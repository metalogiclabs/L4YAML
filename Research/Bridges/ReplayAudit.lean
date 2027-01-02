import Lean

/- Standalone replay checks. Read only printed Lean dependency lists.
   Reject missing profiles, extra dependencies and unaccounted native sites. -/
namespace ReplayAudit

def ensureThat (condition : Bool) (msg : String) : IO Unit := do
  unless condition do throw (IO.userError msg)

def deps (file decl : String) : IO (List String) := do
  let text ← IO.FS.readFile file
  let some tail := (text.splitOn ("'" ++ decl ++ "' depends on axioms:")).tail.head?
    | throw (IO.userError ("no dependency profile for " ++ decl))
  let body := tail.trimAscii.toString
  ensureThat (body.startsWith "[" && body.contains "]") ("malformed profile for " ++ decl)
  let values := (((body.drop 1).toString.splitOn "]").headD "").splitOn ","
  let names := values.map fun v => v.trimAscii.toString
  ensureThat (names.all fun n => !n.isEmpty && n != "sorryAx") ("invalid dependency for " ++ decl)
  return names

def standard := ["propext","Classical.choice","Quot.sound"]

def libraryNative (name : String) : Bool :=
  let s := if name.endsWith "✝" then (name.dropEnd 1).toString else name
  match s.splitOn "._native.native_decide.ax_" with
  | [stem, suffix] =>
    stem.startsWith "L4YAML.Proofs." &&
    match suffix.splitOn "_" with
    | [a,b] => a.toNat?.isSome && b.toNat?.isSome
    | _ => false
  | _ => false

def baseline : IO (List String) := do
  let a ← deps "profile.log" "L4YAML.Tests.Guards.Section77.parse_iff_grammar"
  ensureThat (a.length == 78 && a.eraseDups.length == 78 &&
    (a.take 3).all (standard.contains ·) && (a.drop 3).all libraryNative) "unexpected §7.7 dependencies"
  IO.println "97/97, three standard axioms and 75 library native_decide sites"
  return a

def check (file decl : String) (allowed : List String) (witness := false) : IO Unit := do
  let used ← deps file decl
  let extra := used.filter (fun n => !allowed.contains n)
  IO.println s!"{decl} {used.length} additional dependencies {extra}"
  if witness then
    ensureThat (extra == ["MutantCases.witnesses._native.native_decide.ax_1_1"]) decl
  else
    ensureThat extra.isEmpty decl

def checkProfiles (phase : String) : IO Unit := do
  let base ← baseline
  let ns := "L4YAML.Proofs.TokenGrammar."
  match phase with
  | "base" => pure ()
  | "accepted" =>
    for n in ["accepted_spans","accepted_roots","accepted_links","accepted_root_links"] do
      check "accepted.log" (ns ++ n) base
  | "theorem" =>
    for n in ["node_total","spells","ordered_values","metadata","some_reading","every_reading"] do
      check "theorem.log" (ns ++ "MeaningFlow." ++ n) standard
    for n in ["tables","from_tokens","agreement"] do
      check "theorem.log" ("P1." ++ n) standard
    for n in ["content","public_content","separates","rejects_all"] do
      check "theorem.log" (ns ++ "DocumentContent." ++ n) base (n == "rejects_all")
  | _ => throw (IO.userError phase)

structure Field where
  spelling : String
  anchor : String := ""
  aliasName : String := ""
  nested : Bool := false

def choices : List Field :=
  [⟨"&a z","a","",false⟩, ⟨"&b z","b","",false⟩,
   ⟨"*a","","a",false⟩, ⟨"*b","","b",false⟩,
   ⟨"&a [*a]","a","a",true⟩, ⟨"&b [*a]","b","a",true⟩,
   ⟨"&a [*b]","a","b",true⟩, ⟨"&b [*b]","b","b",true⟩]

/-- Independent positional oracle. Enumerate eligible positions for each
use, including a containing collection only when the use is nested. -/
def row (a b c : Field) : IO String := do
  let fields : List Field := [⟨"&a x","a","",false⟩,⟨"&b x","b","",false⟩,a,b,c]
  let mut edges := #[]
  for (f,i) in fields.zipIdx do
    if !f.aliasName.isEmpty then
      let limit := if f.nested then i+1 else i
      let eligible := (fields.take limit).zipIdx.filter fun p => p.1.anchor == f.aliasName
      let some (_,target) := eligible.getLast? | throw (IO.userError "missing target")
      let rest := if f.nested then ",.item 0" else ""
      edges := edges.push s!"([.item {i}{rest}],some [.item {target}])"
  let yaml := "[" ++ String.intercalate ", " (fields.map Field.spelling) ++ "]"
  return "(\"" ++ yaml ++ "\",[" ++ String.intercalate "," edges.toList ++ "])"

def generate : IO Unit := do
  let mut rows := #[]
  for a in choices do
    for b in choices do
      for c in choices do
        rows := rows.push (← row a b c)
  ensureThat (rows.size == 512 && rows.toList.eraseDups.length == 512) "incomplete controls"
  IO.println "namespace EdgeControls\nopen LinkRepair\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000"
  for k in [:16] do
    let i := k*32
    let batch := String.intercalate ",\n" (rows.extract i (i+32)).toList
    IO.println s!"def batch{i} : List (String × List Edge) := [{batch}]"
    IO.println s!"#guard batch{i}.all (fun r => decide ((LinkRepair.get r.1).map Prod.snd = some [r.2]))"
  IO.println "end EdgeControls"
end ReplayAudit

def main (args : List String) : IO Unit :=
  match args with
  | ["layouts"] => ReplayAudit.generate
  | [phase] => ReplayAudit.checkProfiles phase
  | _ => throw (IO.userError "expected one replay phase")
