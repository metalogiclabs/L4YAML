import L4YAML.Scanner.Scanner
open L4YAML L4YAML.Scanner

/- MathGraph pair separation on actual scanner transitions. The decision
   is whether the successor has returned to depth zero. Use the prepared
   character, never the raw cursor (which may still point into trivia). -/
namespace ReturnDiscovery

def bit (b : Bool) (n : Nat) := if b then n else 0

def features (s : ScannerState) (c : Char) :=
  bit (s.flowLevel == 0) 1 + bit (s.flowLevel == 1) 2 +
  bit (c == '[' || c == '{') 4 + bit (c == ']' || c == '}') 8 +
  bit s.simpleKeyAllowed 16 + bit (s.col == 0) 32 +
  bit (s.currentIndent < 0) 64 + bit (s.flowStack.back? == some true) 128

def observe (i : String) (fuel : Nat) : List (Nat × Bool) := Id.run do
  let mut rows := []
  let mut s := (ScannerState.mk' i).emit .streamStart
  if s.peek? == some '\uFEFF' then s := s.consumeBOM
  for _ in [:fuel] do
    let .ok (some t) := scanNextToken s | break
    let .ok (some (_, c)) := scanNextToken_preprocess s | break
    rows := (features s c, t.flowLevel == 0) :: rows
    s := t
  return rows

def training := ["","x","[]","{}","[[]]","[[x]]","{{x}}","[{}, []]","{a: [x, y]}","[a, b]",
  "k: [x]","- {}","[","[[","[x","[x]","{a}","&a [*a]","---\n[]","[\n#x\n]","'['","a\n...\n---\n{}",
  "a: b","x: y\nz: []","{[[]]: [a]}","[[], x]","!t []","[!t {}]","[a, [b]]","[a, b, c]"]
def masks (rows : List (Nat × Bool)) :=
  let pairs := rows.flatMap fun a => rows.filterMap fun b =>
    if a.2 && !b.2 then some (a.1 ^^^ b.1) else none
  let ok := (List.range 256).filter fun m => pairs.all fun p => m &&& p != 0
  ok.filter fun m => !(ok.any fun n => n != m && n &&& m == n)

def fit := (training.flatMap fun i => observe i (i.utf8ByteSize+1)).eraseDups
def generated := ["","- ",": ","a: ","---\n","\uFEFF","[? ", "{k: "].flatMap fun a =>
  ["", "x", "[]", "{k: v}", "'['", "\"}\"", "&a [*a]", "!t x","[","]","? a: [b]","a\n\t#\n "].flatMap fun x =>
  ["","\n "," #\n ","\r\n","\t"].flatMap fun w =>
  ["["++x++w++"]","{"++x++w++"}","[["++x++w++"], []]","{[a]: "++x++w++"}"].map fun y => a++y
def holdout := generated.eraseDups.filter fun i => !training.contains i
end ReturnDiscovery

open ReturnDiscovery
def main : IO Unit := do
  let ms := masks fit
  if ms != [15] then throw (IO.userError "support changed")
  for (x,y) in [(81,80),(90,88),(113,117),(74,66)] do
    if !fit.contains (x,true) || !fit.contains (y,false) then throw (IO.userError "missing witness pair")
  IO.println s!"fit={fit.length} minimal={ms}"
  for m in ms do
    let table := (fit.map fun (x,y) => (x &&& m,y)).eraseDups
    IO.println s!"mask={m} table={table}"
    let mut count := 0
    let mut missed := 0
    let mut bad := 0
    for i in holdout do
      for (x,y) in observe i (i.utf8ByteSize+1) do
        count := count + 1
        match table.lookup (x &&& m) with
        | none => missed := missed + 1
        | some z => if z != y then bad := bad + 1
    IO.println s!"holdout={holdout.length} steps={count} unseen={missed} wrong={bad}"
    if missed != 0 || bad != 0 then throw (IO.userError "return law failed")
    -- Emit the learned positive rows as an executable proof obligation.
    -- The checker uses the actual scanner relation and arbitrary states.
    let rows := (table.filter Prod.snd).map Prod.fst
    let rhs := String.intercalate " ∨ " (rows.map fun r => s!"code s.flowLevel c = {r}")
    IO.println "BEGIN_LEAN"
    IO.println "import ReturnMinimum"
    IO.println "import ReturnInduction"
    IO.println "open L4YAML L4YAML.Scanner L4YAML.Tests.Guards.ReturnMinimum"
    IO.println "open L4YAML.Tests.Guards.ReturnInduction L4YAML.Tests.Guards.GrammarOwnedUntil"
    IO.println "namespace L4YAML.Tests.Guards.ReturnSynthesis"
    IO.println "lemma learned {i : String} {s p t : ScannerState} {c : Char}"
    IO.println "    (hp : scanNextToken_preprocess s=.ok (some (p,c)))"
    IO.println "    (hn : scanNextToken s=.ok (some t)) :"
    IO.println s!"    Active i t ↔ ({rhs}) ∨ ∃ e, OwnedUntil i t e := by"
    IO.println "  unfold Active"
    IO.println "  rw [decoded hp hn]"
    IO.println "#print axioms learned"
    IO.println "end L4YAML.Tests.Guards.ReturnSynthesis"
