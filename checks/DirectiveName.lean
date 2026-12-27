import VerifiedParser
import L4YAML.Parser.IndexedComposition

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.CharPredicates L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse

namespace L4YAML.DirectiveName

-- §7.7 refinement for [84]. A nonempty ns-char prefix exists exactly
-- when its first character exists and is ns-char. Locations come from
-- scanner dispatch, so quoted and block content is never line-filtered.
def start (input : String) : ScannerState :=
  let s := (ScannerState.mk' input).emit .streamStart
  match s.peek? with
  | some '\uFEFF' => s.consumeBOM
  | _ => s

def Named (s : ScannerState) : Prop :=
  ∀ p, scanNextToken_preprocess s = .ok (some (p,'%')) → p.col = 0 →
    ∃ c, p.advance.peek? = some c ∧ isNsChar c

def valid (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p,'%')) =>
    p.col != 0 || match p.advance.peek? with
      | some c => isNbCharBool c && !isWhiteSpaceBool c
      | none => false
  | _ => true

theorem valid_iff (s : ScannerState) : valid s = true ↔ Named s := by
  unfold valid Named
  cases h : scanNextToken_preprocess s with
  | error => simp
  | ok a =>
    cases a with
    | none => simp
    | some a =>
      obtain ⟨p,c⟩ := a
      by_cases e : c = '%'
      · subst c
        by_cases z : p.col = 0
        · cases ha : p.advance.peek? <;>
            simp [z,ha,isNbCharBool,isNsChar,isPrintable_iff,← Bool.not_eq_true,
              isLineBreak_iff,isWhiteSpace_iff] <;> grind
        · simp [z]
      · simp [e]

inductive Visit : ScannerState → Nat → ScannerState → Prop where
  | zero {s} : Visit s 0 s
  | next {s p q n} : scanNextToken s = .ok (some p) → Visit p n q → Visit s (n+1) q

def check : Nat → ScannerState → Option (Nat × Nat)
  | 0, _ => none
  | n+1, s =>
    if valid s then
      match scanNextToken s with
      | .ok (some p) => check n p
      | _ => none
    else
      match scanNextToken_preprocess s with
      | .ok (some (p,_)) => some (p.line,p.col)
      | _ => some (s.line,s.col)

theorem check_iff (fuel : Nat) (s : ScannerState) :
    check fuel s = none ↔ ∀ n < fuel, ∀ t, Visit s n t → Named t := by
  induction fuel generalizing s with
  | zero => simp [check]
  | succ k ih =>
    have step : (∀ n < k+1, ∀ t, Visit s n t → Named t) ↔
        Named s ∧ ∀ p, scanNextToken s = .ok (some p) → check k p = none := by
      constructor
      · intro h
        exact ⟨h 0 (by omega) s .zero, fun p hp => (ih p).mpr
          (fun n hn t ht => h (n+1) (by omega) t (.next hp ht))⟩
      · rintro ⟨hs,h⟩ n hn t ht
        cases ht with
        | zero => exact hs
        | next hp hv => exact (ih _).mp (h _ hp) _ (by omega) _ hv
    rw [step,← valid_iff,check]
    split
    · split <;> simp_all
    · split <;> simp_all

def parse (input : String) : Except ScanError (Array YamlDocument) :=
  match check ((input.utf8ByteSize+1)*4) (start input) with
  | none => parseYaml input
  | some (l,c) => .error (.directiveTrailingContent l c)

theorem parse_iff_grammar (input : String) :
    (∃ docs, parse input = .ok docs) ↔
      (ExactSurfaceLanguage input ∧ TraceWellFormed input) ∧
      ∀ n < (input.utf8ByteSize+1)*4, ∀ t, Visit (start input) n t → Named t := by
  rw [← Section77.parse_iff_grammar,← check_iff]
  unfold parse
  split <;> simp_all

#print axioms parse_iff_grammar
end L4YAML.DirectiveName

open L4YAML.DirectiveName

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture list")
  let mut count := 0
  let files := (← IO.FS.lines root).map System.FilePath.mk
  for file in files do
    if file.fileName == some "in.yaml" then
      let input ← IO.FS.readFile file
      let fail ← (file.withFileName "error").pathExists
      if (parse input).isOk == fail then throw (IO.userError s!"fixture {file}")
      count := count + 1
  unless count == 402 do throw (IO.userError s!"fixtures {count}")
  let mut total := 0
  for pre in ["","\uFEFF","# note\n","---\nx\n...\n","%a\n"] do
    for nl in ["\n","\r","\r\n"] do
      for name in [""," ","\t"," foo","a","λ","YAML 1.2","TAG ! !"] do
        let input := pre ++ "%" ++ name ++ nl ++ "---"
        let ok := ![""," ","\t"," foo"].contains name
        let a := (parseYaml input).isOk
        let b := (TokenParser.Indexed.parseYamlIx input).isOk
        unless a && b && (parse input).isOk == ok do
          throw (IO.userError s!"{repr input} legacy={a} indexed={b} guarded={(parse input).isOk}")
        total := total+1
  for input in ["'% '","\"%\"","|\n  %\n","# %\n","---\n%a"] do
    unless (parse input).isOk == (parseYaml input).isOk do throw (IO.userError input)
  let w := "%\n---"
  for i in [:w.length] do
    let x := String.ofList (w.toList.eraseIdx i)
    if (parseYaml x).isOk != (parse x).isOk then throw (IO.userError s!"smaller {repr x}")
  IO.println s!"fixtures={count} directive cases={total} deletions=5"
