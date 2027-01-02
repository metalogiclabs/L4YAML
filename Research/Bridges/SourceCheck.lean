import Research.Bridges.ProblemOne

/-! Independent source productions for the mutant boundary.
The expected value, edge and spelling functions use no parser, scanner,
composition routine, event decoder or token grammar. Finite fragment only. -/
open L4YAML L4YAML.TokenParser LinkRepair
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Tests.Guards.Section77
namespace SourceCheck

abbrev Obs := List YamlDocument × List (List Edge)
abbrev Parser := String → Except ScanError LinkRepair.Result
def letter (i : Fin 3) : String := if i.val = 0 then "a" else if i.val = 1 then "b" else "x"
def scalar (x : String) : YamlValue := .scalar { content := x, style := .plain }
def doc (v : YamlValue) : YamlDocument := { value := v }
def wrap (nested : Bool) (v : YamlValue) : YamlValue :=
  if nested then .sequence .flow #[v] none none else v

/-- Codes are grammar choices. The alias production chooses one of three
ordered pairs of distinct positions with the definition before the use. -/
inductive Form where
  | single (i : Fin 3)
  | pair (i j : Fin 3)
  | binding (i : Fin 3) (nested : Bool) (place : Fin 3)

def slots (p : Fin 3) : Nat × Nat :=
  if p.val = 0 then (0,2) else if p.val = 1 then (1,2) else (0,1)
def spell : Form → String
  | .single i => letter i
  | .pair i j => "--- " ++ letter i ++ "\n--- " ++ letter j
  | .binding i n p =>
    let x := if n then "[" ++ letter i ++ "]" else letter i
    let part := fun (k : Nat) => if k = (slots p).1 then "&a " ++ x
      else if k = (slots p).2 then "*a" else x
    "[" ++ part 0 ++ ", " ++ part 1 ++ ", " ++ part 2 ++ "]"

def meaning : Form → Obs
  | .single i => ([doc (scalar (letter i))], [[]])
  | .pair i j => ([doc (scalar (letter i)), doc (scalar (letter j))], [[],[]])
  | .binding i n p =>
    let v := wrap n (scalar (letter i))
    ([doc (.sequence .flow #[v,v,v] none none)],
      [[([.item (slots p).2], some [.item (slots p).1])]])

def read (p : Parser) (x : String) : Option Obs :=
  match p x with
  | .ok r => some (r.1.toList,r.2)
  | .error _ => none

def Satisfies (p : Parser) := ∀ t, read p (spell t) = some (meaning t)
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
lemma single_ok : ∀ i, read graphParse (spell (.single i)) = some (meaning (.single i)) := by
  native_decide
lemma pair_ok : ∀ i j, read graphParse (spell (.pair i j)) = some (meaning (.pair i j)) := by
  native_decide
lemma binding_ok : ∀ i n p, read graphParse (spell (.binding i n p)) =
    some (meaning (.binding i n p)) := by native_decide

lemma original : Satisfies graphParse := by
  intro t
  cases t with
  | single i => exact single_ok i
  | pair i j => exact pair_ok i j
  | binding i n p => exact binding_ok i n p

lemma grammar (t : Form) : ExactSurfaceLanguage (spell t) ∧ TraceWellFormed (spell t) := by
  have h := original t
  unfold read at h
  cases e : graphParse (spell t) with
  | error err => rw [e] at h; contradiction
  | ok r =>
    apply (parse_iff_grammar _).mp
    exact ⟨r.1, by rw [← LinkRepair.projection, e]⟩

def u := Form.pair 0 1
def v := Form.binding 2 false 0
def run (i : Fin 14) : Parser :=
  if h : i.val < 13 then MutantCases.mutant ⟨i.val,h⟩ else graphParse
def code (i : Fin 14) := (read (run i) (spell u),read (run i) (spell v))
lemma identify : ∀ i j, code i = code j → i = j := by native_decide
lemma terminal (i j : Fin 14) : code i = code j ↔ ∀ x, run i x = run j x := by
  constructor
  · intro h
    rw [identify i j h]
    intro x
    rfl
  · intro h
    simp only [code,read,h]
#print axioms terminal

def Passes (p : Parser) (t : Form) := read p (spell t) = some (meaning t)
lemma two : ∀ i, ¬ (Passes (MutantCases.mutant i) u ∧ Passes (MutantCases.mutant i) v) := by
  unfold Passes
  native_decide
lemma reject (i : Fin 13) : ¬ Satisfies (MutantCases.mutant i) :=
  fun h => two i ⟨h u,h v⟩

/-- No one input, even outside this grammar, can kill all 13 mutants. -/
lemma one_fails (x : String) : ∃ i, MutantCases.mutant i x = graphParse x := by
  by_cases h : x = LinkRepair.A
  · subst x
    refine ⟨0, ?_⟩
    have sz : (match parseYamlRaw LinkRepair.A with
      | .error _ => false
      | .ok ds => decide (ds.size ≤ 1)) = true := by native_decide
    cases he : parseYamlRaw LinkRepair.A with
    | error e => simp [MutantCases.mutant, graphParse, he]
    | ok ds =>
      rw [he] at sz
      have le : ds.size ≤ 1 := of_decide_eq_true sz
      simp [MutantCases.mutant, graphParse, he, Probe.alter,le]
  · refine ⟨10, ?_⟩
    cases he : parseYamlRaw x <;> simp [MutantCases.mutant, graphParse, h, he] <;> rfl

/-- The August stopping condition applied to the entire solution set
of a proposed source interpretation. -/
def Accepted (x : String) := ExactSurfaceLanguage x ∧ TraceWellFormed x
def Exact (R : String → Obs → Prop) :=
  ∀ x, Accepted x → ∀ o, R x o ↔ read graphParse x = some o
def Covers (R : String → Obs → Prop) :=
  ∀ x, Accepted x → ∃ o, R x o ∧ read graphParse x = some o
def Unique (R : String → Obs → Prop) :=
  ∀ x, Accepted x → ∀ o q, R x o → R x q → o = q
lemma criterion (R : String → Obs → Prop) : Exact R ↔ Covers R ∧ Unique R := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨ds,hd⟩ := (parse_iff_grammar x).mpr hx
      rw [← LinkRepair.projection] at hd
      cases he : graphParse x with
      | error e => rw [he] at hd; contradiction
      | ok r =>
        have ho : read graphParse x = some (r.1.toList,r.2) := by simp [read,he]
        exact ⟨_, (h x hx _).mpr ho, ho⟩
    · intro x hx o q ho hq
      exact Option.some.inj (((h x hx o).mp ho).symm.trans ((h x hx q).mp hq))
  · rintro ⟨hc,hu⟩ x hx o
    obtain ⟨q,hq,eq⟩ := hc x hx
    constructor
    · intro ho
      rw [hu x hx o q ho hq]
      exact eq
    · intro ho
      rw [Option.some.inj (ho.symm.trans eq)]
      exact hq
#print axioms original
#print axioms grammar
#print axioms two
#print axioms reject
#print axioms one_fails
#print axioms criterion
end SourceCheck
