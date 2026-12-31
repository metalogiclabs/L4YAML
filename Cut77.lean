import Tests.Guards.Proofs.IffGapCensus

open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

namespace Cut77

def MemberOK (i : String) := ExactSurfaceLanguage i ∧ TraceWellFormed i
def Accepted (i : String) := ∃ ds, parseYaml i = .ok ds
def Bridge (i : String) := ∃ B BF, ScanTraceGap B BF i

def Chain : Prop :=
  (∀ i, MemberOK i → Accepted i) ∧ (∀ i, Accepted i → Bridge i)

def Census : Prop :=
  (∀ k, k < errorCtors → ScansAt k) ∧ ShapeProps ∧ ShapeBlocks ∧
  (∀ k, k < errorCtors → ShapeAt k) ∧ TraceAll

lemma accepted_scan {i} (h : Accepted i) : ∃ ts, scan i = .ok ts := by
  obtain ⟨ds, h⟩ := h
  cases hs : scan i with
  | ok ts => exact ⟨ts,rfl⟩
  | error e => simp [parseYaml, parseYamlRaw, scanFiltered, hs] at h

lemma chain_of_gap (g : ∀ i, IffGap i) : Chain := by
  constructor
  · intro i h
    exact parseYaml_of_gap i ((g i).converse h.1 h.2) h.2
  · intro i h
    obtain ⟨ts,hs⟩ := accepted_scan h
    exact (g i).trace ts hs (.inl h)

lemma recover (h : Chain) : Census := by
  refine ⟨?_, shapeProps, shapeBlocks, ?_, ?_⟩
  · intro k _ i e hs _ hg
    obtain ⟨ts,ht⟩ := accepted_scan (h.1 i hg)
    rw [hs] at ht
    cases ht
  · intro k _
    apply shapeAt_of_refusal
    intro i ts e hs hp _ _ hm hw
    obtain ⟨ds,hd⟩ := h.1 i ⟨hm,hw⟩
    simp [parseYaml, parseYamlRaw, hs, hp] at hd
  · intro i _ _ hp
    exact h.2 i (hp.elim id (h.1 i))

lemma gap (h : Census) : ∀ i, IffGap i :=
  iffGap_of_leaves h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem exact_cut : Census ↔ Chain :=
  ⟨fun h => chain_of_gap (gap h), recover⟩

theorem section77 (h : Chain) (i : String) : Accepted i ↔ MemberOK i :=
  parse_iff_grammar_of_gap i (gap (recover h) i)

-- Minimality over positive implication edges on G, A, S, T.
-- All valuations are abstract, including ones unreachable in this implementation.
inductive Obs where | G | A | S | T deriving DecidableEq
open Obs
def obs := [G,A,S,T]
def rows := [false,true]
def holds (p q : Obs) (v : Obs → Bool) := !v p || v q
def same (p q r s : Obs) : Bool :=
  rows.all fun g => rows.all fun a => rows.all fun x => rows.all fun t =>
    let v : Obs → Bool := fun o => match o with
      | G => g
      | A => a
      | S => x
      | T => t
    let background := (!a || x) && (!a || !t || g)
    let target := (!g || x) && (!g || !x || !t || a) && (!(a || g) || !x || t)
    !background || ((holds p q v && holds r s v) == target)

set_option maxHeartbeats 8000000 in
theorem unique_pair : ∀ p q r s : Obs, same p q r s = true ↔
    (p = G ∧ q = A ∧ r = A ∧ s = T) ∨ (p = A ∧ q = T ∧ r = G ∧ s = A) := by
  intro p q r s
  cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem no_single (p q : Obs) : same p q p q ≠ true := by
  intro h
  rcases (unique_pair p q p q).mp h with ⟨rfl,_,h,_⟩ | ⟨rfl,_,h,_⟩ <;> cases h

#print axioms exact_cut
#print axioms unique_pair
end Cut77
