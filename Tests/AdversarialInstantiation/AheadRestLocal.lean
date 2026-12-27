module
public import Tests.AdversarialInstantiation.AheadRestCheck
import all Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.AdversarialInstantiation.AheadRestCheck

/-!
# A key's own property run (§7.7, SideAheadRest, items 961 and 968)

Cross the first value's layout with the key's property order. At s5 the
previous property belongs to the preceding value. At s6 both belong to
the key. Compare the suffix after s4 with the suffix at the saved key.
The comparison concerns the token check only. It supplies no grammar
derivation or general producer for TKeyFramesOn.
-/

namespace Tests.AdversarialInstantiation.AheadRestLocal
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open Tests.AdversarialInstantiation.P961
def crossed1 := "a: &x !t\n&y !u b: c"
def crossed2 := "a: &x\n  !t\n!u &y b: c"
def events7 (i : String) := goOut (stateAt i 7).tokens.toList []
example : ∀ i ∈ [in1, in2, crossed1, crossed2],
    (match parseYaml i with | .ok _ => true | .error _ => false) = true ∧
    (List.range 7).all (stepOk i) = true ∧
    levelsOf (stateAt i 7) = [FrameLevel.map 0] ∧
    (stateAt i 7).simpleKey.possible = true ∧ (stateAt i 7).simpleKey.pos.col = 0 ∧
    (stateAt i 7).allowDirectives = false := by native_decide
example : events7 in1 = events7 crossed1 ∧ events7 in2 = events7 crossed2 ∧
    events7 in1 ≠ events7 crossed2 ∧ events7 in2 ≠ events7 crossed1 := by native_decide


abbrev Tok := Positioned YamlToken
def pair (s : ScannerState) : Option (Tok × Tok) := do
  let b :: rest := s.tokens.toList.reverse | none
  let a :: _ := rest.dropWhile (fun t => isPh t.val) | none
  return (a,b)
def bit (s : ScannerState) : Bool :=
  match pair s with
  | some (a, _) => decide (s.simpleKey.pos.offset ≤ a.pos.offset)
  | none => false

/-- For two ordered property tokens, membership of both in the saved
key's offset interval reduces exactly to membership of the first. -/
lemma local_iff {s : ScannerState} {a b : Tok} (h : pair s = some (a,b))
    (ho : a.pos.offset ≤ b.pos.offset) (he : b.pos.offset < s.offset) :
    bit s = true ↔ (s.simpleKey.pos.offset ≤ a.pos.offset ∧ a.pos.offset < s.offset) ∧
      (s.simpleKey.pos.offset ≤ b.pos.offset ∧ b.pos.offset < s.offset) := by
  simp only [bit, h, decide_eq_true_eq]
  omega

def kind : YamlToken → Nat
  | .anchor _ => 1
  | .tag _ _ => 2
  | _ => 0
def view (s : ScannerState) :=
  (fullB s.tokens.toList, (pair s).map fun (a,b) => (kind a.val, kind b.val))
def own (i : String) (n : Nat) :=
  fullB ((stateAt i n).tokens.toList.drop (stateAt i 4).tokens.size)
/-- Both views end in tag, anchor, with a different owner for the tag. -/
lemma same : view (stateAt in1 5) = view (stateAt in2 6) := by native_decide
lemma no_decoder : ¬ ∃ f : (Bool × Option (Nat × Nat)) → Bool,
    f (view (stateAt in1 5)) = own in1 5 ∧ f (view (stateAt in2 6)) = own in2 6 := by
  rintro ⟨f, h, k⟩
  rw [same, k] at h
  exact (by native_decide : own in2 6 ≠ own in1 5) h
def projection (t : Tok) := (t.pos.offset, kind t.val, isPh t.val)
example : ∀ i ∈ [in1, in2, crossed1, crossed2],
    ∀ n ∈ [5,6], (stateAt i n).simpleKey.possible = true ∧
    fullB (stateAt i n).tokens.toList = true ∧
    ((stateAt i n).tokens.toList.take (stateAt i 4).tokens.size).map projection = (stateAt i 4).tokens.toList.map projection ∧
    own i n = decide (n = 6) ∧ bit (stateAt i n) = own i n ∧
    (match pair (stateAt i n) with
    | none => false
    | some (a,b) => decide (a.pos.offset ≤ b.pos.offset ∧ b.pos.offset < (stateAt i n).offset)) = true := by
  native_decide
#print axioms local_iff
#print axioms no_decoder
/-- Keep placeholders transparent even if their own positions are synthetic. -/
def keep (k : Nat) (t : Tok) : Bool := isPh t.val || decide (k ≤ t.pos.offset)
def ph (t : Tok) := isPh t.val

lemma through_placeholders (k : Nat) (r : List Tok) :
    (r.takeWhile (keep k)).dropWhile ph = (r.dropWhile ph).takeWhile (keep k) := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    cases h : ph x with
    | true =>
      have hx : keep k x = true := by simp [keep, show isPh x.val = true from h]
      simp [List.takeWhile, List.dropWhile, hx, h, ih]
    | false =>
      cases hx : keep k x <;> simp [List.takeWhile, List.dropWhile, h, hx]

/-- Exact reduction of the key-local P961 check to one comparison.
No assumption on older tokens, intervening placeholders, or layout. -/
lemma full_iff {a b : Tok} {r tail : List Tok} {k : Nat}
    (hr : r.dropWhile ph = a :: tail)
    (ha : a.val.isNodeProperty = true) (hb : b.val.isNodeProperty = true)
    (ho : a.pos.offset ≤ b.pos.offset) :
    fullB ((b :: r).takeWhile (keep k)).reverse = decide (k ≤ a.pos.offset) := by
  have hp : isPh a.val = false := by
    cases h : a.val <;> simp [isPh] <;> simp [h, YamlToken.isNodeProperty] at ha
  have hq : isPh b.val = false := by
    cases h : b.val <;> simp [isPh] <;> simp [h, YamlToken.isNodeProperty] at hb
  unfold fullB
  rw [List.reverse_reverse]
  by_cases h : k ≤ b.pos.offset
  · have hx : keep k b = true := by simp [keep, h]
    rw [List.takeWhile, hx]
    change (b.val.isNodeProperty && (match (r.takeWhile (keep k)).dropWhile ph with
      | t :: _ => t.val.isNodeProperty | [] => false)) = _
    rw [through_placeholders, hr]
    by_cases hk : k ≤ a.pos.offset <;> simp [List.takeWhile, keep, hp, hk, ha, hb]
  · have hn : ¬ k ≤ a.pos.offset := fun hk => h (Nat.le_trans hk ho)
    have hx : keep k b = false := by simp [keep, hq, h]
    simp [List.takeWhile, hx, hn]
#print axioms full_iff

def keyFull (s : ScannerState) :=
  fullB (s.tokens.toList.reverse.takeWhile (keep s.simpleKey.pos.offset)).reverse
example : ∀ i ∈ [in1, in2, crossed1, crossed2], ∀ n ∈ [5,6],
    keyFull (stateAt i n) = own i n := by native_decide
end Tests.AdversarialInstantiation.AheadRestLocal
