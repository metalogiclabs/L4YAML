import Tests.AdversarialInstantiation

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.Serialization.TraceOf
open Tests.AdversarialInstantiation
namespace Tests.AdversarialInstantiation.P287.CompactValue

def step (s : ScannerState) : ScannerState :=
  match scanNextToken s with
  | .ok (some t) => t
  | _ => s
def good (s : ScannerState) : Bool :=
  match scanNextToken s with
  | .ok (some _) => true
  | _ => false
lemma step_ok {s : ScannerState} (h : good s = true) : scanNextToken s = .ok (some (step s)) := by
  unfold good at h
  unfold step
  cases he : scanNextToken s with
  | error e => simp [he] at h
  | ok o => cases o <;> simp_all
open L4YAML.Proofs.CouplingBridge
def subject := "?\n: :"
def first := step (StreamBridge.scanSeed subject)
def afterValue := step first
def landing := P205.prepS afterValue
def post := step afterValue

lemma reached : ScanPrefix subject afterValue :=
  ((ScanPrefix.seed : ScanPrefix subject (StreamBridge.scanSeed subject)).step (step_ok (s := StreamBridge.scanSeed subject) (by native_decide))).step
    (step_ok (s := first) (by native_decide))

lemma finalStep : scanNextToken afterValue = .ok (some post) :=
  step_ok (by native_decide)

lemma arm : scanNextToken_preprocess afterValue = .ok (some (landing, ':')) ∧
    BlockGate landing ':' ∧ IndicatorStep landing post ':' := by
  obtain ⟨hp, hi, -⟩ := indicatorStep_of (c := ':') (by native_decide) finalStep
  exact ⟨hp, ⟨okN_eq (by native_decide), okN_eq (by native_decide)⟩, hi⟩

lemma owed : ColonOwed ⟨subject.toList, 0⟩ afterValue landing := by
  obtain ⟨⟨cs, col⟩, h⟩ := corr_of_prefix reached
  obtain ⟨⟨ds, k⟩, g⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ h _ _ arm.1
  have a : cs = [' ', ':'] := CharsFromOffset_unique h.chars_from
    (.cons _ (by native_decide) _ _ (by native_decide)
      (.cons _ (by native_decide) _ _ (by native_decide) (.at_end _ (by native_decide))))
  have b : ds = [':'] := CharsFromOffset_unique g.chars_from
    (.cons _ (by native_decide) _ _ (by native_decide) (.at_end _ (by native_decide)))
  have c : col = 1 := h.col_eq.trans (by native_decide)
  have d : k = 2 := g.col_eq.trans (by native_decide)
  subst cs ds col k
  refine .inr ⟨by native_decide, .inl ⟨.inr ⟨P165.not_entryLast_of_B (by native_decide),
    _, _, h, g, ?_, by decide⟩, .inl (by native_decide)⟩⟩
  exact .cons _ _ _ (.space _ _) (.nil _)

def bit1 := nextFlag (StreamBridge.scanSeed subject) false first
def bit2 := nextFlag first bit1 afterValue

lemma certStep {i : String} {s t : ScannerState} {b : Bool}
    (cert : CertifiedPrefix i s b) (ht : scanNextToken s = .ok (some t))
    (ok : (stepB s b).isSome = true) : CertifiedPrefix i t (nextFlag s b t) := by
  cases he : stepB s b with
  | none => simp [he] at ok
  | some u => exact cert.step ht (stepB_sound (input := i) he ht).2

lemma cert : CertifiedPrefix subject afterValue bit2 := by
  have one : CertifiedPrefix subject first bit1 :=
    certStep (i := subject) .seed (step_ok (s := StreamBridge.scanSeed subject) (by native_decide)) (by native_decide)
  exact certStep one (step_ok (s := first) (by native_decide)) (by native_decide)

lemma bad : ¬ StepObl subject afterValue bit2 post := by
  intro ok
  have ref := (ok.1 (by native_decide) (by native_decide)).1.1
  exact ref.2.2.2 landing arm.1 arm.2.1 arm.2.2 owed

lemma missing (tokens : Array (Positioned YamlToken)) (hs : scan subject = .ok tokens) :
    MissingStep subject tokens := by
  refine ⟨afterValue, post, bit2, cert, finalStep, ?_, bad, (reached.step finalStep).continuation hs⟩
  cases he : stepB afterValue bit2 with
  | none => rfl
  | some u => exact (bad (stepB_sound (input := subject) he finalStep).2).elim

theorem accepted_missing :
    (parseYaml subject).toOption.isSome = true ∧
    ∃ tokens, scan subject = .ok tokens ∧ MissingStep subject tokens := by
  refine ⟨by native_decide, ?_⟩
  have h : (scan subject).toOption.isSome = true := by native_decide
  cases hs : scan subject with
  | error e => simp [hs, Except.toOption] at h
  | ok ts => exact ⟨ts, rfl, missing ts hs⟩

#print axioms accepted_missing
end Tests.AdversarialInstantiation.P287.CompactValue
