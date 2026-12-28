import IndicatorRestClosure
import L4YAML.Proofs.Serialization.TraceOf.ContentTransports
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open L4YAML.Tests.Guards.PropertyOriginFold
namespace IndicatorRestWitness
set_option maxHeartbeats 2000000

def input : String := ": !\n-"
def stateAt : Nat → ScannerState
  | 0 => scanSeed input
  | n + 1 => match scanNextToken (stateAt n) with
    | .ok (some s) => s
    | _ => stateAt n
def pre (n : Nat) : ScannerState × Char :=
  match scanNextToken_preprocess (stateAt n) with
  | .ok (some p) => p
  | _ => (stateAt n, ' ')
def stepOk (n : Nat) : Bool :=
  match scanNextToken (stateAt n) with | .ok (some _) => true | _ => false
def preOk (n : Nat) : Bool :=
  match scanNextToken_preprocess (stateAt n) with | .ok (some _) => true | _ => false
def flowNone (n : Nat) : Bool :=
  match scanNextToken_dispatchFlowIndicators (adOf (pre n).1) (pre n).2 with
  | .ok none => true | _ => false
def blockNone (n : Nat) : Bool :=
  match scanNextToken_dispatchBlockIndicators (adOf (pre n).1) (pre n).2 with
  | .ok none => true | _ => false
def noMarker (n : Nat) : Bool :=
  !atDocumentStart (pre n).1 && !atDocumentEnd (pre n).1
def accepted : Bool := match parseYaml input with | .ok _ => true | _ => false
lemma accepted_true : accepted = true := by native_decide
lemma parses : ∃ docs, parseYaml input = .ok docs := by
  have h := accepted_true
  unfold accepted at h
  cases e : parseYaml input with
  | error err => simp [e] at h
  | ok docs => exact ⟨docs, rfl⟩

lemma step_eq (n : Nat) (h : stepOk n = true) :
    scanNextToken (stateAt n) = .ok (some (stateAt (n+1))) := by
  unfold stepOk at h
  cases hs : scanNextToken (stateAt n) with
  | error e => simp [hs] at h
  | ok o => cases o with
    | none => simp [hs] at h
    | some s => simp [stateAt, hs]
lemma pre_eq (n : Nat) (h : preOk n = true) :
    scanNextToken_preprocess (stateAt n) = .ok (some (pre n)) := by
  unfold preOk at h
  cases hs : scanNextToken_preprocess (stateAt n) with
  | error e => simp [hs] at h
  | ok o => cases o with
    | none => simp [hs] at h
    | some pc => simp [pre, hs]

lemma kind (n : Nat) (hs : stepOk n = true) (hp : preOk n = true)
    (hf : flowNone n = true) (hm : noMarker n = true) (hd : (pre n).2 ≠ '%') :
    BlockGate (pre n).1 (pre n).2 ∧
      (IndicatorStep (pre n).1 (stateAt (n+1)) (pre n).2 ∨
        (scanNextToken_dispatchBlockIndicators (adOf (pre n).1) (pre n).2 = .ok none ∧
          ContentStep (pre n).1 (stateAt (n+1)) (pre n).2)) := by
  obtain ⟨p,c,hpre,h⟩ := step_kind (step_eq n hs)
  rw [pre_eq n hp] at hpre
  have he : pre n = (p,c) := by simpa using hpre
  have he1 : p = (pre n).1 := (congrArg Prod.fst he).symm
  have he2 : c = (pre n).2 := (congrArg Prod.snd he).symm
  subst p; subst c
  rcases h with ⟨hc,-⟩ | hm' | ⟨-,hf'⟩ | ⟨hg,hi⟩ | ⟨hg,hb,hc⟩
  · exact (hd hc).elim
  · unfold noMarker at hm
    rcases hm' with ⟨h,-⟩ | ⟨h,-⟩ <;> simp [h] at hm
  · unfold flowNone at hf
    rw [hf'] at hf
    cases hf
  · exact ⟨hg,.inl hi⟩
  · exact ⟨hg,.inr ⟨hb,hc⟩⟩

lemma indicator (n : Nat) (hs : stepOk n = true) (hp : preOk n = true)
    (hf : flowNone n = true) (hm : noMarker n = true) (hd : (pre n).2 ≠ '%')
    (hb : blockNone n = false) :
    BlockGate (pre n).1 (pre n).2 ∧ IndicatorStep (pre n).1 (stateAt (n+1)) (pre n).2 := by
  obtain ⟨hg,hi | ⟨he,_⟩⟩ := kind n hs hp hf hm hd
  · exact ⟨hg,hi⟩
  · unfold blockNone at hb
    rw [he] at hb
    cases hb

lemma content (n : Nat) (hs : stepOk n = true) (hp : preOk n = true)
    (hf : flowNone n = true) (hm : noMarker n = true) (hd : (pre n).2 ≠ '%')
    (hb : blockNone n = true) :
    BlockGate (pre n).1 (pre n).2 ∧
    scanNextToken_dispatchBlockIndicators (adOf (pre n).1) (pre n).2 = .ok none ∧
    ContentStep (pre n).1 (stateAt (n+1)) (pre n).2 := by
  obtain ⟨hg,hi | he⟩ := kind n hs hp hf hm hd
  · unfold blockNone at hb
    rw [hi.2] at hb
    cases hb
  · exact ⟨hg,he⟩

lemma st0 : scanNextToken (stateAt 0) = .ok (some (stateAt 1)) := step_eq 0 (by native_decide)
lemma st1 : scanNextToken (stateAt 1) = .ok (some (stateAt 2)) := step_eq 1 (by native_decide)
lemma st2 : scanNextToken (stateAt 2) = .ok (some (stateAt 3)) := step_eq 2 (by native_decide)
lemma p0 : scanNextToken_preprocess (stateAt 0) = .ok (some ((pre 0).1, ':')) := by
  have h := pre_eq 0 (by native_decide)
  have he : (pre 0).2 = ':' := by native_decide
  rw [← he]; exact h
lemma p1 : scanNextToken_preprocess (stateAt 1) = .ok (some ((pre 1).1, '!')) := by
  have h := pre_eq 1 (by native_decide)
  have he : (pre 1).2 = '!' := by native_decide
  rw [← he]; exact h
lemma p2 : scanNextToken_preprocess (stateAt 2) = .ok (some ((pre 2).1, '-')) := by
  have h := pre_eq 2 (by native_decide)
  have he : (pre 2).2 = '-' := by native_decide
  rw [← he]; exact h
lemma ind0 : IndicatorStep (pre 0).1 (stateAt 1) ':' := by
  have h := (indicator 0 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)).2
  rwa [show (pre 0).2 = ':' by native_decide] at h
lemma ct1 : BlockGate (pre 1).1 '!' ∧
    scanNextToken_dispatchBlockIndicators (adOf (pre 1).1) '!' = .ok none ∧
    ContentStep (pre 1).1 (stateAt 2) '!' := by
  have h := content 1 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)
  rwa [show (pre 1).2 = '!' by native_decide] at h
lemma ind2 : BlockGate (pre 2).1 '-' ∧ IndicatorStep (pre 2).1 (stateAt 3) '-' := by
  have h := indicator 2 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)
  rwa [show (pre 2).2 = '-' by native_decide] at h
lemma zero0 : (stateAt 0).flowLevel = 0 := by native_decide
lemma zero1 : (stateAt 1).flowLevel = 0 := by native_decide
lemma zero2 : (stateAt 2).flowLevel = 0 := by native_decide
lemma zero3 : (stateAt 3).flowLevel = 0 := by native_decide
lemma prefix1 : ScanPrefix input (stateAt 1) := .step .seed st0
lemma prefix2 : ScanPrefix input (stateAt 2) := .step prefix1 st1
lemma D0 : Depth0 ⟨input.toList, 0⟩ (stateAt 0) := (scanSeed_depth0 input).2
lemma T0 : TFrames0 ⟨input.toList, 0⟩ (stateAt 0) := scanSeed_frames0 input

lemma T1 : TFrames0 ⟨input.toList, 0⟩ (stateAt 1) := by
  have b := D0.2.2
  have h := colonOpen_of_frames0 T0 zero0 b.akpi b.sound p0 ind0 (colonWalk_of_step b zero0 p0 ind0)
  have ha : TFrames0At ⟨input.toList,0⟩ (stateAt 0) (stateAt 1) := by
    rcases h with h | hr | hl
    · exact h
    · rcases hr with ⟨_,_,_,_,_,hoff,_⟩ | ⟨_,_,_,hc,_,_,hn⟩
      · exact (show ¬ 0 < (stateAt 0).offset by native_decide) hoff |>.elim
      · exact (hn (by rw [hc.col_eq]; native_decide)).elim
    · exact ((show ¬ ((pre 0).1.col : Int) ≤ (pre 0).1.currentIndent by native_decide) hl).elim
  exact ha.back_step T0 st0 p0 (ind0.not_boundary p0)
lemma D1 : Depth0 ⟨input.toList,0⟩ (stateAt 1) :=
  ⟨T1.depth0,D0.2.1.step st0 zero0 zero1 D0.2.2,D0.2.2.step st0⟩
lemma K1 : PropColonKey ⟨input.toList, 0⟩ (stateAt 1) := by
  right
  intro p t hp _
  rw [p1] at hp
  simp at hp
lemma K2 : PropColonKey ⟨input.toList, 0⟩ (stateAt 2) := by
  right
  intro p t hp _
  rw [p2] at hp
  simp at hp

def nodeLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with
  | none => false
  | some t => t.val.isNodeBody || t.val == .flowSequenceEnd || t.val == .flowMappingEnd
lemma notNodeLast (s : ScannerState) (h : nodeLastB s = false) : ¬ NodeLast s := by
  rintro ⟨t,ht,hnode⟩
  unfold nodeLastB at h
  rw [ht] at h
  rcases hnode with he | he | he <;> simp [he] at h

lemma T2 : TFrames0 ⟨input.toList,0⟩ (stateAt 2) := by
  have B : BaseStep input (stateAt 1) (stateAt 2) := ⟨st1,zero1,prefix1,D1,T1,K1⟩
  have h := ContentTransports.sideContentRest input _ _ _ _ B zero2 p1 ct1.1 ct1.2.1 ct1.2.2
    (notNodeLast _ (by native_decide))
  have ht := (contentOwed_of_frames0 T1 zero1 p1 ct1.2.2).resolve_right h
  exact ht.back_step T1 st1 p1 ct1.2.2.not_boundary
lemma D2 : Depth0 ⟨input.toList,0⟩ (stateAt 2) :=
  ⟨T2.depth0,D1.2.1.step st1 zero1 zero2 D1.2.2,D1.2.2.step st1⟩
lemma B2 : BaseStep input (stateAt 2) (stateAt 3) :=
  ⟨st2,zero2,prefix2,D2,T2,K2⟩

def propLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with | none => false | some t => t.val.isNodeProperty
lemma propLast2 : PropLast (stateAt 2) := by
  have h : propLastB (stateAt 2) = true := by native_decide
  unfold propLastB at h
  cases ht : (stateAt 2).tokens.back? with
  | none => simp [ht] at h
  | some t => exact ⟨t,ht,by simpa [ht] using h⟩
lemma seqAt2 : SeqAt (stateAt 2) (pre 2).1 '-' := by
  refine ⟨rfl,by native_decide,[],?_⟩
  native_decide
lemma owed2 : IndicatorOwed ⟨input.toList,0⟩ (stateAt 2) (pre 2).1 '-' :=
  .inr ⟨by native_decide,.inr (.inr ⟨seqAt2,.inr (.inl propLast2)⟩)⟩

/-- An accepted input, actual reachable frames, and an inhabited owed branch:
the original refutation-only proposition is false on unchanged upstream. -/
lemma notSideIndicatorRest : ¬ SideIndicatorRest input := by
  intro h
  exact h _ _ _ _ B2 zero3 p2 ind2.1 ind2.2 (.inl rfl)
    (notNodeLast _ (by native_decide)) owed2

/-- The corrected route is constructed, not assumed, at the two preceding
steps and consumed at our actual witness. -/
lemma witness_route : TFrames0 ⟨input.toList,0⟩ (stateAt 3) := by
  have C1 := origin_step (input := input) (s := stateAt 0) ScanPrefix.seed T0 (origin_seed input) st0
  have C2 := origin_step prefix1 T1 C1 st1
  exact IndicatorRestClosure.produce C2 B2 p2 ind2.2 (.inl rfl)
    (notNodeLast _ (by native_decide)) owed2

#print axioms witness_route
#print axioms parses
#print axioms B2
#print axioms owed2
#print axioms notSideIndicatorRest
end IndicatorRestWitness
