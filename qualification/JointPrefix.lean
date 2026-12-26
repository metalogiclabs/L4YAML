import StreamTabSites
import GrammarPreprocessTab
import GrammarLineStamp
open L4YAML L4YAML.Scanner L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.StreamGuardWalk L4YAML.Tests.Guards.StreamGuardSource
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.ScanKeyUp
open L4YAML.Tests.Guards.GrammarBlockOwnerNative

open L4YAML.Tests.Guards.StreamSites L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.StreamFusion L4YAML.Tests.Guards.StreamTabSites
namespace L4YAML.Tests.Guards.JointPrefix

def Line (s : ScannerState) : Prop :=
  ∀ p c, Reach s p c →
    let a := adOf p
    a.inFlow=false →
    ((((c='-' ∧ isBlockEntryCandidate a=true) ∨
       (c='?' ∧ isKeyCandidate a=true ∧ flowKeyPredecessorOk a=true ∧ flowKeyFollowerOk a=true)) →
       ¬Clash a) ∧
     (c=':' → isValueCandidate a=true → a.implicitValueLine≠some a.line))

structure Checks (s : ScannerState) : Prop where
  block : s.inFlow=false → ∀ l c, scanNextToken_preprocess s≠.error (.tabInIndentation l c)
  line : Line s
  owner : ∀ e : ScanError, e.ctorIdx=30 ∨ e.ctorIdx=36 → scanNextToken s≠.error e
  properties : ∀ e : ScanError, e.ctorIdx=19 ∨ e.ctorIdx=41 → scanNextToken s≠.error e

/-- A successful transition certifies the old state, even when the next
state fails. No scanner completeness hypothesis is used. -/
theorem passed {s : ScannerState} {t : Option ScannerState}
    (hs : scanNextToken s=.ok t) : Checks s := by
  refine ⟨?_,?_,fun e _ => by rw [hs]; simp,fun e _ => by rw [hs]; simp⟩
  · intro _ l c he
    simp only [scanNextToken,he,bind,Except.bind] at hs
    cases hs
  · intro p c hr a hz
    have no (k : Nat) (hd : Due a c k) : False := by
      obtain ⟨e,he⟩ := conflict hz hd
      have h : scanNextToken s=.error e := indicator_step ⟨p,c,hr,he⟩
      rw [hs] at h
      cases h
    exact ⟨fun hg hh => no 25 (.inl ⟨rfl,hg,hz,hh⟩),fun hc hv hl =>
      no 26 (.inr ⟨hc,hv,.inl ⟨rfl,hz,hl⟩⟩)⟩

inductive History (i : String) : ScannerState → Prop where
  | start : Joint i (scanSeed i) → History i (scanSeed i)
  | next {s t} : History i s → Checks s → scanNextToken s=.ok (some t) →
      Joint i t → History i t

theorem history {i : String} {s : ScannerState} (hm : Member i)
    (path : ScanPrefix i s) : History i s := by
  induction path with
  | seed => exact .start (joint hm .seed)
  | step path hs ih => exact .next ih (passed hs) hs (joint hm (.step path hs))

theorem History.current {i : String} {s : ScannerState} (h : History i s) : Joint i s := by
  cases h with
  | start j => exact j
  | next _ _ _ j => exact j


/-- At EOF the only outstanding register observation is on the original
token array, before preprocessing unwinds any indentation. -/
theorem eof_register {i : String} {s : ScannerState} (hm : Member i)
    (hist : History i s) (hn : scanNextToken s=.ok none) :
    (∀ e : ScanError, e.ctorIdx=36 → ¬ EndError s e) ↔ danglingNodePos? s = none := by
  have path := hist.current.reached
  have hz := GrammarStreamClosure.stream_eof hm path hn
  constructor
  · intro h
    cases hd : danglingNodePos? s with
    | none => rfl
    | some p =>
      cases hf : s.directivesPresent with
      | true =>
        have he : EndError s (.directiveWithoutDocument s.line) := .inr (.inl ⟨hz,hf,rfl⟩)
        have hx := end_support hm path hz hn he
        rcases hx with hx | hx <;> cases hx
      | false =>
        exact (h (.invalidBareDocument p.line p.col) rfl
          (.inr (.inr (.inl ⟨hz,hf,by simp [scanLoop_checkDanglingNode,hd]⟩)))).elim
  · intro hd e hk he
    rcases he with ⟨hf,_⟩ | ⟨_,_,rfl⟩ | ⟨_,_,ht⟩ | ⟨_,_,_,hv⟩
    · omega
    · cases hk
    · simp [scanLoop_checkDanglingNode,hd] at ht
    · unfold scanLoop_checkFlowValueIndent at hv
      split at hv <;> cases hv
      cases hk

#print axioms eof_register

/-- Only the final state needs a separate proof. Successful steps and
successful EOF already satisfy all four step checks. -/
def Terminal : Prop :=
  ∀ i s, Member i → History i s →
    ((∃ e, scanNextToken s=.error e) → Checks s) ∧
    (scanNextToken s=.ok none → danglingNodePos? s = none)

theorem exact_terminal : Section77 ↔ Terminal := by
  rw [exact_remaining_preprocess]
  constructor
  · rintro ⟨ht,hl,h⟩ i s hm hist
    have path := hist.current.reached
    have safe (e : ScanError) (hk : e.ctorIdx ∈ [19,30,36,41]) :=
      (StreamCensus.each _).mp (h _ hk) i s e hm path rfl
    constructor
    · intro _
      refine ⟨?_,fun p c => hl i s p c hm path,?_,?_⟩
      · intro _ l c he
        exact (ht i s hm path).ok _ he
      · intro e hk
        exact (safe e (by simp; omega)).1
      · intro e hk
        exact (safe e (by simp; omega)).1
    · intro hn
      apply (eof_register hm hist hn).mp
      intro e he
      exact (safe e (by rw [he]; decide)).2 hn (GrammarStreamClosure.stream_eof hm path hn)
  · intro h
    have checks (i : String) (s : ScannerState) (hm : Member i) (path : ScanPrefix i s) :
        Checks s := by
      cases hs : scanNextToken s with
      | ok t => exact passed hs
      | error e => exact (h i s hm (history hm path)).1 ⟨e,hs⟩
    refine ⟨?_,fun i s p c hm path => (checks i s hm path).line p c,?_⟩
    · intro i s hm path
      constructor
      intro e he
      cases e <;> first | exact True.intro | skip
      rename_i l c
      cases hf : s.inFlow
      · exact (checks i s hm path).block hf l c he
      · exact GrammarPreprocessTab.member_flow_preprocess_tab hm path hf l c he
    · intro k hk
      apply (StreamCensus.each k).mpr
      intro i s e hm path he
      simp at hk
      constructor
      · have hc := checks i s hm path
        by_cases ho : e.ctorIdx=30 ∨ e.ctorIdx=36
        · exact hc.owner e ho
        · exact hc.properties e (by omega)
      · intro hn hz hend
        have := end_support hm path hz hn hend
        have hist := history hm path
        exact (eof_register hm hist hn).mpr ((h i s hm hist).2 hn) e (by omega) hend

#print axioms history
#print axioms exact_terminal
end L4YAML.Tests.Guards.JointPrefix
