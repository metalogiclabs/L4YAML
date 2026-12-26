import GrammarMapSibling
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarHashReceipts L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarCollectionInterior L4YAML.Tests.Guards.GrammarExplicitHistory
open L4YAML.Tests.Guards.GrammarMapNativeKind L4YAML.Tests.Guards.GrammarMapFrameGuard
open L4YAML.Tests.Guards.GrammarSequenceSibling
open L4YAML.Tests.Guards.GrammarUnwindTrailing L4YAML.Tests.Guards.GrammarCollectionLanding
open L4YAML.Tests.Guards.GrammarEntryRenewal L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarRenewalNative (phase_ready)
open L4YAML.Tests.Guards.GrammarOwnerLandingFrame
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.IndentStackMono L4YAML.Proofs.IndentStackBase
open L4YAML.Tests.Guards.GrammarPropertyBodyRun
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarSequenceJournal
open L4YAML.Tests.Guards.GrammarCollectionLanding L4YAML.Tests.Guards.GrammarMapFrameGuard L4YAML.Tests.Guards.GrammarFrameRetention
open L4YAML.Tests.Guards.GrammarOwnerLandingFrame L4YAML.Tests.Guards.GrammarUnwindTrailing
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.GrammarMapSibling
namespace L4YAML.Tests.Guards.GrammarSiblingTermination

/-- The same frame used by the trailing-content guard is still visible
to the bare-document guard after preprocessing has unwound inner levels. -/
lemma frame_bare {s p : ScannerState} {c : Char} {q : SurfPos}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    {f : IndentEntry} (hf : f∈s.indents) (hw : f.column=(q.col:Int)) :
    BareDocumentAtStep.Ok false (scanNextToken_checkBareDocument p) := by
  have he : f.column=(p.col:Int) := by rw [hw,←hc.col_eq]
  have hm := preprocess_keeps_frame hp hf (by omega)
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hm
  have ha : p.indents.any (fun e => e.column == (p.col:Int)) = true :=
    Array.any_eq_true.mpr ⟨j,hj,by simp [he]⟩
  constructor
  intro e herr
  simp [scanNextToken_checkBareDocument,ha] at herr

theorem sequence_sibling {i : String} {s p : ScannerState} {A : Warrant}
    {q r b docEnd e : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (path : ScanPrefix i s)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A)
    (hendBound : docEnd.chars.length≤q.chars.length)
    (hi : SIndent q.col e q) (hcur : GLit '-' q r)
    (hprev : ∃ d a ev, A (.sequence d) ∧ d.col=q.col ∧ GLit '-' d a ∧
        GNot SNsChar a ∧ TBlockIndented q.col .blockIn a e ev)
    (hp : scanNextToken_preprocess s=.ok (some (p,'-'))) (hc : ScannerSurfCorr p q) :
    BareDocumentAtStep.Ok false (scanNextToken_checkBareDocument p) ∧
    BareDocumentAtStep.Ok false (scanBlockEntry (adOf p)) := by
  obtain ⟨f,hf,hw,_⟩ := previous_sibling_frame hm hdoc hb henv hendBound hi hcur hprev
  exact ⟨frame_bare hp hc hf hw,
    sibling_dash_safe hm hdoc path hb henv hendBound hi hcur hprev hp hc⟩

theorem mapping_sibling {i : String} {s p : ScannerState} {c : Char} {A : Warrant}
    {q b docEnd e : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd)
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A)
    (hendBound : docEnd.chars.length≤q.chars.length) (hstop : SepStop q)
    (hi : SIndent q.col e q) (hprev : PreviousMap A q.col e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    BareDocumentAtStep.Ok false (scanNextToken_checkBareDocument p) ∧
    MapLanding (adOf p) ((adOf p).col:Int) := by
  have hf := previous_map_frame hm hdoc hb henv hendBound hstop hi hprev
  exact ⟨frame_bare hp hc hf rfl, later_map_landing hp hc hf⟩

theorem explicit_value {i : String} {s p : ScannerState} {A : Warrant} {q r b docEnd : SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd) (hb : AtBoundary i s A q)
    (henv : WindowEnv i b A) (hend : docEnd.chars.length≤q.chars.length)
    (hlink : ExplicitColonLink A q) (hl : GLit ':' q r)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hc : ScannerSurfCorr p q) :
    BareDocumentAtStep.Ok false (scanNextToken_checkBareDocument p) ∧
    MapLanding (adOf p) ((adOf p).col:Int) := by
  obtain ⟨key,a,e,ev,ha,hq,hblank,hbody,hi,hcol⟩ := hlink
  have hprev : PreviousMap A q.col e := ⟨_,a,ha,.question hcol hq hblank (by rwa [←hcol])⟩
  exact mapping_sibling hm hdoc hb henv hend
    (GrammarLicensedExecution.lit_sepStop hl (by decide)) (by rwa [←hcol]) hprev hp hc

#print axioms sequence_sibling
#print axioms mapping_sibling
#print axioms explicit_value
end L4YAML.Tests.Guards.GrammarSiblingTermination
