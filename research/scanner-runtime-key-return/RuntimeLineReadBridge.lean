import SavedFramePath
import LineRead
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf.LineSpan

/-- Reconcile the runtime prefix/offset witness with the existing surface
    span interface. Endpoints are the actual scanner correspondences. -/
lemma Motion.source_span {a b : ScannerState} {s e : SurfPos}
    (motion : Motion a b) (first : ScannerSurfCorr a s) (last : ScannerSurfCorr b e) :
    ∃ used, Span s e used := by
  obtain ⟨pre,split,atOffset⟩ := first.input_prefix
  obtain ⟨used,tail,usedSplit,endOffset,_⟩ := motion.2.2.2 pre s.chars split atOffset first.end_eq
  have lastSplit : b.input.toList = (pre++used)++tail := by
    rw [←motion.1,split,usedSplit,List.append_assoc]
  have endpoint := chars_from_prefix b.input (pre++used) tail lastSplit
  rw [←endOffset] at endpoint
  have same := CharsFromOffset_unique endpoint last.chars_from
  exact ⟨used,by change s.chars = used++e.chars; rw [←same]; exact usedSplit⟩

lemma Motion.line_read {a b : ScannerState} {s e : SurfPos}
    (motion : Motion a b) (first : ScannerSurfCorr a s) (last : ScannerSurfCorr b e) :
    LineRead s e a.line b.line := by
  refine ⟨motion.source_span first last,motion.2.2.1,?_⟩
  intro broken
  by_cases strict : a.line < b.line
  · exact strict
  · have same : a.line = b.line := by have := motion.2.2.1; omega
    exact (motion.noBreak first last same broken).elim

/-- Full actual flow-step producer. Both the endpoint correspondence and
    consumed-span evidence are outputs, rather than caller assumptions. -/
lemma full_flow_step_line_read {before after : ScannerState} {start : SurfPos}
    (first : ScannerSurfCorr before start) (flow : before.inFlow = true)
    (noDirectives : before.allowDirectives = false)
    (step : scanNextToken before = .ok (some after)) :
    ∃ finish, ScannerSurfCorr after finish ∧ LineRead start finish before.line after.line := by
  obtain ⟨finish,last⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr _ _ first _ step
  exact ⟨finish,last,(scanNextToken_motion_inFlow flow noDirectives step).line_read first last⟩
end L4YAML.Proofs.CursorSpan

namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.CursorSpan
open L4YAML.Proofs.Serialization.TraceOf.LineSpan

lemma FlowClosePath.endpoint_corr {before after : ScannerState} {start : SurfPos}
    (path : FlowClosePath before after) (first : ScannerSurfCorr before start) :
    ∃ finish, ScannerSurfCorr after finish := by
  induction path generalizing start with
  | close step zero => exact L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr _ _ first _ step
  | step step positive rest ih =>
    obtain ⟨middle,atMiddle⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr _ _ first _ step
    exact ih atMiddle

/-- The actual finite first-close path supplies the qualified line/span
    interface without a future key, outer route or after-correspondence. -/
lemma FlowClosePath.line_read {before after : ScannerState} {start : SurfPos}
    (path : FlowClosePath before after) (first : ScannerSurfCorr before start)
    (positive : 1 ≤ before.flowLevel) (noDirectives : before.allowDirectives = false) :
    ∃ finish, ScannerSurfCorr after finish ∧ LineRead start finish before.line after.line := by
  obtain ⟨finish,last⟩ := path.endpoint_corr first
  exact ⟨finish,last,(StreamBridge.FlowClosePath.source_motion path positive noDirectives).line_read first last⟩
end L4YAML.Proofs.Serialization.TraceOf
