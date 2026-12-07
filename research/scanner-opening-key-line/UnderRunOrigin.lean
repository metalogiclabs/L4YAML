import LineRead
import SavedFramePath
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.FlowIndexLift
open L4YAML.Proofs.EntryBoundaryLayout L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.CharPredicates
set_option autoImplicit false
namespace OpeningKeyOrigin

lemma whites_span_safe {a e : SurfPos} (white : GStar SSWhite a e) :
    ∃ pre, Span a e pre ∧ ¬ BreakBetween a e := by
  induction white with
  | nil => exact ⟨[],rfl,no_break_refl _⟩
  | cons a middle e first rest ih =>
    obtain ⟨pre,span,safe⟩ := ih
    cases first with
    | space chars col =>
      refine ⟨' '::pre,?_,?_⟩
      · simpa only [Span,List.cons_append] using congrArg (List.cons ' ') span
      · exact no_break_trans (show Span ⟨' '::chars,col⟩ ⟨chars,col+1⟩ [' '] from rfl)
          span (no_break_single (by decide)) safe
    | tab chars col =>
      refine ⟨'\t'::pre,?_,?_⟩
      · simpa only [Span,List.cons_append] using congrArg (List.cons '\t') span
      · exact no_break_trans (show Span ⟨'\t'::chars,col⟩ ⟨chars,col+1⟩ ['\t'] from rfl)
          span (no_break_single (by decide)) safe

/-- Whitespace cannot hide the break of an off-column-zero comments
    derivation when a real content character still follows. -/
lemma comments_in_whites_start_zero {a mid e : SurfPos}
    (white : GStar SSWhite a e) (comments : SSLComments a mid)
    (suffix : e.chars <:+ mid.chars) (nonempty : e.chars ≠ []) : a.col = 0 := by
  rcases sslComments_inline_or_breakOrEnd comments with ⟨_,zero⟩ | broken | ending
  · exact zero
  · exact ((whites_span_safe white).choose_spec.2 (breakBetween_extend_right suffix broken)).elim
  · have empty : mid.chars = [] := ending
    rw [empty] at suffix
    have : e.chars = [] := List.eq_nil_of_suffix_nil suffix
    exact (nonempty this).elim

/-- The actual post-preprocess save flag decides the fresh arm and its
    whole position, rather than just asserting that a key is possible. -/
lemma fresh_key_of_post_flag {sc prep : ScannerState} {c : Char}
    (walk : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (block : prep.inFlow = false) (flag : prep.simpleKeyAllowed = true) :
    prep.simpleKey.possible = true ∧ prep.simpleKey.pos = prep.currentPos := by
  obtain ⟨u,skipped,_,saved,_⟩ := preprocess_save_elim walk
  have uBlock : u.inFlow = false := by
    rw [← saveSimpleKey_inFlow u,← closeStaleExplicitKey_inFlow,← saved]
    exact block
  have uFlag : u.simpleKeyAllowed = true := by
    rw [saved,closeStaleExplicitKey_simpleKeyAllowed,saveSimpleKey_allowed] at flag
    exact flag
  rw [saved,closeStaleExplicitKey_simpleKey,closeStaleExplicitKey_currentPos]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [uBlock]),ite_eq_left uFlag]
  exact ⟨rfl,rfl⟩

/-- The real under-run landing plus the EXISTING S pending arm produces
    the original key's fresh origin. No saved-line or after-key premise. -/
lemma under_run_fresh_origin {start blockPos scan : SurfPos} {sc prep : ScannerState} {c : Char}
    (zero : sc.flowLevel = 0)
    (pending : PendingNode sc false start blockPos scan)
    (corr : ScannerSurfCorr sc scan)
    (walk : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (under : OpenUnderRun start sc prep c) :
    prep.simpleKey.possible = true ∧ prep.simpleKey.pos = prep.currentPos := by
  obtain ⟨m,actual,base,mid,closed,events,park,floor,next,actualCorr,prepCorr,comments,midZero,run⟩ := under
  have same : actual = scan := ScannerSurfCorr_unique actualCorr corr
  subst actual
  have scBlock : sc.inFlow = false := by unfold ScannerState.inFlow; rw [zero]; rfl
  have prepBlock : prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel sc prep c walk,zero]; rfl
  have armed := pending.arm_or_col scBlock
  have flag : prep.simpleKeyAllowed = true := by
    rcases preprocess_flow_thread sc scan base prep c corr prepCorr walk prepBlock armed
        (GStar.nil _) (fun _ _ => next.gate) with landed | inline
    · exact landed.choose_spec.2.2
    · rcases armed with already | positive
      · exact preprocess_simpleKeyAllowed_mono already walk
      · obtain ⟨j,afterIndent,_,indent,white,_⟩ := run
        have suffix := (gstar_suffix (fun _ _ => sswhite_suffix) white).trans (sIndent_suffix indent)
        have head := L4YAML.Proofs.LineOpenGuard.head_of_peek prepCorr (preprocess_some_peek walk)
        have nonempty : base.chars ≠ [] := by intro empty; rw [empty] at head; cases head
        have oldZero := comments_in_whites_start_zero inline.2 comments suffix nonempty
        omega
  exact fresh_key_of_post_flag walk prepBlock flag

/-- The depth-zero fold already carries the S pending arm. A real
    under-run opening therefore supplies its saved-key origin universally
    on that branch, without a new B or saved-line assumption. -/
lemma depth0_under_run_origin {start : SurfPos} {sc prep : ScannerState} {c : Char}
    (depth : Depth0 start sc) (zero : sc.flowLevel = 0)
    (clear : sc.directivesPresent = false)
    (walk : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (under : OpenUnderRun start sc prep c) :
    prep.simpleKey.possible = true ∧ prep.simpleKey.pos = prep.currentPos := by
  obtain ⟨flag,gram,block,flow,scan,_,_,pending,directives,corr,_⟩ := depth.2.1
  cases flag with
  | true => have contradiction := directives rfl; simp [clear] at contradiction
  | false => exact under_run_fresh_origin zero pending corr walk under

/-- An actual depth-zero opening pays directive clearance itself; only
    the fold's existing depth-zero state and actual under-run are used. -/
lemma actual_under_run_origin {start : SurfPos} {sc prep after : ScannerState} {c : Char}
    (depth : Depth0 start sc) (step : scanNextToken sc = .ok (some after))
    (zero : sc.flowLevel = 0) (positive : 1 ≤ after.flowLevel)
    (walk : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (under : OpenUnderRun start sc prep c) :
    prep.simpleKey.possible = true ∧ prep.simpleKey.pos = prep.currentPos :=
  depth0_under_run_origin depth zero (open_step_bracket step zero positive).1 walk under

end OpeningKeyOrigin
