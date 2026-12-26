import GrammarNativeSuccessAdvance
import GrammarSuccessPlainNoFloor
import GrammarSuccessPropertyUntil
import GrammarOwnedDispatchUntil
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarPartCut
open L4YAML.Tests.Guards.GrammarSuccessPlainNoFloor L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
open L4YAML.Tests.Guards.GrammarOwnedUntil L4YAML.Tests.Guards.GrammarOwnedDispatchUntil
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFlowSuccessfulPart

/-- Only source distinctions that affect the native successor remain:
collection punctuation, quote, anchor, alias, tag, original plain span.
No arbitrary floor or hand-supplied continuation class. -/
inductive FlowClass (s p : ScannerState) (c : Char) (q r : SurfPos)
    (a b : List Bool) (u v : Role) (ps rs : List Bool) : Prop where
  | indicator : Indicator s p c → FlowClass s p c q r a b u v ps rs
  | quote : QuoteChar c → FlowClass s p c q r a b u v ps rs
  | anchor : c='&' → FlowClass s p c q r a b u v ps rs
  | alias : c='*' → FlowClass s p c q r a b u v ps rs
  | tag : c='!' → FlowClass s p c q r a b u v ps rs
  | plain {n : Nat} {ctx : YamlContext} : b=a → rs=ps → v=.yaml → Can true .starter u →
      FlowCtx ctx → SNsPlain n ctx q r → FStop n ctx r → FlowClass s p c q r a b u v ps rs

/-- Exhaustive classification of the actual original significant in-flow
fragment selected by the source cut at the real prepared scanner landing. -/
theorem classify_flow {s p : ScannerState} {c : Char} {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (ha : a≠[])
    (hc : ScannerSurfCorr p q) (hbyte : q.chars.head?=some c)
    (hrole : RoleRel a (nativeRole s) u) : FlowClass s p c q r a b u v ps rs := by
  have hmode : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp hne hout =>
    rw [hmode] at h hn hp
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ => simp [Need] at hn
    | plain h hg hf =>
      rename_i n ctx
      have hctx : FlowCtx ctx := by cases ctx <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hg
      cases hp
      exact .plain rfl rfl rfl hn hctx h (hf hg.symm)
    | quotedSingle h _ _ =>
      have he : c='\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; simp at hbyte; exact hbyte.symm
      exact .quote (.inr he)
    | quotedDouble h _ =>
      have he : c='"' := by cases h with | mk _ _ _ hl _ _ => cases hl; simp at hbyte; exact hbyte.symm
      exact .quote (.inl he)
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; exact .tag (Option.some.inj hbyte).symm
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; exact .anchor (Option.some.inj hbyte).symm
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; exact .alias (Option.some.inj hbyte).symm
    | question h hf =>
      cases h
      simp at hbyte; subst c
      refine .indicator (.inr (.inr ⟨rfl,?_⟩))
      rw [peekAt_of_corr hc 1]
      rcases hf with h | h
      · contradiction
      · cases ‹List Char› <;> simp_all [blankHead,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool]
        rcases h with ((h|h)|h)|h <;> simp [h]
    | colon h hf =>
      cases h
      simp at hbyte; subst c
      refine .indicator (.inr (.inl ⟨rfl,.inl ?_⟩))
      rw [peekAt_of_corr hc 1]
      rcases hf with h | ⟨hf,_,_⟩
      · contradiction
      · cases ‹List Char› with
        | nil => rfl
        | cons x xs =>
          simp only [ColonFollow] at hf
          rcases hf with rfl|rfl|rfl|rfl|hf
          all_goals first | rfl | simp [(isFlowIndicator_iff _).mpr hf]
    | gluedColon h =>
      cases h; simp at hbyte; subst c
      exact .indicator (.inr (.inl ⟨rfl,.inr ((hrole.resolve_left ha).trans hn.2)⟩))
    | comma h => cases h; simp at hbyte; subst c; exact .indicator (.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  | seqOpen hl _ => cases hl; simp at hbyte; subst c; exact .indicator (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))
  | seqClose hl _ => cases hl; simp at hbyte; subst c; exact .indicator (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))
  | mapOpen hl _ => cases hl; simp at hbyte; subst c; exact .indicator (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))
  | mapClose hl _ => cases hl; simp at hbyte; subst c; exact .indicator (.inl (by simp [L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar]))

/-- A successful step has already passed the native flow floor gate. -/
lemma actual_floor {s p t : ScannerState} {c : Char} (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t)) :
    ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent) := by
  have hf' : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  intro h
  have hg : scanNextToken_dispatchStructural p c = .error (.underIndentedFlowContent p.line p.col) := by
    simp [scanNextToken_dispatchStructural,hf',h.1,h.2]
  cases recipe_of_success hs with
  | structural hpre _ hstr | flow hpre _ hstr _ _ | indicator hpre _ hstr _ _ _ | content hpre _ hstr _ _ _ _ _ =>
    rw [hp] at hpre; cases hpre; rw [hg] at hstr; cases hstr

/-- Every actual successful in-flow step for the active original bare
document preserves the exact document cut. The source witness itself
selects the branch; the native successful step supplies all prior gates. -/
theorem preserve_inside_window {i : String} {s t : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (hcut : OwnedUntil i s e)
    (hbefore : skipSep (surf i s) ≠ skipSep e)
    (hinside : (skipSep (surf i s)).chars.length < b.chars.length)
    (hdoc : DocumentWindow i b e) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  obtain ⟨p,c,hp⟩ := successful_preprocess hs
  have hhash : c ≠ '#' := by intro he; subst c; exact no_success_hash hp hs
  obtain ⟨src⟩ := owned_source_step_until path hcut hf hp hhash
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse≠[] := by
    intro he
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hh
  cases classify_flow src.fragment hn src.corr src.byte src.role with
  | indicator hi =>
    obtain ⟨u,hr,_,ho⟩ := accept_indicator_until path hcut hf hp hi (actual_floor hf hp hs)
    have he := hr.run; rw [hs] at he; cases he; exact ho
  | quote hq => exact preserve_owned_quote path hcut hbefore hp hq hs
  | anchor he => subst c; exact preserve_owned_anchor path hcut hbefore hp hs
  | alias he => subst c; exact preserve_owned_alias path hcut hbefore hp hs
  | tag he => subst c; exact preserve_owned_tag path hcut hbefore hp hs
  | plain hstk hphase hrole hcan hctx hg hstop =>
    have hland : skipSep (surf i s)=src.landing := by
      obtain ⟨sp,hs'⟩ := corr_of_prefix path
      obtain ⟨a,hca,hskip⟩ := land_skip hs' hp
      have he := ScannerSurfCorr_unique hca src.corr
      rw [surf_of_corr (prefix_input path) hs',hskip,he,prep_noncomment_stop hp src.corr hhash]
    rw [hland] at hinside
    exact preserve_flow_plain_success path hf hp src hdoc hinside hstk hphase hrole hcan hctx hg hstop hs

theorem preserve_inside_body {i : String} {s t : ScannerState} {b e z : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (ha : ActivePart i s b e z)
    (hdoc : DocumentWindow i b e) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t e :=
  preserve_inside_window path hf ha.cut ha.before (ha.inside hf) hdoc hs

#print axioms classify_flow
#print axioms preserve_inside_body
end L4YAML.Tests.Guards.GrammarFlowSuccessfulPart
