import GrammarSuccessQuoteUntil
import GrammarFlowSuccessfulPart
import GrammarIndicatorReceipt
import GrammarColonReceipt
import GrammarFlowFollowFrontier
import GrammarTapeAnchor
import L4YAML.Proofs.Production.NodeProduction
import GrammarSuccessfulRecipe
import GrammarSuccessContentUntil
import GrammarOwnedQuoteUntil
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeQuoteSpan
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarSuccessContentUntil
open L4YAML.Tests.Guards.GrammarOwnedQuoteUntil L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarSourceQuote
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can)
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarPartCut
open L4YAML.Tests.Guards.GrammarOwnedFlowUntil
open L4YAML.Tests.Guards.GrammarIndicatorReceipt
open L4YAML.Tests.Guards.GrammarColonReceipt
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarTrackedSpanCut L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarOwnedColonCut (OwnerReceipt)
open L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarSourceQuote
open L4YAML.Tests.Guards.GrammarQuotedSiteSafety
open L4YAML.Tests.Guards.GrammarAcceptancePlan

namespace L4YAML.Tests.Guards.GrammarBlockSuccessfulPart

theorem preserve_block_neutral {i : String} {s p t : ScannerState} {c : Char} {z : SurfPos} {y : Role}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (src : UntilSourceStep i s p c z) (hs : scanNextToken s=.ok (some t))
    (hstk : s.flowStack.toList.reverse=src.nextStack) (hphase : src.phase=src.nextPhase) (hrole : src.after=y)
    (hzt : t.flowLevel=0) (hskip : skipSep src.finish=skipSep (surf i t)) : OwnedUntil i t z := by
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hz])
  have hnext : src.nextStack=[] := hstk.symm.trans hstack
  have hps : src.phase=[false] := L4YAML.Tests.Guards.GrammarNativePhaseStack.Sync.zero_list src.phaseSync hz
  have hrest := src.rest
  rw [hnext,←hphase,hps,hrole] at hrest
  have hls : src.nextLive=[] := by
    cases he : src.nextLive with
    | nil => rfl
    | cons n ns =>
      have hb := hrest.erase.erase.live_bounds n (by simp [he])
      simp at hb; omega
  have hex : src.nextExplicit=[] := by
    cases he : src.nextExplicit with
    | nil => rfl
    | cons n ns =>
      have hb := hrest.erase.explicit_bounds n (by simp [he])
      simp at hb; omega
  rw [hls,hex] at hrest
  have hsync' := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys (.step path hs)).1
  have hlen' : t.flowStack.toList.reverse.length=t.flowLevel := by simp [hsync'.1]
  have hstack' : t.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen',hzt])
  have hsize := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix (.step path hs)).explicitSize
  refine ⟨src.finish,y,src.finalRole,[false],[],[],#[],none,?_,Or.inl hstack',?_,
    L4YAML.Tests.Guards.GrammarNativePhaseStack.Sync.zero hzt,
    L4YAML.Tests.Guards.GrammarOriginAlignment.Aligned.seed hzt,
    L4YAML.Tests.Guards.GrammarExplicitOriginAlignment.ExplicitAligned.seed hsize,?_,?_⟩
  · exact hskip
  · rwa [hstack']
  · simp [hstack']
  · simp [ScannerState.inFlow,hzt]

def BlockIndicator (c : Char) := c='-' ∨ c='?' ∨ c=':'

/-- Every actual selected significant source fragment strictly advances;
virtual grammar document-prefix comments are transparent. -/
def SelectedProgress (q r : SurfPos) : Prop := r.chars.length<q.chars.length

open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRoleTape (Read Need)
open L4YAML.Tests.Guards.GrammarOuterTrailing (OuterEnd)

lemma directive_strict {q r : SurfPos} (h : SLDirective q r) : SelectedProgress q r := by
  unfold SelectedProgress
  cases h with
  | yaml rest _ _ _ _ _ _ _ hw hd1 hdot hd2 hc =>
    have hle := (((((sslComments_suffix hc).trans
      (gplus_suffix (fun _ _ => gchar_suffix) hd2)).trans
      (glit_suffix hdot)).trans
      (gplus_suffix (fun _ _ => gchar_suffix) hd1)).trans
      (gstar_suffix (fun _ _ => sswhite_suffix) hw)).length_le
    simp at hle ⊢; omega
  | tag rest _ _ _ _ _ _ _ hw _ _ hh hw2 hp _ hc _ _ _ =>
    have hle := (((((sslComments_suffix hc).trans
      (gplus_suffix (fun _ _ => gchar_suffix) hp)).trans
      (gplus_suffix (fun _ _ => sswhite_suffix) hw2)).trans
      (tagHandleRun_suffix hh)).trans
      (gstar_suffix (fun _ _ => sswhite_suffix) hw)).length_le
    simp at hle ⊢; omega
  | reserved rest _ _ _ _ hg _ _ _ hsk hc =>
    have hg := L4YAML.Proofs.SurfaceSpan.gstar_of_gplus hg
    have hle := (((sslComments_suffix hc).trans
      (gstar_suffix (fun _ _ => gchar_suffix) hsk)).trans
      (gstar_suffix (fun _ _ => gchar_suffix) hg)).length_le
    simp at hle ⊢; omega

lemma literal_strict {n : Nat} {q r : SurfPos} (h : SCLLiteral n q r) : SelectedProgress q r := by
  cases h with
  | mk _ _ _ _ _ hh hc =>
    have hle := ((slLiteralContent_suffix hc).trans (scbBlockHeader_suffix hh)).length_le
    unfold SelectedProgress
    simp at hle ⊢; omega

lemma folded_strict {n : Nat} {q r : SurfPos} (h : SCLFolded n q r) : SelectedProgress q r := by
  cases h with
  | mk _ _ _ _ _ hh hc =>
    have hle := ((slLiteralContent_suffix hc).trans (scbBlockHeader_suffix hh)).length_le
    unfold SelectedProgress
    simp at hle ⊢; omega

open L4YAML.Tests.Guards.GrammarSignificant (OutsideHead)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarRoleTape (Need)
lemma fragment_next_block {s m : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Fragment s m a b u v ps qs) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep m) ∨
    (skipSep s=s ∧ s.chars ≠ [] ∧ Significant s m a b u v ps qs ∧ SelectedProgress s m) := by
  cases h with
  | seqOpen h hn => refine .inr ⟨?_,?_,.seqOpen h hn,?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
  | seqClose h ht => refine .inr ⟨?_,?_,.seqClose h ht,?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
  | mapOpen h hn => refine .inr ⟨?_,?_,.mapOpen h hn,?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
  | mapClose h ht => refine .inr ⟨?_,?_,.mapClose h ht,?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
  | neutral h hn hp =>
    cases h with
    | sep h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sep_skip h⟩
    | inlineSep h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sepInLine_skip h⟩
    | indent h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sindent_skip h⟩
    | comments h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,sslComments_skip h⟩
    | lineComment h => cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,slComment_skip h⟩
    | emptyNode h => cases h; cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,rfl⟩
    | docPrefix h =>
      cases h with
      | comments _ _ hg =>
        have hnil : a=[] := by cases a <;> simp_all [Need]
        cases hp; exact .inl ⟨rfl,rfl,.inl hnil,gstar_slComment_skip hg⟩
      | bom _ _ _ hg => exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.docPrefix (.bom _ _ _ hg)) hn hp (by intro he; cases he) (by intro _; exact ⟨_,rfl,by simp⟩),by have hle := (L4YAML.Proofs.SurfaceSpan.gstar_suffix (fun _ _ h => slComment_suffix h) hg).length_le; unfold SelectedProgress; simp at hle ⊢; omega⟩
    | plain h hm hg =>
      have he := L4YAML.Tests.Guards.GrammarTapeNext.content_starts (plain_contentHead h)
      exact .inr ⟨he.1,he.2,.neutral (.plain h hm hg) hn hp (by intro he; cases he) (by intro he; cases he),L4YAML.Tests.Guards.GrammarDocumentEndCut.plain_strict_any h⟩
    | quotedSingle h hq ht =>
      have he := L4YAML.Tests.Guards.GrammarTapeNext.content_starts (sq_contentHead h)
      exact .inr ⟨he.1,he.2,.neutral (.quotedSingle h hq ht) hn hp (by intro he; cases he) (by intro he; cases he),by exact L4YAML.Tests.Guards.GrammarDocumentEndCut.read_flow_progress (u:=.mid) (Read.quotedSingle h hq (by simp [OuterEnd])) (by simp [Need,Can]) (by intro h; cases h)⟩
    | quotedDouble h ht =>
      have he := L4YAML.Tests.Guards.GrammarTapeNext.content_starts (dq_contentHead h)
      exact .inr ⟨he.1,he.2,.neutral (.quotedDouble h ht) hn hp (by intro he; cases he) (by intro he; cases he),by exact L4YAML.Tests.Guards.GrammarDocumentEndCut.read_flow_progress (u:=.mid) (Read.quotedDouble h (by simp [OuterEnd])) (by simp [Need,Can]) (by intro h; cases h)⟩
    | directive h => refine .inr ⟨?_,?_,.neutral (.directive h) hn hp (by intro he; cases he) ?_,directive_strict h⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
    | docStart h => refine .inr ⟨?_,?_,.neutral (.docStart h) hn hp (by intro he; cases he) ?_,?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] <;> omega)
    | docEnd h => refine .inr ⟨?_,?_,.neutral (.docEnd h) hn hp (by intro he; cases he) ?_,?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] <;> omega)
    | literal h ht => refine .inr ⟨?_,?_,.neutral (.literal h ht) hn hp (by intro he; cases he) ?_,literal_strict h⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
    | folded h ht => refine .inr ⟨?_,?_,.neutral (.folded h ht) hn hp (by intro he; cases he) ?_,folded_strict h⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
    | tag h ht =>
      obtain ⟨_,_,rfl⟩ := tag_head h
      exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.tag h ht) hn hp (by intro he; cases he) (by intro he; cases he),by exact L4YAML.Tests.Guards.GrammarDocumentEndCut.read_flow_progress (u:=.mid) (Read.tag h ht) (by simp [Need,Can]) (by intro h; cases h)⟩
    | anchor h =>
      obtain ⟨_,_,rfl⟩ := anchor_head h
      exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.anchor h) hn hp (by intro he; cases he) (by intro he; cases he),by exact L4YAML.Tests.Guards.GrammarDocumentEndCut.read_flow_progress (u:=.mid) (Read.anchor h) (by simp [Need,Can]) (by intro h; cases h)⟩
    | alias h ht =>
      obtain ⟨_,_,rfl⟩ := alias_head h
      exact .inr ⟨by simp [skipSep,skip],by simp,.neutral (.alias h ht) hn hp (by intro he; cases he) (by intro he; cases he),by exact L4YAML.Tests.Guards.GrammarDocumentEndCut.read_flow_progress (u:=.mid) (Read.alias h (by simp [OuterEnd])) (by simp [Need,Can]) (by intro h; cases h)⟩
    | dash h => refine .inr ⟨?_,?_,.neutral (.dash h) hn hp (by intro he; cases he) (by intro he; cases he),?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
    | question h ht => refine .inr ⟨?_,?_,.neutral (.question h ht) hn hp (by intro he; cases he) (by intro he; cases he),?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
    | colon h ht => refine .inr ⟨?_,?_,.neutral (.colon h ht) hn hp (by intro he; cases he) (by intro he; cases he),?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
    | gluedColon h => refine .inr ⟨?_,?_,.neutral (.gluedColon h) hn hp (by intro he; cases he) (by intro he; cases he),?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])
    | comma h => refine .inr ⟨?_,?_,.neutral (.comma h) hn hp (by intro he; cases he) (by intro he; cases he),?_⟩ <;> (cases h <;> simp [skipSep,skip,OutsideHead,SelectedProgress,BlockIndicator,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool])

lemma block_indicator_shape {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (ha : a=[])
    (hc : BlockIndicator c) (hbyte : q.chars.head?=some c)
    (hblank : q.chars[1]?.all isBlankBool=true) (hstrict : r.chars.length<q.chars.length) : a=b ∧ ps=rs ∧ v=.mid ∧ GLit c q r := by
  have hm : (!a.isEmpty)=false := by simp [ha]
  cases h with
  | neutral h hn hp hne hout =>
    rw [hm] at h hn hp
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix h =>
      cases h with
      | comments _ _ hg =>
        have hq : skipSep q=q := by
          obtain ⟨cs,col⟩ := q
          cases cs with
          | nil => simp at hbyte
          | cons x xs => simp at hbyte; subst x; rcases hc with rfl|rfl|rfl <;> simp [skipSep,skip]
        have hs := gstar_slComment_skip hg
        rw [hq] at hs
        have hh := (skip_suffix false r.chars r.col).length_le
        change (skipSep r).chars.length ≤ r.chars.length at hh
        rw [←hs] at hh; omega
      | bom _ _ _ hg => simp at hbyte; subst c; simp [BlockIndicator] at hc
    | directive h | docEnd h | literal h _ | folded h _ => cases h <;> simp at hbyte <;> subst c <;> simp [BlockIndicator] at hc
    | docStart h =>
      cases h; simp at hbyte; subst c
      simp [isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at hblank
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi => simp at hbyte; subst ch; rcases hc with rfl|rfl|rfl <;> exact (hi (by decide)).elim
      | dashSafe next rest col hs | colonSafe next rest col hs | questionSafe next rest col hs =>
        simp at hblank; exact (L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hblank (plainSafe_nsChar hs)).elim
    | quotedSingle h _ _ | quotedDouble h _ =>
      cases h with | mk _ _ _ hl _ _ => cases hl; simp at hbyte; subst c; simp [BlockIndicator] at hc
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte; subst c; simp [BlockIndicator] at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte; subst c; simp [BlockIndicator] at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hbyte; subst c; simp [BlockIndicator] at hc
    | dash h | question h _ | colon h _ =>
      have he := h; cases he; simp at hbyte; subst c; cases hp; exact ⟨rfl,rfl,rfl,h⟩
    | gluedColon h => simp [L4YAML.Tests.Guards.GrammarRoleTape.Need] at hn
    | comma h => cases h; simp at hbyte; subst c; simp [BlockIndicator] at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h; simp at hbyte; subst c; simp [BlockIndicator] at hc

open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut (ExplicitDelta)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut (Delta)
open L4YAML.Tests.Guards.GrammarOwnedColonCut (OwnerReceipt colon_sig)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)

theorem next_block {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {live ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs live ex floor lock) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep f ∧ live=[] ∧ ex=[]) ∨
    ∃ r k x y rs nextLive nextEx, RoleRel a u x ∧ (skipSep s).chars≠[] ∧
      Significant (skipSep s) r a k x y ps rs ∧ Tape r f k b y v rs qs nextLive nextEx floor lock ∧
      Delta a.length (skipSep s) x live nextLive ∧ ExplicitDelta a.length (skipSep s) x ex nextEx ∧
      (lock=true → QuietAt floor a k x y ps rs) ∧
      (∀ n ∈ nextLive, QuietAt n.depth a k x y ps rs) ∧ (∀ n ∈ nextEx, QuietAt n.depth a k x y ps rs) ∧ OwnerReceipt a k x ps rs (skipSep s) live ex ∧ SelectedProgress (skipSep s) r := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,rfl,rfl,rfl⟩
  | atom h ha hb hquiet hsafe =>
    rcases fragment_next_block h with h0 | ⟨hf,hn,hsig,hstrict⟩
    · exact .inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2,rfl,rfl⟩
    · exact .inr ⟨_,_,_,_,_,[],[],Or.inr rfl,by rw [hf]; exact hn,by rw [hf]; exact hsig,.nil hb,Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _,hquiet,by simp,by simp,fun h1 h2 h3 h4 => .inl (hsafe h1 h2 h3 h4),by rw [hf]; exact hstrict⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
    · rcases ih2 with ⟨rfl,rfl,hsync',hh,_,_⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
      · exact .inl ⟨rfl,rfl,hsync.trans hsync',hskip.trans hh,rfl,rfl⟩
      · rw [←hskip] at hn hf hd hex hown hstrict
        exact .inr ⟨r,k,x,y,rs,ls,es,hsync.trans hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
    · exact .inr ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,.append ht hr,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
    · have hk : skipSep k=k := by cases hcol; simp [skipSep,skip]
      have hrel := hsync.resolve_left hne
      obtain ⟨hn,hf⟩ := colon_sig hcol hr
      rw [←hskip] at hn hf
      have hstrict : SelectedProgress (skipSep k) f := by rw [hk]; cases hcol; simp [SelectedProgress]
      exact .inr ⟨f,owner,v,w,rs,[],[],hsync,hn,hf,.nil hfloor,Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _,
        by intro h he; have := hlock h; omega,by simp,by simp,fun _ _ _ _ => .inl (hrel.symm.trans hrole),by rw [hskip]; exact hstrict⟩
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,n::ls,es,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,
        Delta.start hd n rfl hhead.symm ((hrel.resolve_left hne).symm.trans hrole) (hhead.symm ▸ hkey),hex,
        by intro h he; have := hlock h; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact hnotes m hm,henotes,by simpa [OwnerReceipt] using hown,hstrict⟩
  | @started origin s k f a b u v w ps qs rs live explicit floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
    · have hk : skipSep k=k := by cases hcol; simp [skipSep,skip]
      obtain ⟨hn,hf⟩ := colon_sig hcol hr
      rw [←hskip] at hn hf
      have hstrict : SelectedProgress (skipSep k) f := by rw [hk]; cases hcol; simp [SelectedProgress]
      exact .inr ⟨f,a,v,w,rs,[],[],hsync,hn,hf,.nil hfloor,
        Delta.finish (Delta.same _ _ _ []) ⟨a.length,origin,k⟩ rfl (hk.symm.trans hskip.symm),ExplicitDelta.same _ _ _ [],
        by intro h he; have := hlock h; omega,by simp,by simp,fun _ _ _ _ => .inr (.inl ⟨⟨a.length,origin,k⟩,by simp,rfl,hk.symm.trans hskip.symm⟩),by rw [hskip]; exact hstrict⟩
    · exact .inr ⟨r,d,x,y,ts,_,es,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _,hex,
        by intro h he; have := hlock h; have := hl.erase.bounds.1; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact hnotes m hm,henotes,by intro h1 h2 h3 h4; rcases hown h1 h2 h3 h4 with h|h|h; exact .inl h; obtain ⟨n,hm,hdep,hcol'⟩ := h; exact .inr (.inl ⟨n,by simp [hm],hdep,hcol'⟩); exact .inr (.inr h),hstrict⟩
  | @explicitPending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [hhead,he] at hskip
      have hh := hkey.1
      rw [hskip] at hh
      cases hcol; simp at hh
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,ls,n::es,hrel,hn,hf,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,
        ExplicitDelta.start hex n rfl hhead.symm ((hrel.resolve_left hne).symm.trans hrole) (hhead.symm ▸ hkey),
        by intro h he; have := hlock h; omega,hnotes,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact henotes m hm,by simpa [OwnerReceipt] using hown,hstrict⟩
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes,hown,hstrict⟩
    · have hk : skipSep k=k := by cases hcol; simp [skipSep,skip]
      obtain ⟨hn,hf⟩ := colon_sig hcol hr
      rw [←hskip] at hn hf
      have hstrict : SelectedProgress (skipSep k) f := by rw [hk]; cases hcol; simp [SelectedProgress]
      exact .inr ⟨f,a,v,w,rs,[],[],hsync,hn,hf,.nil hfloor,
        Delta.same _ _ _ [],ExplicitDelta.finish (ExplicitDelta.same _ _ _ []) ⟨a.length,origin,k⟩ rfl (hk.symm.trans hskip.symm),
        by intro h he; have := hlock h; omega,by simp,by simp,fun _ _ _ _ => .inr (.inr ⟨⟨a.length,origin,k⟩,by simp,rfl,hk.symm.trans hskip.symm⟩),by rw [hskip]; exact hstrict⟩
    · exact .inr ⟨r,d,x,y,ts,ls,_,hrel,hn,hf,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,ExplicitDelta.keep hex _,
        by intro h he; have := hlock h; have := hl.erase.bounds.1; omega,hnotes,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact henotes m hm,by intro h1 h2 h3 h4; rcases hown h1 h2 h3 h4 with h|h|h; exact .inl h; exact .inr (.inl h); obtain ⟨n,hm,hdep,hcol'⟩ := h; exact .inr (.inr ⟨n,by simp [hm],hdep,hcol'⟩),hstrict⟩

theorem owned_source_step_before_end_block {i : String} {s p : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s e) (hbefore : skipSep (surf i s) ≠ skipSep e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hhash : c ≠ '#') :
    ∃ src : UntilSourceStep i s p c e, SelectedProgress src.landing src.finish := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,hq,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hland : skipSep q=landing := by rw [hq,surf_of_corr (prefix_input path) hs,hskip,prep_noncomment_stop hp hcl hhash]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hstack : agrees s s.flowStack.toList.reverse := rfl
  have halen : s.flowStack.toList.reverse.length=s.flowLevel := (agreesSize hstack hsync).symm
  rcases next_block hTape with ⟨_,_,_,hempty,_,_⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hfrag,hrest,hdelta,hex,_,hquiet,henotes,hown,hstrict⟩
  · exact (hbefore (hq.symm.trans hempty)).elim
  · rw [hland,halen] at hdelta hex
    rw [hland] at hfrag hown hstrict
    have hreal' : s.inFlow=true → LastTokenReal s.tokens := by
      intro hf
      apply hreal
      intro he
      have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
      simp [he,hf] at hfa
    exact ⟨⟨landing,r,k,x,y,v,ps,rs,live,ls,ex,es,ks,o,hcl,hhead,hrole.trans hrel,hphase,hAlign,hExplicit,hreal',hfresh,hfrag,hrest,hdelta,hex,hquiet,hown,henotes⟩,hstrict⟩



/-- Complete successful block punctuation: the real source literal and the
native indicator receipt meet at the same endpoint, irrespective of the
block indents changed by the actual indicator. -/
theorem preserve_block_indicator {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (src : UntilSourceStep i s p c e) (hstrict : SelectedProgress src.landing src.finish)
    (hd : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok (some t))
    (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  -- The native dispatch itself determines these three possible bytes.
  have hclass : BlockIndicator c := by
    unfold scanNextToken_dispatchBlockIndicators at hd
    simp only [bind,Except.bind,pure,Except.pure] at hd
    split at hd
    · rename_i h; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact .inl h.1.1
    · split at hd
      · rename_i h; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact .inr (.inl h.1.1.1)
      · split at hd
        · rename_i h; simp only [Bool.and_eq_true,beq_iff_eq] at h; exact .inr (.inr h.1)
        · cases hd
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hz])
  have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr
  have hpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact preprocess_peek_eq s p c hp
  have hpzero : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hadzero : (adOf p).flowLevel=0 := by unfold adOf; split <;> exact hpzero
  have hnotflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadzero]
  obtain ⟨r,hl,hcr,hblank⟩ : ∃ r, GLit c src.landing r ∧ ScannerSurfCorr t r ∧ src.landing.chars[1]?.all isBlankBool=true := by
    rcases hclass with rfl|rfl|rfl
    · exact dash_native_receipt hcorr hpk hd
    · exact question_native_receipt hcorr hpk hd
    · obtain ⟨r,hl,hcr⟩ := colon_native_receipt hcorr hpk hd
      have hcand := L4YAML.Tests.Guards.GrammarFlowFollowFrontier.colon_candidate hd
      have hblank := L4YAML.Tests.Guards.GrammarFlowFollowFrontier.colon_candidate_block_blank hcand hnotflow
      exact ⟨r,hl,hcr,by rwa [peekAt_of_corr hcorr 1] at hblank⟩
  obtain ⟨hstk,hphase,hrole,hsrc⟩ := block_indicator_shape src.fragment hstack hclass src.byte hblank hstrict
  have he := glit_det hl hsrc; subst r
  have hzt : t.flowLevel=0 := by rw [L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hd]; exact hadzero
  have hskip : skipSep src.finish=skipSep (surf i t) := by rw [surf_of_corr (prefix_input (.step path hs)) hcr]
  exact preserve_block_neutral path hz hp src hs hstk hphase hrole hzt hskip

/-- The real first outer flow opener is a source-owned successful native
flow arm, so it uses the same exact source preservation machinery. -/
theorem preserve_block_flow_open {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s e) (hbefore : skipSep (surf i s) ≠ skipSep e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hg : LandingGuards s p) (hstruct : scanNextToken_dispatchStructural p c=.ok none)
    (hcontent : ContentGuards p) (hchar : L4YAML.Tests.Guards.GrammarRoleFlowSeek.FlowChar c)
    (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  obtain ⟨u,hr,_,ho⟩ := accept_flow_until path ht hbefore hp hchar hg hstruct hcontent
  have he := hr.run; rw [hs] at he; cases he; exact ho

theorem preserve_owned_block_indicator {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (ht : OwnedUntil i s e)
    (hbefore : skipSep (surf i s) ≠ skipSep e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hhash : c ≠ '#')
    (hd : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok (some t))
    (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  obtain ⟨src,hstrict⟩ := owned_source_step_before_end_block path ht hbefore hp hhash
  exact preserve_block_indicator path hz hp src hstrict hd hs

#print axioms next_block
#print axioms owned_source_step_before_end_block
#print axioms preserve_owned_block_indicator
#print axioms preserve_block_indicator
#print axioms preserve_block_flow_open
end L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
