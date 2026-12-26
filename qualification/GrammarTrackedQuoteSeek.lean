import GrammarPlainDispatchAccept
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need Read Action After)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment PhaseAction)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarQuoteAcceptance
namespace L4YAML.Tests.Guards.GrammarTrackedQuoteSeek

inductive QuoteLex : Char → SurfPos → SurfPos → Prop where
  | single {n ctx s r} : SCSingleQuoted n ctx s r → NotQuote r → QuoteLex '\'' s r
  | double {n ctx s r} : SCDoubleQuoted n ctx s r → QuoteLex '"' s r

def QuoteChar (c : Char) := c='"' ∨ c='\''

lemma read_seek {act : Action} {before : Role} {s m q : SurfPos} {c : Char}
    (h : Read true s m act) (hn : Need true before act)
    (hq : skipSep s=q) (hch : q.chars.head?=some c) (hc : QuoteChar c) :
    (skipSep m=q ∧ act=.trivia) ∨ (act=.json ∧ QuoteLex c q m) := by
  have he : (skipSep s).chars.head?=some c := hq ▸ hch
  cases h with
  | sep h => exact .inl ⟨(sep_skip h).symm.trans hq,rfl⟩
  | inlineSep h => exact .inl ⟨(sepInLine_skip h).symm.trans hq,rfl⟩
  | indent h => exact .inl ⟨(sindent_skip h).symm.trans hq,rfl⟩
  | comments h => exact .inl ⟨(sslComments_skip h).symm.trans hq,rfl⟩
  | lineComment h => exact .inl ⟨(slComment_skip h).symm.trans hq,rfl⟩
  | emptyNode h => cases h; exact .inl ⟨hq,rfl⟩
  | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ => simp [Need] at hn
  | plain h _ _ =>
    rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he; subst c
      rcases hc with rfl | rfl <;> exact (hi (by decide)).elim
    | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => rcases hc with rfl | rfl <;> simp at he
  | quotedSingle h hnq _ =>
    have h' : skipSep s=s := (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (sq_contentHead h)).1
    rw [h'] at hq; subst q
    have hh : s.chars.head?=some '\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
    rw [hh] at hch; cases hch
    exact .inr ⟨rfl,.single h hnq⟩
  | quotedDouble h _ =>
    have h' : skipSep s=s := (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (dq_contentHead h)).1
    rw [h'] at hq; subst q
    have hh : s.chars.head?=some '"' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
    rw [hh] at hch; cases hch
    exact .inr ⟨rfl,.double h⟩
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hc with rfl|rfl <;> simp [skipSep,skip] at he
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hc with rfl|rfl <;> simp [skipSep,skip] at he
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hc with rfl|rfl <;> simp [skipSep,skip] at he
  | colon h _ | gluedColon h | comma h | question h _ => cases h <;> rcases hc with rfl|rfl <;> simp [skipSep,skip] at he

lemma fragment_seek {s m q : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Fragment s m a b u v ps rs) (hf : a ≠ []) (hq : skipSep s=q)
    (hch : q.chars.head?=some c) (hc : QuoteChar c) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep m=q) ∨
    (a=b ∧ ps=rs ∧ v=.json ∧ Can true .starter u ∧ QuoteLex c q m) := by
  have he : (skipSep s).chars.head?=some c := hq ▸ hch
  have hflow : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp =>
    rw [hflow] at h hn hp
    rcases read_seek h hn hq hch hc with ⟨hs,rfl⟩ | ⟨rfl,hl⟩
    · cases hp; exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,hs⟩
    · cases hp; exact .inr ⟨rfl,rfl,rfl,hn,hl⟩
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> rcases hc with rfl | rfl <;> simp [skipSep,skip] at he

/-- Source quote selection carries exact residual tape and all live origins. -/
theorem seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    {live : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps rs live floor lock) (hf : a ≠ [])
    (hq : skipSep s=q) (hch : q.chars.head?=some c) (hc : QuoteChar c) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=q ∧ live=[]) ∨
    ∃ r nextLive, Can true .starter u ∧ QuoteLex c q r ∧
      Tape r f a b .json v ps rs nextLive floor lock ∧ Delta a.length q u live nextLive := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,hq,rfl⟩
  | atom h ha hb hquiet =>
    rcases fragment_seek h hf hq hch hc with ⟨rfl,rfl,hr,hs⟩ | ⟨rfl,rfl,rfl,hcan,hl⟩
    · exact .inl ⟨rfl,rfl,hr,hs,rfl⟩
    · exact .inr ⟨_,[],hcan,hl,.nil hb,Delta.same _ _ _ _⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl⟩ | ⟨r,ls,hcan,hlit,ht,hd⟩
    · have he := hrole.resolve_left hf
      rcases ih2 hf hskip with ⟨rfl,rfl,hr',hf',_⟩ | ⟨r,ls,hcan,hlit,ht,hd⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hr',hf',rfl⟩
      · exact .inr ⟨r,ls,he.symm ▸ hcan,hlit,ht,he.symm ▸ hd⟩
    · exact .inr ⟨r,ls,hcan,hlit,.append ht hr,hd⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 hf hq with ⟨_,_,_,hskip,_⟩ | ⟨r,ls,hcan,hlit,ht,hd⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head?=some c := hskip ▸ hch
      cases hcol; rcases hc with rfl|rfl <;> simp at hh
    · let n : Origin := ⟨owner.length,origin,k⟩
      have he := hhead.symm.trans hq
      exact .inr ⟨r,n::ls,hcan,hlit,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.start hd n rfl he hrole (he ▸ hkey)⟩
  | @started origin s k f a b u v w ps qs rs live floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl⟩ | ⟨r,ls,hcan,hlit,ht,hd⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head?=some c := hskip ▸ hch
      cases hcol; rcases hc with rfl|rfl <;> simp at hh
    · exact .inr ⟨r,_,hcan,hlit,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _⟩

#print axioms seek
end L4YAML.Tests.Guards.GrammarTrackedQuoteSeek
