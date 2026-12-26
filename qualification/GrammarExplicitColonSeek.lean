import GrammarExplicitOriginAlignment
import GrammarTrackedColonSeek
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin KeyHead QuietAt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut (Delta colon_not_idle key_head_no_colon)
open L4YAML.Tests.Guards.GrammarExplicitSpanTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarRoleTape (Role OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (SourceColonFollower colon_fragment)
open L4YAML.Tests.Guards.GrammarTrackedColonSeek (Receipt)
namespace L4YAML.Tests.Guards.GrammarExplicitColonSeek

theorem seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role}
    {live ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps rs live ex floor lock) (hf : a ≠ []) (hq : skipSep s=q)
    (hc : q.chars.head? = some ':') (hselect : SourceColonFollower q ∨ u=.json) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=q ∧ live=[] ∧ ex=[]) ∨
    ∃ r tail nextLive nextEx note enote, ps=false::tail ∧ GLit ':' q r ∧ (OrdinaryColonFollow r.chars ∨ u=.json) ∧
      Tape r f a b .mid v (true::tail) rs nextLive nextEx floor lock ∧
      Delta a.length q u live nextLive ∧ ExplicitDelta a.length q u ex nextEx ∧ Receipt live a.length q note ∧ Receipt ex a.length q enote ∧
      (lock=true → floor < a.length) ∧ (∀ n ∈ nextLive, n.depth ≠ a.length) ∧ (∀ n ∈ nextEx, n.depth ≠ a.length) := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,hq,rfl,rfl⟩
  | atom h ha hb hquiet =>
    rcases L4YAML.Tests.Guards.GrammarEntryPhaseCut.fragment_next h with ⟨hab,hps,hr,he⟩ | ⟨hskip,_⟩
    · exact .inl ⟨hab,hps,hr,he.symm.trans hq,rfl,rfl⟩
    · rw [hskip] at hq; subst q
      rcases colon_fragment h hf hc hselect hskip with ⟨tail,he1,he2,rfl,rfl,hl,ho⟩ | ⟨rfl,rfl,rfl,he⟩
      · refine .inr ⟨_,tail,[],[],none,none,he1,hl,ho,he2 ▸ Tape.nil hb,Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _,by simp [Receipt],by simp [Receipt],?_,by simp,by simp⟩
        intro hlock
        apply Nat.lt_of_le_of_ne ha
        intro he
        have hr := hquiet hlock he.symm rfl
        rw [he1,he2] at hr
        simp at hr
      · exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,he.symm.trans hskip,rfl,rfl⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,tail,ls,es,note,enote,hps,hcol,hfol,ht,hd,hex,hn,hen,hlock,hnotes,henotes⟩
    · have he := hrole.resolve_left hf
      rcases ih2 hf hskip (by rwa [←he]) with ⟨rfl,rfl,hrole',hh,_,_⟩ | ⟨r,tail,ls,es,note,enote,hps,hcol,hfol,ht,hd,hex,hn,hen,hlock,hnotes,henotes⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hrole',hh,rfl,rfl⟩
      · exact .inr ⟨r,tail,ls,es,note,enote,hps,hcol,by rwa [he],ht,he.symm ▸ hd,he.symm ▸ hex,hn,hen,hlock,hnotes,henotes⟩
    · exact .inr ⟨r,tail,ls,es,note,enote,hps,hcol,hfol,.append ht hr,hd,hex,hn,hen,hlock,hnotes,henotes⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    have he := hhead.symm.trans hq
    rcases hselect with hs | hs
    · exact False.elim (key_head_no_colon (he ▸ hkey) hc hs)
    · rw [hrole] at hs; contradiction
  | @started origin s k f a b u v w ps qs rs live explicit floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,tail,ls,es,note,enote,hps,hcol',hfol,ht,hd,hex,hn,hen,hlock',hnotes,henotes⟩
    · have he := hrole.resolve_left hf
      have hk : skipSep k = k := by cases hcol; simp [skipSep,skip]
      have hland := hk.symm.trans hskip
      rcases ih2 hf hskip (by rwa [←he]) with ⟨_,_,_,hh,_,_⟩ | ⟨r,tail,ls,es,note,enote,hps,hcol',hfol,ht,hd,hex,hn,hen,hlock',hnotes,henotes⟩
      · exact False.elim (colon_not_idle hcol (hskip.trans hh.symm))
      · refine .inr ⟨r,tail,ls,es,some ⟨a.length,origin,k⟩,enote,hps,hcol',by rwa [he],ht.lower hfloor (fun h => .inr (hlock h)),
          Delta.finish (he.symm ▸ hd) _ rfl hland,he.symm ▸ hex,?_,hen,hlock,hnotes,henotes⟩
        intro n hn; cases hn; exact ⟨by simp,rfl,hland⟩
    · have hlt := hlock' rfl
      refine .inr ⟨r,tail,⟨b.length,origin,k⟩::ls,es,note,enote,hps,hcol',hfol,.started hne hhead hspan hline hcol ht hr hfloor hlock,
        Delta.keep hd _,hex,?_,hen,?_,?_,henotes⟩
      · intro n he; obtain ⟨hm,hdep,hend⟩ := hn n he; exact ⟨by simp [hm],hdep,hend⟩
      · intro hl; have := hlock hl; omega
      · intro n hm; rcases List.mem_cons.mp hm with rfl | hm
        · change b.length ≠ a.length; omega
        · exact hnotes n hm

  | @explicitPending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hcol hl hr hfloor hlock ih1 ih2 =>
    have he := hhead.symm.trans hq
    have hst := hkey.1
    rw [he,hc] at hst
    contradiction
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,tail,ls,es,note,enote,hps,hcol',hfol,ht,hd,hex,hn,hen,hlock',hnotes,henotes⟩
    · have he := hrole.resolve_left hf
      have hk : skipSep k=k := by cases hcol; simp [skipSep,skip]
      have hland := hk.symm.trans hskip
      rcases ih2 hf hskip (by rwa [←he]) with ⟨_,_,_,hh,_,_⟩ | ⟨r,tail,ls,es,note,enote,hps,hcol',hfol,ht,hd,hex,hn,hen,hlock',hnotes,henotes⟩
      · exact False.elim (colon_not_idle hcol (hskip.trans hh.symm))
      · refine .inr ⟨r,tail,ls,es,note,some ⟨a.length,origin,k⟩,hps,hcol',by rwa [he],ht.lower hfloor (fun h => .inr (hlock h)),
          he.symm ▸ hd,ExplicitDelta.finish (he.symm ▸ hex) _ rfl hland,hn,?_,hlock,hnotes,henotes⟩
        intro n hn; cases hn; exact ⟨by simp,rfl,hland⟩
    · have hlt := hlock' rfl
      refine .inr ⟨r,tail,ls,⟨b.length,origin,k⟩::es,note,enote,hps,hcol',hfol,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,
        hd,ExplicitDelta.keep hex _,hn,?_,?_,hnotes,?_⟩
      · intro n he; obtain ⟨hm,hdep,hend⟩ := hen n he; exact ⟨by simp [hm],hdep,hend⟩
      · intro hl; have := hlock hl; omega
      · intro n hm; rcases List.mem_cons.mp hm with rfl|hm
        · change b.length ≠ a.length; omega
        · exact henotes n hm

#print axioms seek
end L4YAML.Tests.Guards.GrammarExplicitColonSeek
