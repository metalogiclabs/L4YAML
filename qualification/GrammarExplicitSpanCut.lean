import GrammarExplicitSpanGrammar
import GrammarSignificant
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin KeyHead QuietAt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut (Delta colon_not_idle)
open L4YAML.Tests.Guards.GrammarExplicitSpanTape
open L4YAML.Tests.Guards.GrammarSignificant (Significant fragment_next)
namespace L4YAML.Tests.Guards.GrammarExplicitSpanCut

/-- A source explicit key can be introduced only at its original '?', and
removed only at its own following colon; unlike an implicit key, it need
not occupy one line. -/
def ExplicitDelta (d : Nat) (q : SurfPos) (role : Role) (old new : List Origin) : Prop :=
  (∀ n ∈ new, n ∈ old ∨ (n.depth=d ∧ n.start=q ∧ role=.fresh ∧ QuestionHead q)) ∧
  (∀ n ∈ old, n ∈ new ∨ (n.depth=d ∧ n.colon=q))
lemma ExplicitDelta.same (d : Nat) (q : SurfPos) (role : Role) (xs : List Origin) : ExplicitDelta d q role xs xs :=
  ⟨fun _ h => .inl h,fun _ h => .inl h⟩
lemma ExplicitDelta.keep {d q role xs ys} (h : ExplicitDelta d q role xs ys) (n : Origin) : ExplicitDelta d q role (n::xs) (n::ys) := by
  constructor <;> intro x hx <;> rcases List.mem_cons.mp hx with rfl|hx
  · exact .inl (by simp)
  · rcases h.1 x hx with h|h
    · exact .inl (by simp [h])
    · exact .inr h
  · exact .inl (by simp)
  · rcases h.2 x hx with h|h
    · exact .inl (by simp [h])
    · exact .inr h
lemma ExplicitDelta.start {d q role ys} (h : ExplicitDelta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.start=q) (hr : role=.fresh) (hh : QuestionHead q) : ExplicitDelta d q role [] (n::ys) := by
  refine ⟨?_,fun _ h => by simp at h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact .inr ⟨hd,hq,hr,hh⟩
  · exact h.1 x hx
lemma ExplicitDelta.finish {d q role ys} (h : ExplicitDelta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.colon=q) : ExplicitDelta d q role [n] ys := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases h.1 x hx with h|h
    · simp at h
    · exact .inr h
  · intro x hx
    simp at hx; subst x; exact .inr ⟨hd,hq⟩

/-- The exact source zipper preserves both kinds of outstanding key. The
explicit and implicit notes are disjoint and both carry their own quiet
body at their own owner depth. -/
theorem next {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {live ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs live ex floor lock) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep f ∧ live=[] ∧ ex=[]) ∨
    ∃ r k x y rs nextLive nextEx, RoleRel a u x ∧ (skipSep s).chars≠[] ∧
      Significant (skipSep s) r a k x y ps rs ∧ Tape r f k b y v rs qs nextLive nextEx floor lock ∧
      Delta a.length (skipSep s) x live nextLive ∧ ExplicitDelta a.length (skipSep s) x ex nextEx ∧
      (lock=true → QuietAt floor a k x y ps rs) ∧
      (∀ n ∈ nextLive, QuietAt n.depth a k x y ps rs) ∧ (∀ n ∈ nextEx, QuietAt n.depth a k x y ps rs) := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,rfl,rfl,rfl⟩
  | atom h ha hb hquiet =>
    rcases fragment_next h with h0 | ⟨hf,hn,hsig⟩
    · exact .inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2,rfl,rfl⟩
    · exact .inr ⟨_,_,_,_,_,[],[],Or.inr rfl,by rw [hf]; exact hn,by rw [hf]; exact hsig,.nil hb,Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _,hquiet,by simp,by simp⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
    · rcases ih2 with ⟨rfl,rfl,hsync',hh,_,_⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
      · exact .inl ⟨rfl,rfl,hsync.trans hsync',hskip.trans hh,rfl,rfl⟩
      · rw [←hskip] at hn hf hd hex
        exact .inr ⟨r,k,x,y,rs,ls,es,hsync.trans hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
    · exact .inr ⟨r,k,x,y,rs,ls,es,hrel,hn,hf,.append ht hr,hd,hex,hquiet,hnotes,henotes⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
    · rcases ih2 with ⟨_,_,_,hh,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
      · exact False.elim (colon_not_idle hcol hh)
      · rw [←hskip] at hn hf hd hex
        exact .inr ⟨r,d,x,y,ts,ls,es,hsync.trans hrel,hn,hf,ht.lower hfloor (fun h => .inr (hlock h)),hd,hex,by intro h he; have := hlock h; omega,hnotes,henotes⟩
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,n::ls,es,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,
        Delta.start hd n rfl hhead.symm ((hrel.resolve_left hne).symm.trans hrole) (hhead.symm ▸ hkey),hex,
        by intro h he; have := hlock h; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact hnotes m hm,henotes⟩
  | @started origin s k f a b u v w ps qs rs live explicit floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
    · rcases ih2 with ⟨_,_,_,hh,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
      · exact False.elim (colon_not_idle hcol hh)
      · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
        rw [←hskip] at hn hf hd hex
        exact .inr ⟨r,d,x,y,ts,ls,es,hsync.trans hrel,hn,hf,ht.lower hfloor (fun h => .inr (hlock h)),
          Delta.finish hd ⟨a.length,origin,k⟩ rfl (he.symm.trans hskip.symm),hex,by intro h he; have := hlock h; omega,hnotes,henotes⟩
    · exact .inr ⟨r,d,x,y,ts,_,es,hrel,hn,hf,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _,hex,
        by intro h he; have := hlock h; have := hl.bounds.1; omega,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact hnotes m hm,henotes⟩
  | @explicitPending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 with ⟨_,rfl,hsync,hskip,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [hhead,he] at hskip
      have hh := hkey.1
      rw [hskip] at hh
      cases hcol; simp at hh
    · let n : Origin := ⟨owner.length,origin,k⟩
      exact .inr ⟨r,d,x,y,ts,ls,n::es,hrel,hn,hf,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,
        ExplicitDelta.start hex n rfl hhead.symm ((hrel.resolve_left hne).symm.trans hrole) (hhead.symm ▸ hkey),
        by intro h he; have := hlock h; omega,hnotes,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact henotes m hm⟩
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip,rfl,rfl⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
    · rcases ih2 with ⟨_,_,_,hh,_,_⟩ | ⟨r,d,x,y,ts,ls,es,hrel,hn,hf,ht,hd,hex,hquiet,hnotes,henotes⟩
      · exact False.elim (colon_not_idle hcol hh)
      · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
        rw [←hskip] at hn hf hd hex
        exact .inr ⟨r,d,x,y,ts,ls,es,hsync.trans hrel,hn,hf,ht.lower hfloor (fun h => .inr (hlock h)),hd,
          ExplicitDelta.finish hex ⟨a.length,origin,k⟩ rfl (he.symm.trans hskip.symm),by intro h he; have := hlock h; omega,hnotes,henotes⟩
    · exact .inr ⟨r,d,x,y,ts,ls,_,hrel,hn,hf,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,ExplicitDelta.keep hex _,
        by intro h he; have := hlock h; have := hl.bounds.1; omega,hnotes,
        by intro m hm; rcases List.mem_cons.mp hm with rfl|hm; exact hquiet rfl; exact henotes m hm⟩

#print axioms next
end L4YAML.Tests.Guards.GrammarExplicitSpanCut
