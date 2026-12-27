import GrammarTrackedFlowSeek
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarRoleTape (Role OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (SourceColonFollower colon_fragment)
namespace L4YAML.Tests.Guards.GrammarTrackedColonSeek

/-- If an implicit-key source span is discharged, its exact origin is among
the live original grammar notes before the colon. -/
def Receipt (live : List Origin) (depth : Nat) (q : SurfPos) (note : Option Origin) : Prop :=
  ∀ n, note = some n → n ∈ live ∧ n.depth = depth ∧ n.colon=q

theorem seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role}
    {live : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps rs live floor lock) (hf : a ≠ []) (hq : skipSep s=q)
    (hc : q.chars.head? = some ':') (hselect : SourceColonFollower q ∨ u=.json) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=q ∧ live=[]) ∨
    ∃ r tail nextLive note, ps=false::tail ∧ GLit ':' q r ∧ (OrdinaryColonFollow r.chars ∨ u=.json) ∧
      Tape r f a b .mid v (true::tail) rs nextLive floor lock ∧
      Delta a.length q u live nextLive ∧ Receipt live a.length q note ∧
      (lock=true → floor < a.length) ∧ (∀ n ∈ nextLive, n.depth ≠ a.length) := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,hq,rfl⟩
  | atom h ha hb hquiet =>
    rcases L4YAML.Tests.Guards.GrammarEntryPhaseCut.fragment_next h with ⟨hab,hps,hr,he⟩ | ⟨hskip,_⟩
    · exact .inl ⟨hab,hps,hr,he.symm.trans hq,rfl⟩
    · rw [hskip] at hq; subst q
      rcases colon_fragment h hf hc hselect hskip with ⟨tail,he1,he2,rfl,rfl,hl,ho⟩ | ⟨rfl,rfl,rfl,he⟩
      · refine .inr ⟨_,tail,[],none,he1,hl,ho,he2 ▸ Tape.nil hb,Delta.same _ _ _ _,by simp [Receipt],?_,by simp⟩
        intro hlock
        apply Nat.lt_of_le_of_ne ha
        intro he
        have hr := hquiet hlock he.symm rfl
        rw [he1,he2] at hr
        simp at hr
      · exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,he.symm.trans hskip,rfl⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip,rfl⟩ | ⟨r,tail,ls,note,hps,hcol,hfol,ht,hd,hn,hlock,hnotes⟩
    · have he := hrole.resolve_left hf
      rcases ih2 hf hskip (by rwa [←he]) with ⟨rfl,rfl,hrole',hh,_⟩ | ⟨r,tail,ls,note,hps,hcol,hfol,ht,hd,hn,hlock,hnotes⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hrole',hh,rfl⟩
      · exact .inr ⟨r,tail,ls,note,hps,hcol,by rwa [he],ht,he.symm ▸ hd,hn,hlock,hnotes⟩
    · exact .inr ⟨r,tail,ls,note,hps,hcol,hfol,.append ht hr,hd,hn,hlock,hnotes⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    have he := hhead.symm.trans hq
    rcases hselect with hs | hs
    · exact False.elim (key_head_no_colon (he ▸ hkey) hc hs)
    · rw [hrole] at hs; contradiction
  | @started origin s k f a b u v w ps qs rs live floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 ih2 =>
    rcases ih1 hf hq hselect with ⟨rfl,rfl,hrole,hskip,rfl⟩ | ⟨r,tail,ls,note,hps,hcol',hfol,ht,hd,hn,hlock',hnotes⟩
    · have he := hrole.resolve_left hf
      have hk : skipSep k = k := by cases hcol; simp [skipSep,skip]
      have hland := hk.symm.trans hskip
      rcases ih2 hf hskip (by rwa [←he]) with ⟨_,_,_,hh,_⟩ | ⟨r,tail,ls,note,hps,hcol',hfol,ht,hd,hn,hlock',hnotes⟩
      · exact False.elim (colon_not_idle hcol (hskip.trans hh.symm))
      · refine .inr ⟨r,tail,ls,some ⟨a.length,origin,k⟩,hps,hcol',by rwa [he],ht.lower hfloor (fun h => .inr (hlock h)),
          Delta.finish (he.symm ▸ hd) _ rfl hland,?_,hlock,hnotes⟩
        intro n hn; cases hn; exact ⟨by simp,rfl,hland⟩
    · have hlt := hlock' rfl
      refine .inr ⟨r,tail,⟨b.length,origin,k⟩::ls,note,hps,hcol',hfol,.started hne hhead hspan hline hcol ht hr hfloor hlock,
        Delta.keep hd _,?_,?_,?_⟩
      · intro n he; obtain ⟨hm,hdep,hend⟩ := hn n he; exact ⟨by simp [hm],hdep,hend⟩
      · intro hl; have := hlock hl; omega
      · intro n hm; rcases List.mem_cons.mp hm with rfl | hm
        · change b.length ≠ a.length; omega
        · exact hnotes n hm

/-- The explicit tracked grammar colon receipt now pays the native
implicit sequence line check, with no supplied line oracle. -/
theorem line_of_tracked_receipt {s p : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    {live : List Origin} {n : Origin} {q t f : SurfPos} {a b ps qs : List Bool} {u v : Role} {floor : Nat} {lock : Bool}
    (ht : Tape t f a b u v ps qs live floor lock)
    (hs : a.length = s.flowLevel)
    (ha : L4YAML.Tests.Guards.GrammarOriginAlignment.Aligned s ks o live)
    (hn : Receipt live a.length q (some n))
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hc : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr p q) : p.simpleKey.pos.line = p.line ∧ p.col ≤ p.simpleKey.pos.col + 1024 := by
  obtain ⟨hm,hd,hq⟩ := hn n rfl
  obtain ⟨_,_,_,_,hspan,hline⟩ := ht.live_bounds n hm
  rw [←hq] at hc
  exact L4YAML.Tests.Guards.GrammarOriginAlignment.prepared_colon_line ha hm (hd.trans hs) hf hp hc hspan hline

#print axioms line_of_tracked_receipt
#print axioms seek
end L4YAML.Tests.Guards.GrammarTrackedColonSeek
