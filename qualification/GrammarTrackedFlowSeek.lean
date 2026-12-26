import GrammarOriginAlignment
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarPhaseFlowAccept (Piece fragment_seek)
namespace L4YAML.Tests.Guards.GrammarTrackedFlowSeek

theorem seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    {live : List Origin} {floor : Nat}
    (h : Tape s f a b u v ps rs live floor) (hc : FlowChar c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) :
    (a = b ∧ ps = rs ∧ RoleRel a u v ∧ skipSep f = q ∧ live=[]) ∨
    ∃ r k x y qs nextLive, RoleRel a u x ∧ Piece c q r a k x y ps qs ∧
      Tape r f k b y v qs rs nextLive floor ∧ Delta a.length q x live nextLive := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,hq,rfl⟩
  | atom h ha hb =>
    rcases fragment_seek h hc hq hch with ⟨rfl,rfl,hr,hs⟩ | hp
    · exact .inl ⟨rfl,rfl,hr,hs,rfl⟩
    · exact .inr ⟨_,_,_,_,_,[],Or.inr rfl,hp,.nil hb,Delta.same _ _ _ _⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,rfl,hrole,hskip,rfl⟩ | ⟨r,k,x,y,qs,ls,hrel,hp,ht,hd⟩
    · rcases ih2 hskip with ⟨rfl,rfl,hr',hf,_⟩ | ⟨r,k,x,y,qs,ls,hr',hp,ht,hd⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hr',hf,rfl⟩
      · exact .inr ⟨r,k,x,y,qs,ls,hrole.trans hr',hp,ht,hd⟩
    · exact .inr ⟨r,k,x,y,qs,ls,hrel,hp,.append ht hr,hd⟩
  | @pending origin k f owner u v w ps qs rs floor hrole hne hkey hhead hspan hline hcol hl hr hfloor ih1 ih2 =>
    rcases ih1 hq with ⟨_,_,_,hskip,_⟩ | ⟨r,d,x,y,zs,ls,hrel,hp,ht,hd⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some c := hskip ▸ hch
      cases hcol
      simp at hh; subst c; simp [FlowChar] at hc
    · let n : Origin := ⟨owner.length,origin,k⟩
      have he := hhead.symm.trans hq
      exact .inr ⟨r,d,x,y,zs,n::ls,hrel,hp,.started hne hhead hspan hline hcol ht hr hfloor,
        Delta.start hd n rfl he ((hrel.resolve_left hne).symm.trans hrole) (he ▸ hkey)⟩
  | @started origin s k f a b u v w ps qs rs live floor hne hhead hspan hline hcol hl hr hfloor ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,rfl,hrole,hskip,rfl⟩ | ⟨r,d,x,y,zs,ls,hrel,hp,ht,hd⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some c := hskip ▸ hch
      cases hcol
      simp at hh; subst c; simp [FlowChar] at hc
    · exact .inr ⟨r,d,x,y,zs,_,hrel,hp,.started hne hhead hspan hline hcol ht hr hfloor,Delta.keep hd _⟩

#print axioms seek
end L4YAML.Tests.Guards.GrammarTrackedFlowSeek
