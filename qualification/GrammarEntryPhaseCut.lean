import GrammarEntryPhaseGrammar
import GrammarRoleCut
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape
open L4YAML.Tests.Guards.GrammarEntryPhaseGrammar
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarEntryPhaseCut

abbrev RTape := L4YAML.Tests.Guards.GrammarRoleTape.Tape
abbrev RFragment := L4YAML.Tests.Guards.GrammarRoleTape.Fragment

lemma fragment_erase {s m : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Fragment s m a b u v ps qs) : RFragment s m a b u v := by
  cases h with
  | neutral h hn _ => exact .neutral h hn
  | seqOpen h hn => exact .seqOpen h hn
  | seqClose h ht => exact .seqClose h ht
  | mapOpen h hn => exact .mapOpen h hn
  | mapClose h ht => exact .mapClose h ht

lemma tape_erase {s f : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Tape s f a b u v ps qs) : RTape s f a b u v := by
  induction h with
  | nil => exact .nil
  | atom h => exact .atom (fragment_erase h)
  | append _ _ ih1 ih2 => exact .append ih1 ih2

lemma fragment_next {s m : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Fragment s m a b u v ps qs) :
    (a = b ∧ ps = qs ∧ RoleRel a u v ∧ skipSep s = skipSep m) ∨
      (skipSep s = s ∧ s.chars ≠ []) := by
  cases h with
  | seqOpen h _ => cases h; exact .inr (by simp [skipSep,skip])
  | seqClose h _ => cases h; exact .inr (by simp [skipSep,skip])
  | mapOpen h _ => cases h; exact .inr (by simp [skipSep,skip])
  | mapClose h _ => cases h; exact .inr (by simp [skipSep,skip])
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
        have hnil : a = [] := by cases a <;> simp_all [Need]
        cases hp
        exact .inl ⟨rfl,rfl,.inl hnil,gstar_slComment_skip hg⟩
      | bom _ _ _ _ => exact .inr (by simp [skipSep,skip])
    | plain h _ _ => exact .inr (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (plain_contentHead h))
    | quotedSingle h _ _ => exact .inr (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (sq_contentHead h))
    | quotedDouble h _ => exact .inr (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (dq_contentHead h))
    | directive h => cases h <;> exact .inr (by simp [skipSep,skip])
    | docStart h => cases h <;> exact .inr (by simp [skipSep,skip])
    | docEnd h => cases h <;> exact .inr (by simp [skipSep,skip])
    | literal h _ => cases h <;> exact .inr (by simp [skipSep,skip])
    | folded h _ => cases h <;> exact .inr (by simp [skipSep,skip])
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; exact .inr (by simp [skipSep,skip])
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; exact .inr (by simp [skipSep,skip])
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; exact .inr (by simp [skipSep,skip])
    | dash h => cases h; exact .inr (by simp [skipSep,skip])
    | question h _ => cases h; exact .inr (by simp [skipSep,skip])
    | colon h _ => cases h; exact .inr (by simp [skipSep,skip])
    | gluedColon h => cases h; exact .inr (by simp [skipSep,skip])
    | comma h => cases h; exact .inr (by simp [skipSep,skip])

/-- The grammar zipper retains the colon-occupancy stack even across a
separator borrowed by the previous scalar. -/
theorem tape_next {s f : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Tape s f a b u v ps qs) :
    (a = b ∧ ps = qs ∧ RoleRel a u v ∧ skipSep s = skipSep f) ∨
      ∃ r k x y rs, RoleRel a u x ∧ (skipSep s).chars ≠ [] ∧
        Fragment (skipSep s) r a k x y ps rs ∧ Tape r f k b y v rs qs := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,rfl⟩
  | atom h =>
    rcases fragment_next h with h0 | ⟨hf,hn⟩
    · exact .inl h0
    · exact .inr ⟨_,_,_,_,_,RoleRel.rfl' _ _,by rw [hf]; exact hn,by rw [hf]; exact h,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip⟩ | ⟨r,k,x,y,rs,hrel,hn,hf,ht⟩
    · rcases ih2 with ⟨rfl,rfl,hsync',hh⟩ | ⟨r,k,x,y,rs,hrel,hn,hf,ht⟩
      · exact .inl ⟨rfl,rfl,hsync.trans hsync',hskip.trans hh⟩
      · rw [← hskip] at hn hf
        exact .inr ⟨r,k,x,y,rs,hsync.trans hrel,hn,hf,ht⟩
    · exact .inr ⟨r,k,x,y,rs,hrel,hn,hf,.append ht hr⟩

lemma flow_colon_phase {mode : Bool} {act : Action} {p q : Bool}
    (hm : mode = true) (ha : act = .colon ∨ act = .gluedColon)
    (h : PhaseAction mode act p q) : p = false ∧ q = true := by
  subst mode
  rcases ha with rfl | rfl <;> exact h

/-- A grammar-prescribed colon cannot be the second colon of its local
entry; nested collections have their own bit and restore the caller's. -/
theorem no_second_colon {s m : SurfPos} {a : List Bool} {u v : Role} {p q : Bool} {ps : List Bool}
    {act : Action}
    (h : Fragment s m a a u v (p::ps) (q::ps))
    (hread : Read (!a.isEmpty) s m act)
    (hflow : a ≠ [])
    (ha : act = .colon ∨ act = .gluedColon)
    (hphase : PhaseAction (!a.isEmpty) act p q) : p = false ∧ q = true :=
  flow_colon_phase (by cases a <;> simp_all) ha hphase

#print axioms tape_next
#print axioms tape_erase
#print axioms no_second_colon
end L4YAML.Tests.Guards.GrammarEntryPhaseCut
