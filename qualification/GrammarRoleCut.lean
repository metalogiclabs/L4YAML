import GrammarRoleNative
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarRoleGrammar
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarRoleCut

/-- Outside a flow collection, block token emissions can change the last
real token. Inside flow, the previous syntactic role must agree exactly. -/
def RoleRel (stack : List Bool) (r u : Role) : Prop := stack = [] ∨ r = u

lemma RoleRel.rfl' (stack : List Bool) (r : Role) : RoleRel stack r r := Or.inr rfl
lemma RoleRel.trans {stack : List Bool} {a b c : Role}
    (h : RoleRel stack a b) (h' : RoleRel stack b c) : RoleRel stack a c := by
  rcases h with h | rfl
  · exact Or.inl h
  · exact h'

lemma fragment_next {s m : SurfPos} {a b : List Bool} {u v : Role}
    (h : Fragment s m a b u v) :
    (a = b ∧ RoleRel a u v ∧ skipSep s = skipSep m) ∨ (skipSep s = s ∧ s.chars ≠ []) := by
  cases h with
  | seqOpen h => cases h; exact .inr (by simp [skipSep,skip])
  | seqClose h _ => cases h; exact .inr (by simp [skipSep,skip])
  | mapOpen h => cases h; exact .inr (by simp [skipSep,skip])
  | mapClose h _ => cases h; exact .inr (by simp [skipSep,skip])
  | neutral h hn =>
    cases h with
    | sep h => exact .inl ⟨rfl,RoleRel.rfl' _ _,sep_skip h⟩
    | inlineSep h => exact .inl ⟨rfl,RoleRel.rfl' _ _,sepInLine_skip h⟩
    | indent h => exact .inl ⟨rfl,RoleRel.rfl' _ _,sindent_skip h⟩
    | comments h => exact .inl ⟨rfl,RoleRel.rfl' _ _,sslComments_skip h⟩
    | lineComment h => exact .inl ⟨rfl,RoleRel.rfl' _ _,slComment_skip h⟩
    | emptyNode h => cases h; exact .inl ⟨rfl,RoleRel.rfl' _ _,rfl⟩
    | docPrefix h =>
      cases h with
      | comments _ _ hg =>
        have hnil : a = [] := by cases a <;> simp_all [Need]
        exact .inl ⟨rfl,.inl hnil,gstar_slComment_skip hg⟩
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

/-- The next grammar fragment carries BOTH the actual typed stack and the
predecessor role; a separator cannot silently erase a flow predecessor. -/
theorem tape_next {s f : SurfPos} {a b : List Bool} {u v : Role} (h : Tape s f a b u v) :
    (a = b ∧ RoleRel a u v ∧ skipSep s = skipSep f) ∨
      ∃ r k x y, RoleRel a u x ∧ (skipSep s).chars ≠ [] ∧
        Fragment (skipSep s) r a k x y ∧ Tape r f k b y v := by
  induction h with
  | nil => exact .inl ⟨rfl,RoleRel.rfl' _ _,rfl⟩
  | atom h =>
    rcases fragment_next h with h0 | ⟨hf,hn⟩
    · exact .inl h0
    · exact .inr ⟨_,_,_,_,RoleRel.rfl' _ _,by rw [hf]; exact hn,by rw [hf]; exact h,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,hsync,hskip⟩ | ⟨r,k,x,y,hrel,hn,hf,ht⟩
    · rcases ih2 with ⟨rfl,hsync',hh⟩ | ⟨r,k,x,y,hrel,hn,hf,ht⟩
      · exact .inl ⟨rfl,hsync.trans hsync',hskip.trans hh⟩
      · rw [← hskip] at hn hf
        exact .inr ⟨r,k,x,y,hsync.trans hrel,hn,hf,ht⟩
    · exact .inr ⟨r,k,x,y,hrel,hn,hf,.append ht hr⟩

def TapeCut (i : String) (s : ScannerState) : Prop :=
  ∃ q col before after, skipSep q = skipSep (surf i s) ∧
    RoleRel s.flowStack.toList.reverse (nativeRole s) before ∧
    Tape q ⟨[],col⟩ s.flowStack.toList.reverse [] before after ∧
    (s.flowStack.toList.reverse ≠ [] → LastTokenReal s.tokens)

lemma next_of_cut {i : String} {s : ScannerState} (h : TapeCut i s)
    (hn : (skipSep (surf i s)).chars ≠ []) :
    ∃ r col k x y v, RoleRel s.flowStack.toList.reverse (nativeRole s) x ∧
      Fragment (skipSep (surf i s)) r s.flowStack.toList.reverse k x y ∧ Tape r ⟨[],col⟩ k [] y v := by
  obtain ⟨q,col,u,v,hq,hrole,ht,_⟩ := h
  rcases tape_next ht with ⟨_,_,he⟩ | ⟨r,k,x,y,hr,_,hf,ht⟩
  · rw [hq] at he
    have he' := congrArg SurfPos.chars he
    simp [skipSep,skip] at he'
    exact (hn he').elim
  · rw [hq] at hf
    exact ⟨r,col,k,x,y,v,hrole.trans hr,hf,ht⟩

open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
lemma chain_roles {flag : Bool} {s m : SurfPos} {ev : List Event} (h : Chain flag s m ev) :
    Balanced false .any .any s m := by
  induction h with
  | nil => exact empty
  | skip _ _ _ _ _ hc _ ih => exact seq (oneSep (P:=.any) (.lineComment hc)) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact seq (suffixDoc hs) ih
  | explicit _ _ _ _ _ _ hs _ ih => exact seq (explicitDoc hs) ih
  | doc _ _ _ _ _ hd _ ih => exact seq (anyDoc hd) ih

theorem cut_seed {i : String} (h : Member i) : TapeCut i (scanSeed i) := by
  obtain ⟨ev,col,htr⟩ := h.1
  obtain ⟨s₀,hpre,k⟩ := stream_chain htr
  have hch := k (.nil false _)
  have hmark := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  have hbal := seq (gstar (fun h => oneSep (P:=.any) (.lineComment h)) hmark) (chain_roles hch)
  obtain ⟨after,hta,_⟩ := hbal [] rfl .mid trivial
  refine ⟨behindMark i.toList,col,.mid,after,?_,?_,?_,?_⟩
  · rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  · exact Or.inl (L4YAML.Tests.Guards.GrammarTapeNext.seed_stack i)
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; exact hta
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; simp

#print axioms cut_seed
#print axioms next_of_cut
end L4YAML.Tests.Guards.GrammarRoleCut
