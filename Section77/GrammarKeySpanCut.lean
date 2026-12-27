import GrammarKeySpanGrammar
import GrammarKeyLineWitness
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarKeySpanTape
open L4YAML.Tests.Guards.GrammarKeySpanGrammar
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarKeySpanCut

abbrev PTape := L4YAML.Tests.Guards.GrammarEntryPhaseTape.Tape

lemma tape_erase {s f : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Tape s f a b u v ps qs) : PTape s f a b u v ps qs := by
  induction h with
  | nil => exact .nil
  | atom h => exact .atom h
  | append _ _ hl hr => exact .append hl hr
  | keySpan _ _ _ _ _ _ _ _ hl hr => exact .append hl hr

/-- A note is a checked original key span, indexed by its owning collection
depth. Notes survive while that key is being scanned, including nested
collections that temporarily suspend its native key. -/
structure SpanNote where
  depth : Nat
  origin : SurfPos
  colon : SurfPos
  started : Bool

def SpanNote.Valid (n : SpanNote) : Prop :=
  n.colon.chars <:+ n.origin.chars ∧ BoundedKeyLine n.origin n.colon

/-- Exact native line validation from a note and the actual reservation
origin. The suffix fact is retained from the source grammar. -/
theorem note_line {s : ScannerState} {n : SpanNote}
    (h : n.Valid) (hk : s.simpleKey.pos.col = n.origin.col ∧ KeyAt s.input s.simpleKey n.origin)
    (hc : ScannerSurfCorr s n.colon) : s.simpleKey.pos.line = s.line ∧ s.col ≤ s.simpleKey.pos.col + 1024 := by
  exact ⟨keyLine_of_oneLine hk.2 hc h.1.length_le h.2.1, by rw [hk.1, ←hc.col_eq]; exact h.2.2⟩

/-- A positioned zipper exposes the next fragment, carries all active key
span notes, and does not discard a surrounding key span on a nested open.
The annotations do not change the underlying phase/role derivation. -/
theorem tape_next {s f : SurfPos} {a b ps qs : List Bool} {u v : Role}
    (h : Tape s f a b u v ps qs) :
    (a=b ∧ ps=qs ∧ RoleRel a u v ∧ skipSep s=skipSep f) ∨
      ∃ r k x y rs, ∃ notes : List SpanNote, RoleRel a u x ∧
        (skipSep s).chars ≠ [] ∧ Fragment (skipSep s) r a k x y ps rs ∧
        Tape r f k b y v rs qs ∧ (∀ n ∈ notes, n.Valid ∧ (n.started = false → n.origin = skipSep s)) := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,Or.inr rfl,rfl⟩
  | atom h =>
    rcases L4YAML.Tests.Guards.GrammarEntryPhaseCut.fragment_next h with h0 | ⟨hf,hn⟩
    · exact .inl h0
    · exact .inr ⟨_,_,_,_,_,[],Or.inr rfl,by rw [hf]; exact hn,by rw [hf]; exact h,.nil,by simp⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,rfl,hsync,hskip⟩ | ⟨r,k,x,y,rs,ns,hrel,hn,hf,ht,hvalid⟩
    · rcases ih2 with ⟨rfl,rfl,hsync',hh⟩ | ⟨r,k,x,y,rs,ns,hrel,hn,hf,ht,hvalid⟩
      · exact .inl ⟨rfl,rfl,hsync.trans hsync',hskip.trans hh⟩
      · rw [← hskip] at hn hf
        exact .inr ⟨r,k,x,y,rs,ns,hsync.trans hrel,hn,hf,ht,by simpa [hskip] using hvalid⟩
    · exact .inr ⟨r,k,x,y,rs,ns,hrel,hn,hf,.append ht hr,hvalid⟩
  | @keySpan origin s k f a b u v w ps qs rs started hstart hhead hspan hline hcol hl hr ih1 ih2 =>
    let note : SpanNote := ⟨b.length,origin,k,started⟩
    have hnv : note.Valid ∧ (note.started = false → note.origin = skipSep s) := by
      refine ⟨⟨hspan,hline⟩,?_⟩
      intro hst
      rw [hstart hst,hhead]
    rcases ih1 with ⟨rfl,rfl,hsync,hskip⟩ | ⟨r,d,x,y,ts,ns,hrel,hn,hf,ht,hvalid⟩
    · rcases ih2 with ⟨_,he,hsync',hh⟩ | ⟨r,d,x,y,ts,ns,hrel,hn,hf,ht,hvalid⟩
      · exact .inl ⟨rfl,he,hsync.trans hsync',hskip.trans hh⟩
      · rw [←hskip] at hn hf
        exact .inr ⟨r,d,x,y,ts,note::ns,hsync.trans hrel,hn,hf,ht,
          by intro n hm; rcases List.mem_cons.mp hm with rfl | he
             · exact hnv
             · simpa [hskip] using hvalid n he⟩
    · exact .inr ⟨r,d,x,y,ts,note::ns,hrel,hn,hf,.keySpan true (by simp) hhead hspan hline hcol ht hr,
        by intro n hm; rcases List.mem_cons.mp hm with rfl | he
           · exact hnv
           · exact hvalid n he⟩

open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
lemma chain_spans {flag : Bool} {s m : SurfPos} {ev : List Event} (h : Chain flag s m ev) :
    Balanced false .quiet .any .any s m := by
  induction h with
  | nil => exact empty
  | skip _ _ _ _ _ hc _ ih => exact seq (oneSep (P:=.any) (.lineComment hc)) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact seq (suffixDoc hs) ih
  | explicit _ _ _ _ _ _ hs _ ih => exact seq (explicitDoc hs) ih
  | doc _ _ _ _ _ hd _ ih => exact seq (anyDoc hd) ih

/-- The complete original grammar gives a cut with its exact key-span tape
and actual phase stack. -/
def KeySpanCut (i : String) (s : ScannerState) : Prop :=
  ∃ q col before after ps,
    skipSep q = skipSep (surf i s) ∧
    RoleRel s.flowStack.toList.reverse (nativeRole s) before ∧
    Tape q ⟨[],col⟩ s.flowStack.toList.reverse [] before after ps [false] ∧
    Sync s ps (activeMark s) ∧
    (s.flowStack.toList.reverse ≠ [] → LastTokenReal s.tokens)

theorem cut_seed {i : String} (h : Member i) : KeySpanCut i (scanSeed i) := by
  obtain ⟨ev,col,htr⟩ := h.1
  obtain ⟨s₀,hpre,k⟩ := stream_chain htr
  have hch := k (.nil false _)
  have hmark := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  have hbal := seq (gstar (fun h => oneSep (P:=.any) (.lineComment h)) hmark) (chain_spans hch)
  obtain ⟨after,q,hta,_,he⟩ := hbal [] rfl .mid trivial false [] trivial
  have he' : q = false := he
  subst q
  refine ⟨behindMark i.toList,col,.mid,after,[false],?_,?_,?_,?_,?_⟩
  · rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  · exact Or.inl (L4YAML.Tests.Guards.GrammarTapeNext.seed_stack i)
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; exact hta
  · exact Sync.zero (scanSeed_depth0 i).1
  · rw [L4YAML.Tests.Guards.GrammarTapeNext.seed_stack]; simp

#print axioms tape_erase
#print axioms tape_next
#print axioms note_line
#print axioms cut_seed
end L4YAML.Tests.Guards.GrammarKeySpanCut
