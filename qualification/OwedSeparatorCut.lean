import OwedHashWitness
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHashWitness
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.OwedSeparatorCut

/-- Preserve the actual grammar continuation at its cut, not necessarily the
physical scanner offset. The latter may already have spent a separator. -/
def CursorAt (i : String) (s : ScannerState) (q : SurfPos) : Prop :=
  ∃ fin ev, TSeq (Head i s) (TSeq (Tails i s (levelsOf s)) Rest) q fin ev ∧ fin.chars = []

lemma at_physical_iff (i : String) (s : ScannerState) :
    CursorAt i s (surf i s) ↔ Cursor i s := Iff.rfl

/-- The grammar cut can sit immediately before an actual consumed ASCII blank.
The next greedy separator landing is identical, without changing the grammar. -/
def BorrowedBlank (i : String) (s : ScannerState) (q : SurfPos) : Prop :=
  ∃ w, (w = ' ' ∨ w = '\t') ∧ charBefore i s.offset = some w ∧
    q = surfAt i (s.offset - 1) (s.col - 1) ∧
    q.chars = w :: (surf i s).chars ∧ q.col + 1 = (surf i s).col

lemma borrowed_skip {i : String} {s : ScannerState} {q : SurfPos} (h : BorrowedBlank i s q) :
    skipSep q = skipSep (surf i s) := by
  obtain ⟨w,hw,_,_,hc,hk⟩ := h
  unfold skipSep
  rw [hc]
  rw [← hk]
  simp [skip, hw]

def CutCursor (i : String) (s : ScannerState) : Prop :=
  Cursor i s ∨ ∃ q, BorrowedBlank i s q ∧ CursorAt i s q

lemma cut_same_landing {i : String} {s : ScannerState} (h : CutCursor i s) :
    ∃ q, CursorAt i s q ∧ skipSep q = skipSep (surf i s) := by
  rcases h with h | ⟨q,hb,h⟩
  · exact ⟨_, h,rfl⟩
  · exact ⟨q,h,borrowed_skip hb⟩

def q : SurfPos := ⟨[' ','#',' ','c','\n',']'],2⟩

lemma actual_blank : BorrowedBlank input s₂ q := by
  refine ⟨' ',.inl rfl,?_,?_,?_,?_⟩
  · native_decide
  · have hc : (surfAt input (s₂.offset - 1) (s₂.col - 1)).chars = q.chars := by native_decide
    have hk : (surfAt input (s₂.offset - 1) (s₂.col - 1)).col = q.col := by native_decide
    cases h : surfAt input (s₂.offset - 1) (s₂.col - 1) with
    | mk cs k => simp [h,q] at hc hk; subst cs; subst k; rfl
  · native_decide
  · native_decide

lemma actual_repaired : CursorAt input s₂ q := by
  have hf : s₂.flowLevel ≠ 0 := by native_decide
  have hn : (levelsOf s₂).isEmpty = true := by native_decide
  have hl : levelsOf s₂ = [] := List.isEmpty_iff.mp hn
  have hstack : s₂.flowStack.toList.reverse = [true] := by native_decide
  have hv : (realToks s₂).head?.map (·.val) = some (.scalar "a" .plain) := by native_decide
  refine ⟨⟨[],1⟩,[],?_,rfl⟩
  unfold L4YAML.Tests.Guards.OwedStatement.Head
  rw [if_neg hf]
  unfold FlowHead
  rw [hn,hstack]
  have hh : (FlowEntry 0 .flowIn input s₂ true).1 q q [] := by
    unfold FlowEntry
    rw [hv]
    exact .left _ _ _ ⟨rfl,rfl⟩
  have ht : FlowTail 0 .flowIn true q ⟨[],1⟩ [] :=
    .mk _ ⟨[']'],0⟩ _ [] [] ⟨.some _ _ comment_sep,rfl⟩
      (.left _ _ _ ⟨.mk _ _,rfl⟩)
  have hi : FlowInner 0 .flowIn input s₂ [true] q ⟨[],1⟩ [] :=
    .mk _ _ _ [] [] (.left _ _ _ (.mk _ _ _ [] [] hh ht)) ⟨rfl,rfl⟩
  have hh' : TSeq (FlowInner 0 .flowIn input s₂ [true])
      (fun a b e => e = [] ∧ (SSLComments a b ∨ (b = a ∧ (a.chars = [] ∨ a.col = 0)))) q ⟨[],1⟩ [] :=
    .mk _ _ _ [] [] hi ⟨rfl,.inr ⟨rfl,.inl rfl⟩⟩
  rw [hl]
  exact .mk _ _ _ [] [] (.left _ _ _ hh') (.mk _ _ _ [] [] ⟨rfl,rfl⟩ (.mk _ _ _ [] [] (.nil _) (.nil _)))

lemma strict_cut : CutCursor input s₂ ∧ ¬ Cursor input s₂ :=
  ⟨.inr ⟨q,actual_blank,actual_repaired⟩,no_cursor⟩

#print axioms borrowed_skip
#print axioms strict_cut
end L4YAML.Tests.Guards.OwedSeparatorCut
