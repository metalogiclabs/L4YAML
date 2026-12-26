import ReturnGrammar
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.ReturnOwnerPair

def root := "  x\n- []"
def seq := "- x\n- []"
def start : SurfPos := ⟨['x','\n','-',' ','[',']'],2⟩
def afterX : SurfPos := ⟨['\n','-',' ','[',']'],3⟩
def sibling : SurfPos := ⟨['-',' ','[',']'],0⟩
def finish : SurfPos := ⟨[],4⟩

lemma member_of {i : String} (h1 : i.toList.count '-' < 3) (h2 : i.toList.count '.' < 3)
    (h : TBlockNode 0 .blockIn ⟨i.toList,0⟩ finish []) : Member i := by
  have free : SForbiddenFree ⟨i.toList,0⟩ finish := by
    intro pre post he _ _ hf
    change i.toList = pre ++ post at he
    rw [he] at h1 h2
    cases hf <;> simp [List.count_append] at h1 h2 <;> omega
  have tr : TraceOf i [] := by
    refine ⟨4,?_⟩
    simpa [finish] using TLYamlStream.single ⟨i.toList,0⟩ ⟨i.toList,0⟩ finish finish [] []
      (.comments _ _ (.nil _)) (.some _ _ _ (.bare _ _ _ (.mk _ _ _ h free))) (.nil _)
  refine ⟨⟨[],tr⟩,?_⟩
  intro ev h
  have he := traceOf_det h tr
  subst ev
  trivial

lemma first : SNsPlainOneLine .flowOut start afterX :=
  .mk _ _ _ _ (.nonIndicator .flowOut 'x' ['\n','-',' ','[',']'] 2
    (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)

lemma continuation : SSNsPlainNextLine 0 .flowOut afterX finish := by
  refine .mk 0 .flowOut afterX afterX sibling sibling sibling ⟨[' ','[',']'],1⟩ finish
    (.nil _) (.lf _ _) (.nil _) (.mk 0 _ _ _ (.zero _) (.none _))
    (.safe .flowOut '-' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide)) ?_
  refine .cons _ ⟨[']'],3⟩ _ (.mk _ _ ⟨['[',']'],2⟩ _
    (.cons _ _ _ (.space _ _) (.nil _)) (.safe .flowOut '[' _ _
      (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide))) ?_
  exact .cons _ finish _ (.mk _ _ _ _ (.nil _) (.safe .flowOut ']' _ _
    (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide))) (.nil _)

lemma root_valid : Member root := by
  apply member_of (by decide) (by decide)
  apply TBlockNode.flowInBlock 0 .blockIn _ start finish _ []
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.cons _ _ _ (.space _ _) (.nil _))))
  · unfold TopTabOk; simp; decide
  · exact .content _ _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ first (.cons _ _ _ continuation (.nil _))))
  · exact .withComment _ _ _ (.noSep _ _ (.eof 4)) (.nil _)

lemma gap (xs : List Char) : GNot SNsChar ⟨' '::xs,1⟩ := by
  intro t h
  cases h with
  | mk => rename_i hs; exact hs.2.1 (by decide)

lemma seq_valid : Member seq := by
  apply member_of (by decide) (by decide)
  let a : SurfPos := ⟨seq.toList,0⟩
  let b : SurfPos := ⟨' '::start.chars,1⟩
  let d : SurfPos := ⟨[' ','[',']'],1⟩
  refine .blockSeq 0 .blockIn 0 a a a _ [] [] (.none _) (.startOfLine _ _ (.nil _)) ?_
  refine .cons 0 a a b sibling finish [] [] (.zero _) (.mk _ _) (gap _) (.node _ _ _ _ _ ?_) ?_
  · apply TBlockNode.flowInBlock 1 .blockIn _ start afterX _ []
    · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
    · unfold TopTabOk; simp
    · exact .content _ _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ first (.nil _)))
    · exact .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
  · refine .single 0 sibling sibling d d finish [] (.zero _) (.mk _ _) (gap _) (.node _ _ _ _ _ ?_)
    apply TBlockNode.flowInBlock 1 .blockIn _ ⟨['[',']'],2⟩ finish _ []
    · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
    · unfold TopTabOk; simp
    · exact .content _ _ _ _ _ (.flowSeq _ _ _ _ _ (.empty _ _ _ _ _ _ (.mk _ _) (.none _) (.mk _ _)))
    · exact .withComment _ _ _ (.noSep _ _ (.eof 4)) (.nil _)

def observation (i : String) (k : Nat) : Option (List Char × Nat × Nat × Int × Nat) := do
  let mut s := scanSeed i
  for _ in [:k] do
    let .ok (some t) := scanNextToken s | none
    s := t
  let .ok (some (p,_)) := scanNextToken_preprocess s | none
  let .ok (some t) := scanNextToken s | none
  return (i.toList.drop p.offset,p.col,p.flowLevel,p.currentIndent,t.offset-p.offset)

set_option maxHeartbeats 4000000 in
lemma distinction :
    observation root 0 = some (start.chars,2,0,-1,6) ∧
    observation seq 1 = some (start.chars,2,0,0,1) := by decide +kernel
#print axioms root_valid
#print axioms seq_valid
#print axioms distinction

/- No deterministic selector with just these three observables can
   predict the consumed span even on the original language. -/
lemma insufficient : ¬ ∃ f : List Char → Nat → Nat → Nat,
    ∀ i, Member i → ∀ k cs col depth owner width,
      observation i k = some (cs,col,depth,owner,width) → f cs col depth = width := by
  rintro ⟨f,h⟩
  have h1 := h root root_valid 0 _ _ _ _ _ distinction.1
  have h2 := h seq seq_valid 1 _ _ _ _ _ distinction.2
  omega

/- One bit separates this pair. No universal sufficiency claim. -/
lemma separated :
    ∃ f : Bool → Nat, ∀ i k, (i=root ∧ k=0) ∨ (i=seq ∧ k=1) →
    ∀ cs col depth owner width, observation i k = some (cs,col,depth,owner,width) →
      f (decide (owner<0)) = width := by
  refine ⟨fun b => if b then 6 else 1,?_⟩
  rintro i k (⟨rfl,rfl⟩|⟨rfl,rfl⟩) cs col depth owner width ho
  · rw [distinction.1] at ho; cases ho; rfl
  · rw [distinction.2] at ho; cases ho; rfl

def result (i : String) : Option Nat :=
  match scan i with
  | .error e => some e.ctorIdx
  | .ok _ => none

/- Remove the same final byte. This is a scanner control only. -/
set_option maxHeartbeats 4000000 in
lemma truncation : result "  x\n- ["=none ∧ result "- x\n- ["=some 33 := by decide +kernel
#print axioms insufficient
#print axioms separated
#print axioms truncation
end L4YAML.Tests.Guards.ReturnOwnerPair
