import ReturnLearnedStop
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (QuietAt)
open L4YAML.Tests.Guards.ReturnLearnedStop
namespace L4YAML.Tests.Guards.ReturnCutWitness

def input := "ab"
def q : SurfPos := ⟨['a','b'],0⟩
def m : SurfPos := ⟨['b'],1⟩
def z : SurfPos := ⟨[],2⟩
lemma span_free {s s' : SurfPos} (h1 : s.chars.count '-' = 0) (h2 : s.chars.count '.' = 0) :
    SForbiddenFree s s' := by
  intro pre post h _ _ hf
  rw [h] at h1 h2
  cases hf <;> simp [List.count_append] at h1 h2

lemma whole : SNsPlain 0 .flowOut q z :=
  .mk 0 .flowOut _ _ _ (.mk .flowOut _ _ _
    (.nonIndicator .flowOut 'a' ['b'] 0 (by unfold isNsPlainSafe isNsChar; decide) (by decide))
    (.cons _ _ _ (.mk .flowOut _ _ _ (.nil _) (.safe .flowOut 'b' [] 1
      (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide))) (.nil _))) (.nil _)
lemma left : SNsPlain 0 .flowOut q m :=
  .mk 0 .flowOut _ _ _ (.mk .flowOut _ _ _
    (.nonIndicator .flowOut 'a' ['b'] 0 (by unfold isNsPlainSafe isNsChar; decide) (by decide))
    (.nil _)) (.nil _)
lemma right : SNsPlain 0 .flowOut m z :=
  .mk 0 .flowOut _ _ _ (.mk .flowOut _ _ _
    (.nonIndicator .flowOut 'b' [] 1 (by unfold isNsPlainSafe isNsChar; decide) (by decide))
    (.nil _)) (.nil _)
lemma block_root : TBlockNode 0 .blockIn ⟨input.toList,0⟩ ⟨[],2⟩ [] := by
  apply TBlockNode.flowInBlock 0 .blockIn _ q z _ []
  · exact .inline _ _ _ (.startOfLine _)
  · unfold TopTabOk; simp; decide
  · exact .content _ _ _ _ _ (.plain _ _ _ _ whole)
  · exact .withComment _ _ _ (.noSep _ _ (.eof 2)) (.nil _)
lemma exact_trace : TraceOf input [] := by
  refine ⟨2,?_⟩
  let cs := input.toList
  simpa using TLYamlStream.single ⟨cs,0⟩ ⟨cs,0⟩ ⟨[],2⟩ ⟨[],2⟩ [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ block_root (span_free (by decide) (by decide))))) (.nil _)

lemma exact_member : ExactSurfaceLanguage input ∧ TraceWellFormed input := by
  refine ⟨⟨[],exact_trace⟩,?_⟩
  intro ev h
  have he := traceOf_det h exact_trace
  subst ev
  trivial
lemma atomic {s t : SurfPos} {r : Role} (hg : SNsPlain 0 .flowOut s t) :
    Tape s t [] [] r .yaml [false] [false] [] [] 0 true :=
  .atom (.neutral (stack:=[]) (before:=r) (act:=.plain)
    (.plain hg rfl (by intro h; cases h)) (Or.inl rfl) rfl)

lemma ambiguity : RefusalLocal.Member input ∧
    Tape q z [] [] .mid .yaml [false] [false] [] [] 0 true ∧
    Tape q m [] [] .mid .yaml [false] [false] [] [] 0 true ∧
    Tape m z [] [] .yaml .yaml [false] [false] [] [] 0 true ∧
    skipSep m ≠ skipSep z ∧ More "" m ∧ ¬More "" z := by
  refine ⟨exact_member,atomic whole,atomic left,atomic right,?_,?_,?_⟩
  · simp [m,z,skipSep,skip]
  · exact .inl ⟨_,.safe .flowOut 'b' [] 1 (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide)⟩
  · rintro (⟨_,hg⟩|⟨_,hh⟩)
    · unfold z at hg; cases hg
    · cases hh

lemma native {s : ScannerState} (hc : ScannerSurfCorr s q) (hf : s.inFlow=false)
    (hi : s.currentIndent < 0) : ∃ t, scanPlainScalar s=.ok t ∧ ScannerSurfCorr t z := by
  obtain ⟨t,_,ht,ht',_⟩ := ReturnOutside.outside_scalar s hf hc whole (.nil _) false
    (by simp) (.inl (by trivial)) (by omega) (span_free (by decide) (by decide))
  exact ⟨t,ht,ht'⟩
#print axioms ambiguity
#print axioms native
end L4YAML.Tests.Guards.ReturnCutWitness
