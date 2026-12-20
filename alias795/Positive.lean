import L4YAML.Proofs.Serialization.TraceOf.Document
import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents
namespace L4YAML.FlowValueReplay
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
abbrev p0 : SurfPos := ⟨"?\n:*a :".toList, 0⟩
abbrev p1 : SurfPos := ⟨"\n:*a :".toList, 1⟩
abbrev p2 : SurfPos := ⟨":*a :".toList, 0⟩
abbrev p3 : SurfPos := ⟨"*a :".toList, 1⟩
abbrev p4 : SurfPos := ⟨['a',' ',':'], 2⟩
abbrev p5 : SurfPos := ⟨[' ',':'], 3⟩
abbrev p6 : SurfPos := ⟨[':'], 4⟩
abbrev p7 : SurfPos := ⟨[], 5⟩
lemma free : SForbiddenFree p0 p7 := by
  intro pre post h _ _ hf
  have h1 : p0.chars.count '-' = 0 := by decide
  have h2 : p0.chars.count '.' = 0 := by decide
  rw [h] at h1 h2
  cases hf <;> simp [List.count_append] at h1 h2
-- The second entry is an implicit plain key, including the leading colon.
lemma plain : SNsPlainOneLine .blockKey p2 p5 :=
  .mk _ p2 p3 p5 (.colonSafe _ '*' _ 0 (by unfold isNsPlainSafe isNsChar; decide))
    (.cons p3 p4 p5 (.mk _ _ _ _ (.nil _) (.safe _ '*' _ 1 (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide)))
    (.cons p4 p5 p5 (.mk _ _ _ _ (.nil _) (.safe _ 'a' _ 2 (by unfold isNsPlainSafe isNsChar; decide) (by decide) (by decide))) (.nil _)))
lemma positive : TraceOf "?\n:*a :" [] :=
  ⟨5, .single p0 p0 p7 p7 [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.blockMap 0 .blockIn 0 p0 p0 p0 p7 [] [] (.none _) (.startOfLine _ _ (.nil _))
        (.cons 0 p0 p0 p2 p7 [] [] (.zero _)
          (.explicitEmpty 0 p0 p1 p2 [] (.mk _ 0) (by decide)
            (.empty _ _ _ _ (.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ 1))) (.nil _))))
          (by intro s h; cases h; decide)
          (.single 0 p2 p2 p7 [] (.zero _) (.implicitKeyEmpty 0 p2 p6 p7 p7 []
            (.yamlKey p2 p5 p6 plain (.some _ _ (.whites _ _ (.mk _ _ _ (.space _ 3) (.nil _))))) (.mk _ 4)
            (.withComment _ _ _ (.noSep _ _ (.eof 5)) (.nil _))))))
      free))) (.nil _)⟩
-- Every nonblank continuation is excluded, for every column and suffix.
lemma nonblank (c : Char) (cs : List Char) (n : Nat) (hc : isBlankBool c = false) :
    ¬ BlockExplicitValueAt ⟨c :: cs,n⟩ := fun h => Bool.noConfusion (hc.symm.trans h.2)
#print axioms positive
#print axioms nonblank

-- A local refinement is admissible exactly when it retains the old restriction
-- and requires scanner separation. In the implication order this guard is weakest.
lemma admissible_iff (P : SurfPos → Prop) :
    ((∀ s, P s → NoTabAt s) ∧
      (∀ s, P s → s.chars.head?.all isBlankBool = true)) ↔
    (∀ s, P s → BlockExplicitValueAt s) :=
  ⟨fun ⟨ht,hb⟩ s h => ⟨ht s h,hb s h⟩,
   fun hp => ⟨fun s h => (hp s h).1, fun s h => (hp s h).2⟩⟩

-- Reconstruct this constructor with the very same endpoints and event lists.
-- Subderivations are premises in the refined grammar.
lemma preserve_entry {n : Nat} {s a b c d t : SurfPos} {u v : List Event}
    (hq : GLit '?' s a) (hg : BlockQuestionAt a)
    (hk : TBlockIndented n .blockOut a b u) (hi : SIndent n b c)
    (hc : GLit ':' c d) (ht : NoTabAt d)
    (hb : d.chars.head?.all isBlankBool = true)
    (hv : TBlockIndented n .blockOut d t v) :
    TBlockMapEntry n s t (u ++ v) :=
  .explicit _ _ _ _ _ _ _ _ _ hq hg hk hi hc ⟨ht,hb⟩ hv
#print axioms admissible_iff
#print axioms preserve_entry
end L4YAML.FlowValueReplay
