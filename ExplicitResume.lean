import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

open L4YAML.Proofs.IndentStackCover
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge

namespace ExplicitResume
variable {P : SurfPos → List Event → Prop} {n : Nat} {ks : List FrameLevel}
  {start a b stop : SurfPos} {ev key : List Event}

/-- Retain both legal continuations until the value is known. -/
def Pending (P : SurfPos → List Event → Prop) (n : Nat) (ks : List FrameLevel)
    (s : SurfPos) (es : List Event) : Prop :=
  TResumeFrames P (FrameLevel.map n :: ks) s es ∧
  ∀ {i v z vs}, SIndent n s i → GLit ':' i v → BlockExplicitValueAt v →
    TBlockIndented n .blockOut v z vs →
    TResumeFrames P (FrameLevel.map n :: ks) z (es ++ vs)

lemma retain
    (next : ∀ {z es}, TBlockMapEntry n a z es →
      TResumeFrames P (FrameLevel.map n :: ks) z (ev ++ es))
    (q : GLit '?' a b) (sep : BlockQuestionAt b)
    (k : TBlockIndented n .blockOut b stop key) :
    Pending P n ks stop (ev ++ key) := by
  refine ⟨next (.explicitEmpty _ _ _ _ _ q sep k), ?_⟩
  intro i v z vs ind colon ok val
  rw [List.append_assoc]
  exact next (.explicit _ _ _ _ _ _ _ _ _ q sep k ind colon ok val)

lemma first
    (route : ∀ z es, TBlockMapEntries n start z es → TResumeFrames P ks z (ev ++ es))
    (ind : SIndent n start a) (q : GLit '?' a b) (sep : BlockQuestionAt b)
    (k : TBlockIndented n .blockOut b stop key) :
    Pending P n ks stop (ev ++ key) :=
  retain (fun h => TResumeFrames.mapOpen route ind h) q sep k

lemma later
    (resume : TResumeFrames P (FrameLevel.map n :: ks) start ev)
    (ind : SIndent n start a) (q : GLit '?' a b) (sep : BlockQuestionAt b)
    (k : TBlockIndented n .blockOut b stop key) :
    Pending P n ks stop (ev ++ key) := by
  have ok : LaterColonOk a := by cases q; simp [LaterColonOk, List.take]
  exact retain (fun h => TResumeFrames.mapNext resume ind ok h) q sep k

#print axioms first
#print axioms later

/-- The extra continuation only needs the compact forms of [185]. -/
def Compact (P : SurfPos → List Event → Prop) (n : Nat) (ks : List FrameLevel)
    (s : SurfPos) (es : List Event) : Prop :=
  ∀ {i v m u z vs}, SIndent n s i → GLit ':' i v → BlockExplicitValueAt v →
    SIndent m v u → (TCompactSeq (n+1+m) u z vs ∨ TCompactMap (n+1+m) u z vs) →
    TResumeFrames P (FrameLevel.map n :: ks) z (es ++ vs)

lemma exactResidual :
    Pending P n ks stop ev ↔
      TResumeFrames P (FrameLevel.map n :: ks) stop ev ∧ Compact P n ks stop ev := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i v m u z vs ind colon ok hi value
    apply h.2 ind colon ok
    cases value with
    | inl seq => exact .compactSeq _ _ _ _ _ _ _ hi seq
    | inr map => exact .compactMap _ _ _ _ _ _ _ hi map
  · rintro ⟨ordinary, compact⟩
    refine ⟨ordinary, ?_⟩
    intro i v z vs ind colon ok value
    have laterOk : LaterColonOk i := by
      cases colon with
      | mk cs col =>
        cases cs with
        | nil => simp [LaterColonOk]
        | cons c rest =>
          have noTab : some c ≠ some '\t' := ok.1
          simp [LaterColonOk, List.take, show c ≠ '\t' from fun e => noTab (congrArg some e)]
    cases value with
    | compactSeq _ _ _ _ _ _ _ hi seq => exact compact ind colon ok hi (.inl seq)
    | compactMap _ _ _ _ _ _ _ hi map => exact compact ind colon ok hi (.inr map)
    | node _ _ _ _ _ node =>
      exact TResumeFrames.mapNext ordinary ind laterOk (.emptyKeyNode _ _ _ _ _ colon node)
    | empty _ _ _ _ ws =>
      exact TResumeFrames.mapNext ordinary ind laterOk (.emptyKeyEmpty _ _ _ _ colon ws)

#print axioms exactResidual
end ExplicitResume
