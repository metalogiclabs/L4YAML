import Tests.Guards.Proofs.RootBlockIndent
import L4YAML.Parser.Composition
-- #627 snapshot 83f858eb49206649ba29d48c67d2ea4de7e7faf4. Target #674 at 1635610d85924a5c658969dd933a37f22f268424.

/- Comparison snapshot from #656 at a41852435f28b46e4e1f4f378219f56a59ff0d1a.
The unchanged flow, leaf and directive types are shared. Only the recursive
block and document constructors that can reach a changed premise are copied. -/
namespace L4YAML.Proofs.Serialization.TraceOf.Comparison
open L4YAML L4YAML.Surface L4YAML.CharPredicates RootTab
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option maxHeartbeats 2000000

def BlockScalarEnd656 (P : SurfPos → SurfPos → Prop) (s s' : SurfPos) : Prop :=
  ∃ p, P s p ∧ L4YAML.Surface.SSLComments p s' ∧ BlockScalarStopAt p

mutual

  /-- Event-annotated `SBlockNode`. -/
  inductive TBlockNode656 : Nat → YamlContext → SurfPos → SurfPos → List Event → Prop where
    | blockLiteral (n : Nat) (c : YamlContext) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        SSeparate n c s s₁ →
        (TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c)))) s₁ s₂ ev1 →
        TopTabOk n s s₂ →
        SCLLiteral n s₂ s' →
        BlockScalarEnd656 (SCLLiteral n) s₂ s' →
        TBlockNode656 n c s s' (ev1)
    | blockFolded (n : Nat) (c : YamlContext) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        SSeparate n c s s₁ →
        (TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c)))) s₁ s₂ ev1 →
        TopTabOk n s s₂ →
        SCLFolded n s₂ s' →
        BlockScalarEnd656 (SCLFolded n) s₂ s' →
        TBlockNode656 n c s s' (ev1)
    | blockSeq (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        (TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c))) s s₁ ev1 →
        SSLComments s₁ s₂ →
        TBlockSeqEntries656 (seqSpaces n c + m) s₂ s' ev2 →
        TBlockNode656 n c s s' (ev1 ++ ev2)
    | blockMap (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        (TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c))) s s₁ ev1 →
        SSLComments s₁ s₂ →
        TBlockMapEntries656 (n + m) s₂ s' ev2 →
        TBlockNode656 n c s s' (ev1 ++ ev2)
    | flowInBlock (n : Nat) (c : YamlContext) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        SSeparate n .flowOut s s₁ →
        TopTabOk n s s₁ →
        TFlowNode n .flowOut s₁ s₂ ev1 →
        SSLComments s₂ s' →
        TBlockNode656 n c s s' (ev1)
    | emptyNode (n : Nat) (c : YamlContext) (s s' : SurfPos) :
        SSLComments s s' →
        TBlockNode656 n c s s' ([])

  /-- Event-annotated `SBlockIndented`. -/
  inductive TBlockIndented656 : Nat → YamlContext → SurfPos → SurfPos → List Event → Prop where
    | compactSeq (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        SIndent m s s₁ →
        TCompactSeq656 (n + 1 + m) s₁ s' ev1 →
        TBlockIndented656 n c s s' (ev1)
    | compactMap (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        SIndent m s s₁ →
        TCompactMap656 (n + 1 + m) s₁ s' ev1 →
        TBlockIndented656 n c s s' (ev1)
    | node (n : Nat) (c : YamlContext) (s s' : SurfPos) (ev1 : List Event) :
        TBlockNode656 (n + 1) c s s' ev1 →
        TBlockIndented656 n c s s' (ev1)
    | empty (n : Nat) (c : YamlContext) (s s' : SurfPos) :
        SSLComments s s' →
        TBlockIndented656 n c s s' ([])

  /-- Event-annotated `SBlockSeqEntries`. -/
  inductive TBlockSeqEntries656 : Nat → SurfPos → SurfPos → List Event → Prop where
    | single (n : Nat) (s s₁ s₂ s₃ s' : SurfPos) (ev1 : List Event) :
        SIndent n s s₁ →
        GLit '-' s₁ s₂ →
        GNot SNsChar s₂ →
        TBlockIndented656 n .blockIn s₂ s' ev1 →
        TBlockSeqEntries656 n s s' (ev1)
    | cons (n : Nat) (s s₁ s₂ s₃ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        GLit '-' s₁ s₂ →
        GNot SNsChar s₂ →
        TBlockIndented656 n .blockIn s₂ s₃ ev1 →
        TBlockSeqEntries656 n s₃ s' ev2 →
        TBlockSeqEntries656 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SBlockMapEntry`. -/
  inductive TBlockMapEntry656 : Nat → SurfPos → SurfPos → List Event → Prop where
    | explicit (n : Nat) (s s₁ s₂ s₃ s₄ s' : SurfPos) (ev1 ev2 : List Event) :
        GLit '?' s s₁ →
        BlockQuestionAt s₁ →
        TBlockIndented656 n .blockOut s₁ s₂ ev1 →
        SIndent n s₂ s₃ →
        GLit ':' s₃ s₄ →
        BlockExplicitValueAt s₄ →
        TBlockIndented656 n .blockOut s₄ s' ev2 →
        TBlockMapEntry656 n s s' (ev1 ++ ev2)
    | explicitEmpty (n : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        GLit '?' s s₁ →
        BlockQuestionAt s₁ →
        TBlockIndented656 n .blockOut s₁ s' ev1 →
        TBlockMapEntry656 n s s' (ev1)
    | implicitKeyNode (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        TImplicitKey s s₁ ev1 →
        GLit ':' s₁ s₂ →
        TBlockNode656 (n + 1) .blockOut s₂ s' ev2 →
        TBlockMapEntry656 n s s' (ev1 ++ ev2)
    | implicitKeyEmpty (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        TImplicitKey s s₁ ev1 →
        GLit ':' s₁ s₂ →
        SSLComments s₂ s' →
        TBlockMapEntry656 n s s' (ev1)
    | emptyKeyNode (n : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        GLit ':' s s₁ →
        TBlockNode656 (n + 1) .blockOut s₁ s' ev1 →
        TBlockMapEntry656 n s s' (ev1)
    | emptyKeyEmpty (n : Nat) (s s₁ s' : SurfPos) :
        GLit ':' s s₁ →
        SSLComments s₁ s' →
        TBlockMapEntry656 n s s' ([])

  /-- Event-annotated `SBlockMapEntries`. -/
  inductive TBlockMapEntries656 : Nat → SurfPos → SurfPos → List Event → Prop where
    | single (n : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        SIndent n s s₁ →
        TBlockMapEntry656 n s₁ s' ev1 →
        TBlockMapEntries656 n s s' (ev1)
    | cons (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        TBlockMapEntry656 n s₁ s₂ ev1 →
        LaterColonAt n s₂ →
        TBlockMapEntries656 n s₂ s' ev2 →
        TBlockMapEntries656 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactSeq`. -/
  inductive TCompactSeq656 : Nat → SurfPos → SurfPos → List Event → Prop where
    | mk (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        GLit '-' s s₁ →
        GNot SNsChar s₁ →
        TBlockIndented656 n .blockIn s₁ s₂ ev1 →
        TCompactSeqTail656 n s₂ s' ev2 →
        TCompactSeq656 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactSeqTail`. -/
  inductive TCompactSeqTail656 : Nat → SurfPos → SurfPos → List Event → Prop where
    | nil (n : Nat) (s : SurfPos) :
        TCompactSeqTail656 n s s ([])
    | cons (n : Nat) (s s₁ s₂ s₃ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        GLit '-' s₁ s₂ →
        GNot SNsChar s₂ →
        TBlockIndented656 n .blockIn s₂ s₃ ev1 →
        TCompactSeqTail656 n s₃ s' ev2 →
        TCompactSeqTail656 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactMap`. -/
  inductive TCompactMap656 : Nat → SurfPos → SurfPos → List Event → Prop where
    | mk (n : Nat) (s s₁ s' : SurfPos) (ev1 ev2 : List Event) :
        TBlockMapEntry656 n s s₁ ev1 →
        TCompactMapTail656 n s₁ s' ev2 →
        TCompactMap656 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactMapTail`. -/
  inductive TCompactMapTail656 : Nat → SurfPos → SurfPos → List Event → Prop where
    | nil (n : Nat) (s : SurfPos) :
        TCompactMapTail656 n s s ([])
    | cons (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        LaterColonOk s₁ →
        TBlockMapEntry656 n s₁ s₂ ev1 →
        TCompactMapTail656 n s₂ s' ev2 →
        TCompactMapTail656 n s s' (ev1 ++ ev2)

end

inductive TLBareDocument656 : TRel where
  | mk (s s' : SurfPos) (ev : List Event) :
      TBlockNode656 0 .blockIn s s' ev →
      SForbiddenFree s s' →
      TLBareDocument656 s s' ev

/-- The part of `[208] l-explicit-document` after `---`. -/
def TLExplicitBody656 : TRel :=
  TAlt TLBareDocument656 (TSeq (Lift SENode) (Lift SSLComments))

/-- Annotated `[208] l-explicit-document`: `---` opens the document. -/
inductive TLExplicitDocument656 : TRel where
  | withContent (s s₁ s' : SurfPos) (ev : List Event) :
      SCDirectivesEnd s s₁ →
      TLExplicitBody656 s₁ s' ev →
      TLExplicitDocument656 s s' (.beginDocument :: ev)

/-- Annotated `[209] l-directive-document`: the directives' declarations are
emitted after the `beginDocument` of the document they belong to; the run holds at most one `%YAML`
(item 675; the surface twin `SLDirectiveDocument` keeps `GPlus SLDirective`). -/
inductive TLDirectiveDocument656 : TRel where
  | mk (s s₁ s₂ s' : SurfPos) (evDirs ev : List Event) :
      TLDirectiveRun s s₁ evDirs →
      SCDirectivesEnd s₁ s₂ →
      TLExplicitBody656 s₂ s' ev →
      TLDirectiveDocument656 s s' (.beginDocument :: evDirs ++ ev)

/-- Annotated `[210] l-any-document`. -/
inductive TLAnyDocument656 : TRel where
  | directive (s s' : SurfPos) (ev : List Event) : TLDirectiveDocument656 s s' ev → TLAnyDocument656 s s' ev
  | explicit (s s' : SurfPos) (ev : List Event) : TLExplicitDocument656 s s' ev → TLAnyDocument656 s s' ev
  | bare (s s' : SurfPos) (ev : List Event) : TLBareDocument656 s s' ev → TLAnyDocument656 s s' ev

inductive TLYamlStream656 : TRel where
  | single (s s₁ s₂ s' : SurfPos) (e₁ e₂ : List Event) :
      SLDocumentPrefix s s₁ →
      TOpt TLAnyDocument656 s₁ s₂ e₁ →
      TStar TLDocumentSuffix s₂ s' e₂ →
      TLYamlStream656 s s' (e₁ ++ e₂)
  | suffixContinue (s s₁ s₂ s₃ s₄ s' : SurfPos) (e₀ e₁ e₂ e₃ : List Event) :
      TLYamlStream656 s s₁ e₀ →
      TPlus TLDocumentSuffix s₁ s₂ e₁ →
      GStar SLComment s₂ s₃ →
      TOpt TLAnyDocument656 s₃ s₄ e₂ →
      TStar TLDocumentSuffix s₄ s' e₃ →
      TLYamlStream656 s s' (e₀ ++ e₁ ++ e₂ ++ e₃)
  | implicitContinue (s s₁ s₂ s₃ s' : SurfPos) (e₀ e₁ e₂ : List Event) :
      TLYamlStream656 s s₁ e₀ →
      GStar SLComment s₁ s₂ →
      TOpt TLExplicitDocument656 s₂ s₃ e₁ →
      TStar TLDocumentSuffix s₃ s' e₂ →
      TLYamlStream656 s s' (e₀ ++ e₁ ++ e₂)


def Trace656 (input : String) (ev : List Event) : Prop :=
  RootBlockIndent input ∧ ∃ col, TLYamlStream656 ⟨input.toList, 0⟩ ⟨[], col⟩ ev

lemma forgetStop {P : SurfPos → SurfPos → Prop} {n s t} (h : BlockScalarEnd P n s t) :
    BlockScalarEnd656 P s t := by
  obtain ⟨p, he, hp, hc⟩ := h
  refine ⟨p, hp, hc, ?_⟩
  unfold blockScalarStop at he
  split at he
  · cases he
  · simp only [Option.bind_eq_some_iff] at he
    obtain ⟨_, _, h⟩ := he
    split at h
    · cases h; assumption
    · cases h

lemma lower {n c s t e} (h : TBlockNode n c s t e) : TBlockNode656 n c s t e := by
  apply TBlockNode.rec
    (motive_1 := fun n c s t e _ => TBlockNode656 n c s t e)
    (motive_2 := fun n c s t e _ => TBlockIndented656 n c s t e)
    (motive_3 := fun n s t e _ => TBlockSeqEntries656 n s t e)
    (motive_4 := fun n s t e _ => TBlockMapEntry656 n s t e)
    (motive_5 := fun n s t e _ => TBlockMapEntries656 n s t e)
    (motive_6 := fun n s t e _ => TCompactSeq656 n s t e)
    (motive_7 := fun n s t e _ => TCompactSeqTail656 n s t e)
    (motive_8 := fun n s t e _ => TCompactMap656 n s t e)
    (motive_9 := fun n s t e _ => TCompactMapTail656 n s t e)
    (motive_10 := fun s t e _ => True)
    (motive_11 := fun n c s t e _ => True)
    (motive_12 := fun n c s t e _ => True)
    (motive_13 := fun n c s t e _ => True)
    (motive_14 := fun n c s t e _ => True)
    (motive_15 := fun n c s t e _ => True)
    (motive_16 := fun n c s t e _ => True)
    (motive_17 := fun n c s t e _ => True)
    (motive_18 := fun n c s t e _ => True)
    (motive_19 := fun n c s t e _ => True)
    (motive_20 := fun n c s t e _ => True)
  all_goals try assumption
  · intro n c s s₁ s₂ s' ev1 h0 h1 h2 h3 h4
    exact TBlockNode656.blockLiteral n c s s₁ s₂ s' ev1 h0 h1 h2 h3 (forgetStop h4)
  · intro n c s s₁ s₂ s' ev1 h0 h1 h2 h3 h4
    exact TBlockNode656.blockFolded n c s s₁ s₂ s' ev1 h0 h1 h2 h3 (forgetStop h4)
  · intro n c m s s₁ s₂ s' ev1 ev2 h0 h1 h2 ih2
    exact TBlockNode656.blockSeq n c m s s₁ s₂ s' ev1 ev2 h0 h1 ih2
  · intro n c m s s₁ s₂ s' ev1 ev2 h0 h1 h2 ih2
    exact TBlockNode656.blockMap n c m s s₁ s₂ s' ev1 ev2 h0 h1 ih2
  · intro n c s s₁ s₂ s' ev1 h0 h1 h2 h3 ih2
    exact TBlockNode656.flowInBlock n c s s₁ s₂ s' ev1 h0 h1 h2 h3
  · intro n c s s' h0
    exact TBlockNode656.emptyNode n c s s' h0
  · intro n c m s s₁ s' ev1 h0 h1 ih1
    exact TBlockIndented656.compactSeq n c m s s₁ s' ev1 h0 ih1
  · intro n c m s s₁ s' ev1 h0 h1 ih1
    exact TBlockIndented656.compactMap n c m s s₁ s' ev1 h0 ih1
  · intro n c s s' ev1 h0 ih0
    exact TBlockIndented656.node n c s s' ev1 ih0
  · intro n c s s' h0
    exact TBlockIndented656.empty n c s s' h0
  · intro n s s₁ s₂ s₃ s' ev1 h0 h1 h2 h3 ih3
    exact TBlockSeqEntries656.single n s s₁ s₂ s₃ s' ev1 h0 h1 h2 ih3
  · intro n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 h3 h4 ih3 ih4
    exact TBlockSeqEntries656.cons n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 ih3 ih4
  · intro n s s₁ s₂ s₃ s₄ s' ev1 ev2 h0 h1 h2 h3 h4 h5 h6 ih2 ih6
    exact TBlockMapEntry656.explicit n s s₁ s₂ s₃ s₄ s' ev1 ev2 h0 h1 ih2 h3 h4 h5 ih6
  · intro n s s₁ s' ev1 h0 h1 h2 ih2
    exact TBlockMapEntry656.explicitEmpty n s s₁ s' ev1 h0 h1 ih2
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 ih0 ih2
    exact TBlockMapEntry656.implicitKeyNode n s s₁ s₂ s' ev1 ev2 h0 h1 ih2
  · intro n s s₁ s₂ s' ev1 h0 h1 h2 ih0
    exact TBlockMapEntry656.implicitKeyEmpty n s s₁ s₂ s' ev1 h0 h1 h2
  · intro n s s₁ s' ev1 h0 h1 ih1
    exact TBlockMapEntry656.emptyKeyNode n s s₁ s' ev1 h0 ih1
  · intro n s s₁ s' h0 h1
    exact TBlockMapEntry656.emptyKeyEmpty n s s₁ s' h0 h1
  · intro n s s₁ s' ev1 h0 h1 ih1
    exact TBlockMapEntries656.single n s s₁ s' ev1 h0 ih1
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 h3 ih1 ih3
    exact TBlockMapEntries656.cons n s s₁ s₂ s' ev1 ev2 h0 ih1 h2 ih3
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 h3 ih2 ih3
    exact TCompactSeq656.mk n s s₁ s₂ s' ev1 ev2 h0 h1 ih2 ih3
  · intro n s
    exact TCompactSeqTail656.nil n s
  · intro n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 h3 h4 ih3 ih4
    exact TCompactSeqTail656.cons n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 ih3 ih4
  · intro n s s₁ s' ev1 ev2 h0 h1 ih0 ih1
    exact TCompactMap656.mk n s s₁ s' ev1 ev2 ih0 ih1
  · intro n s
    exact TCompactMapTail656.nil n s
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 h3 ih2 ih3
    exact TCompactMapTail656.cons n s s₁ s₂ s' ev1 ev2 h0 h1 ih2 ih3
  all_goals intros; trivial

lemma bare {s t e} (h : TLBareDocument s t e) : TLBareDocument656 s t e := by
  cases h with
  | mk _ _ _ hn hf => exact .mk _ _ _ (lower hn) hf

lemma body {s t e} (h : TLExplicitBody s t e) : TLExplicitBody656 s t e := by
  cases h with
  | left _ _ _ hb => exact .left _ _ _ (bare hb)
  | right _ _ _ he => exact .right _ _ _ he

lemma expl {s t e} (h : TLExplicitDocument s t e) : TLExplicitDocument656 s t e := by
  cases h with
  | withContent _ _ _ _ h1 h2 => exact .withContent _ _ _ _ h1 (body h2)

lemma doc {s t e} (h : TLAnyDocument s t e) : TLAnyDocument656 s t e := by
  cases h with
  | directive _ _ _ hd =>
    cases hd with
    | mk _ _ _ _ _ _ hr he hb => exact .directive _ _ _ (.mk _ _ _ _ _ _ hr he (body hb))
  | explicit _ _ _ he => exact .explicit _ _ _ (expl he)
  | bare _ _ _ hb => exact .bare _ _ _ (bare hb)

lemma opt {P Q : TRel} (f : ∀ {s t e}, P s t e → Q s t e)
    {s t e} (h : TOpt P s t e) : TOpt Q s t e := by
  cases h with
  | none => exact .none _
  | some _ _ _ p => exact .some _ _ _ (f p)

lemma stream {s t e} (h : TLYamlStream s t e) : TLYamlStream656 s t e := by
  induction h with
  | single _ _ _ _ _ _ p o z => exact .single _ _ _ _ _ _ p (opt doc o) z
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ p g o z ih =>
    exact .suffixContinue _ _ _ _ _ _ _ _ _ _ ih p g (opt doc o) z
  | implicitContinue _ _ _ _ _ _ _ _ _ g o z ih =>
    exact .implicitContinue _ _ _ _ _ _ _ _ ih g (opt expl o) z

lemma inclusion {i e} (h : TraceOf i e) : Trace656 i e :=
  ⟨trace_guard h, h.elim fun col t => ⟨col, stream t⟩⟩

def noTriple : List Char → Bool
  | [] => true
  | c :: cs => !((c :: cs).take 3 == ['-', '-', '-'] || (c :: cs).take 3 == ['.', '.', '.']) && noTriple cs

lemma noTriple_suffix : ∀ (pre : List Char) {post : List Char}, noTriple (pre ++ post) = true →
    noTriple post = true
  | [], _, h => h
  | _ :: pre, _, h => noTriple_suffix pre (by simp [noTriple] at h; exact h.2)

/-- A span whose text holds neither `---` nor `...` holds no `[206]` line start. -/
lemma free_of_noTriple {s s' : SurfPos} (h : noTriple s.chars = true) : SForbiddenFree s s' := by
  intro pre post hs _ _ hf
  rw [hs] at h
  have := noTriple_suffix pre h
  cases hf <;> simp [noTriple] at this

lemma eofC (col : Nat) : SSLComments ⟨[], col⟩ ⟨[], col⟩ :=
  .withComment _ _ _ (.noSep _ _ (.eof col)) (.nil _)
lemma litLit : SCLLiteral 0 ⟨['|', '\n', ' ', '\n', 'x'], 0⟩ ⟨[], 1⟩ :=
    (.mk 0 0 _ 0 ⟨[' ', '\n', 'x'], 0⟩ _
      (.mk _ _ _ (.left _ _ (.mk _ _ _ (.empty _) (.empty _)))
        (.noSep _ _ (.break _ _ (SBBreak.lf _ 1))))
      (SLLiteralContent.mk 0 _ ⟨[], 1⟩ ⟨[], 1⟩ ⟨[], 1⟩ ⟨[], 1⟩ _
        (.some _ _ (.mk _ ⟨['\n', 'x'], 1⟩ _
          (SLNbLiteralText.mk 0 _ _ _ (.nil _)
            (.mk _ _ _ (.zero _) (GPlus.mk _ _ _ (GChar.mk ' ' _ 0 (by unfold isNbChar; decide)) (.nil _)))
            (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isNbChar; decide)))
          (.cons _ ⟨[], 1⟩ _
            (SBNbLiteralNext.mk 0 _ ⟨['x'], 0⟩ _ (SBBreak.lf _ 1)
              (SLNbLiteralText.mk 0 _ _ _ (.nil _)
                (.mk _ _ _ (.zero _) (GPlus.mk _ _ _ (GChar.mk 'x' _ 0 (by unfold isNbChar; decide)) (.nil _)))
                (fun _ hg => by cases hg)))
            (.nil _))))
        (.none _) (.nil _) (.none _) (.none _)))
lemma litNode : TBlockNode656 0 .blockIn ⟨['|', '\n', ' ', '\n', 'x'], 0⟩ ⟨[], 1⟩ [] :=
  .blockLiteral 0 .blockIn _ _ _ _ [] (.inline 0 _ _ (.startOfLine _)) (.none _)
    (by first | exact .of_same | exact .of_succ | decide) litLit ⟨_, litLit, eofC 1, by decide⟩
lemma streamOf {cs : List Char} {col : Nat} (h : TBlockNode656 0 .blockIn ⟨cs, 0⟩ ⟨[], col⟩ [])
    (hf : noTriple cs = true) : TLYamlStream656 ⟨cs, 0⟩ ⟨[], col⟩ [] := by
  have := TLYamlStream656.single ⟨cs, 0⟩ ⟨cs, 0⟩ ⟨[], col⟩ ⟨[], col⟩ [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ h (free_of_noTriple hf)))) (.nil _)
  simpa using this
lemma strictInclusion : (∀ i e, TraceOf i e → Trace656 i e) ∧
    (Trace656 "|\n \nx" [] ∧ ¬ ∃ ev, TraceOf "|\n \nx" ev) :=
  ⟨fun _ _ => inclusion, ⟨strict.1, 1, streamOf litNode (by decide)⟩, strict.2⟩


namespace Earlier

inductive SLNbLiteralText627 : Nat → SurfPos → SurfPos → Prop where
  | mk (n : Nat) (s s₁ s' : SurfPos) :
      GStar (SLEmpty n .blockIn) s s₁ →
      GSeq (SIndent n) (GPlus SNbChar) s₁ s' →
      SLNbLiteralText627 n s s'

inductive SBNbLiteralNext627 : Nat → SurfPos → SurfPos → Prop where
  | mk (n : Nat) (s s₁ s' : SurfPos) :
      SBAsLineFeed s s₁ → SLNbLiteralText627 n s₁ s' →
      SBNbLiteralNext627 n s s'

inductive SLLiteralContent627 : Nat → SurfPos → SurfPos → Prop where
  | mk (n : Nat) (s s₁ s₂ s₃ s₄ s' : SurfPos) :
      GOpt (GSeq (SLNbLiteralText627 n) (GStar (SBNbLiteralNext627 n))) s s₁ →
      GOpt SBBreak s₁ s₂ →
      GStar (SLEmpty n .blockIn) s₂ s₃ →
      GOpt (SLTrailComments n) s₃ s₄ →
      GOpt (fun a b => SIndentLe n a b ∧ b.chars = []) s₄ s' →
      SLLiteralContent627 n s s'

inductive SCLLiteral627 : Nat → SurfPos → SurfPos → Prop where
  | mk (n : Nat) (m : Nat) (rest : List Char) (col : Nat) (s₁ s' : SurfPos) :
      SCBBlockHeader ⟨rest, col + 1⟩ s₁ →
      SLLiteralContent627 (n + m) s₁ s' →
      SCLLiteral627 n ⟨'|' :: rest, col⟩ s'

mutual

  /-- Event-annotated `SBlockNode`. -/
  inductive TBlockNode627 : Nat → YamlContext → SurfPos → SurfPos → List Event → Prop where
    | blockLiteral (n : Nat) (c : YamlContext) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        SSeparate n c s s₁ →
        (TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c)))) s₁ s₂ ev1 →
        TopTabOk n s s₂ →
        SCLLiteral627 n s₂ s' →
        TBlockNode627 n c s s' (ev1)
    | blockFolded (n : Nat) (c : YamlContext) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        SSeparate n c s s₁ →
        (TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c)))) s₁ s₂ ev1 →
        TopTabOk n s s₂ →
        SCLFolded n s₂ s' →
        TBlockNode627 n c s s' (ev1)
    | blockSeq (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        (TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c))) s s₁ ev1 →
        SSLComments s₁ s₂ →
        TBlockSeqEntries627 (seqSpaces n c + m) s₂ s' ev2 →
        TBlockNode627 n c s s' (ev1 ++ ev2)
    | blockMap (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        (TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c))) s s₁ ev1 →
        SSLComments s₁ s₂ →
        TBlockMapEntries627 (n + m) s₂ s' ev2 →
        TBlockNode627 n c s s' (ev1 ++ ev2)
    | flowInBlock (n : Nat) (c : YamlContext) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        SSeparate n .flowOut s s₁ →
        TopTabOk n s s₁ →
        TFlowNode n .flowOut s₁ s₂ ev1 →
        SSLComments s₂ s' →
        TBlockNode627 n c s s' (ev1)
    | emptyNode (n : Nat) (c : YamlContext) (s s' : SurfPos) :
        SSLComments s s' →
        TBlockNode627 n c s s' ([])

  /-- Event-annotated `SBlockIndented`. -/
  inductive TBlockIndented627 : Nat → YamlContext → SurfPos → SurfPos → List Event → Prop where
    | compactSeq (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        SIndent m s s₁ →
        TCompactSeq627 (n + 1 + m) s₁ s' ev1 →
        TBlockIndented627 n c s s' (ev1)
    | compactMap (n : Nat) (c : YamlContext) (m : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        SIndent m s s₁ →
        TCompactMap627 (n + 1 + m) s₁ s' ev1 →
        TBlockIndented627 n c s s' (ev1)
    | node (n : Nat) (c : YamlContext) (s s' : SurfPos) (ev1 : List Event) :
        TBlockNode627 (n + 1) c s s' ev1 →
        TBlockIndented627 n c s s' (ev1)
    | empty (n : Nat) (c : YamlContext) (s s' : SurfPos) :
        SSLComments s s' →
        TBlockIndented627 n c s s' ([])

  /-- Event-annotated `SBlockSeqEntries`. -/
  inductive TBlockSeqEntries627 : Nat → SurfPos → SurfPos → List Event → Prop where
    | single (n : Nat) (s s₁ s₂ s₃ s' : SurfPos) (ev1 : List Event) :
        SIndent n s s₁ →
        GLit '-' s₁ s₂ →
        GNot SNsChar s₂ →
        TBlockIndented627 n .blockIn s₂ s' ev1 →
        TBlockSeqEntries627 n s s' (ev1)
    | cons (n : Nat) (s s₁ s₂ s₃ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        GLit '-' s₁ s₂ →
        GNot SNsChar s₂ →
        TBlockIndented627 n .blockIn s₂ s₃ ev1 →
        TBlockSeqEntries627 n s₃ s' ev2 →
        TBlockSeqEntries627 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SBlockMapEntry`. -/
  inductive TBlockMapEntry627 : Nat → SurfPos → SurfPos → List Event → Prop where
    | explicit (n : Nat) (s s₁ s₂ s₃ s₄ s' : SurfPos) (ev1 ev2 : List Event) :
        GLit '?' s s₁ →
        NoTabAt s₁ →
        TBlockIndented627 n .blockOut s₁ s₂ ev1 →
        SIndent n s₂ s₃ →
        GLit ':' s₃ s₄ →
        NoTabAt s₄ →
        TBlockIndented627 n .blockOut s₄ s' ev2 →
        TBlockMapEntry627 n s s' (ev1 ++ ev2)
    | explicitEmpty (n : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        GLit '?' s s₁ →
        NoTabAt s₁ →
        TBlockIndented627 n .blockOut s₁ s' ev1 →
        TBlockMapEntry627 n s s' (ev1)
    | implicitKeyNode (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        TImplicitKey s s₁ ev1 →
        GLit ':' s₁ s₂ →
        TBlockNode627 (n + 1) .blockOut s₂ s' ev2 →
        TBlockMapEntry627 n s s' (ev1 ++ ev2)
    | implicitKeyEmpty (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 : List Event) :
        TImplicitKey s s₁ ev1 →
        GLit ':' s₁ s₂ →
        SSLComments s₂ s' →
        TBlockMapEntry627 n s s' (ev1)
    | emptyKeyNode (n : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        GLit ':' s s₁ →
        TBlockNode627 (n + 1) .blockOut s₁ s' ev1 →
        TBlockMapEntry627 n s s' (ev1)
    | emptyKeyEmpty (n : Nat) (s s₁ s' : SurfPos) :
        GLit ':' s s₁ →
        SSLComments s₁ s' →
        TBlockMapEntry627 n s s' ([])

  /-- Event-annotated `SBlockMapEntries`. -/
  inductive TBlockMapEntries627 : Nat → SurfPos → SurfPos → List Event → Prop where
    | single (n : Nat) (s s₁ s' : SurfPos) (ev1 : List Event) :
        SIndent n s s₁ →
        TBlockMapEntry627 n s₁ s' ev1 →
        TBlockMapEntries627 n s s' (ev1)
    | cons (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        TBlockMapEntry627 n s₁ s₂ ev1 →
        LaterColonAt n s₂ →
        TBlockMapEntries627 n s₂ s' ev2 →
        TBlockMapEntries627 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactSeq`. -/
  inductive TCompactSeq627 : Nat → SurfPos → SurfPos → List Event → Prop where
    | mk (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        GLit '-' s s₁ →
        GNot SNsChar s₁ →
        TBlockIndented627 n .blockIn s₁ s₂ ev1 →
        TCompactSeqTail627 n s₂ s' ev2 →
        TCompactSeq627 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactSeqTail`. -/
  inductive TCompactSeqTail627 : Nat → SurfPos → SurfPos → List Event → Prop where
    | nil (n : Nat) (s : SurfPos) :
        TCompactSeqTail627 n s s ([])
    | cons (n : Nat) (s s₁ s₂ s₃ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        GLit '-' s₁ s₂ →
        GNot SNsChar s₂ →
        TBlockIndented627 n .blockIn s₂ s₃ ev1 →
        TCompactSeqTail627 n s₃ s' ev2 →
        TCompactSeqTail627 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactMap`. -/
  inductive TCompactMap627 : Nat → SurfPos → SurfPos → List Event → Prop where
    | mk (n : Nat) (s s₁ s' : SurfPos) (ev1 ev2 : List Event) :
        TBlockMapEntry627 n s s₁ ev1 →
        TCompactMapTail627 n s₁ s' ev2 →
        TCompactMap627 n s s' (ev1 ++ ev2)

  /-- Event-annotated `SCompactMapTail`. -/
  inductive TCompactMapTail627 : Nat → SurfPos → SurfPos → List Event → Prop where
    | nil (n : Nat) (s : SurfPos) :
        TCompactMapTail627 n s s ([])
    | cons (n : Nat) (s s₁ s₂ s' : SurfPos) (ev1 ev2 : List Event) :
        SIndent n s s₁ →
        LaterColonOk s₁ →
        TBlockMapEntry627 n s₁ s₂ ev1 →
        TCompactMapTail627 n s₂ s' ev2 →
        TCompactMapTail627 n s s' (ev1 ++ ev2)

end
inductive TLBareDocument627 : TRel where
  | mk (s s' : SurfPos) (ev : List Event) :
      TBlockNode627 0 .blockIn s s' ev →
      SForbiddenFree s s' →
      TLBareDocument627 s s' ev

/-- The part of `[208] l-explicit-document` after `---`. -/
def TLExplicitBody627 : TRel :=
  TAlt TLBareDocument627 (TSeq (Lift SENode) (Lift SSLComments))

/-- Annotated `[208] l-explicit-document`: `---` opens the document. -/
inductive TLExplicitDocument627 : TRel where
  | withContent (s s₁ s' : SurfPos) (ev : List Event) :
      SCDirectivesEnd s s₁ →
      TLExplicitBody627 s₁ s' ev →
      TLExplicitDocument627 s s' (.beginDocument :: ev)

/-- Annotated `[209] l-directive-document`: the directives' declarations are
emitted after the `beginDocument` of the document they belong to; the run holds at most one `%YAML`
(item 675; the surface twin `SLDirectiveDocument` keeps `GPlus SLDirective`). -/
inductive TLDirectiveDocument627 : TRel where
  | mk (s s₁ s₂ s' : SurfPos) (evDirs ev : List Event) :
      TLDirectiveRun s s₁ evDirs →
      SCDirectivesEnd s₁ s₂ →
      TLExplicitBody627 s₂ s' ev →
      TLDirectiveDocument627 s s' (.beginDocument :: evDirs ++ ev)

/-- Annotated `[210] l-any-document`. -/
inductive TLAnyDocument627 : TRel where
  | directive (s s' : SurfPos) (ev : List Event) : TLDirectiveDocument627 s s' ev → TLAnyDocument627 s s' ev
  | explicit (s s' : SurfPos) (ev : List Event) : TLExplicitDocument627 s s' ev → TLAnyDocument627 s s' ev
  | bare (s s' : SurfPos) (ev : List Event) : TLBareDocument627 s s' ev → TLAnyDocument627 s s' ev

inductive TLYamlStream627 : TRel where
  | single (s s₁ s₂ s' : SurfPos) (e₁ e₂ : List Event) :
      SLDocumentPrefix s s₁ →
      TOpt TLAnyDocument627 s₁ s₂ e₁ →
      TStar TLDocumentSuffix s₂ s' e₂ →
      TLYamlStream627 s s' (e₁ ++ e₂)
  | suffixContinue (s s₁ s₂ s₃ s₄ s' : SurfPos) (e₀ e₁ e₂ e₃ : List Event) :
      TLYamlStream627 s s₁ e₀ →
      TPlus TLDocumentSuffix s₁ s₂ e₁ →
      GStar SLComment s₂ s₃ →
      TOpt TLAnyDocument627 s₃ s₄ e₂ →
      TStar TLDocumentSuffix s₄ s' e₃ →
      TLYamlStream627 s s' (e₀ ++ e₁ ++ e₂ ++ e₃)
  | implicitContinue (s s₁ s₂ s₃ s' : SurfPos) (e₀ e₁ e₂ : List Event) :
      TLYamlStream627 s s₁ e₀ →
      GStar SLComment s₁ s₂ →
      TOpt TLExplicitDocument627 s₂ s₃ e₁ →
      TStar TLDocumentSuffix s₃ s' e₂ →
      TLYamlStream627 s s' (e₀ ++ e₁ ++ e₂)

def Trace627 (input : String) (ev : List Event) : Prop :=
  ∃ col, TLYamlStream627 ⟨input.toList, 0⟩ ⟨[], col⟩ ev

lemma text {n s t} (h : SLNbLiteralText n s t) : SLNbLiteralText627 n s t := by
  cases h with
  | mk _ _ e g _ => exact .mk _ _ _ _ e g

lemma lines {n s t} (h : GStar (SBNbLiteralNext n) s t) :
    GStar (SBNbLiteralNext627 n) s t := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ a _ ih =>
    cases a with
    | mk _ _ b tx => exact .cons _ _ _ (.mk _ _ _ _ b (text tx)) ih

lemma literal {n s t} (h : SCLLiteral n s t) : SCLLiteral627 n s t := by
  cases h with
  | mk m _ _ _ _ hd body =>
    cases body with
    | mk _ _ _ _ _ o b e c z =>
      refine .mk _ m _ _ _ _ hd (.mk _ _ _ _ _ _ _ ?_ b e c z)
      cases o with
      | none => exact .none _
      | some _ g =>
        cases g with
        | mk _ _ a r => exact .some _ _ (.mk _ _ _ (text a) (lines r))

lemma lower {n c s t e} (h : TBlockNode656 n c s t e) : TBlockNode627 n c s t e := by
  apply TBlockNode656.rec
    (motive_1 := fun n c s t e _ => TBlockNode627 n c s t e)
    (motive_2 := fun n c s t e _ => TBlockIndented627 n c s t e)
    (motive_3 := fun n s t e _ => TBlockSeqEntries627 n s t e)
    (motive_4 := fun n s t e _ => TBlockMapEntry627 n s t e)
    (motive_5 := fun n s t e _ => TBlockMapEntries627 n s t e)
    (motive_6 := fun n s t e _ => TCompactSeq627 n s t e)
    (motive_7 := fun n s t e _ => TCompactSeqTail627 n s t e)
    (motive_8 := fun n s t e _ => TCompactMap627 n s t e)
    (motive_9 := fun n s t e _ => TCompactMapTail627 n s t e)
  all_goals try assumption
  · intro n c s s₁ s₂ s' ev1 h0 h1 h2 h3 h4
    exact TBlockNode627.blockLiteral n c s s₁ s₂ s' ev1 h0 h1 h2 (literal h3)
  · intro n c s s₁ s₂ s' ev1 h0 h1 h2 h3 h4
    exact TBlockNode627.blockFolded n c s s₁ s₂ s' ev1 h0 h1 h2 h3
  · intro n c m s s₁ s₂ s' ev1 ev2 h0 h1 h2 ih2
    exact TBlockNode627.blockSeq n c m s s₁ s₂ s' ev1 ev2 h0 h1 ih2
  · intro n c m s s₁ s₂ s' ev1 ev2 h0 h1 h2 ih2
    exact TBlockNode627.blockMap n c m s s₁ s₂ s' ev1 ev2 h0 h1 ih2
  · intro n c s s₁ s₂ s' ev1 h0 h1 h2 h3
    exact TBlockNode627.flowInBlock n c s s₁ s₂ s' ev1 h0 h1 h2 h3
  · intro n c s s' h0
    exact TBlockNode627.emptyNode n c s s' h0
  · intro n c m s s₁ s' ev1 h0 h1 ih1
    exact TBlockIndented627.compactSeq n c m s s₁ s' ev1 h0 ih1
  · intro n c m s s₁ s' ev1 h0 h1 ih1
    exact TBlockIndented627.compactMap n c m s s₁ s' ev1 h0 ih1
  · intro n c s s' ev1 h0 ih0
    exact TBlockIndented627.node n c s s' ev1 ih0
  · intro n c s s' h0
    exact TBlockIndented627.empty n c s s' h0
  · intro n s s₁ s₂ s₃ s' ev1 h0 h1 h2 h3 ih3
    exact TBlockSeqEntries627.single n s s₁ s₂ s₃ s' ev1 h0 h1 h2 ih3
  · intro n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 h3 h4 ih3 ih4
    exact TBlockSeqEntries627.cons n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 ih3 ih4
  · intro n s s₁ s₂ s₃ s₄ s' ev1 ev2 h0 h1 h2 h3 h4 h5 h6 ih2 ih6
    exact TBlockMapEntry627.explicit n s s₁ s₂ s₃ s₄ s' ev1 ev2 h0 h1.1 ih2 h3 h4 h5.1 ih6
  · intro n s s₁ s' ev1 h0 h1 h2 ih2
    exact TBlockMapEntry627.explicitEmpty n s s₁ s' ev1 h0 h1.1 ih2
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 ih2
    exact TBlockMapEntry627.implicitKeyNode n s s₁ s₂ s' ev1 ev2 h0 h1 ih2
  · intro n s s₁ s₂ s' ev1 h0 h1 h2
    exact TBlockMapEntry627.implicitKeyEmpty n s s₁ s₂ s' ev1 h0 h1 h2
  · intro n s s₁ s' ev1 h0 h1 ih1
    exact TBlockMapEntry627.emptyKeyNode n s s₁ s' ev1 h0 ih1
  · intro n s s₁ s' h0 h1
    exact TBlockMapEntry627.emptyKeyEmpty n s s₁ s' h0 h1
  · intro n s s₁ s' ev1 h0 h1 ih1
    exact TBlockMapEntries627.single n s s₁ s' ev1 h0 ih1
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 h3 ih1 ih3
    exact TBlockMapEntries627.cons n s s₁ s₂ s' ev1 ev2 h0 ih1 h2 ih3
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 h3 ih2 ih3
    exact TCompactSeq627.mk n s s₁ s₂ s' ev1 ev2 h0 h1 ih2 ih3
  · intro n s
    exact TCompactSeqTail627.nil n s
  · intro n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 h3 h4 ih3 ih4
    exact TCompactSeqTail627.cons n s s₁ s₂ s₃ s' ev1 ev2 h0 h1 h2 ih3 ih4
  · intro n s s₁ s' ev1 ev2 h0 h1 ih0 ih1
    exact TCompactMap627.mk n s s₁ s' ev1 ev2 ih0 ih1
  · intro n s
    exact TCompactMapTail627.nil n s
  · intro n s s₁ s₂ s' ev1 ev2 h0 h1 h2 h3 ih2 ih3
    exact TCompactMapTail627.cons n s s₁ s₂ s' ev1 ev2 h0 h1 ih2 ih3


lemma bare {s t e} (h : TLBareDocument656 s t e) : TLBareDocument627 s t e := by
  cases h with
  | mk _ _ _ hn hf => exact .mk _ _ _ (lower hn) hf

lemma body {s t e} (h : TLExplicitBody656 s t e) : TLExplicitBody627 s t e := by
  cases h with
  | left _ _ _ hb => exact .left _ _ _ (bare hb)
  | right _ _ _ he => exact .right _ _ _ he

lemma expl {s t e} (h : TLExplicitDocument656 s t e) : TLExplicitDocument627 s t e := by
  cases h with
  | withContent _ _ _ _ h1 h2 => exact .withContent _ _ _ _ h1 (body h2)

lemma doc {s t e} (h : TLAnyDocument656 s t e) : TLAnyDocument627 s t e := by
  cases h with
  | directive _ _ _ hd =>
    cases hd with
    | mk _ _ _ _ _ _ hr he hb => exact .directive _ _ _ (.mk _ _ _ _ _ _ hr he (body hb))
  | explicit _ _ _ he => exact .explicit _ _ _ (expl he)
  | bare _ _ _ hb => exact .bare _ _ _ (bare hb)

lemma opt {P Q : TRel} (f : ∀ {s t e}, P s t e → Q s t e)
    {s t e} (h : TOpt P s t e) : TOpt Q s t e := by
  cases h with
  | none => exact .none _
  | some _ _ _ p => exact .some _ _ _ (f p)

lemma stream {s t e} (h : TLYamlStream656 s t e) : TLYamlStream627 s t e := by
  induction h with
  | single _ _ _ _ _ _ p o z => exact .single _ _ _ _ _ _ p (opt doc o) z
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ p g o z ih =>
    exact .suffixContinue _ _ _ _ _ _ _ _ _ _ ih p g (opt doc o) z
  | implicitContinue _ _ _ _ _ _ _ _ _ g o z ih =>
    exact .implicitContinue _ _ _ _ _ _ _ _ ih g (opt expl o) z


lemma inclusion627 {i e} (h : Trace656 i e) : Trace627 i e :=
  h.2.elim fun col t => ⟨col, stream t⟩

lemma blockScalarTrace : Trace627 "|2\n\t" [] := by
  change ∃ col, TLYamlStream627 ⟨['|','2','\n','\t'],0⟩ ⟨[],col⟩ []
  have header : SCBBlockHeader ⟨['2','\n','\t'],1⟩ ⟨['\t'],0⟩ :=
    .mk _ _ _ (.left _ _ (.mk _ _ _ (.digit _ _ (.mk _ _ _ (by decide))) (.empty _)))
      (.noSep _ _ (.break _ _ (.lf _ _)))
  have text : SLNbLiteralText627 0 ⟨['\t'],0⟩ ⟨[],1⟩ :=
    .mk _ _ _ _ (.nil _) (.mk _ _ _ (.zero _) (.mk _ _ _
      (.mk _ _ _ (by unfold isNbChar; decide)) (.nil _)))
  have body : SLLiteralContent627 0 ⟨['\t'],0⟩ ⟨[],1⟩ :=
    .mk _ _ _ _ _ _ _ (.some _ _ (.mk _ _ _ text (.nil _))) (.none _) (.nil _) (.none _) (.none _)
  have hb : TBlockNode627 0 .blockIn ⟨['|','2','\n','\t'],0⟩ ⟨[],1⟩ [] :=
    .blockLiteral _ _ _ _ _ _ _ (SSeparateLines.inline _ _ _ (.startOfLine _))
      (.none _) TopTabOk.of_same (.mk _ 0 _ _ _ _ header body)
  exact ⟨1, .single _ _ ⟨[],1⟩ _ [] [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ hb (free_of_noTriple (by decide))))) (.nil _)⟩


lemma no656 : ¬ ∃ ev, Trace656 "|2\n\t" ev := by
  rintro ⟨_, guard, _⟩
  have := guard (d := 2) (k := 0) (chomp := .clip)
    (.inl (.mk ['2','\n','\t'] 0))
    (.indentFirst _ _ _ _ _ (.digit '2' _ _ (by decide) (by decide)) (.clip _))
    (.break_ _ _ _ (.nil _) (.lf _ _)) (.nil _) (.zero _) rfl
  omega

lemma chain :
    (∀ i e, TraceOf i e → Trace656 i e) ∧
    (∀ i e, Trace656 i e → Trace627 i e) ∧
    (Trace656 "|\n \nx" [] ∧ ¬ ∃ e, TraceOf "|\n \nx" e) ∧
    (Trace627 "|2\n\t" [] ∧ ¬ ∃ e, Trace656 "|2\n\t" e) :=
  ⟨strictInclusion.1, fun _ _ => inclusion627, strictInclusion.2, blockScalarTrace, no656⟩

#print axioms chain
end Earlier
end L4YAML.Proofs.Serialization.TraceOf.Comparison

namespace L4YAML.Proofs.Serialization.TraceOf.RootTab
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)

/-- Both sides of §7.7 are false on the entire under-indented root family. -/
lemma familyIff {i : String} (bad : ¬ RootBlockIndent i) :
    (∃ docs, parseYaml i = .ok docs) ↔ (∃ ev, TraceOf i ev) ∧ TraceWellFormed i := by
  constructor
  · rintro ⟨docs, h⟩
    cases hs : scan i with
    | ok ts => exact (bad (rootBlockIndent_of_scan hs)).elim
    | error e => simp [parseYaml, parseYamlRaw, scanFiltered, hs] at h
  · exact fun h => (outside bad h.1).elim

/-- For an arbitrary prior trace relation, the guard is its largest safe
subrelation. It preserves all readings on every successful scan. -/
lemma maximal (R : String → List Event → Prop) :
    (∀ Q : String → List Event → Prop,
      (∀ i e, Q i e → R i e) → (∀ i e, Q i e → RootBlockIndent i) →
      ∀ i e, Q i e → RootBlockIndent i ∧ R i e) ∧
    (∀ i ts, scan i = .ok ts → ∀ e, (RootBlockIndent i ∧ R i e) ↔ R i e) :=
  ⟨fun _ sub safe i e h => ⟨safe i e h, sub i e h⟩,
   fun _ _ ok _ => ⟨And.right, fun r => ⟨rootBlockIndent_of_scan ok, r⟩⟩⟩

lemma firstRefusal : scanNextToken ((ScannerState.mk' "|2\n\t").emit .streamStart) =
    .error (.tabInIndentation 1 0) := by cbv

#print axioms familyIff
#print axioms maximal
#print axioms firstRefusal
end L4YAML.Proofs.Serialization.TraceOf.RootTab
