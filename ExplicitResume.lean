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

open L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode
/-- Strengthen the scanner's actual question-mark park without changing its tokens or events. -/
lemma question_pending {k : Nat} {sp_start sp_block sp_ind : SurfPos} {s_ad s' : ScannerState}
    {ev_c ev_o : List Event}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some '?')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad '?' = .ok (some s'))
    (h_nd : s_ad.allowDirectives = false) (h_nf : s_ad.inFlow = false)
    (h_route : ∀ sp_k ev, TBlockMapEntry k sp_ind sp_k ev →
      TResumeFrames P (FrameLevel.map k :: ks) sp_k (ev_c ++ ev_o ++ ev))
    (h_floor : L4YAML.Proofs.PreprocessIndentStable.IndentAt s' (k + 1)) (h_next : L4YAML.Proofs.StreamAccum.NextIsSep s')
    (h_col : sp_ind.col = k) :
    ∃ sp', GLit '?' sp_ind sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] ∧
      TPendingNodeF (Pending P k ks) sp_start s' false sp_block sp' ev_c ev_o [] := by
  obtain ⟨pos, lit, corr, stream, _⟩ := question_step hS hcorr hpeek h_dispatch h_nd h_nf h_route h_floor h_next h_col
  have hk := L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey h_dispatch
  have sep := blockQuestionAt_of_dispatch h_nf h_dispatch hcorr lit corr
  exact ⟨pos, lit, corr, stream,
    .pendingKey _ _ k _ _ (fun _ _ key => retain (fun entry => h_route _ _ entry) lit sep key)
      h_floor.1 h_next ((L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h_dispatch).trans h_nd)
      (by have := L4YAML.Proofs.StreamAccum.glit_col lit; omega)
      (L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hk) (not_nodeLast_scanKey hk) h_floor.2⟩

#print axioms question_pending

/-- Reassociate the stack without assuming anything about nested entries. -/
lemma stack {Q : SurfPos → List Event → Prop} (inner outer : List FrameLevel)
    (pos : SurfPos) (es : List Event) :
    TResumeFrames (TResumeFrames Q outer) inner pos es ↔
    TResumeFrames Q (inner ++ outer) pos es := by
  induction inner generalizing pos es with
  | nil =>
    constructor
    · intro h
      exact TResumeFrames.close h
    · exact fun h => .bottom _ _ h
  | cons e rest ih =>
    constructor
    · intro h
      cases h with
      | level _ _ _ _ k =>
        exact .level _ _ _ _ fun z vs t => (ih _ _).mp (k z vs t)
    · intro h
      cases h with
      | level _ _ _ _ k =>
        exact .level _ _ _ _ fun z vs t => (ih _ _).mpr (k z vs t)

/-- The old fold can always forget the explicit route at any depth. -/
lemma forget {inner : List FrameLevel}
    (h : TResumeFrames (Pending P n ks) inner stop ev) :
    TResumeFrames P (inner ++ FrameLevel.map n :: ks) stop ev :=
  (stack _ _ _ _).mp (TResumeFrames.imp (fun _ _ p => p.1) h)

/-- At the matching colon the entire inner stack may close. The scanner
    supplies the separation guard, even for a compact collection. -/
lemma resume {inner : List FrameLevel} {s t : ScannerState}
    (h : TResumeFrames (Pending P n ks) inner stop ev)
    (ind : SIndent n stop a) (nf : s.inFlow = false)
    (lvl : (s.col : Int) ≤ s.currentIndent)
    (dispatch : scanNextToken_dispatchBlockIndicators s ':' = .ok (some t))
    (before : ScannerSurfCorr s a) (colon : GLit ':' a b) (after : ScannerSurfCorr t b) :
    ∀ z vs, TBlockIndented n .blockOut b z vs →
      TResumeFrames P (FrameLevel.map n :: ks) z (ev ++ vs) :=
  fun _ _ val => (TResumeFrames.close h).2 ind colon
    (blockExplicitValueAt_of_dispatch nf lvl dispatch before colon after) val

#print axioms stack
#print axioms forget
#print axioms resume

/-- Two independent continuations can be carried through precisely the same
    sequence of nested tails, including all their emitted events. -/
lemma both (A B : SurfPos → List Event → Prop) (inner : List FrameLevel)
    (pos : SurfPos) (es : List Event) :
    TResumeFrames (fun z vs => A z vs ∧ B z vs) inner pos es ↔
    TResumeFrames A inner pos es ∧ TResumeFrames B inner pos es := by
  constructor
  · intro h
    exact ⟨TResumeFrames.imp (fun _ _ p => p.1) h, TResumeFrames.imp (fun _ _ p => p.2) h⟩
  · induction inner generalizing pos es with
    | nil =>
      exact fun h => .bottom _ _ ⟨TResumeFrames.close h.1, TResumeFrames.close h.2⟩
    | cons e rest ih =>
      rintro ⟨left, right⟩
      cases left with
      | level _ _ _ _ l =>
        cases right with
        | level _ _ _ _ r =>
          exact .level _ _ _ _ fun z vs t => ih z _ ⟨l z vs t, r z vs t⟩

/-- Exactly what the old fold needs in addition, at arbitrary key depth. -/
lemma exactAtDepth (inner : List FrameLevel) :
    TResumeFrames (Pending P n ks) inner stop ev ↔
    TResumeFrames P (inner ++ FrameLevel.map n :: ks) stop ev ∧
    TResumeFrames (Compact P n ks) inner stop ev := by
  rw [← stack, ← both]
  exact ⟨TResumeFrames.imp (fun _ _ h => exactResidual.mp h),
    TResumeFrames.imp (fun _ _ h => exactResidual.mpr h)⟩

#print axioms both
#print axioms exactAtDepth
end ExplicitResume
