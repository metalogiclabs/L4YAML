import Tests.AdversarialInstantiation
namespace Tests.AdversarialInstantiation
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.SerializationWellFormed
/- The two frame implications fail even when the source and cursor agree.
   Neither state is reachable from the seed. The pending content continuation is
   vacuous immediately before an inline colon. Frames after the step would close
   the document at EOF, contradicting the duplicate-directive exclusion. -/
namespace NoUnconditional
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf.Converse
open P265 P265.BarePair

/-- Item 677 with an inline colon in the suffix instead of a marker. -/
def two : List Char := P260.dY ++ ['a', ':']
lemma no_run {s' : SurfPos} {ev : List Event}
    (h : TLDirectiveRun ⟨P260.dY ++ two, 0⟩ s' ev) : s' = ⟨two, 0⟩ := by
  obtain ⟨b, _, _, h₂, h₃⟩ := P275.run_yaml_first h (P275.yamlHead_dY _)
  have hb : b = ⟨two, 0⟩ := P677.yaml_end (cs := 'Y' :: 'A' :: 'M' :: 'L' :: ' ' :: '1' :: '.' :: '2' :: '\n' :: ['a', ':']) h₂.1.1
  subst hb
  cases h₃ with
  | nil => rfl
  | cons _ _ _ _ _ h _ => exact absurd (P275.yamlHead_dY ['a', ':']) h.2

variable {cs : List Char}
open P273 (pct)
lemma keyFlow {t : SurfPos} {ev : List Event} (h : TFlowNode 0 .blockKey (pct cs) t ev) : False := by
  cases h with
  | alias => obtain ⟨ha, _⟩ := ‹TCNsAliasNode _ _ _›; cases ha
  | content => exact no_content (.percent _) ‹TFlowContent _ _ _ _ _›
  | propsEmpty | propsContent => exact P273.props ‹TCNsProperties _ _ _ _ _›

lemma noMap {n : Nat} {t : SurfPos} {ev : List Event}
    (h : TBlockMapEntries n (pct cs) t ev) : False := by
  suffices ∀ u e, TBlockMapEntry 0 (pct cs) u e → False by
    cases h <;> cases ‹SIndent _ _ _› <;> exact this _ _ ‹TBlockMapEntry _ _ _ _›
  intro u e he
  cases he with
  | implicitKeyNode | implicitKeyEmpty =>
    cases ‹TImplicitKey _ _ _› <;> first
      | exact no_plain (.percent _) ‹SNsPlain 0 .blockKey _ _›
      | exact keyFlow ‹TFlowNode _ _ _ _ _›
  | _ => cases ‹GLit _ _ _›

lemma block {t : SurfPos} {ev : List Event}
    (h : TBlockNode 0 .blockIn (pct cs) t ev) : t = pct cs := by
  cases h with
  | emptyNode => exact ssl_eq (.percent _) ‹SSLComments _ _›
  | flowInBlock =>
    cases sep_eq (.percent _) ‹SSeparate 0 .flowOut _ _›
    exact (P273.flow ‹TFlowNode _ _ _ _ _›).elim
  | blockMap =>
    cases P273.entries ‹TOpt _ _ _ _› ‹SSLComments _ _›
    exact (noMap ‹TBlockMapEntries _ _ _ _›).elim
  | blockSeq =>
    cases P273.entries ‹TOpt _ _ _ _› ‹SSLComments _ _›
    generalize seqSpaces 0 .blockIn + _ = n at *
    cases ‹TBlockSeqEntries _ _ _ _› <;> cases ‹SIndent _ _ _› <;> cases ‹GLit '-' _ _›
  | blockLiteral | blockFolded =>
    cases sep_eq (.percent _) ‹SSeparate 0 .blockIn _ _›
    cases ‹TOpt _ _ _ _› with
    | none => first | cases ‹SCLLiteral _ _ _› | cases ‹SCLFolded _ _ _›
    | some => cases ‹TSeq _ _ _ _ _›; exact (P273.props ‹TCNsProperties _ _ _ _ _›).elim

lemma no_doc {t : SurfPos} {ev : List Event} (h : TOpt TLAnyDocument ⟨P260.dY ++ two, 0⟩ t ev) :
    t = ⟨P260.dY ++ two, 0⟩ := by
  cases h with
  | none => rfl
  | some =>
    cases ‹TLAnyDocument _ _ _› with
    | bare => cases ‹TLBareDocument _ _ _›; exact block ‹TBlockNode _ _ _ _ _›
    | explicit => cases ‹TLExplicitDocument _ _ _›; cases ‹SCDirectivesEnd _ _›
    | directive =>
      cases ‹TLDirectiveDocument _ _ _›
      cases no_run ‹TLDirectiveRun _ _ _›
      cases ‹SCDirectivesEnd _ _›

/-- Every stream derivation from the two `%YAML` lines ends where it starts. -/
lemma stuck {a b : SurfPos} {ev : List Event} (h : StreamX a b ev) (ha : a = ⟨P260.dY ++ two, 0⟩) :
    b = ⟨P260.dY ++ two, 0⟩ := by
  induction h with
  | single s s₁ s₂ s' e₁ e₂ hp hdoc hs =>
    subst ha
    cases prefix_eq (.percent _) hp
    cases no_doc hdoc
    exact P677.no_suffix hs
  | suffixContinue s s₁ _ _ _ _ _ _ _ _ h0 hs1 _ _ _ ih =>
    cases ih ha
    cases hs1 with
    | mk _ _ _ _ _ h1 _ => cases h1; cases ‹SCDocumentEnd _ _›
  | implicitContinue s s₁ s₂ s₃ s' e₀ e₁ e₂ h0 hp hdoc hs ih =>
    cases ih ha
    cases prefix_eq (.percent _) hp
    cases hdoc with
    | some _ _ _ h => cases h; cases ‹SCDirectivesEnd _ _›
    | none => exact P677.no_suffix hs

lemma twoYaml_not_member : ¬ ExactSurfaceLanguage "%YAML 1.2\n%YAML 1.2\na:" := by
  rintro ⟨_, _, h⟩
  cases stuck (.ofStream h) rfl

def skipped (r : Except ScanError (Option ScannerState)) : Bool :=
  match r with | .ok none => true | _ => false

lemma skip_eq {r : Except ScanError (Option ScannerState)} (h : skipped r = true) :
    r = .ok none := by
  rcases r with _ | (_ | _) <;> first | rfl | cases h

lemma arms {s p t : ScannerState} {c : Char} (h : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hd : p.directivesPresent = false)
    (hb : atDocumentBoundary (P146.ad p) = false)
    (hs : scanNextToken_dispatchStructural p c = .ok none)
    (hf : scanNextToken_dispatchFlowIndicators (P146.ad p) c = .ok none) :
    IndicatorStep p t c ∨ (scanNextToken_dispatchBlockIndicators (P146.ad p) c = .ok none ∧ ContentStep p t c) := by
  unfold scanNextToken at h
  unfold P146.ad at hf
  simp only [hp, hs, hf, bind, Except.bind, pure, Except.pure] at h
  repeat' first | contradiction | split at h
  all_goals simp only [Except.ok.injEq, Option.some.injEq] at h
  all_goals subst t
  · exact .inl ⟨hd, by assumption⟩
  · exact .inr ⟨by assumption,hd,fun _ => hb,by assumption⟩


def bad := "%YAML 1.2\n%YAML 1.2\na:"
def before (stay : Bool) : ScannerState :=
  let s := { P182.afterSeedStep "a:" with input := bad, inputEnd := bad.utf8ByteSize, offset := 21, line := 2 }
  { s with
    simpleKeyAllowed := stay
    simpleKey := { s.simpleKey with pos := s.currentPos }
    indents := if stay then s.indents.push {column := 1, isSequence := false} else s.indents.push {column := 0, isSequence := false} }
abbrev prep (b : Bool) := P205.prepS (before b)
abbrev afterS (b : Bool) := P239.stepS (before b)

lemma frames (b : Bool) : TFrames0 ⟨bad.toList, 0⟩ (before b) := by
  refine ⟨false, ⟨bad.toList, 0⟩, ⟨[':'], 1⟩, [], [], [],
    ⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _), by cases b <;> native_decide⟩,
    .pendingContent _ _ ⟨[':'], 1⟩ _ _ (fun _ hs => ?_) (.nil _) (fun _ _ h => ?_)
      (by cases b <;> native_decide) (by cases b <;> native_decide)
      (P269.nodeLast_of (by cases b <;> native_decide)),
    ⟨.cons _ (by cases b <;> native_decide) ':' _ (by cases b <;> native_decide)
       (.at_end _ (by cases b <;> native_decide)), by cases b <;> native_decide, by cases b <;> native_decide,
       ⟨P260.dY ++ P260.dY ++ ['a'], by cases b <;> native_decide⟩, by cases b <;> native_decide,
       lineCol_of (P260.dY ++ P260.dY ++ ['a']) (by cases b <;> native_decide) (by cases b <;> native_decide) (by cases b <;> native_decide) (by cases b <;> native_decide)⟩,
    nofun, (fun h => ?_), P191.sentinel_of (by cases b <;> native_decide),
    P191.mono_of (by cases b <;> native_decide), by cases b <;> native_decide⟩
  · exact (L4YAML.Proofs.StreamAccum.sslComments_refutes_inline_residue hs (Or.inr (Or.inl rfl))
      ⟨by decide, _, .nil _, rfl⟩).elim
  · exact (show (before b).peek? ≠ some '#' by cases b <;> native_decide) h.2
  · exact ((show (before b).allowDirectives ≠ true by cases b <;> native_decide) h).elim

def preB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) => c == ':'
  | _ => false

lemma pre (b : Bool) : scanNextToken_preprocess (before b) = .ok (some (prep b, ':')) := by
  have h : preB (before b) = true := by cases b <;> native_decide
  unfold preB at h
  unfold prep P205.prepS
  rcases hh : scanNextToken_preprocess (before b) with e | (_ | ⟨p,c⟩) <;> rw [hh] at h <;> simp at h
  subst h; rfl

lemma step (b : Bool) : scanNextToken (before b) = .ok (some (afterS b)) := by
  have h : (scanNextToken (before b)).toOption.join.isSome = true := by cases b <;> native_decide
  unfold afterS P239.stepS
  rcases hh : scanNextToken (before b) with e | (_ | t) <;> rw [hh] at h <;> first | rfl | cases h

lemma indicator (b : Bool) : IndicatorStep (prep b) (afterS b) ':' := by
  apply (arms (step b) (pre b) (by cases b <;> native_decide) (by cases b <;> native_decide)
    (skip_eq (by cases b <;> native_decide)) (skip_eq (by cases b <;> native_decide))).resolve_right
  rintro ⟨h,-⟩
  have hh : skipped (scanNextToken_dispatchBlockIndicators (P146.ad (prep b)) ':') = false := by
    cases b <;> native_decide
  rw [h] at hh
  cases hh

lemma no_frames (b : Bool) : ¬ TFrames0 ⟨bad.toList, 0⟩ (afterS b) := by
  intro h
  have hn : scanNextToken (afterS b) = .ok none := by
    have hh : skipped (scanNextToken (afterS b)) = true := by cases b <;> native_decide
    exact skip_eq hh
  exact twoYaml_not_member ⟨_, finish_of_frames0 h hn (by cases b <;> native_decide)⟩

open L4YAML.Proofs.IndentStackCover (FrameLevel)
lemma both (b : Bool) :
    (before b).input = bad ∧ TFrames0 ⟨bad.toList, 0⟩ (before b) ∧ (before b).flowLevel = 0 ∧
    L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv (before b) ∧
    scanNextToken_preprocess (before b) = .ok (some (prep b, ':')) ∧
    IndicatorStep (prep b) (afterS b) ':' ∧ scanNextToken (before b) = .ok (some (afterS b)) ∧
    (afterS b).flowLevel = 0 ∧ (prep b).simpleKey.possible = true ∧
    (prep b).simpleKey.pos.offset = (prep b).offset ∧ (prep b).explicitKeyLine = none ∧
    (if b then (prep b).currentIndent = ((prep b).col : Int) ∧ levelsOf (prep b) = [FrameLevel.map (prep b).col]
     else (prep b).currentIndent < ((prep b).col : Int)) ∧
    ColonKey ⟨bad.toList, 0⟩ (before b) ∧
    ¬ TFrames0 ⟨bad.toList, 0⟩ (afterS b) ∧
    ¬ TFrames0At ⟨bad.toList, 0⟩ (before b) (afterS b) := by
  refine ⟨rfl, frames b, ?_, P203.akpi_of ?_, pre b, indicator b, step b, ?_, ?_, ?_, ?_, ?_,
    (fun p _ hp _ => .inr (.inr (.inl (by
      rw [P205.prepS_eq hp]
      cases b <;> native_decide)))), no_frames b,
    fun h => no_frames b (h.back_step (frames b) (step b) (pre b) ((indicator b).not_boundary (pre b)))⟩
  all_goals cases b <;> native_decide
#guard !P280.clear (before true) (prep true) && !P280.clear (before false) (prep false)
#print axioms frames
#print axioms no_frames
#print axioms both
end NoUnconditional
end Tests.AdversarialInstantiation
