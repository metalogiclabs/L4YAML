import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-! # Concrete instances of the corrected scanner fold

The mapping takes three successful steps, with the saved key in the first
state and the mapping frame in the next two. The empty sequence
passes through a flow opener and a base close.
Both end with an actual successful scan and its event trace.
-/

namespace FrameWitnesses
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.DocBridge L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def run (src : String) : Nat → ScannerState
  | 0 => scanSeed src
  | n+1 => let sc := run src n; (scanNextToken sc).toOption.join.getD sc

lemma moved (src : String) (n : Nat)
    (h : (scanNextToken (run src n)).toOption.join.isSome = true) :
    scanNextToken (run src n) = .ok (some (run src (n+1))) := by
  rw [run]
  cases hs : scanNextToken (run src n) with
  | error => rw [hs] at h; cases h
  | ok opt => cases opt with
    | none => rw [hs] at h; cases h
    | some => rfl

lemma rootMapBottom (cs : List Char) : ∀ sp_end ev, TBlockMapEntries 0 ⟨cs, 0⟩ sp_end ev →
    TResumeFrames (TLYamlStream ⟨cs, 0⟩) [] sp_end ([] ++ ev) :=
  fun sp_end ev h => .bottom _ _ (by
    simpa using TLYamlStream.bareRoute (GStar.nil _) sp_end ev
      (TBlockNode.blockMap 0 .blockIn 0 _ _ _ _ [] ev (.none _) (.startOfLine _ _ (.nil _)) h))

open L4YAML.Proofs.IndentStackCover (FrameLevel)
def s := run "a: b"
def root : SurfPos := ⟨['a',':',' ','b'],0⟩
def afterA : SurfPos := ⟨[':',' ','b'],1⟩
def afterColon : SurfPos := ⟨[' ','b'],2⟩
def donePos : SurfPos := ⟨[],4⟩
lemma stepA : scanNextToken (s 0) = .ok (some (s 1)) := moved _ 0 (by decide +kernel)
lemma stepC : scanNextToken (s 1) = .ok (some (s 2)) := moved _ 1 (by decide +kernel)
lemma stepB : scanNextToken (s 2) = .ok (some (s 3)) := moved _ 2 (by decide +kernel)
lemma reachedA : ScanPrefix "a: b" (s 1) := .step .seed stepA
lemma reachedC : ScanPrefix "a: b" (s 2) := reachedA.step stepC
lemma reachedB : ScanPrefix "a: b" (s 3) := reachedC.step stepB

lemma coords {sc : ScannerState} (path : ScanPrefix "a: b" sc) {sp : SurfPos}
    (hc : sc.col = sp.col) (cf : CharsFromOffset sc.input sc.offset sp.chars) :
    ScannerSurfCorr sc sp := by
  have ex : ∃ u, ScannerSurfCorr sc u := by
    clear hc cf
    induction path with
    | seed =>
      obtain ⟨_,_,sn,_,_,_,_,_,corr,_⟩ := scanSeed_frames0 "a: b"
      exact ⟨sn,corr⟩
    | step _ h ih =>
      obtain ⟨u,hu⟩ := ih
      exact ScanStrictCoupling.scanNextToken_corr _ _ hu _ h
  obtain ⟨u,hu⟩ := ex
  have chars := CharsFromOffset_unique hu.chars_from cf
  have col := hu.col_eq.trans hc
  have eq : u = sp := by cases u; cases sp; simp_all only
  exact eq ▸ hu

lemma corrA : ScannerSurfCorr (s 1) afterA := by
  apply coords reachedA (by decide +kernel)
  rw [show (s 1).input = "a: b" by decide +kernel, show (s 1).offset = 1 by decide +kernel]
  exact .cons _ (by decide +kernel) _ _ (by decide +kernel)
    (.cons _ (by decide +kernel) _ _ (by decide +kernel)
      (.cons _ (by decide +kernel) _ _ (by decide +kernel) (.at_end _ (by decide +kernel))))
lemma corrC : ScannerSurfCorr (s 2) afterColon := by
  apply coords reachedC (by decide +kernel)
  rw [show (s 2).input = "a: b" by decide +kernel, show (s 2).offset = 2 by decide +kernel]
  exact .cons _ (by decide +kernel) _ _ (by decide +kernel)
    (.cons _ (by decide +kernel) _ _ (by decide +kernel) (.at_end _ (by decide +kernel)))
lemma corrB : ScannerSurfCorr (s 3) donePos :=
  coords reachedB (by decide +kernel) (.at_end _ (by decide +kernel))
lemma keyA : TImplicitKey root afterA [] :=
  .yamlKey _ afterA _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0
    (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.none _)
lemma prefixBundle {input sc} (h : ScanPrefix input sc) : ScanBundle sc := by
  induction h with
  | seed => exact (scanSeed_depth0 input).2.2.2
  | step _ h ih => exact ih.step h

lemma keyFrames : TKeyFrames0 false root (s 1) := by
  have bundle := prefixBundle reachedA
  have lv : levelsOf (s 1) = [] := by decide +kernel
  unfold TKeyFrames0
  rw [lv]
  refine ⟨root,afterA,root,afterA,0,[],[],[],
    ⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _),by decide +kernel⟩,corrA,?_,.nil _,
    ?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,bundle.base,bundle.mono,nofun⟩
  · intro sp h
    unfold afterA at h
    cases h with
    | nil => exact keyA
    | cons => rename_i hw _; cases hw
  · rintro _ _ ⟨_,h⟩
    exact (by decide +kernel : (s 1).peek? ≠ some '#') h
  · intro u e he
    exact TResumeFrames.mapOpen (rootMapBottom _) (.zero _) he

lemma park {sc : ScannerState} {sn : SurfPos} (path : ScanPrefix "a: b" sc)
    (corr : ScannerSurfCorr sc sn)
    (ev : goOut sc.tokens.toList [] = ([],[]))
    (nd : sc.allowDirectives = false) (off : 0 < sc.offset) (nc : sc.peek? ≠ some '#') (col : sc.col ≠ 0)
    (close : ∀ mid, SSLComments sn mid → TResumeFrames (TLYamlStream root) (levelsOf sc) mid []) :
    TFrames0 root sc := by
  have b := prefixBundle path
  exact ⟨false,root,sn,[],[],[],⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _),ev⟩,
    .pendingContent _ _ _ _ _ close (.nil _) (fun _ _ h => nc h.2) off nd,corr,nofun,
    (fun h => by rw [nd] at h; cases h),b.base,b.mono,fun h => (col h).elim⟩

lemma frameA : TFrames0 root (s 1) := by
  apply park reachedA corrA <;> try decide +kernel
  intro mid h
  rw [show levelsOf (s 1) = [] by decide +kernel]
  exact .bottom _ _ (TLYamlStream.bareRoute (.nil _) _ []
    (.flowInBlock 0 .blockIn root root afterA mid [] (.inline _ _ _ (.startOfLine _))
      (.content _ _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _
        (.nonIndicator _ 'a' _ 0 (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)))) h))

lemma frameC : TFrames0 root (s 2) := by
  apply park reachedC corrC <;> try decide +kernel
  intro mid h
  rw [show levelsOf (s 2) = [FrameLevel.map 0] by decide +kernel]
  exact TResumeFrames.mapOpen (rootMapBottom _) (.zero _)
    (.implicitKeyEmpty 0 root afterA afterColon mid [] keyA (.mk _ _) h)

lemma frameB : TFrames0 root (s 3) := by
  apply park reachedB corrB <;> try decide +kernel
  intro mid h
  rw [show levelsOf (s 3) = [FrameLevel.map 0] by decide +kernel]
  exact TResumeFrames.mapOpen (rootMapBottom _) (.zero _)
    (.implicitKeyNode 0 root afterA afterColon mid [] [] keyA (.mk _ _)
      (.flowInBlock 1 .blockOut afterColon ⟨['b'],3⟩ donePos mid []
        (.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ 2) (.nil _))))
        (.content _ _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _
          (.nonIndicator _ 'b' _ 3 (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)))) h))

lemma noStep3 {t} (h : scanNextToken (s 3) = .ok (some t)) : False := by
  have hn : (scanNextToken (s 3)).toOption.join.isSome = false := by decide +kernel
  rw [h] at hn
  cases hn

lemma stages {sc t} (path : ScanPrefix "a: b" sc) (h : scanNextToken sc = .ok (some t)) :
    t = s 1 ∨ t = s 2 ∨ t = s 3 := by
  induction path generalizing t with
  | seed => exact .inl (Option.some.inj (Except.ok.inj (h.symm.trans stepA)))
  | step _ prev ih =>
    rcases ih prev with rfl|rfl|rfl
    · exact .inr (.inl (Option.some.inj (Except.ok.inj (h.symm.trans stepC))))
    · exact .inr (.inr (Option.some.inj (Except.ok.inj (h.symm.trans stepB))))
    · exact (noStep3 h).elim

lemma mapGap : FramesColonGap (fun _ => False) (fun _ => False) "a: b" where
  block := by
    intro sc t h _ _ _ _ _ path
    have hf : TFrames0 root t := by
      rcases stages path h with rfl|rfl|rfl
      · exact frameA
      · exact frameC
      · exact frameB
    refine ⟨fun _ _ _ _ => hf, ?_⟩
    intro _ _
    rcases stages path h with rfl|rfl|rfl
    · exact fun _ _ _ _ => .inl ⟨false,keyFrames⟩
    · exact colonKey_of_allowed (by decide +kernel) (by decide +kernel)
    · intro q v hq _
      have hn : (scanNextToken_preprocess (s 3)).toOption.join.isSome = false := by decide +kernel
      rw [hq] at hn
      cases hn
  flowOpen := by
    intro sc t h _ pos _ _ _ path
    exfalso
    rcases stages path h with rfl|rfl|rfl <;> exact (by decide +kernel : ¬ _) pos

  flowStep := fun _ _ _ _ _ bad => bad.elim
  flowClose := fun _ _ _ _ _ _ bad => bad.elim

lemma viaFold {tokens} (h : scan "a: b" = .ok tokens) : TraceOf "a: b" (tokenEvents tokens) :=
  scan_trace_of_gap _ _ mapGap.framesKeyGap.framesFlowGap.framesGap.gap h

lemma concrete {input : String} {KR KS : ScannerState → Prop} (g : FramesColonGap KR KS input) (ok : (scan input).toOption.isSome = true) :
    ∃ tokens, scan input = .ok tokens ∧ TraceOf input (tokenEvents tokens) := by
  cases h : scan input with
  | error => rw [h] at ok; cases ok
  | ok tokens => exact ⟨tokens,rfl,scan_trace_of_gap _ _ g.framesKeyGap.framesFlowGap.framesGap.gap h⟩

lemma acceptedMapping : ∃ tokens, scan "a: b" = .ok tokens ∧ TraceOf "a: b" (tokenEvents tokens) :=
  concrete mapGap (by decide +kernel)

lemma listGap : FramesColonGap (fun sc => sc = run "[]" 1) (fun _ => True) "[]" := by
  have openStep := moved "[]" 0 (by decide +kernel)
  have closeStep := moved "[]" 1 (by decide +kernel)
  have endStep : (scanNextToken (run "[]" 2)).toOption.join.isSome = false := by decide +kernel
  have short : ∀ {sc}, ScanPrefix "[]" sc →
      sc = run "[]" 0 ∨ sc = run "[]" 1 ∨ sc = run "[]" 2 := by
    intro sc path
    induction path with
    | seed => exact .inl rfl
    | step _ h ih =>
      rcases ih with rfl|rfl|rfl
      · exact .inr (.inl (Option.some.inj (Except.ok.inj (h.symm.trans openStep))))
      · exact .inr (.inr (Option.some.inj (Except.ok.inj (h.symm.trans closeStep))))
      · rw [h] at endStep
        cases endStep
  have seedOnly : ∀ {sc next}, ScanPrefix "[]" sc → sc.flowLevel = 0 →
      scanNextToken sc = .ok (some next) → sc = run "[]" 0 := by
    intro sc next path zero h
    rcases short path with rfl|rfl|rfl
    · rfl
    · exact ((by decide +kernel : (run "[]" 1).flowLevel ≠ 0) zero).elim
    · rw [h] at endStep
      cases endStep
  constructor
  · intro sc next h z z' _ _ _ path
    rw [seedOnly path z h,openStep] at h
    cases h
    exact ((by decide +kernel : (run "[]" 1).flowLevel ≠ 0) z').elim
  · intro sc next h z pos d t k path
    obtain rfl := seedOnly path z h
    rw [openStep] at h
    cases h
    have nosep : ¬ NextIsSep (scanSeed "[]") := by
      unfold NextIsSep
      rw [show (scanSeed "[]").peek? = some '[' by decide +kernel]
      decide
    have clean : ¬ OpenResidue (scanSeed "[]") := by
      unfold OpenResidue
      decide +kernel
    have bad : ¬ (OpenResidue (scanSeed "[]") ∨ OpenFinished ⟨"[]".toList,0⟩ (scanSeed "[]") ∨
        ∃ p c, scanNextToken_preprocess (scanSeed "[]") = .ok (some (p,c)) ∧
          OpenUnderRun ⟨"[]".toList,0⟩ (scanSeed "[]") p c) := by
      rintro (r | ⟨_, _, _, _, _, positive⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, sep, _⟩)
      · exact clean r
      · exact (by decide +kernel : ¬ 0 < (scanSeed "[]").offset) positive
      · exact nosep sep
    exact ⟨fun q => (bad (.inr q)).elim, fun q => (bad q).elim, rfl, fun _ _ _ _ => trivial⟩
  · intro sc next h _ pos eq
    rw [eq,closeStep] at h
    cases h
    exact ((by decide +kernel : ¬ 1 ≤ (run "[]" 2).flowLevel) pos).elim
  · intro sc next h _ _ _ eq
    rw [eq,closeStep] at h
    cases h
    refine ⟨fun hz => ((by decide +kernel : (run "[]" 2).col ≠ 0) hz.1).elim, ?_⟩
    intro _ q v hq _
    have hn : (scanNextToken_preprocess (run "[]" 2)).toOption.join.isSome = false := by decide +kernel
    rw [hq] at hn
    cases hn

lemma acceptedList : ∃ tokens, scan "[]" = .ok tokens ∧ TraceOf "[]" (tokenEvents tokens) :=
  concrete listGap (by decide +kernel)

#print axioms acceptedMapping
#print axioms acceptedList

end FrameWitnesses
namespace FalsePark
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.DocBridge L4YAML.Proofs.CouplingBridge

/-- Even the complete frames predicate can lose its stream start. -/
lemma arbitraryStart {sc : ScannerState} {sn : SurfPos} (corr : ScannerSurfCorr sc sn)
    (handles : (goOut sc.tokens.toList []).2 = []) (nd : sc.allowDirectives = false)
    (off : 0 < sc.offset) (nc : sc.peek? ≠ some '#') (col : sc.col ≠ 0)
    (base : IndentStackBase.SentinelBase sc) (mono : IndentStackMono.Mono sc)
    (blocked : ∀ mid, ¬ SSLComments sn mid) (input : List Char) :
    TFrames0 ⟨input,0⟩ sc := by
  refine ⟨false,⟨input,0⟩,sn,[],(goOut sc.tokens.toList []).1,[],
    ⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _),Prod.ext rfl handles⟩,
    .pendingContent _ _ _ _ _ (fun mid h => (blocked mid h).elim) (.nil _)
      (fun _ _ h => nc h.2) off nd,corr,nofun,
    (fun h => by rw [nd] at h; cases h),base,mono,fun h => (col h).elim⟩

open FrameWitnesses
/-- The reachable cursor at the colon in "a: b" admits every stream start. -/
lemma atColon (input : List Char) : TFrames0 ⟨input,0⟩ (s 1) := by
  have b := prefixBundle reachedA
  refine arbitraryStart corrA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) b.base b.mono ?_ input
  intro mid h
  unfold afterA at h
  cases h with
  | withComment _ _ _ hline _ =>
    cases hline with
    | withSep _ _ _ sep _ _ =>
      cases sep with
      | whites => rename_i plus; cases plus with
        | mk => rename_i one _; cases one
    | noSep _ hb => cases hb with
      | «break» _ _ br => cases br

#print axioms arbitraryStart
#print axioms atColon
end FalsePark
