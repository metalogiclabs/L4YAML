import CloseKeyRoute
import Tests.Guards.Proofs.TraceSidesCensus
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.CloseKeyRoute
open L4YAML.Proofs.IndentStackCover (FrameLevel)
namespace L4YAML.Tests.Guards.IndicatorCounterexample
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def input := ": !\n-"
def s0 := scanSeed input
def next (s : ScannerState) : ScannerState := match scanNextToken s with
  | .ok (some t) => t
  | _ => s
def prep (s : ScannerState) : ScannerState := match scanNextToken_preprocess s with
  | .ok (some (p,_)) => p
  | _ => s
def s1 := next s0
def s2 := next s1
def s3 := next s2
def p0 := prep s0
def p1 := prep s1
def p2 := prep s2

def okSomeB {α : Type} (x : Except ScanError (Option α)) : Bool := match x with | .ok (some _) => true | _ => false
def okU (x : Except ScanError Unit) : Bool := match x with | .ok _ => true | _ => false
def okN {α : Type} (x : Except ScanError (Option α)) : Bool := match x with | .ok none => true | _ => false
lemma okU_eq {x : Except ScanError Unit} (h : okU x = true) : x = .ok () := by cases x <;> simp [okU] at h ⊢
lemma okN_eq {α : Type} {x : Except ScanError (Option α)} (h : okN x = true) : x = .ok none := by cases x with
  | error e => simp [okN] at h
  | ok o => cases o <;> simp [okN] at h ⊢
lemma next_eq {s : ScannerState} (h : okSomeB (scanNextToken s) = true) : scanNextToken s = .ok (some (next s)) := by
  unfold next
  cases hx : scanNextToken s with
  | error e => simp [hx,okSomeB] at h
  | ok o => cases o <;> simp_all [okSomeB]
def preB (sc : ScannerState) (c : Char) : Bool := match scanNextToken_preprocess sc with
  | .ok (some (_,c')) => c' == c
  | _ => false
lemma pre_of {sc : ScannerState} {c : Char} (h : preB sc c = true) : scanNextToken_preprocess sc = .ok (some (prep sc,c)) := by
  unfold preB at h
  unfold prep
  cases hx : scanNextToken_preprocess sc with
  | error e => simp [hx] at h
  | ok o =>
    cases o with
    | none => simp [hx] at h
    | some pc =>
      obtain ⟨p,c'⟩ := pc
      simp only [hx,beq_iff_eq] at h
      simp [h]
def gatesB (sc p : ScannerState) (c : Char) : Bool :=
  okU (scanNextToken_checkDanglingNode sc p) && okU (scanNextToken_checkFlowValueIndent sc p) &&
    okN (scanNextToken_dispatchStructural p c) && okU (scanNextToken_checkNoPendingDirectives p) &&
    okU (scanNextToken_checkBareDocument p) && okN (scanNextToken_dispatchFlowIndicators (adOf p) c)
lemma indicator_of_ok {sc p s' : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hg : gatesB sc p c = true)
    (hn : okN (scanNextToken_dispatchBlockIndicators (adOf p) c) = false)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s') := by
  simp only [gatesB, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hg
  unfold scanNextToken at h_ok
  unfold adOf at *
  simp only [bind, Except.bind, pure, Except.pure, hp, okU_eq h1, okU_eq h2, okN_eq h3, okU_eq h4, okU_eq h5,
    okN_eq h6] at h_ok
  cases hx : scanNextToken_dispatchBlockIndicators
      (if p.allowDirectives then { p with allowDirectives := false, documentEverStarted := true } else p) c with
  | error e => simp [hx] at h_ok
  | ok o =>
    cases o with
    | none => simp [hx, okN] at hn
    | some t => simp only [hx] at h_ok; simpa using h_ok
lemma content_of_ok {sc p s' : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hg : gatesB sc p c = true)
    (h7 : okN (scanNextToken_dispatchBlockIndicators (adOf p) c) = true)
    (h8 : okU (scanNextToken_checkAdjacentValue (adOf p) c) = true)
    (h_ok : scanNextToken sc = .ok (some s')) :
    scanNextToken_dispatchContent (adOf p) c = .ok s' := by
  simp only [gatesB,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := hg
  unfold scanNextToken at h_ok
  unfold adOf at *
  simp only [bind, Except.bind,pure,Except.pure,hp,okU_eq h1,okU_eq h2,okN_eq h3,okU_eq h4,okU_eq h5,
    okN_eq h6,okN_eq h7,okU_eq h8] at h_ok
  cases hx : scanNextToken_dispatchContent
    (if p.allowDirectives then {p with allowDirectives := false, documentEverStarted := true} else p) c with
  | error e => simp [hx] at h_ok
  | ok t => simp only [hx] at h_ok; simpa using h_ok
lemma h01 : scanNextToken s0 = .ok (some s1) := next_eq (by native_decide)
lemma h12 : scanNextToken s1 = .ok (some s2) := next_eq (by native_decide)
lemma h23 : scanNextToken s2 = .ok (some s3) := next_eq (by native_decide)
lemma hp0 : scanNextToken_preprocess s0 = .ok (some (p0, ':')) := pre_of (by native_decide)
lemma hp1 : scanNextToken_preprocess s1 = .ok (some (p1, '!')) := pre_of (by native_decide)
lemma hp2 : scanNextToken_preprocess s2 = .ok (some (p2, '-')) := pre_of (by native_decide)
lemma hi0 : IndicatorStep p0 s1 ':' := ⟨by native_decide,indicator_of_ok hp0 (by native_decide) (by native_decide) h01⟩
lemma hi2 : IndicatorStep p2 s3 '-' := ⟨by native_decide,indicator_of_ok hp2 (by native_decide) (by native_decide) h23⟩
lemma hc1 : ContentStep p1 s2 '!' := by
  refine ⟨by native_decide,?_,content_of_ok hp1 (by native_decide) (by native_decide) (by native_decide) h12⟩
  intro h
  exact ((by native_decide : (adOf p1).col ≠ 0) h).elim
lemma hg0 : BlockGate p0 ':' := ⟨okN_eq (by native_decide),okN_eq (by native_decide)⟩
lemma hg2 : BlockGate p2 '-' := ⟨okN_eq (by native_decide),okN_eq (by native_decide)⟩
lemma s0f : s0.flowLevel = 0 := by native_decide
lemma s1f : s1.flowLevel = 0 := by native_decide
lemma s2f : s2.flowLevel = 0 := by native_decide
lemma s3f : s3.flowLevel = 0 := by native_decide
lemma path0 : ScanPrefix input s0 := .seed
lemma path1 : ScanPrefix input s1 := path0.step h01
lemma path2 : ScanPrefix input s2 := path1.step h12

lemma frames0 : TFrames0 ⟨input.toList,0⟩ s0 := scanSeed_frames0 input
lemma key0 : PropColonKey ⟨input.toList,0⟩ s0 := .inr (scanSeed_colonKey input)
lemma base0 : BaseStep input s0 s1 := ⟨h01,s0f,path0,(scanSeed_depth0 input).2,frames0,key0⟩
lemma frames1 : TFrames0 ⟨input.toList,0⟩ s1 := by
  have b := bundle_of_prefix path0
  exact (keyColon_of_colonKey frames0 key0.colonKey s0f b.akpi b.sound hp0 hi0
    (colonWalk_of_step b s0f hp0 hi0) h01).resolve_right
    (L4YAML.Tests.Guards.TraceColonRest.block_colon_owed_false base0 hp0 hg0 hi0)

def propLastB (s : ScannerState) : Bool := match s.tokens.back? with | some t => t.val.isNodeProperty | none => false
def nodeLastB (s : ScannerState) : Bool := match s.tokens.back? with | some t => t.val.isNodeBody || t.val == .flowSequenceEnd || t.val == .flowMappingEnd | none => false
lemma not_prop_of {s : ScannerState} (h : propLastB s = false) : ¬ PropLast s := by
  rintro ⟨t,ht,hv⟩; simp [propLastB,ht,hv] at h
lemma not_node_of {s : ScannerState} (h : nodeLastB s = false) : ¬ NodeLast s := by
  rintro ⟨t,ht,hv⟩; rcases hv with h' | h' | h' <;> simp [nodeLastB,ht,h'] at h
lemma not_prop1 : ¬ PropLast s1 := not_prop_of (by native_decide)
lemma not_node1 : ¬ NodeLast s1 := not_node_of (by native_decide)

lemma not_finished1 : ¬ FinishedLast s1 := fun h => h.elim not_node1 (fun h => not_prop1 h.1)
lemma not_content_owed1 : ¬ ContentOwed ⟨input.toList,0⟩ s1 p1 '!' := by
  rintro (⟨_,hres,_,_,_⟩ | ⟨hle,_⟩)
  · rcases hres with ⟨_,_,_,_,_,_,hf⟩ | hu | ⟨_,hpr,_⟩
    · exact not_finished1 hf
    · have h := hu.col hp1 (by decide) (.inl (by native_decide))
      have h1 : p1.col = 2 := by native_decide
      have h2 : L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s1 = 1 := by native_decide
      omega
    · exact not_prop1 hpr
  · have h1 : p1.col = 2 := by native_decide
    have h2 : p1.currentIndent = 0 := by native_decide
    omega
lemma frames2 : TFrames0 ⟨input.toList,0⟩ s2 :=
  ((contentOwed_of_frames0 frames1 s1f hp1 hc1).resolve_right not_content_owed1).back_step frames1 h12 hp1 hc1.not_boundary
lemma key2 : PropColonKey ⟨input.toList,0⟩ s2 := .inr (colonKey_iff_demand.mpr (fun h => by
  obtain ⟨p,t,hp,_,_,_,_⟩ := h
  rw [hp2] at hp
  cases hp))
lemma sdepth1 : SDepth0 ⟨input.toList,0⟩ s1 := SDepth0.step h01 s0f s1f (bundle_of_prefix path0) (scanSeed_depth0 input).2.2.1
lemma sdepth2 : SDepth0 ⟨input.toList,0⟩ s2 := SDepth0.step h12 s1f s2f (bundle_of_prefix path1) sdepth1
lemma base2 : BaseStep input s2 s3 := ⟨h23,s2f,path2,⟨frames2.depth0,sdepth2,bundle_of_prefix path2⟩,frames2,key2⟩

lemma prop2 : PropLast s2 := by
  have h : propLastB s2 = true := by native_decide
  unfold propLastB at h
  cases hh : s2.tokens.back? with
  | none => rw [hh] at h; cases h
  | some t => rw [hh] at h; exact ⟨t,hh,h⟩
lemma not_node2 : ¬ NodeLast s2 := not_node_of (by native_decide)
lemma owed2 : IndicatorOwed ⟨input.toList,0⟩ s2 p2 '-' := by
  refine .inr ⟨by native_decide, .inr (.inr ⟨?_, .inr (.inl prop2)⟩)⟩
  exact ⟨rfl,by native_decide,[],by native_decide⟩

/-- Not just a stopped decider: the exact current SideIndicatorRest is false at a
fully constructed BaseStep on an actual accepted five-character YAML input. -/
lemma sideIndicatorRest_refuted : ¬ SideIndicatorRest input := by
  intro h
  exact (h s2 s3 p2 '-' base2 s3f hp2 hg2 hi2 (.inl rfl) not_node2) owed2

lemma ok_exists {α : Type} {x : Except ScanError α} (h : x.toOption.isSome = true) : ∃ a, x = .ok a := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a,rfl⟩
lemma scan_accepts : ∃ toks, scan input = .ok toks := ok_exists (by native_decide)
lemma parse_accepts : ∃ docs, parseYaml input = .ok docs := ok_exists (by native_decide)

/-- Even the actual weaker universal census statement is refuted: the input
scans and parses. No strengthened hypothesis is used to obtain the witness. -/
lemma sideAll_indicatorRest_refuted : ¬ L4YAML.Tests.Guards.TraceSidesCensus.SideAll SideIndicatorRest := by
  intro h
  obtain ⟨toks,hs⟩ := scan_accepts
  exact sideIndicatorRest_refuted (h input toks hs (.inl parse_accepts))

/-- Paying all 25 sides of the present decomposition is mathematically impossible.
This is not a refutation of the trace leaf; the repaired witness proves that separately. -/
lemma original_trace_sides_refuted : ¬ TraceSides input :=
  fun h => sideIndicatorRest_refuted h.indicatorRest

#print axioms original_trace_sides_refuted
#print axioms sideIndicatorRest_refuted
#print axioms sideAll_indicatorRest_refuted
#eval s1.tokens.back?
#eval s2.tokens.back?
#eval (s2.currentIndent,p2.currentIndent,p2.col,levelsOf p2)


end L4YAML.Tests.Guards.IndicatorCounterexample
