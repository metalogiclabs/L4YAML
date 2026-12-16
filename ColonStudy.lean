import Tests.AdversarialInstantiation

/- Row 12 research only. The scanner-to-TraceOf direction via scan_trace_of_gap,
   FramesGap.gap, P278.colonKey_of_clear and P276.off_owed. The check is sufficient
   only. Failure leaves the input unclassified. Run with lake env lean ColonStudy.lean
   after lake build Tests.AdversarialInstantiation. -/

namespace Tests.AdversarialInstantiation.ColonStudy
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open P203

/-- The compact colon owes a park even though its frames are already provable. -/
lemma compact :
    ColonOwed ⟨dashColonA.toList, 0⟩ (P182.afterSeedStep dashColonA) (prepOf dashColonA) ∧
    TFrames0 ⟨dashColonA.toList, 0⟩ (postOf dashColonA ':') := by
  refine ⟨.inl ⟨.inr ?_, .inl (by native_decide)⟩, dashColonA_frames⟩
  have hl : levelsOf (P182.afterSeedStep dashColonA) = [FrameLevel.seq 0] := by native_decide
  refine ⟨⟨dashColonA.toList, 0⟩, ⟨[' ', ':', ' ', 'a'], 1⟩, [], 1, [],
    ⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _), by native_decide⟩,
    ⟨.cons _ (by native_decide) ' ' _ (by native_decide) (.cons _ (by native_decide) ':' _ (by native_decide) (.cons _ (by native_decide) ' ' _ (by native_decide) (.cons _ (by native_decide) 'a' _ (by native_decide) (.at_end _ (by native_decide))))),
      by native_decide, by native_decide, ⟨['-'], by native_decide⟩, by native_decide,
      lineCol_of (['-']) (by native_decide) (by native_decide)⟩,
    .block 0 [] (fun sp_mid ev_n h => ?_), ⟨by native_decide, by native_decide⟩, ?_⟩
  · rw [hl]
    refine TResumeFrames.imp (P := TFreeStream ⟨['-', ' ', ':', ' ', 'a'], 0⟩ ⟨['-', ' ', ':', ' ', 'a'], 0⟩) (Q := TDocStream _ _) (fun _ _ f _ => f (free_of_noTriple (by decide))) ?_
    simpa using TResumeFrames.seqOpen (P147.rootSeqBottom _) (.zero _) (GLit.mk [' ', ':', ' ', 'a'] 0)
      (gnotSpace _ _) h
  · have hp : (P182.afterSeedStep dashColonA).peek? = some ' ' := by native_decide
    unfold L4YAML.Proofs.StreamAccum.NextIsSep
    rw [hp]
    decide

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


def notColon (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) => c != ':'
  | _ => true

def passes (s t : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p,c)) =>
    !p.directivesPresent && !atDocumentBoundary (P146.ad p) &&
    skipped (scanNextToken_dispatchStructural p c) &&
    skipped (scanNextToken_dispatchFlowIndicators (P146.ad p) c) &&
    decide (p.currentIndent < (p.col : Int)) &&
    match scanNextToken_dispatchBlockIndicators (P146.ad p) c with
    | .ok (some _) =>
      c == ':' && t.simpleKeyAllowed && p.explicitKeyLine == none &&
      ((p.simpleKey.pos.offset != p.offset && p.simpleKey.possible &&
        (decide (p.currentIndent < (p.simpleKey.pos.col : Int)) ||
         decide ((levelsOf s).head? = some (FrameLevel.map s.simpleKey.pos.col)))) ||
        (!P269.nodeLastB s && (s.peek? == some ':' || s.needIndentCheck)))
    | .ok none =>
      c != '&' && c != '!' && c != '*' && !P269.nodeLastB s && P278.noTabB p &&
      decide (L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s ≤ p.col) &&
      (notColon t || P278.clearB s p t c)
    | _ => false
  | _ => false

def checkSteps : Nat → ScannerState → Bool
  | 0, _ => false
  | n+1, s =>
    match scanNextToken s with
    | .ok none => true
    | .ok (some t) => t.flowLevel == 0 && passes s t && checkSteps n t
    | _ => false

def ready (s : ScannerState) := ∃ n, checkSteps n s = true

lemma next {s t : ScannerState} (h : scanNextToken s = .ok (some t)) (hr : ready s) :
    t.flowLevel = 0 ∧ passes s t = true ∧ ready t := by
  obtain ⟨_|n, hn⟩ := hr
  · cases hn
  simp only [checkSteps, h, Bool.and_eq_true, beq_iff_eq] at hn
  exact ⟨hn.1.1, hn.1.2, n, hn.2⟩

lemma gap {input : String} (h : ready (scanSeed input)) :
    FramesGap (fun s => ColonKey ⟨input.toList, 0⟩ s ∧ ready s) (fun _ => False) input where
  seed := ⟨scanSeed_colonKey input, h⟩
  flowStep := fun _ _ _ _ _ hf => hf.elim
  flowClose := fun _ _ _ _ _ _ hf => hf.elim
  flowOpen := fun _ _ ho _ hf _ _ hr => by have := (next ho hr.2).1; omega
  block := by
    rintro s t ho hz ht hd hf ⟨hk,hr⟩
    obtain ⟨-, ha, hn⟩ := next ho hr
    obtain ⟨p,c,hp,-⟩ := scanNextToken_keyStack ho
    simp only [passes, hp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha
    obtain ⟨⟨⟨⟨⟨hdp,hb⟩,hs⟩,hflow⟩,hgt⟩,ha⟩ := ha
    rcases arms ho hp hdp hb (skip_eq hs) (skip_eq hflow) with hi | ⟨hbi,hc⟩
    · have hbi : scanNextToken_dispatchBlockIndicators (P146.ad p) c = .ok (some t) := hi.2
      simp only [hbi, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne] at ha
      obtain ⟨⟨⟨rfl,ha⟩,he⟩,hdj⟩ := ha
      refine ⟨fun _ _ _ => ?_, colonKey_of_allowed ht ha, hn⟩
      rcases hdj with ⟨⟨hne,hposs⟩,htop⟩ | ⟨hl,hsep⟩
      · exact (keyColon_of_colonKey hf hk hz hd.2.2.akpi hp hi ho).resolve_right
          (P276.off_owed hne hposs hgt (by intro l hl; rw [he] at hl; cases hl) htop)
      · apply TFrames0At.back_step hf ho hp (hi.not_boundary hp)
        apply (colonOpen_of_frames0 hf hz hd.2.2.akpi hp hi).resolve_right
        rintro ((⟨_,_,_,_,_,_,hlast⟩ | ⟨_,_,_,_,_,_,_,_,hfl,hsp⟩) | hle | ⟨l,hl',-⟩)
        · exact P269.not_nodeLast_of hl hlast
        · rcases hsep with hpk | hcheck
          · unfold L4YAML.Proofs.StreamAccum.NextIsSep at hsp
            rw [hpk] at hsp
            exact absurd hsp (by decide)
          · rw [hfl.1] at hcheck; cases hcheck
        · omega
        · rw [he] at hl'; cases hl'
    · simp only [hbi, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        bne_iff_ne] at ha
      obtain ⟨⟨⟨⟨⟨⟨ha,hi⟩,hs⟩,hl⟩,htab⟩,hm⟩,hdj⟩ := ha
      refine ⟨fun _ hcontent _ => ?_, ?_, hn⟩
      · rcases hcontent p c hp hc with (⟨_,_,_,_,_,_,hlast⟩ | hu | ⟨he|he|he,-⟩) | hle
        · exact (P269.not_nodeLast_of hl hlast).elim
        · rcases hu.landing (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) with hlt | htab'
          · omega
          · exact (P278.noTab_sound htab htab').elim
        · contradiction
        · contradiction
        · contradiction
        · omega
      · rcases hdj with hx | hx
        · intro _ _ hp' _
          simp [notColon, hp'] at hx
        · exact P278.colonKey_of_clear hf hz hp hc ho hx

lemma trace {input : String} {tokens : Array (Positioned YamlToken)}
    (h : ready (scanSeed input)) (hs : scan input = .ok tokens) : TraceOf input (tokenEvents tokens) :=
  scan_trace_of_gap input tokens (gap h).gap hs

def valid (s : String) := checkSteps (s.utf8ByteSize + 2) (scanSeed s)

#guard !checkSteps 0 (scanSeed "") && checkSteps 1 (scanSeed "") && !checkSteps 1 (scanSeed "a") && checkSteps 2 (scanSeed "a")
#guard !valid "[a]" && !valid "- : a" && !valid "a: b\nc: d"
#guard valid "a: b" && valid ": b" && valid "a:\n  b: c"

lemma mapping : ∃ tokens, scan "a: b" = .ok tokens ∧ TraceOf "a: b" (tokenEvents tokens) := by
  have ha : (scan "a: b").toOption.isSome = true := by native_decide
  cases he : scan "a: b" with
  | error e => rw [he] at ha; cases ha
  | ok ts => exact ⟨ts, rfl, trace ⟨6, by native_decide⟩ he⟩

def corpus (rows : List String) : Nat × Nat × Nat × Nat := Id.run do
  let mut ok := 0
  let mut seen := 0
  let mut inher := 0
  let mut self := 0
  for s in rows do
    if valid s && (scan s).toOption.isSome then
      ok := ok + 1
      for (pre,post) in (P107.stepsOf s).getD [] do
        if P180.armOf pre post == "colon" then
          seen := seen + 1
          let p := P205.prepS pre
          if p.simpleKey.pos.offset == p.offset then self := self + 1
          else inher := inher + 1
  return (ok, seen, inher, self)

#guard (scan dashColonA).toOption.isSome && preB dashColonA ':' && stepB dashColonA ':'
#eval ["a: b", "a:\n  b: c", "a: b\nc: d", ": b", "- : a", "[a]", "a:"].map valid
#guard corpus (P113.allRows ++ P118.extraRows ++ P135.extraRows) == (87, 34, 26, 8)
#eval corpus (P113.allRows ++ P118.extraRows ++ P135.extraRows)
#print axioms compact
#print axioms trace
#print axioms mapping
end Tests.AdversarialInstantiation.ColonStudy
