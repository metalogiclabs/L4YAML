/-
Research prototype on NASA/JPL L4YAML PR 411 a7efe3f8.
P158/P159 witnesses below reproduce upstream source under OwnerWitness.
The new contribution begins with newMapColonRoute and ImplicitKeyHandoff,
and ties the existing fold to actual block transitions on one concrete input.
This is a focused proof experiment, not production integration.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import L4YAML.Scanner.Scanner
public meta import L4YAML.CapstoneAttr
import all L4YAML.Proofs.Production.ScalarProduction
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.StructureProduction
import all L4YAML.Proofs.Scanner.BlockScalarIndentFloor
import all L4YAML.Proofs.Scanner.ScannerPlainContent
import all L4YAML.Proofs.Scanner.ScannerPlainScalar
import all L4YAML.Proofs.Scanner.ScannerProofs
public section

/- Research boundary: this supplies the colon consumer for a NEW mapping.
It does not produce the key or the mapping route from scanner reachability.
Capstone path: colon_step -> ScanTraceGap.block -> scan_trace_of_gap -> Group 7.7.
-/
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

namespace FlowBlockResearch

/-- A newly opened mapping can consume an already completed grammatical key.
All nesting and properties are represented by the supplied TImplicitKey.
The route is retained from BEFORE the key, rather than recovered from a closed stream. -/
lemma newMapColonRoute {n : Nat} {sp_start sp sp_key sp_colon : SurfPos}
    {ev_pre ev_key : List Event}
    (route : ∀ finish events, TBlockMapEntries n sp finish events →
      TLYamlStream sp_start finish (ev_pre ++ events))
    (indent : SIndent n sp sp_key)
    (key : TImplicitKey sp_key sp_colon ev_key) :
    TPendingNode.IndicatorRoute sp_start sp_colon (ev_pre ++ ev_key) ':' := by
  refine .colon n ?_
  intro after finish events colon value
  have entry := TBlockMapEntry.implicitKeyNode n sp_key sp_colon after finish ev_key events key colon value
  simpa [List.append_assoc] using route finish (ev_key ++ events)
    (TBlockMapEntries.single n sp sp_key finish (ev_key ++ events) indent entry)

#print axioms newMapColonRoute
end FlowBlockResearch

namespace OwnerWitness
namespace P158
section A
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PreprocessIndentStable
lemma seed_accum (input : String) (st : ScannerState)
    (h_st : st = (match (ScannerState.mk' input |>.emit .streamStart).peek? with
      | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
      | _ => ScannerState.mk' input |>.emit .streamStart)) :
    ∃ sp, SLYamlStream ⟨input.toList, 0⟩ sp ∧ ScannerCorrectness.KeysBehindCursor st ∧
      StaleCursorFloor.StaleKeyCursorFloor st ∧
      FlowStackK ⟨input.toList, 0⟩ st st.flowLevel st.flowStack (tailOf st.tokens) sp sp ∧
      PendingNode st false ⟨input.toList, 0⟩ sp sp ∧ ScannerSurfCorr st sp ∧ ¬ st.flowLevel ≥ 1 ∧
      IndentStackBase.SentinelBase st ∧ IndentStackMono.Mono st ∧ PendingKeySound.Sound st ∧
      ColFloor.ColFloor st ∧ ScalarWalkColFloor.LiveKeyTop st := by
  subst h_st
  obtain ⟨sp, h_stream, h_corr, h_col, h_prefix⟩ := initial_stream_and_prefix input
  refine ⟨sp,
    h_stream,
    -- Item 81: the seed's keys are vacuously behind — `mk'` saves nothing and
    -- neither the `streamStart` emission nor §5.2's BOM touches key or stack.
    (by
      have h_sk0 : ((ScannerState.mk' input).emit YamlToken.streamStart).simpleKey.possible
          = false := by simp [ScannerState.emit, ScannerState.mk']
      have h_ss0 : ((ScannerState.mk' input).emit YamlToken.streamStart).simpleKeyStack
          = #[] := by simp [ScannerState.emit, ScannerState.mk']
      have h_base : ∀ s : ScannerState, s.simpleKey.possible = false →
          s.simpleKeyStack = #[] → ScannerCorrectness.KeysBehindCursor s := by
        intro s h1 h2
        constructor
        · intro hp; rw [h1] at hp; cases hp
        · intro j hj; rw [h2] at hj; exact absurd hj (by simp)
      split
      · exact h_base _
          (by rw [ScannerCorrectness.consumeBOM_preserves_simpleKey]; exact h_sk0)
          (by rw [ScannerCorrectness.consumeBOM_preserves_simpleKeyStack]; exact h_ss0)
      · exact h_base _ h_sk0 h_ss0),
    -- Item 123: same seed, same reason — no key is live.
    (by
      have h_sk0 : ((ScannerState.mk' input).emit YamlToken.streamStart).simpleKey.possible
          = false := by simp [ScannerState.emit, ScannerState.mk']
      split
      · exact StaleCursorFloor.StaleKeyCursorFloor.of_cleared
          (by rw [ScannerCorrectness.consumeBOM_preserves_simpleKey]; exact h_sk0)
      · exact StaleCursorFloor.StaleKeyCursorFloor.of_cleared h_sk0),
    ?_,
    -- Item 35: the seed parks at a LINE START — the stream's own, after the
    -- BOM if there is one (§5.2 spends no column).  That is the whole of the
    -- block-context side of `noPending`'s `h_col`.
    -- Item 76: …and the seed's SAVE is armed, because `ScannerState.mk'` arms it
    -- and neither the `streamStart` emission nor §5.2's BOM touches the flag.
    -- **Item 223: …and the seed's SAVED KEY is down**, which is the conjunct the
    -- tightened field asks for — and which THIS `refine` has been proving twice
    -- already, at item 81's `KeysBehindCursor` and item 123's stale-cursor floor
    -- (`h_sk0`, both above).  The fact was in hand at the park both times and
    -- the park was handed the flag alone.
    (PendingNode.noPending ⟨input.toList, 0⟩ sp (Or.inl h_col)
      (Or.inl (by
        have h_emit : ((ScannerState.mk' input).emit YamlToken.streamStart).simpleKeyAllowed
            = true := by simp [ScannerState.emit, ScannerState.mk']
        have h_sk0 : ((ScannerState.mk' input).emit YamlToken.streamStart).simpleKey.possible
            = false := by simp [ScannerState.emit, ScannerState.mk']
        split
        · refine ⟨?_, ?_⟩
          · show ({ (((ScannerState.mk' input).emit YamlToken.streamStart)).advance with
                col := 0 } : ScannerState).simpleKeyAllowed = true
            show (((ScannerState.mk' input).emit YamlToken.streamStart)).advance.simpleKeyAllowed
              = true
            rw [ScannerCorrectness.advance_preserves_simpleKeyAllowed]; exact h_emit
          · rw [ScannerCorrectness.consumeBOM_preserves_simpleKey]; exact h_sk0
        · exact ⟨h_emit, h_sk0⟩))
      -- Item 116: the seed's `h_nodoc` is the real payment — the witness is
      -- `initial_stream_and_prefix`'s own last conjunct, and the premise is
      -- ignored because the seed holds it unconditionally.
      (fun _ => h_prefix)
      -- Item 186: and the seed's `h_noek`, paid the way `h_arm` is —
      -- `ScannerState.mk'` writes the register `none`, the `streamStart`
      -- emission carries it, and §5.2's BOM advance carries it too.
      (fun _ => by
        have h_emit : ((ScannerState.mk' input).emit YamlToken.streamStart).explicitKeyLine
            = none := by simp [ScannerState.emit, ScannerState.mk']
        split
        · show ({ (((ScannerState.mk' input).emit YamlToken.streamStart)).advance with
              col := 0 } : ScannerState).explicitKeyLine = none
          show (((ScannerState.mk' input).emit YamlToken.streamStart)).advance.explicitKeyLine
            = none
          rw [ExplicitKeyCoupling.advance_preserves_explicitKeyLine]; exact h_emit
        · exact h_emit)
      -- Item 208: and the seed's `h_ntop`, paid the way `h_arm` and `h_noek`
      -- are — `ScannerState.mk'` leaves the indent stack EMPTY, where
      -- `currentIndent` reads the stream level `-1`, and neither the
      -- `streamStart` emission nor §5.2's BOM advance pushes anything.  This
      -- is the one producer of the eight that pays a witness rather than a
      -- refutation, and the only one the instrument's raw error list splits:
      -- its three arguments are `by` blocks, so a missing field breaks four
      -- times and the naive census reads 11 for a constructor with 8.
      (fun _ => by
        have h_emit : ((ScannerState.mk' input).emit YamlToken.streamStart).currentIndent
            < 0 := by
          simp [ScannerState.currentIndent, ScannerState.emit, ScannerState.mk']
        split
        · show ({ (((ScannerState.mk' input).emit YamlToken.streamStart)).advance with
              col := 0 } : ScannerState).currentIndent < 0
          show (((ScannerState.mk' input).emit YamlToken.streamStart)).advance.currentIndent
            < 0
          rw [currentIndent_of_indents_eq
            (ScannerLoopInvariant.advance_indents _)]
          exact h_emit
        · exact h_emit)
      (fun _ hne => absurd h_col hne)),
    h_corr,
    (fun hge => absurd hge (by
      -- the seed scanner is at flow level 0, so the flow-interior conjunct is vacuous
      split <;>
        simp [consumeBOM_flowLevel, ScannerCorrectness.emit_preserves_flowLevel,
          ScannerState.mk'])),
    -- Item 146: the seed's stack IS the sentinel, and neither the `streamStart`
    -- emission nor §5.2's BOM touches it.
    (by
      have h_emit : IndentStackBase.SentinelBase
          ((ScannerState.mk' input).emit YamlToken.streamStart) :=
        (IndentStackBase.mk'_base input).of_indents_eq (ScannerContracts.emit_indents _ _)
      split
      · exact h_emit.of_indents_eq (by
          show ({ ((ScannerState.mk' input).emit YamlToken.streamStart).advance with
            col := 0 } : ScannerState).indents = _
          exact CouplingBridge.advance_indents _)
      · exact h_emit),
    -- Item 147: and the seed's stack is monotone for the same reason — a
    -- one-entry stack has no consecutive pair to order.
    (by
      have h_emit : IndentStackMono.Mono
          ((ScannerState.mk' input).emit YamlToken.streamStart) :=
        (IndentStackMono.mk'_mono input).of_indents_eq (ScannerContracts.emit_indents _ _)
      split
      · exact h_emit.of_indents_eq (by
          show ({ ((ScannerState.mk' input).emit YamlToken.streamStart).advance with
            col := 0 } : ScannerState).indents = _
          exact CouplingBridge.advance_indents _)
      · exact h_emit),
    -- Item 339: the seed's pending-key carrier and column floor — `mk'` has no
    -- pending key, an empty flow stack and the stream level `-1` under column 0;
    -- the `streamStart` emission and §5.2's BOM advance keep all of it.
    (by
      split
      · exact ColFloor.seed_bom_sound input
      · exact ColFloor.seed_sound input),
    (by
      split
      · exact ColFloor.seed_bom_colfloor input ‹_›
      · exact ColFloor.seed_colfloor input),
    (by
      split
      · exact ColFloor.seed_bom_LiveKeyTop input
      · exact ColFloor.seed_LiveKeyTop input)⟩
  -- B.4β: the initial scanner has `flowLevel = 0` (fresh `mk'`, `emit`/`advance`
  -- preserve it), so the empty flow stack is `nil` (depth 0); its frame-tail
  -- index is free (9b(ii)).
  split
  · rw [consumeBOM_flowLevel, ScannerCorrectness.consumeBOM_preserves_flowStack,
        ScannerCorrectness.emit_preserves_flowStack]
    exact ⟨0, 0, #[], none, ScannerState.mk' input, FlowStackB.nil sp _,
      (by simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk']),
      fun h => absurd h (by simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk']),
      fun h => absurd h (by simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk']),
      Nat.zero_le _,
      fun h => absurd h (by
      simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk'])⟩
  · rw [ScannerCorrectness.emit_preserves_flowStack]
    exact ⟨0, 0, #[], none, ScannerState.mk' input, FlowStackB.nil sp _,
      (by simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk']),
      fun h => absurd h (by simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk']),
      fun h => absurd h (by simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk']),
      Nat.zero_le _,
      fun h => absurd h (by
      simp [ScannerCorrectness.emit_preserves_flowLevel, ScannerState.mk'])⟩

end A
section B
open L4YAML L4YAML.Scanner L4YAML.Proofs L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerPlainScalar L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers L4YAML.Proofs.ScannerProofs
lemma seed_flow_inv (input : String) (st : ScannerState)
    (h_st : st = (match (ScannerState.mk' input |>.emit .streamStart).peek? with
      | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
      | _ => ScannerState.mk' input |>.emit .streamStart)) :
    FlowContextPSV st.tokens ∧ FlowNestingInv st ∧ AllKeysPlaceholderInv st := by
  subst h_st
  refine ⟨
    (by -- FlowContextPSV for initial state (1 token: .streamStart, not plain)
        have h_tok_eq : (match (ScannerState.mk' input |>.emit .streamStart).peek? with
            | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
            | _ => ScannerState.mk' input |>.emit .streamStart).tokens =
            (ScannerState.mk' input |>.emit .streamStart).tokens := by
          split
          · exact L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens _
          · rfl
        suffices h_suf : FlowContextPSV (ScannerState.mk' input |>.emit .streamStart).tokens by
          exact Eq.mpr (congrArg FlowContextPSV h_tok_eq) h_suf
        intro i hi h_flow
        have h_size : (ScannerState.mk' input |>.emit .streamStart).tokens.size = 1 := by
          rw [emit_tokens_size]; simp [ScannerState.mk']
        have h_i0 : i = 0 := by omega
        subst h_i0
        simp [ScannerState.emit, ScannerState.mk']),
    (by -- FlowNestingInv for initial state (flowLevel = 0, single non-flow token)
        unfold FlowNestingInv
        split <;> (
          try simp only [consumeBOM_preserves_tokens, consumeBOM_preserves_flowLevel]
          simp only [ScannerState.emit, ScannerState.mk', ScannerState.currentPos]
          unfold flowNesting
          exact flowNesting_go_streamStart _)),
    (by -- AllKeysPlaceholderInv for initial state (simpleKey.possible = false, empty stack)
        have h_poss : (match (ScannerState.mk' input |>.emit .streamStart).peek? with
            | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
            | _ => ScannerState.mk' input |>.emit .streamStart).simpleKey.possible = false := by
          split
          · rw [consumeBOM_preserves_simpleKey]; simp [ScannerState.emit, ScannerState.mk']
          · simp [ScannerState.emit, ScannerState.mk']
        have h_stack : (match (ScannerState.mk' input |>.emit .streamStart).peek? with
            | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
            | _ => ScannerState.mk' input |>.emit .streamStart).simpleKeyStack.size = 0 := by
          split
          · have := consumeBOM_preserves_simpleKeyStack (ScannerState.mk' input |>.emit .streamStart)
            simp_all [ScannerState.emit, ScannerState.mk']
          · simp [ScannerState.emit, ScannerState.mk']
        have h_empty : ∀ j, ¬(j < (match (ScannerState.mk' input |>.emit .streamStart).peek? with
            | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
            | _ => ScannerState.mk' input |>.emit .streamStart).simpleKeyStack.size) := by
          intro j; rw [h_stack]; omega
        have h_not_poss : ¬(match (ScannerState.mk' input |>.emit .streamStart).peek? with
            | some '\uFEFF' => (ScannerState.mk' input |>.emit .streamStart).consumeBOM
            | _ => ScannerState.mk' input |>.emit .streamStart).simpleKey.possible = true := by
          rw [h_poss]; decide
        exact ⟨fun hp => absurd hp h_not_poss,
               fun j hj => absurd hj (h_empty j),
               fun hp => absurd hp h_not_poss,
               fun j hj => absurd hj (h_empty j)⟩)⟩

end B
section C
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.Serialization.TraceOf.DocBridge

/-- The scanner's `k`-th state on `input`, from the seed. -/
def stateAt (input : String) : Nat → Option ScannerState
  | 0 => some (StreamBridge.scanSeed input)
  | k + 1 => match stateAt input k with
    | some s => (match scanNextToken s with | .ok (some s') => some s' | _ => none)
    | none => none

lemma stateAt_succ {input : String} {k : Nat} {s' : ScannerState} (h : stateAt input (k + 1) = some s') :
    ∃ s, stateAt input k = some s ∧ scanNextToken s = .ok (some s') := by
  rw [stateAt] at h
  cases hk : stateAt input k with
  | none => rw [hk] at h; cases h
  | some s =>
    rw [hk] at h
    refine ⟨s, rfl, ?_⟩
    simp only at h
    split at h
    · rename_i s'' hs; cases h; exact hs
    · cases h

end C
end P158
namespace P159
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
namespace W
open P158

/-- The seed's preprocess leaves no token event (evaluated per input). -/
def seedGoB (input : String) : Bool :=
  match scanNextToken_preprocess (StreamBridge.scanSeed input) with
  | .ok (some (p, _)) => decide (goOut p.tokens.toList [] = ([], []))
  | _ => false

lemma seedGo_spec {input : String} (hB : seedGoB input = true) (s_prep : ScannerState) (c : Char)
    (h_pre : scanNextToken_preprocess (StreamBridge.scanSeed input) = .ok (some (s_prep, c))) :
    goOut s_prep.tokens.toList [] = ([], []) := by
  unfold seedGoB at hB
  rw [h_pre] at hB
  simpa using hB

/-- The seed has what the base open asks at the line start. -/
lemma seed_openFacts (input : String) (s_prep : ScannerState) (c : Char)
    (h_go : goOut s_prep.tokens.toList [] = ([], [])) :
    OpenFacts ⟨input.toList, 0⟩ (StreamBridge.scanSeed input) s_prep c := by
  obtain ⟨sp, _, h_corr, h_col, h_prefix⟩ := initial_stream_and_prefix input
  obtain ⟨sp_s, s1, s_kbc, s_scf, s_fl, s_pn, s_corr, s_n1, s_base, s_mono, s_sound, s_cf, s_lkt⟩ :=
    seed_accum input (StreamBridge.scanSeed input) rfl
  obtain ⟨s_fpsv, s_fni, s_akpi⟩ := seed_flow_inv input (StreamBridge.scanSeed input) rfl
  have h_eq : sp = sp_s := ScannerSurfCorr_unique h_corr s_corr
  subst h_eq
  have h0 : (StreamBridge.scanSeed input).flowLevel = 0 := by omega
  have h_flowT : TFlowStackK ⟨input.toList, 0⟩ (StreamBridge.scanSeed input) (StreamBridge.scanSeed input).flowLevel
      (StreamBridge.scanSeed input).flowStack (tailOf (StreamBridge.scanSeed input).tokens) sp sp sp [] := by
    refine ⟨s_fl, ?_⟩
    obtain ⟨n, kc, km, g, s0, hB, hsz, _⟩ := s_fl
    have hks : (StreamBridge.scanSeed input).flowStack = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    rw [h0, hks] at hB ⊢
    generalize tailOf (StreamBridge.scanSeed input).tokens = tl at hB ⊢
    cases hB with
    | nil sp tl => exact ⟨#[], 0, KmSound.empty _ 0, fun n _ => ⟨.nil _ _, by omega⟩⟩
    | «open» d ks km tl sp_block sp_cur h => cases h
  exact ⟨sp, sp, sp, sp, sp, sp, [], [], 0, s1, .nil sp, h_flowT, s_pn, s_corr,
    ⟨s_kbc, s_scf, s_base, s_mono, s_sound, s_cf, s_lkt, s_akpi, s_fpsv, s_fni⟩,
    .single _ sp sp sp [] [] h_prefix (.none _) (.nil _), by simpa using h_go,
    .inr ⟨rfl, h_col, by simpa using TLYamlStream.bareRoute h_prefix⟩⟩

/-- The flow depth of the `k`-th state (0 where there is none). -/
def lvl (input : String) (k : Nat) : Nat :=
  match stateAt input k with | some s => s.flowLevel | none => 0

/-- **`FlowInv` on real scanner states**: every state from the first step to step `k + 1`, when the
first step opens and the depth stays positive. -/
lemma flowInv_at (input : String) (hB : seedGoB input = true) : ∀ (k : Nat) (s : ScannerState),
    stateAt input (k + 1) = some s → (∀ j, j ≤ k → 1 ≤ lvl input (j + 1)) → FlowInv ⟨input.toList, 0⟩ s := by
  intro k
  induction k with
  | zero =>
    intro s h h_in
    obtain ⟨s0, h0, h_ok⟩ := stateAt_succ h
    cases h0
    have hl := h_in 0 (Nat.le_refl _)
    simp only [lvl, h] at hl
    exact flow_open_step _ _ s h_ok (scanSeed_depth0 input).1 hl
      (fun sp c hp => seed_openFacts input sp c (seedGo_spec hB sp c hp))
  | succ k ih =>
    intro s h h_in
    obtain ⟨s1, h1, h_ok⟩ := stateAt_succ h
    have hl1 := h_in k (by omega)
    simp only [lvl, h1] at hl1
    have hl := h_in (k + 1) (Nat.le_refl _)
    simp only [lvl, h] at hl
    exact (flow_fold_step _ s1 s h_ok hl1 (ih s1 h1 (fun j hj => h_in j (by omega)))).1 hl

/-- The walk's side conditions, evaluated: no token event at the seed's preprocess, depth positive
on steps `1 … k + 1`, and step `k + 2` back at depth 0. -/
def walkB (input : String) (k : Nat) : Bool :=
  seedGoB input && (List.range (k + 1)).all (fun j => decide (1 ≤ lvl input (j + 1))) &&
    (match stateAt input (k + 2) with | some s => decide (s.flowLevel = 0) | none => false)

/-- **The base close on a real scanner state**: `TDepth0` with the scanner bundle, after `k + 1`
steps inside. -/
lemma close_of_walkB {input : String} {k : Nat} (h : walkB input k = true) :
    ∃ s3, stateAt input (k + 2) = some s3 ∧ TDepth0 ⟨input.toList, 0⟩ s3 ∧ ScanBundle s3 := by
  simp only [walkB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hB, h_in⟩, h3⟩ := h
  cases h3s : stateAt input (k + 2) with
  | none => rw [h3s] at h3; cases h3
  | some s3 =>
    rw [h3s] at h3
    have h0 : s3.flowLevel = 0 := by simpa using h3
    obtain ⟨s2, h2, h_ok⟩ := stateAt_succ h3s
    have hl2 := h_in k (by omega)
    simp only [lvl, h2] at hl2
    exact ⟨s3, rfl, (flow_fold_step _ s2 s3 h_ok hl2
      (flowInv_at input hB k s2 h2 (fun j hj => h_in j (by omega)))).2 h0⟩

/-- Line-start opens, with the number of steps inside (less one) up to the base close. -/
def rows : List (String × Nat) :=
  [("[a]", 1), ("{a: b}", 3), ("[[a], {b: c}]", 9), ("[&x a, *x]", 4), ("# c\n[a]", 1), ("\n\n[a]", 1),
   ("  [a]", 1), ("[a]\n", 1), ("[]", 0), ("[a]: b", 1)]

example : walkB "[a]" 1 = true := by native_decide
example := close_of_walkB (input := "[a]") (k := 1) (by native_decide)
example := close_of_walkB (input := "{a: b}") (k := 3) (by native_decide)
example := close_of_walkB (input := "[[a], {b: c}]") (k := 9) (by native_decide)
example := close_of_walkB (input := "[&x a, *x]") (k := 4) (by native_decide)
example := close_of_walkB (input := "# c\n[a]") (k := 1) (by native_decide)
example := close_of_walkB (input := "[]") (k := 0) (by native_decide)
-- The implicit key: the open and the close hold at the line start; the `:` after it is the block side's.
example := close_of_walkB (input := "[a]: b") (k := 1) (by native_decide)

/-- The first `k` with `walkB`, and the token events at the base close. -/
def read (input : String) (fuel : Nat) : Option (Nat × List Event) :=
  ((List.range fuel).find? (walkB input ·)).bind fun k =>
    (stateAt input (k + 2)).map fun s => (k, (goOut s.tokens.toList []).1)
end W
end P159
end OwnerWitness

open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Scanner
deriving instance DecidableEq for Except
deriving instance DecidableEq for Positioned
deriving instance DecidableEq for ScanError
deriving instance DecidableEq for IndentEntry
deriving instance DecidableEq for SimpleKeyState
deriving instance DecidableEq for ScannerState
namespace FlowBlockResearch
/-- Block-invariant slice at an implicit-key colon. The mapping width is the
scanner's saved key column. This is NOT the full invariant B or a seed theorem. -/
@[expose] def ImplicitKeyHandoff (start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ (block beginKey keyStart colon : SurfPos) (closedEvents prefixEvents keyEvents : List Event),
  TSLYamlStream start sc block closedEvents (prefixEvents ++ keyEvents) [] ∧
  ScannerSurfCorr sc colon ∧
  SIndent sc.simpleKey.pos.col beginKey keyStart ∧
  TImplicitKey keyStart colon keyEvents ∧
  (∀ finish events, TBlockMapEntries sc.simpleKey.pos.col beginKey finish events →
    TLYamlStream start finish (closedEvents ++ prefixEvents ++ events)) ∧
  (sc.simpleKey.possible = true → ∀ i t,
    i = sc.simpleKey.tokenIndex ∨ i = sc.simpleKey.tokenIndex + 1 →
    sc.tokens.toList[i]? = some t → t.val = .placeholder)

/-- Actual block-colon production from the handoff slice, for every grammatical
implicit key admitted by its producer, regardless of its interior or properties. -/
lemma ImplicitKeyHandoff.step {start : SurfPos} {sc out : ScannerState}
    (h : ImplicitKeyHandoff start sc) (peek : sc.peek? = some ':')
    (dispatch : scanNextToken_dispatchBlockIndicators sc ':' = .ok (some out)) :
    TDepth0 start out := by
  obtain ⟨block, beginKey, keyStart, colon, ec, ep, ek, stream, cursor, indent, key, mapping, slots⟩ := h
  obtain ⟨after, lit, corr, stream', pending⟩ :=
    TPendingNode.colon_step (n := sc.simpleKey.pos.col) stream cursor peek dispatch slots
      (fun after finish events lit value => by
        simpa [List.append_assoc] using mapping finish (ek ++ events)
          (TBlockMapEntries.single _ beginKey keyStart finish (ek ++ events) indent
            (.implicitKeyNode _ keyStart colon after finish ek events key lit value)))
  exact ⟨false, block, after, ec, ep ++ ek, [], stream', pending, corr, nofun⟩
end FlowBlockResearch

namespace FlowBlockResearch.Concrete
@[expose] def input := "[a]: b"
@[expose] def p (i : Nat) : SurfPos := ⟨input.toList.drop i, i⟩
@[expose] def st : Nat → ScannerState
 | 0 => scanSeed input
 | k+1 => match scanNextToken (st k) with | .ok (some s) => s | _ => st k

/-- Bounded executable controls; these do not establish general grammatical coverage. -/
@[expose] def acceptedControls : List String :=
  ["[]: b", "{}: b", "[[a]]: b", "{a: b}: c", "[&x a, *x]: b",
   "&x [a]: b", "!t [a]: b", "&x !t [a]: b", "? [a]\n: b"]
@[expose] def rejectedControls : List String := ["[a}: b", "{a]: b", "[a: b", "[a]: [b}"]
example : (acceptedControls.all fun i => (scan i).toOption.isSome) = true := by native_decide
example : (rejectedControls.all fun i => (scan i).toOption.isNone) = true := by native_decide
example : OwnerWitness.P159.W.walkB input 0 = false ∧
    OwnerWitness.P159.W.walkB input 1 = true ∧
    OwnerWitness.P159.W.walkB input 2 = false := by native_decide

lemma key : TImplicitKey (p 0) (p 3) [] := by
  apply TImplicitKey.jsonKey (p 0) (p 3) (p 3) [] _ (.none _)
  apply TFlowNode.content
  apply TFlowContent.flowSeq
  apply TFlowSequence.nonempty 0 .blockKey (p 0) (p 1) (p 1) (p 2) (p 3) []
  · exact .mk _ _
  · exact .none _
  · apply TFlowSeqEntries.single 0 .flowKey (p 1) (p 2) (p 2) [] _ (.none _)
    apply TFlowSeqEntry.node
    apply TFlowNode.content
    apply TFlowContent.plain
    exact .mk _ _ _ _ (.nonIndicator _ 'a' _ _ (by simp [isNsPlainSafe, isNsChar, L4YAML.CharPredicates.isLineBreakProp, L4YAML.CharPredicates.isWhiteSpaceProp, L4YAML.CharPredicates.isPrintableProp, L4YAML.CharPredicates.isFlowIndicatorProp, L4YAML.CharPredicates.isLineFeedProp, L4YAML.CharPredicates.isCarriageReturnProp, L4YAML.CharPredicates.isSpaceProp, L4YAML.CharPredicates.isTabProp]) (by decide)) (.nil _)
  · exact .mk _ _

lemma rootMapRoute : ∀ finish events, TBlockMapEntries 0 (p 0) finish events →
    TLYamlStream (p 0) finish events := by
  intro finish events entries
  exact TLYamlStream.bareRoute (.nil _) finish events
    (by simpa using (TBlockNode.blockMap 0 .blockIn 0 (p 0) (p 0) (p 0) finish [] events
      (.none _) (.startOfLine _ _ (.nil _)) entries))

lemma colonRoute : TPendingNode.IndicatorRoute (p 0) (p 3) [] ':' :=
  newMapColonRoute (ev_pre := []) rootMapRoute (.zero _) key

lemma value : TBlockNode 1 .blockOut (p 4) (p 6) [] := by
  apply TBlockNode.flowInBlock 1 .blockOut (p 4) (p 5) (p 6) (p 6) []
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
  · apply TFlowNode.content
    apply TFlowContent.plain
    exact .mk _ _ _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'b' _ _ (by simp [isNsPlainSafe, isNsChar, L4YAML.CharPredicates.isLineBreakProp, L4YAML.CharPredicates.isWhiteSpaceProp, L4YAML.CharPredicates.isPrintableProp, L4YAML.CharPredicates.isFlowIndicatorProp, L4YAML.CharPredicates.isLineFeedProp, L4YAML.CharPredicates.isCarriageReturnProp, L4YAML.CharPredicates.isSpaceProp, L4YAML.CharPredicates.isTabProp]) (by decide)) (.nil _)) (.nil _)
  · exact .withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _)

lemma corr3 : ScannerSurfCorr (st 3) (p 3) := by
  refine ⟨?_, by native_decide, by native_decide, ?_, ?_⟩
  · have hin : (st 3).input = input := by native_decide
    have hoff : (st 3).offset = 3 := by native_decide
    rw [hin, hoff]
    change CharsFromOffset input 3 [':', ' ', 'b']
    exact .cons 3 (by decide) ':' [' ', 'b'] rfl
      (.cons 4 (by decide) ' ' ['b'] rfl (.cons 5 (by decide) 'b' [] rfl (.at_end 6 (by decide))))
  · exact ⟨['[','a',']'], by native_decide, by native_decide⟩
  · intro i hi hp
    have hs : (st 3).indents.size = 1 := by native_decide
    omega

lemma beforeColon : TSLYamlStream (p 0) (st 3) (p 0) [] [] [] :=
  ⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _), by native_decide⟩

lemma slots : (st 3).simpleKey.possible = true → ∀ i t,
    i = (st 3).simpleKey.tokenIndex ∨ i = (st 3).simpleKey.tokenIndex + 1 →
    (st 3).tokens.toList[i]? = some t → t.val = .placeholder := by
  have h : (st 3).simpleKey.tokenIndex = 1 ∧
      ((st 3).tokens.toList[1]?).map (·.val) = some .placeholder ∧
      ((st 3).tokens.toList[2]?).map (·.val) = some .placeholder := by native_decide
  intro _ i t hi ht
  rw [h.1] at hi
  have hh : ((st 3).tokens.toList[i]?).map (·.val) = some .placeholder := by
    rcases hi with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  rw [ht] at hh
  exact Option.some.inj hh

lemma colonProduction : ∃ sp', GLit ':' (p 3) sp' ∧ ScannerSurfCorr (st 4) sp' ∧
    TSLYamlStream (p 0) (st 4) (p 0) [] [] [] ∧
    TPendingNode (p 0) false (p 0) sp' [] [] [] := by
  apply TPendingNode.colon_step (n := 0) beforeColon corr3 (by native_decide) (by native_decide) slots
  intro after finish events colon val
  simpa using rootMapRoute finish events
    (TBlockMapEntries.single 0 (p 0) (p 0) finish events (.zero _)
      (TBlockMapEntry.implicitKeyNode 0 (p 0) (p 3) after finish [] events key colon val))


/-- Non-vacuous instance of the handoff slice at the real `[a]: b` colon. -/
lemma handoff : ImplicitKeyHandoff (p 0) (st 3) := by
  have hc : (st 3).simpleKey.pos.col = 0 := by native_decide
  refine ⟨p 0, p 0, p 0, p 3, [], [], [], beforeColon, corr3, ?_, key, ?_, slots⟩
  · rw [hc]; exact .zero _
  · rw [hc]; simpa using rootMapRoute

lemma depthAfterColon : TDepth0 (p 0) (st 4) :=
  handoff.step (by native_decide) (by native_decide)

/-- The completed key and value are a full bare mapping through EOF. -/
lemma grammar : TLYamlStream (p 0) (p 6) [] := by
  exact rootMapRoute (p 6) []
    (TBlockMapEntries.single 0 (p 0) (p 0) (p 6) [] (.zero _)
      (.implicitKeyNode 0 (p 0) (p 3) (p 4) (p 6) [] [] key (.mk _ _) value))

/-- The upstream flow fold's result, identified with this SAME actual scanner state. -/
lemma close : TDepth0 (p 0) (st 3) ∧ ScanBundle (st 3) := by
  obtain ⟨s, hs, hd, hb⟩ := OwnerWitness.P159.W.close_of_walkB
    (input := input) (k := 1) (by native_decide)
  have heq : OwnerWitness.P158.stateAt input 3 = some (st 3) := by native_decide
  rw [heq] at hs
  cases hs
  exact ⟨hd, hb⟩

@[expose] def output := (scan input).toOption.getD #[]

/-- Full scan agrees with the grammatical trace, including the final unwind. -/
lemma scanTrace : scan input = .ok output ∧
    TraceOf input (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents output) := by
  refine ⟨by native_decide, ?_⟩
  have hev : L4YAML.Proofs.Serialization.TokenEvents.tokenEvents output = [] := by native_decide
  rw [hev]
  exact ⟨6, by simpa [p, input] using grammar⟩

/-- Bounded milestone: owner flow fold, real colon production, real value step,
EOF and full grammar all tied to the scanner's actual states on `[a]: b`.
The key is constructed for this input; no universal block invariant is claimed. -/
lemma milestone :
    (TDepth0 (p 0) (st 3) ∧ ScanBundle (st 3)) ∧
    TDepth0 (p 0) (st 4) ∧
    (∃ sp', GLit ':' (p 3) sp' ∧ ScannerSurfCorr (st 4) sp' ∧
      TSLYamlStream (p 0) (st 4) (p 0) [] [] [] ∧
      TPendingNode (p 0) false (p 0) sp' [] [] []) ∧
    scanNextToken (st 3) = .ok (some (st 4)) ∧
    scanNextToken (st 4) = .ok (some (st 5)) ∧
    scanNextToken (st 5) = .ok none ∧
    TBlockNode 1 .blockOut (p 4) (p 6) [] ∧
    TLYamlStream (p 0) (p 6) [] ∧
    scan input = .ok output ∧
    TraceOf input (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents output) :=
  ⟨close, depthAfterColon, colonProduction, by native_decide, by native_decide, by native_decide,
    value, grammar, scanTrace⟩

#print axioms ImplicitKeyHandoff.step
#print axioms depthAfterColon
#print axioms key
#print axioms value
#print axioms colonProduction
#print axioms close
#print axioms milestone
end FlowBlockResearch.Concrete

open Lean Elab Command in
run_cmd do
  let names := [``FlowBlockResearch.ImplicitKeyHandoff.step, ``FlowBlockResearch.Concrete.milestone]
  let mut checked : NameSet := {}
  for n in names do
    for a in (← liftCoreM (collectAxioms n)) do
      if [``propext, ``Classical.choice, ``Quot.sound].contains a then continue
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
  logInfo m!"FlowBlock axiom replay passed: {checked.toList.length} nonstandard claims independently checked"
