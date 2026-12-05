/-
Research-only proof packet for item 560 NEXT(4), on the exact upstream item 561
PR head. The serialization projection forgets both indentation-pop blockEnd
tokens and simple-key placeholders, not merely the latter. No scanner
reachability, unchanged indentation, or pending-handle-clear premise.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import all L4YAML.Proofs.Production.StreamAccum
public section
set_option autoImplicit false

namespace FlowBlockResearch.Depth0EventTransport
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCoupling

/-- Every indentation pop is silent in the full event/handle pair. -/
lemma unwind_events (s : ScannerState) (col : Int) (p : List String) :
    goOut (unwindIndents s col).tokens.toList p = goOut s.tokens.toList p := by
  obtain ⟨ends, he, hs⟩ := unwindIndents_tokens_append s col
  rw [he, goOut_append]
  have h : goOut ends (goOut s.tokens.toList p).2 = ([], (goOut s.tokens.toList p).2) := by
    simpa using goOut_blockEnds ends hs [] (goOut s.tokens.toList p).2
  rw [h]
  simp

/-- Key reservation changes no event and no held directive. -/
lemma save_events (s : ScannerState) (p : List String) :
    goOut (saveSimpleKey s).tokens.toList p = goOut s.tokens.toList p := by
  rcases saveSimpleKey_tokens_shape s with he | ⟨t, ht, he⟩
  · rw [he]
  · have hs : ∀ r, goOut [t] r = ([], r) := fun r => by
      rw [goOut_silent t (by rw [ht]; rfl) (by rw [ht]; simp)
        (by intro a b; rw [ht]; simp)]
      rfl
    rw [he, Array.toList_push, Array.toList_push, goOut_append, goOut_append, hs, hs]
    simp

/-- All successful non-EOF preprocessing is silent, INCLUDING dedent.
    The equality is for every incoming pending-handle list. -/
lemma preprocess_events {sc prep : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess sc = .ok (some (prep, c))) (p : List String) :
    goOut prep.tokens.toList p = goOut sc.tokens.toList p := by
  obtain ⟨u, sk, hsk, hprep, hu⟩ := preprocess_save_elim hpre
  rw [hprep, closeStaleExplicitKey_tokens, save_events]
  rcases hu with he | he
  · rw [he, ScannerCorrectness.skipToContent_preserves_tokens sc sk hsk]
  · rw [he]
    change goOut (unwindIndents sk (sk.col : Int)).tokens.toList p = _
    rw [unwind_events, ScannerCorrectness.skipToContent_preserves_tokens sc sk hsk]

/-- Transport only the trace coupling, not a grammatical park to a new cursor. -/
lemma stream_transport {start block : SurfPos} {sc prep : ScannerState}
    {ec eo : List Event} {p : List String} {c : Char}
    (h : TSLYamlStream start sc block ec eo p)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep, c))) :
    TSLYamlStream start prep block ec eo p :=
  ⟨h.stream, (preprocess_events hpre []).trans h.events⟩

/-- Read the actual item's Depth0 and synchronize the source surface cursor.
    The T park is intentionally still the old park; its geometric transport
    and equality of its indentation with the S park are separate obligations. -/
lemma depth0_transport {start : SurfPos} {sc prep : ScannerState} {c : Char}
    (h : Depth0 start sc)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep, c))) :
    ∃ bs bt gram block flow scan tblock ec eo p,
      SLYamlStream start gram ∧
      FlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block flow ∧
      PendingNode sc bs start flow scan ∧
      ScannerSurfCorr sc scan ∧ BlockStack gram block ∧
      TSLYamlStream start prep tblock ec eo p ∧
      TPendingNode start bt tblock scan ec eo p ∧ ScanBundle sc := by
  obtain ⟨hT, hS, b⟩ := h
  obtain ⟨bt, tblock, tscan, ec, eo, p, ht, hp, hc, _⟩ := hT
  obtain ⟨bs, gram, block, flow, scan, hg, hf, hs, _, hsc, hb⟩ := hS
  have he := ScannerSurfCorr_unique hsc hc
  subst tscan
  exact ⟨bs, bt, gram, block, flow, scan, tblock, ec, eo, p,
    hg, hf, hs, hsc, hb, stream_transport ht hpre, hp, b⟩

/-- Exactly the event premise in OpenFacts, when the trace has no held handles. -/
lemma open_events {start block : SurfPos} {sc prep : ScannerState}
    {ec eo : List Event} {c : Char}
    (h : TSLYamlStream start sc block ec eo [])
    (hpre : scanNextToken_preprocess sc = .ok (some (prep, c))) :
    goOut prep.tokens.toList [] = (ec ++ eo, []) :=
  (stream_transport h hpre).events

#print axioms unwind_events
#print axioms save_events
#print axioms preprocess_events
#print axioms stream_transport
#print axioms depth0_transport
#print axioms open_events

end FlowBlockResearch.Depth0EventTransport
