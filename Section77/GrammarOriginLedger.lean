import GrammarSpanQuestionAccept
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerEkStack L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarKeySpanCut (SpanNote)
open L4YAML.Tests.Guards.GrammarSpanColonAccept
namespace L4YAML.Tests.Guards.GrammarOriginLedger

/-- Native reservations at every flow depth, indexed by the actual scanner
stack (slot zero is the suspended block reservation). -/
structure Ledger (s : ScannerState) (parked : Array (Option SurfPos)) (active : Option SurfPos) : Prop where
  size : parked.size = s.flowLevel
  sound : OriginSound s parked
  held : HeldOrigin s active

lemma Ledger.seed {s : ScannerState} (h : s.flowLevel = 0) : Ledger s #[] none :=
  ⟨by simp [h], OriginSound.empty s, HeldOrigin.none s⟩

/-- A pending source span starts exactly at the native preparation landing;
for an already-started span we must have retained its reservation, rather
than guess its origin from the current line. -/
theorem prepare_note {s p : ScannerState} {c : Char} {land : SurfPos} {n : SpanNote}
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p land)
    (hstart : n.started = false → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none ∧ n.origin = land)
    (hheld : n.started = true → Located s n.origin) : PreparedOrigin p (some n.origin) := by
  cases hn : n.started with
  | false =>
    obtain ⟨ha,he,hl⟩ := hstart hn
    exact start_note_origin hf ha he hn (fun _ => hl) hp hc
  | true => exact held_prepared_keyAt hf (hheld hn) hp

/-- A started note at the current grammar frame is sufficient, through the
actual preprocessor, to discharge the implicit-sequence colon line receipt. -/
theorem colon_receipt_of_origin {s p : ScannerState} {land : SurfPos} {n : SpanNote}
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hc : ScannerSurfCorr p land)
    (hstart : n.started = false → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none ∧ n.origin = land)
    (hheld : n.started = true → Located s n.origin) : LineReceipt p (some n) := by
  exact (prepare_note hf hp hc hstart hheld n.origin rfl).2.2

lemma Ledger.content {s p t : ScannerState} {c : Char} {land : SurfPos}
    {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (h : Ledger s ks o) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (ho : PreparedOrigin p o) (hf : p.inFlow = true) (hc : ScannerSurfCorr p land)
    (hd : scanNextToken_dispatchContent p c = .ok t) : Ledger t ks o := by
  have hl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
  have ht := dispatchContent_preserves_flowLevel _ _ _ hd
  refine ⟨by rw [ht,hl]; exact h.size, ?_, content_origin ho hf hc hd⟩
  apply h.sound.transport
  · rw [dispatchContent_preserves_simpleKeyStack _ _ _ hd, preprocess_preserves_simpleKeyStack _ _ _ hp]
  · rw [dispatchContent_preserves_explicitKeyStack _ _ _ hd, preprocess_preserves_explicitKeyStack _ _ _ hp]
  · rw [dispatchContent_input hc hd,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]

/-- Preparation does not change any suspended key origin. -/
lemma Ledger.prep {s p : ScannerState} {c : Char} {ks : Array (Option SurfPos)}
    {o : Option SurfPos} (h : Ledger s ks o)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    ks.size = p.flowLevel ∧ OriginSound p ks := by
  refine ⟨?_, h.sound.transport (preprocess_preserves_simpleKeyStack _ _ _ hp)
    (preprocess_preserves_explicitKeyStack _ _ _ hp) (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)⟩
  rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
  exact h.size

lemma open_seq {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : ks.size = s.flowLevel) (hpark : OriginSound s ks) (ho : PreparedOrigin s o) :
    Ledger (scanFlowSequenceStart s) (ks.push o) none := by
  refine ⟨?_,park_origin_seq hpark ho,HeldOrigin.none _⟩
  rw [Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel,hsize]

lemma open_map {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : ks.size = s.flowLevel) (hpark : OriginSound s ks) (ho : PreparedOrigin s o) :
    Ledger (scanFlowMappingStart s) (ks.push o) none := by
  refine ⟨?_,park_origin_map hpark ho,HeldOrigin.none _⟩
  rw [Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel,hsize]

lemma close_seq {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : (ks.push o).size = s.flowLevel) (hpark : OriginSound s (ks.push o)) :
    Ledger (scanFlowSequenceEnd s) ks o := by
  obtain ⟨hks,ho⟩ := restore_origin_seq hpark
  refine ⟨?_,hks,ho⟩
  rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos s (by simp at hsize; omega),←hsize,Array.size_push]
  omega

lemma close_map {s : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (hsize : (ks.push o).size = s.flowLevel) (hpark : OriginSound s (ks.push o)) :
    Ledger (scanFlowMappingEnd s) ks o := by
  obtain ⟨hks,ho⟩ := restore_origin_map hpark
  refine ⟨?_,hks,ho⟩
  rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos s (by simp at hsize; omega),←hsize,Array.size_push]
  omega

/-- A native transition with unchanged flow stack may discard its active
reservation, without discarding any parked grammar key origin. -/
lemma reset {s t : ScannerState} {ks : Array (Option SurfPos)} {o : Option SurfPos}
    (h : Ledger s ks o) (hl : t.flowLevel = s.flowLevel)
    (hk : t.simpleKeyStack = s.simpleKeyStack) (he : t.explicitKeyStack = s.explicitKeyStack)
    (hi : t.input = s.input) : Ledger t ks none :=
  ⟨hl.symm ▸ h.size, h.sound.transport hk he hi, HeldOrigin.none _⟩

#print axioms Ledger.prep
#print axioms open_seq
#print axioms open_map
#print axioms close_seq
#print axioms close_map
#print axioms reset
#print axioms prepare_note
#print axioms colon_receipt_of_origin
#print axioms Ledger.content
end L4YAML.Tests.Guards.GrammarOriginLedger
