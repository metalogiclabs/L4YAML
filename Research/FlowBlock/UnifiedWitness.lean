module
public import Research.FlowBlock.FlowToColon
public import Research.FlowBlock.EndToEndWitness
public meta import Research.FlowBlock.SavedFlowKey
public meta import Research.FlowBlock.LocalKeySpan
public meta import Research.FlowBlock.EndToEndWitness
public meta import Research.FlowBlock.RootProducer
public section
namespace FlowBlockResearch.UnifiedWitness
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TokenEvents
open FlowBlockResearch.Concrete

/-- A real producer of the strengthened frozen mapping invariant. The route
precedes the key; the opening cursor and event prefix come from the actual
opening proof, and the saved key's column is checked at that actual state. -/
lemma openingInv : FlowToColon.KeyMappingFlowAt (p 0) (p 0) (p 0) [] (st 1) := by
  obtain ⟨base,ev_pre,flow,pr,c,hpre,hcorr,hgo⟩ :=
    flow_open_step_named ⟨input.toList,0⟩ (st 0) (st 1) EndToEndWitness.step0
      (by native_decide) (by simp [EndToEndWitness.level1])
      (fun prep c hp => OwnerWitness.P159.W.seed_openFacts input prep c
        (OwnerWitness.P159.W.seedGo_spec (by native_decide) prep c hp))
  change scanNextToken_preprocess (scanSeed input) = .ok (some (pr,c)) at hpre
  rw [EndToEndWitness.preprocess0] at hpre
  cases hpre
  have hb : base = p 0 := ScannerSurfCorr_unique hcorr EndToEndWitness.corrPrep
  have hg : goOut EndToEndWitness.prep.tokens.toList [] = ([],[]) := by native_decide
  have he : ev_pre = [] := congrArg Prod.fst (hgo.symm.trans hg)
  subst ev_pre
  subst base
  refine ⟨?_,EndToEndWitness.originBeforeKey,?_,?_⟩
  · simpa [p] using flow
  · unfold FlowSync
    native_decide
  · native_decide

lemma interiorInv : FlowToColon.KeyMappingFlowAt (p 0) (p 0) (p 0) [] (st 2) :=
  (FlowToColon.preserve openingInv EndToEndWitness.step1 (by simp [EndToEndWitness.level1])).1
    (by simp [EndToEndWitness.level2])

/-- The general root producer constructs its origin, preserves the saved
column and consumes the full actual colon step. Instantiate it here, rather
than supply this input's hand-built mapping route. -/
lemma colon : TDepth0 (p 0) (st 4) := by
  obtain ⟨closed,out,hclosed,hstep,_,depth⟩ :=
    RootProducer.colon_of_rootWalk (input := input) (k := 1) (by native_decide)
  have actual : OwnerWitness.P158.stateAt input 3 = some (st 3) := by native_decide
  rw [actual] at hclosed
  cases hclosed
  rw [EndToEndWitness.step3] at hstep
  cases hstep
  exact depth

/-- All existing gap fields remain constructed; the block colon field now
uses the strengthened actual saved-key/span continuation. This is still the
finite B for this input, not a universal block invariant. -/
lemma gap : ScanTraceGap EndToEndWitness.B EndToEndWitness.BF input :=
  { EndToEndWitness.gap with
    block := by
      intro sc out hok _ hout h
      rcases h.2 with rfl | rfl | rfl | rfl
      · rw [EndToEndWitness.step0] at hok; cases hok
        have := EndToEndWitness.level1; omega
      · rw [EndToEndWitness.step3] at hok; cases hok
        exact ⟨colon,.inr (.inr (.inl rfl))⟩
      · rw [EndToEndWitness.step4] at hok; cases hok
        exact ⟨EndToEndWitness.depthAfterValue,.inr (.inr (.inr rfl))⟩
      · rw [EndToEndWitness.step5] at hok; cases hok }

lemma traceThroughFold : TraceOf input (tokenEvents output) :=
  scan_trace_of_gap input output gap EndToEndWitness.scanSuccess
#print axioms traceThroughFold
end FlowBlockResearch.UnifiedWitness
