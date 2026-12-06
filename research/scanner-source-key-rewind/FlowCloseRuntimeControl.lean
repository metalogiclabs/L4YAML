import RightOpeningMetadataFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum OwnerSource
namespace FlowCloseRuntimeControl
open FrozenRootQuestionFixture (input seed start question opened middle closed produced questionStep openedStep
  middleStep middleFlow closeStep)
open RightOpeningMetadataFixture (prepared character walk beforeDepth afterDepth)
lemma traceQuestion : StreamBridge.TDepth0 start question := by
  obtain ⟨_,_,_,slot,_,_,_,_,corr,_,_,_,_,block,state,pending⟩ := produced
  exact ⟨false,block,slot,[],[],[],state,pending,corr,nofun⟩
lemma depthQuestion : StreamBridge.Depth0 start question := by
  have initial := StreamBridge.scanSeed_depth0 input
  exact ⟨traceQuestion,initial.2.2.1.step questionStep initial.1 beforeDepth initial.2.2.2,
    initial.2.2.2.step questionStep⟩
lemma lastKey : question.tokens.back?.map (·.val) = some YamlToken.key := by native_decide
lemma newestKey : question.tokens.toList.reverse.head?.map (·.val) = some YamlToken.key := by native_decide
lemma parked : StreamBridge.OpenParked question prepared := by
  refine ⟨RightOpeningMetadataFixture.rightLanding,?_,?_⟩
  · have key := newestKey
    cases history : question.tokens.toList.reverse with
    | nil => trivial
    | cons t ts =>
      simp only [history,List.head?_cons,Option.map_some,Option.some.injEq] at key
      simp only [StreamBridge.PropsRight,key]
  · have key := lastKey
    cases back : question.tokens.back? with
    | none => simp [back] at key
    | some t =>
      simp only [back,Option.map_some,Option.some.injEq] at key
      simp only [key]
lemma openingFacts : StreamBridge.OpenFacts start question prepared character := by
  obtain ⟨ch,clear⟩ := StreamBridge.flow_open_inputs openedStep beforeDepth afterDepth walk
  have value : character ≠ '&' ∧ character ≠ '!' ∧ character ≠ '*' := by
    rcases ch with h | h <;> rw [h] <;> decide
  exact StreamBridge.open_facts_of_original_park depthQuestion beforeDepth clear walk value parked
lemma openedTrace : StreamBridge.FlowInv start opened := by
  apply StreamBridge.flow_open_step start question opened openedStep beforeDepth afterDepth
  intro prep c actual
  have same : (prepared,character) = (prep,c) := Option.some.inj (Except.ok.inj (walk.symm.trans actual))
  cases same
  obtain ⟨ch,clear⟩ := StreamBridge.flow_open_inputs openedStep beforeDepth afterDepth walk
  have value : character ≠ '&' ∧ character ≠ '!' ∧ character ≠ '*' := by
    rcases ch with h | h <;> rw [h] <;> decide
  exact StreamBridge.open_facts_of_original_park depthQuestion beforeDepth clear walk value parked
lemma middleDepth : 1 ≤ middle.flowLevel := by native_decide
lemma closedDepth : closed.flowLevel = 0 := by native_decide
lemma middleTrace : StreamBridge.FlowInv start middle :=
  (StreamBridge.flow_fold_step start opened middle middleStep afterDepth openedTrace).1 middleDepth
lemma closedTrace : StreamBridge.Depth0 start closed :=
  (StreamBridge.flow_fold_step start middle closed closeStep middleDepth middleTrace).2 closedDepth
#print axioms openedTrace
#print axioms closedTrace
end FlowCloseRuntimeControl
