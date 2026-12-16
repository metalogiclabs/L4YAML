/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.AdversarialInstantiation

/-! The kernel must unfold the scanner through the explicit-key paths.
This guard reads implementation bodies, like the other body-reading guards.
The input selection and general step lemma live with the corpus. -/

namespace Tests.AdversarialInstantiation.P285
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
lemma covers : inputs.all (checkedBy selfStep) = true := by
  simp only [inputs, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- For any reachable step on these inputs, the scan supplies the route.
No caller has to assume a successful guard at the colon. -/
lemma self_saved_of_mem {input : String} (mem : input ∈ inputs)
    {s p t : ScannerState} (path : ScanPrefix input s)
    (hf : TFrames0 ⟨input.toList, 0⟩ s)
    (hz : s.flowLevel = 0) (h : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, ':')))
    (hi : IndicatorStep p t ':') (he : p.simpleKey.pos.offset = p.offset) :
    TFrames0 ⟨input.toList, 0⟩ t :=
  self_saved (List.all_eq_true.mp covers input mem) path hf hz h hp hi he

end Tests.AdversarialInstantiation.P285
