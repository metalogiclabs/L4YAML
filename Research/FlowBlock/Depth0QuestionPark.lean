/-
Item 560 NEXT(3): use the actual question dispatch and the trace route's
own index to establish the floor. No new carrier, no assumed S/T equality.
The incoming T entry route and the dispatcher guards remain explicit.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import all L4YAML.Proofs.Production.StreamAccum
public section
set_option autoImplicit false

namespace FlowBlockResearch.Depth0QuestionPark
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge

/-- A map-value S park's floor and top bound pin its index, rather than
    allowing a second, independently chosen T width. -/
lemma map_width_agreement {sc : ScannerState} {n k : Nat}
    (hfloor : IndentFloor sc (n + 1)) (htop : sc.currentIndent ≤ (n : Int))
    (hactual : sc.currentIndent = (k : Int)) : n = k := by
  have hlo := hfloor.int_le_of_succ
  omega

/-- The actual question dispatch produces a T content route at the same
    shifted floor as the scanner. This is a strengthened question_step,
    not a new pending-node carrier. -/
lemma question_park {sp_start sp_block sp_ind : SurfPos} {s_ad s' : ScannerState}
    {ev_c ev_o : List Event} {c : Char}
    (hS : TSLYamlStream sp_start s_ad sp_block ev_c ev_o [])
    (hcorr : ScannerSurfCorr s_ad sp_ind) (hpeek : s_ad.peek? = some '?')
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_ad '?' = .ok (some s'))
    (h_route : ∀ sp_k ev, TBlockMapEntry sp_ind.col sp_ind sp_k ev →
      TLYamlStream sp_start sp_k (ev_c ++ ev_o ++ ev))
    (h_noflow : s_ad.inFlow = false)
    (h_top : s_ad.currentIndent ≤ (s_ad.col : Int))
    (h_nic : s_ad.needIndentCheck = false)
    (h_candidate : isKeyCandidate s_ad = true) :
    ∃ sp', GLit '?' sp_ind sp' ∧ ScannerSurfCorr s' sp' ∧
      TSLYamlStream sp_start s' sp_block ev_c ev_o [] ∧
      TPendingNode sp_start false sp_block sp' ev_c ev_o [] ∧
      ContentPark sp_start sp' c ev_c (sp_ind.col + 1) ev_o ∧
      IndentFloor s' (sp_ind.col + 1) ∧ NextIsSep s' ∧
      s'.currentIndent = (sp_ind.col : Int) := by
  obtain ⟨sp', h_lit, hcorr', hS', hP⟩ :=
    question_step hS hcorr hpeek h_dispatch h_route
  have hk := dispatchBlock_question_scanKey h_dispatch
  have hlo := scanKey_col_le_currentIndent h_noflow hk
  have hhi := IndentStackCover.scanKey_top_le h_noflow hk h_top
  have hcol := hcorr.col_eq
  have hwidth : s'.currentIndent = (sp_ind.col : Int) := by omega
  have hnic := (scanKey_needIndentCheck h_noflow hk).trans h_nic
  have hfloor : IndentFloor s' (sp_ind.col + 1) :=
    IndentFloor.succ_of_int_le hnic (by omega)
  have hnext := nextIsSep_of_scanKey h_noflow hpeek h_candidate hk
  refine ⟨sp', h_lit, hcorr', hS', hP, ?_, hfloor, hnext, hwidth⟩
  exact .mapValue sp_ind.col ev_o fun sp_mid ev_n h =>
    h_route _ _ (.explicitEmpty sp_ind.col _ _ _ _ h_lit (.node sp_ind.col .blockOut _ _ _ h))

#print axioms map_width_agreement
#print axioms question_park
end FlowBlockResearch.Depth0QuestionPark
