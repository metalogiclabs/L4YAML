import Tests.AdversarialInstantiation.SavedOnLineRows
import InheritedRunComplete
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.InheritedPropertyGate L4YAML.Tests.Guards.InheritedRunComplete
open L4YAML.Tests.Guards.FlowMarkerGate L4YAML.Tests.Guards.FreshFlowComplete
open L4YAML.Tests.Guards.KeyDemandFrontier
namespace L4YAML.Tests.Guards.KeyCloseComplete

open Tests.AdversarialInstantiation.P960 Tests.AdversarialInstantiation.SavedOnLineRows

/-- The unsaved opening and the colon need only share the scanner fields in
item 960. The live key is strictly behind the colon by the prefix invariant. -/
lemma unsavedOnLine (input : String) : UnsavedOnLine input := by
  intro q t p u hO _ pathT ht hk hiv hi hdoc hp hu hpk hpossP' _ hKeyLine hkeep
  obtain ⟨x,d,hPath,h0X,hpreX,hres,y,hOpen,h1Y⟩ := hO
  have hn := open_no_residue (dirInv_of_prefix hPath).2 hOpen h0X h1Y
  obtain ⟨hResid,hPR⟩ := hres.resolve_left (fun h => hn (.inl h))
  have hposs : t.simpleKey.possible = true := by rw [← hpk]; exact hpossP'
  have hd : InheritedColon t := by
    refine ⟨p,u,hp,hu,?_,by simp [hpossP'],?_⟩
    · rw [hpk]
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ((bundle_of_prefix pathT).kbc.1 hposs)
        (preprocess_offset_ge _ _ _ hp))
    · rintro ⟨l,he,hne,hl⟩
      exact ((hkeep l he).resolve_left hne).2 hl
  have hpossP : q.simpleKey.possible = true := by rw [← hk]; exact hposs
  have hqline : q.line = t.line := by
    rw [← hKeyLine, ← hk]
    exact (inherited_colon_same_line pathT ht hd).2.2
  by_cases hFresh : q.simpleKey.pos.offset = q.offset
  · exact fresh_flow_open_not_owed hPath hOpen h0X h1Y hpreX pathT ht hd hk hi hqline hdoc hiv hFresh hResid
  · have hnb := flow_open_not_boundary hOpen h0X h1Y hpreX
    have hbr := (open_step_bracket hOpen h0X h1Y).2 q d hpreX
    have hsDir := (open_step_bracket hOpen h0X h1Y).1
    have hdp : q.directivesPresent = false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hpreX]
      exact hsDir
    obtain ⟨hK,hL,hSt,_,_,_,hP0,hKl0⟩ := inherited_prep_origin hPath h0X hpreX hpossP hKeyLine hFresh hnb
    have hProp := (inherited_prep_property_or_colon hPath h0X hpreX hpossP hKeyLine hFresh hnb
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)
        (by rcases hbr with rfl | rfl <;> decide)).resolve_right (by rcases hbr with rfl | rfl <;> decide)
    have hpl := propLast_of_kept_property hPath hdp hpreX hSt hProp
    have hClear := future_property_clear hPath h0X hsDir hpl pathT ht hd
      (by rw [hk,hK]) (hi.trans hSt) hP0 (hL.symm.trans hqline)
      (hdoc.trans (preprocess_preserves_docStartLine _ _ _ hpreX))
      (hiv.trans (preprocess_preserves_implicitValueLine _ _ _ hpreX))
    letI : L4YAML.Proofs.StreamContinuation.CanStep x := ⟨_, hOpen⟩
    obtain ⟨_,_,hC,hNext⟩ := inherited_property_landing hPath h0X hpreX hdp hpossP hKeyLine hFresh hnb hProp
    have hOff : q.offset ≠ x.offset := by
      intro h
      obtain ⟨sp,hcorr⟩ := corr_of_prefix hPath
      obtain ⟨spP,hcorrP⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcorr _ _ hpreX
      have he : x.peek? = q.peek? := L4YAML.Proofs.ScalarWalkColFloor.peek_congr
        (L4YAML.Proofs.TabIndentBridge.preprocess_input hpreX).symm h.symm (by
          rw [hcorr.end_eq,hcorrP.end_eq,L4YAML.Proofs.TabIndentBridge.preprocess_input hpreX])
      unfold NextIsSep at hNext
      rw [he,preprocess_some_peek hpreX] at hNext
      rcases hbr with rfl | rfl <;>
        simp [isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at hNext
    rcases hPR hClear with h | h | h | h
    · omega
    · exact hC h
    · exact hOff h
    · omega

lemma closeKeyRest (input : String) : SideCloseKeyRest input :=
  closeKeyRest_of_unsaved (unsavedOnLine input)

#print axioms unsavedOnLine
#print axioms closeKeyRest
end L4YAML.Tests.Guards.KeyCloseComplete
