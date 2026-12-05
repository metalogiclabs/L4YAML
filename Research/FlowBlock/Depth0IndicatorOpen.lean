/-
Actual dash and colon opening producers. Reuse the existing trace routes,
scanner-paid indentation floors, and shared OpenFacts consumer.
Incoming T routes, saved-key lineage, Depth0 and actual landing remain explicit.
-/
module
public import Research.FlowBlock.Depth0ParkConsumer
import all L4YAML.Proofs.Production.StreamAccum
public section
set_option autoImplicit false

namespace FlowBlockResearch.Depth0IndicatorOpen
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge
open FlowBlockResearch.Depth0ParkConsumer

/-- The real dash transition pays its own column, using the accumulator's
    unconditional floor proof and the original grammatical entry route. -/
lemma openAfterDash {start tblock ind : SurfPos}
    {before prep ad sc out : ScannerState} {ec eo : List Event}
    (hpre : scanNextToken_preprocess before = .ok (some (prep, '-')))
    (had : ad = if prep.allowDirectives then
      { prep with allowDirectives := false, documentEverStarted := true } else prep)
    (hS : TSLYamlStream start ad tblock ec eo [])
    (hcorr : ScannerSurfCorr prep ind)
    (hdisp : scanNextToken_dispatchBlockIndicators ad '-' = .ok (some sc))
    (hroute : ∀ sp' sp_k ev, GLit '-' ind sp' → GNot SNsChar sp' →
      TBlockIndented ind.col .blockIn sp' sp_k ev → TLYamlStream start sp_k (ec ++ eo ++ ev))
    (hnf : prep.inFlow = false)
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0)
    (hok : scanNextToken sc = .ok (some out)) (h1 : 1 ≤ out.flowLevel)
    (hright : ∀ p c, scanNextToken_preprocess sc = .ok (some (p,c)) →
      sc.currentIndent < (p.col : Int)) :
    FlowInv start out := by
  have hdisp' : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then
        { prep with allowDirectives := false, documentEverStarted := true } else prep)
      '-' = .ok (some sc) := by rw [← had]; exact hdisp
  have hcorr' : ScannerSurfCorr ad ind := by
    rw [had]; exact corr_of_allowDirectives_update hcorr
  have hp : ad.peek? = some '-' := by
    have hp0 : prep.peek? = some '-' := preprocess_some_peek hpre
    rw [had]; split <;> exact hp0
  obtain ⟨land, hlit, hnot, hc, ht, _⟩ :=
    dash_step hS hcorr' hp hdisp hroute
  have hf := indicator_floor_dash_at_col (k := ind.col) rfl hcorr hpre hdisp'
  have hn := dispatchBlock_next_of_some hnf (preprocess_some_peek hpre) hdisp'
  apply flow_open_step start sc out hok h0 h1
  intro p c h
  have park : ContentPark start land c ec (ind.col + 1) eo :=
    .block ind.col eo fun sp_mid ev_n hnode => hroute _ _ _ hlit hnot hnode
  have hcol := glit_col hlit
  exact actualParkFacts d.2.1 d.2.2 h0 clear ht hc park hf hn
    (hright p c h) (.inl (by omega))

/-- A colon's grammatical width follows either the fresh save at the
    indicator or the inherited live key, not an arbitrary receiver column. -/
lemma openAfterColon {start tblock ind : SurfPos}
    {before prep ad sc out : ScannerState} {ec eo : List Event} {n : Nat}
    (hpre : scanNextToken_preprocess before = .ok (some (prep, ':')))
    (had : ad = if prep.allowDirectives then
      { prep with allowDirectives := false, documentEverStarted := true } else prep)
    (hS : TSLYamlStream start ad tblock ec eo [])
    (hcorr : ScannerSurfCorr prep ind)
    (hdisp : scanNextToken_dispatchBlockIndicators ad ':' = .ok (some sc))
    (hslots : ad.simpleKey.possible = true → ∀ i t,
      i = ad.simpleKey.tokenIndex ∨ i = ad.simpleKey.tokenIndex + 1 →
      ad.tokens.toList[i]? = some t → t.val = .placeholder)
    (hroute : ∀ sp' sp_k ev, GLit ':' ind sp' →
      TBlockNode (n + 1) .blockOut sp' sp_k ev → TLYamlStream start sp_k (ec ++ eo ++ ev))
    (hnf : prep.inFlow = false)
    (payment : (n = ind.col ∧ prep.simpleKey.pos.col = prep.col) ∨
      (before.simpleKey.possible = true ∧ before.simpleKey.pos.col = n ∧
       prep.simpleKey = before.simpleKey ∧ prep.simpleKey.pos.line = prep.line ∧
       prep.simpleKey.pos.offset ≠ prep.offset))
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0)
    (hok : scanNextToken sc = .ok (some out)) (h1 : 1 ≤ out.flowLevel)
    (hright : ∀ p c, scanNextToken_preprocess sc = .ok (some (p,c)) →
      sc.currentIndent < (p.col : Int)) :
    FlowInv start out := by
  have hdisp' : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then
        { prep with allowDirectives := false, documentEverStarted := true } else prep)
      ':' = .ok (some sc) := by rw [← had]; exact hdisp
  have hcorr' : ScannerSurfCorr ad ind := by
    rw [had]; exact corr_of_allowDirectives_update hcorr
  have hp : ad.peek? = some ':' := by
    have hp0 : prep.peek? = some ':' := preprocess_some_peek hpre
    rw [had]; split <;> exact hp0
  obtain ⟨land, hlit, hc, ht, _⟩ :=
    colon_step hS hcorr' hp hdisp hslots hroute
  have hf : IndentFloor sc (n + 1) := by
    rcases payment with ⟨he, hs⟩ | ⟨hposs, hcol, hinh, hline, hbehind⟩
    · exact indicator_floor_colon_at_col_of_save he.symm hcorr
        (noflow_disp_of_noflow hnf) hs hpre hdisp'
    · exact implicit_key_floor hposs hcol hinh hline hbehind hnf hpre hdisp'
  have hn := dispatchBlock_next_of_some hnf (preprocess_some_peek hpre) hdisp'
  apply flow_open_step start sc out hok h0 h1
  intro p c h
  have park : ContentPark start land c ec (n + 1) eo :=
    .mapValue n eo fun sp_mid ev_n hnode => hroute _ _ _ hlit hnode
  have hcol := glit_col hlit
  exact actualParkFacts d.2.1 d.2.2 h0 clear ht hc park hf hn
    (hright p c h) (.inl (by omega))

#print axioms openAfterDash
#print axioms openAfterColon
end FlowBlockResearch.Depth0IndicatorOpen
