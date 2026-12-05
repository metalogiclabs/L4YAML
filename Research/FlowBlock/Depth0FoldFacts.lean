/- Fold-facing parked producers. The guard already demanded by ScanTraceGap supplies
   the actual right-of-indent fact; no future step or hypothetical landing premise.
   Incoming stream, grammatical route, slots and key lineage remain explicit. -/
module
public import Research.FlowBlock.Depth0IndicatorOpen
public import Research.FlowBlock.Depth0DocEndConsumer
import all L4YAML.Proofs.Production.StreamAccum
public section
set_option autoImplicit false

namespace FlowBlockResearch.Depth0FoldFacts
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge
open FlowBlockResearch.Depth0ParkConsumer

lemma questionFacts {start tblock ind : SurfPos} {before sc landing : ScannerState} {c : Char}
    {ec eo : List Event}
    (hS : TSLYamlStream start before tblock ec eo [])
    (hcorr : ScannerSurfCorr before ind) (hpeek : before.peek? = some '?')
    (hdispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some sc))
    (hroute : ∀ sp_k ev, TBlockMapEntry ind.col ind sp_k ev →
      TLYamlStream start sp_k (ec ++ eo ++ ev))
    (hnf : before.inFlow = false)
    (htop : before.currentIndent ≤ (before.col : Int))
    (hnic : before.needIndentCheck = false)
    (hcandidate : isKeyCandidate before = true)
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0) (hpark : OpenParked sc landing) :
    OpenFacts start sc landing c := by
  obtain ⟨land,hlit,hc,ht,_,park,floor,next,_⟩ :=
    Depth0QuestionPark.question_park (c := c) hS hcorr hpeek hdispatch hroute
      hnf htop hnic hcandidate
  have hcol := glit_col hlit
  exact actualParkFacts d.2.1 d.2.2 h0 clear ht hc park floor next
    hpark.1 (.inl (by omega))

lemma dashFacts {start tblock ind : SurfPos}
    {before prep ad sc landing : ScannerState} {c : Char} {ec eo : List Event}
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
    (h0 : sc.flowLevel = 0) (hpark : OpenParked sc landing) :
    OpenFacts start sc landing c := by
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
  have park : ContentPark start land c ec (ind.col + 1) eo :=
    .block ind.col eo fun sp_mid ev_n hnode => hroute _ _ _ hlit hnot hnode
  have hcol := glit_col hlit
  exact actualParkFacts d.2.1 d.2.2 h0 clear ht hc park hf hn
    hpark.1 (.inl (by omega))

lemma colonFacts {start tblock ind : SurfPos}
    {before prep ad sc landing : ScannerState} {c : Char} {ec eo : List Event} {n : Nat}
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
    (h0 : sc.flowLevel = 0) (hpark : OpenParked sc landing) :
    OpenFacts start sc landing c := by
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
  have park : ContentPark start land c ec (n + 1) eo :=
    .mapValue n eo fun sp_mid ev_n hnode => hroute _ _ _ hlit hnode
  have hcol := glit_col hlit
  exact actualParkFacts d.2.1 d.2.2 h0 clear ht hc park hf hn
    hpark.1 (.inl (by omega))

#print axioms questionFacts
#print axioms dashFacts
#print axioms colonFacts
end FlowBlockResearch.Depth0FoldFacts
