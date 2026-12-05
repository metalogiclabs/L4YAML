/- Actual document-end route through the shared production flow_open_step.
   Prior marker dispatch, source trace, and owner depth-zero carrier remain premises. -/
module
public import Research.FlowBlock.Depth0ParkConsumer
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.StructureProduction
public section

namespace FlowBlockResearch.Depth0DocEndConsumer
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift StreamBridge.TPendingNode

section Marker
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.StructureCoupling
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.PreprocessProduction L4YAML.Proofs.LandingTab
open L4YAML.Proofs.ScanStrictCoupling

/-- The actual landing, not a supplied separation or an assumed no-break
    property. The same-line arm is excluded by [204]'s suffix restriction. -/
lemma route_of_preprocess {start tblock scan : SurfPos} {sc prep : ScannerState}
    {ec : List Event} {c : Char}
    (stream : TLYamlStream start tblock ec) (marker : SCDocumentEnd tblock scan)
    (corr : ScannerSurfCorr sc scan) (next : NextIsSep sc)
    (tail : LineTailSuffix scan.chars)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hc : c = '[' ∨ c = '{') :
    ∃ land, ScannerSurfCorr prep land ∧ FlowRoute start land 0 (ec ++ [.endDocument]) := by
  obtain ⟨mid, ws, land, hland, hws, hcomment, hcorr, hpk, _⟩ :=
    preprocess_some_ssl_comments_landing sc scan prep c corr hpre
      (sp_gram := scan) (GStar.nil _) (fun _ _ => next.gate)
  have he : land = ws := by
    rcases hpk with h | h
    · exact h
    · rw [preprocess_some_peek hpre] at h
      cases h
  subst land
  rcases hland with h | h
  · have hsep : SSeparateLines 0 mid ws :=
      SSeparateLines.commented 0 mid mid ws (sslComments_refl_of_col0 h.2.1)
        (SFlowLinePrefix.mk 0 mid mid ws (SIndent.zero mid)
          (ScalarProduction.gstar_sswhite_to_gopt_sep hws))
    refine ⟨ws, hcorr, ?_⟩
    intro tok events hT finish hssl
    simpa [List.append_assoc] using
      TLYamlStream.suffixRoute stream marker h.1 finish events
        (.flowInBlock 0 .blockIn mid ws tok finish events hsep (.content _ _ _ _ _ hT) hssl)
  · rw [h.1] at hws
    obtain ⟨rest, hpos⟩ := ScalarProduction.peek_some_sp hcorr (preprocess_some_peek hpre)
    have hhead : ws.chars.head? = some c := by rw [hpos]; rfl
    exact (LineNoOpen.no_open_across_whites tail.toLineNoOpen hws hhead hc).elim

/-- Derive the three source-side facts from the actual preceding marker
    dispatcher, with no finite corpus assumptions. -/
lemma marker_payment {before sc : ScannerState} {tblock scan : SurfPos}
    (beforeCorr : ScannerSurfCorr before tblock)
    (atMarker : atDocumentEnd before = true)
    (hmark : scanDocumentEnd before = .ok sc)
    (beforeBase : IndentStackBase.SentinelBase before)
    (marker : SCDocumentEnd tblock scan) (corr : ScannerSurfCorr sc scan) :
    NextIsSep sc ∧ LineTailSuffix scan.chars ∧ sc.currentIndent < 0 := by
  obtain ⟨rest,hchars,_⟩ := atDocumentEnd_chars before tblock beforeCorr atMarker
  exact ⟨nextIsSep_after_marker3 beforeCorr hchars corr
      (SCDocumentEnd_chars marker hchars) (atDocumentEnd_follower atMarker),
    (scanDocumentEnd_restTailSuffix corr.end_eq hmark).to_surface corr,
    ColFloor.scanDocumentEnd_currentIndent_neg hmark beforeBase⟩

end Marker

lemma actualMarkerFacts {start tblock scan : SurfPos} {before sc prep : ScannerState}
    {ec : List Event} {c : Char}
    (s : SDepth0 start sc) (b : ScanBundle sc) (h0 : sc.flowLevel = 0)
    (beforeCorr : ScannerSurfCorr before tblock) (atMarker : atDocumentEnd before = true)
    (hmark : scanDocumentEnd before = .ok sc)
    (beforeBase : IndentStackBase.SentinelBase before)
    (clear : sc.directivesPresent = false)
    (t : TSLYamlStream start sc tblock ec [.endDocument] [])
    (marker : SCDocumentEnd tblock scan) (corr : ScannerSurfCorr sc scan)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c))) :
    OpenFacts start sc prep c := by
  obtain ⟨flag,g,bl,f,ss,hg,hf,hp,hd,hcorr,hbl⟩ := s
  have he := ScannerSurfCorr_unique hcorr corr
  subst ss
  have hflag : flag = false := by
    cases flag with
    | false => rfl
    | true =>
      have ht := hd rfl
      rw [clear] at ht
      cases ht
  subst flag
  obtain ⟨next,tail,_⟩ :=
    marker_payment beforeCorr atMarker hmark beforeBase marker corr
  exact ⟨g,bl,bl,f,scan,tblock,ec,[.endDocument],0,hg,hbl,
    Depth0ParkConsumer.emptyTraceStack h0 hf,hp,corr,b,t,
    .inr (.inr ⟨rfl,marker,rfl,fun hc => route_of_preprocess t.stream marker corr next tail hpre hc⟩)⟩

lemma openAfterMarker {start tblock scan : SurfPos} {before sc out : ScannerState}
    {ec : List Event}
    (d : Depth0 start sc)
    (beforeCorr : ScannerSurfCorr before tblock) (atMarker : atDocumentEnd before = true)
    (hmark : scanDocumentEnd before = .ok sc)
    (beforeBase : IndentStackBase.SentinelBase before)
    (clear : sc.directivesPresent = false)
    (t : TSLYamlStream start sc tblock ec [.endDocument] [])
    (marker : SCDocumentEnd tblock scan) (corr : ScannerSurfCorr sc scan)
    (hok : scanNextToken sc = .ok (some out)) (h0 : sc.flowLevel = 0)
    (h1 : 1 ≤ out.flowLevel) :
    FlowInv start out := by
  apply flow_open_step start sc out hok h0 h1
  intro prep c hpre
  exact actualMarkerFacts d.2.1 d.2.2 h0 beforeCorr atMarker hmark beforeBase clear t marker corr hpre

#print axioms route_of_preprocess
#print axioms marker_payment
#print axioms actualMarkerFacts
#print axioms openAfterMarker
end FlowBlockResearch.Depth0DocEndConsumer
