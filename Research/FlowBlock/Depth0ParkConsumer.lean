/-
Actual parked OpenFacts consumer. No new scanner invariant.
At a real question dispatch, the qualified producer retains the route width
and separator; the original source trace supplies events. Right-of-indent
is required only at the actual preprocessing landing, not hypothetical
landings. Universal B and the full set of park producers remain open.
-/
module
public import Research.FlowBlock.Depth0QuestionPark
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public section
set_option autoImplicit false
namespace FlowBlockResearch.Depth0ParkConsumer
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowIndexLift L4YAML.Proofs.ScannerPlainScalarValid

lemma emptyTraceStack {start block flow : SurfPos} {sc : ScannerState}
    (h0 : sc.flowLevel = 0)
    (h : FlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block flow) :
    TFlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block block flow [] := by
  refine ⟨h, ?_⟩
  obtain ⟨n, kc, km, g, s0, hB, hsz, _⟩ := h
  have hks : sc.flowStack = #[] := Array.eq_empty_of_size_eq_zero (by omega)
  rw [h0, hks] at hB ⊢
  generalize tailOf sc.tokens = tl at hB ⊢
  cases hB with
  | nil sp tl => exact ⟨#[], 0, KmSound.empty sc 0, fun n _ => ⟨.nil _ _, by omega⟩⟩
  | «open» d ks km tl sp_block sp_cur h => cases h

/-- Construct OpenFacts from the owner's real depth-zero S carrier and the
    actual T park. The old universal h_nur is deliberately not a premise. -/
lemma actualParkFacts {start tblock scan : SurfPos} {sc prep : ScannerState}
    {ec eo : List Event} {m : Nat} {c : Char}
    (s : SDepth0 start sc) (b : ScanBundle sc) (h0 : sc.flowLevel = 0)
    (clear : sc.directivesPresent = false)
    (t : TSLYamlStream start sc tblock ec eo [])
    (corr : ScannerSurfCorr sc scan)
    (park : ContentPark start scan c ec m eo) (floor : IndentFloor sc m)
    (next : NextIsSep sc) (hright : sc.currentIndent < (prep.col : Int))
    (hpos : 0 < scan.col ∨ m = 0) :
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
  exact ⟨g,bl,bl,f,scan,tblock,ec,eo,m,hg,hbl,emptyTraceStack h0 hf,
    hp,corr,b,t,.inl ⟨park,floor,next,.inr ⟨hright,hpos⟩⟩⟩

/-- Actual question dispatcher followed by actual scanner opening.
    The producer's index is the scanner's own width, not a guessed S/T
    equality. The pre-existing entry route and actual right-of-indent
    condition are explicit. -/
lemma openAfterQuestion {start tblock ind : SurfPos} {before sc out : ScannerState}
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
    (h0 : sc.flowLevel = 0)
    (hok : scanNextToken sc = .ok (some out)) (h1 : 1 ≤ out.flowLevel)
    (hright : ∀ prep c, scanNextToken_preprocess sc = .ok (some (prep,c)) →
      sc.currentIndent < (prep.col : Int)) :
    FlowInv start out := by
  apply flow_open_step start sc out hok h0 h1
  intro prep c hpre
  obtain ⟨land,hlit,hc,ht,_,park,floor,next,_⟩ :=
    Depth0QuestionPark.question_park (c := c) hS hcorr hpeek hdispatch hroute
      hnf htop hnic hcandidate
  have hcol := glit_col hlit
  exact actualParkFacts d.2.1 d.2.2 h0 clear ht hc park floor next
    (hright prep c hpre) (.inl (by omega))

#print axioms emptyTraceStack
#print axioms actualParkFacts
#print axioms openAfterQuestion
end FlowBlockResearch.Depth0ParkConsumer
