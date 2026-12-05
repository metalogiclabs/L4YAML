/- Classify the CURRENT T park, without reconstructing its dispatch history.
   The open side consumes the existing event/route witness; the other side
   retains an explicit geometry debt or an unclassified park family.
   Neither side asserts a universal B or retires an R2 slot. -/
module
public import Research.FlowBlock.Depth0FoldFacts
public section
set_option autoImplicit false
namespace FlowBlockResearch.Depth0CurrentPark
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge
open FlowBlockResearch.Depth0ParkConsumer

/-- Exact residual families, not a True/punt alternative. The completed-content
    family includes compact-entry content; its closure and white run survive. -/
def ResidualRoute (start block scan : SurfPos) (ec eo : List Event) (p : List String) : Prop :=
  (block = scan ∧ scan.col = 0 ∧ GStar SLDocumentPrefix start scan ∧ ec = [] ∧ eo = [] ∧ p = []) ∨
  (SCDocumentEnd block scan ∧ eo = [.endDocument]) ∨
  (∃ gram, GStar SSWhite gram scan ∧
    (∀ mid, SSLComments gram mid → TLYamlStream start mid (ec ++ eo)) ∧ p = [])

lemma route_or_residual {start block scan : SurfPos} {ec eo : List Event}
    {p : List String} {c : Char}
    (h : TPendingNode start false block scan ec eo p) (hc : c = '[' ∨ c = '{') :
    (p = [] ∧ ∃ m, ContentPark start scan c ec m eo) ∨
      ResidualRoute start block scan ec eo p := by
  cases h with
  | noPending sp ec hcol hprefix hnil =>
    exact .inr (.inl ⟨rfl,hcol,hprefix,hnil,rfl,rfl⟩)
  | pendingDocEnd block scan ec p marker =>
    exact .inr (.inr (.inl ⟨marker,rfl⟩))
  | pendingDocStart block scan ec ed route =>
    exact .inl ⟨rfl,0,.docStart ed route⟩
  | pendingContent block scan gram ec eo close run =>
    exact .inr (.inr (.inr ⟨gram,run,close,rfl⟩))
  | pendingProps block scan node sp n ec eo ep sep props route =>
    have hval : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '*' := by
      rcases hc with rfl | rfl <;> decide
    exact .inl ⟨rfl,n,.props n node sp eo ep sep props route hval⟩
  | pendingBlock block scan n ec eo close =>
    exact .inl ⟨rfl,n+1,.block n eo close⟩
  | pendingMapValue block scan n ec eo close =>
    exact .inl ⟨rfl,n+1,.mapValue n eo close⟩
  | pendingBlockContent block scan gram n ec eo close _ run =>
    exact .inr (.inr (.inr ⟨gram,run,close,rfl⟩))

/-- Reuse the current fold's actual T-side witness, not a historical producer. -/
lemma current_route_or_residual {start : SurfPos} {sc : ScannerState} {c : Char}
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (hc : c = '[' ∨ c = '{') :
    ∃ block scan ec eo p, TSLYamlStream start sc block ec eo p ∧ ScannerSurfCorr sc scan ∧
      ((p = [] ∧ ∃ m, ContentPark start scan c ec m eo) ∨ ResidualRoute start block scan ec eo p) := by
  obtain ⟨flag,block,scan,ec,eo,p,t,h,corr,hflag⟩ := d.1
  have hf : flag = false := by
    cases flag with
    | false => rfl
    | true =>
      have ht := hflag rfl
      rw [clear] at ht
      cases ht
  subst flag
  exact ⟨block,scan,ec,eo,p,t,corr,route_or_residual h hc⟩

/-- At the current opening, either the existing witness pays OpenFacts, or
    retain its exact residual. A geometry debt is for that witness only;
    it is not a refutation that a different witness could pay. -/
lemma open_or_debt {start : SurfPos} {sc prep : ScannerState} {c : Char}
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0) (hpark : OpenParked sc prep)
    (hc : c = '[' ∨ c = '{') :
    OpenFacts start sc prep c ∨
      ∃ block scan ec eo p, TSLYamlStream start sc block ec eo p ∧ ScannerSurfCorr sc scan ∧
        (ResidualRoute start block scan ec eo p ∨
          (p = [] ∧ ∃ m, ContentPark start scan c ec m eo ∧
            ¬ (IndentFloor sc m ∧ NextIsSep sc ∧ (0 < scan.col ∨ m = 0)))) := by
  classical
  obtain ⟨block,scan,ec,eo,p,t,corr,h⟩ := current_route_or_residual d clear hc
  rcases h with ⟨hp,m,route⟩ | residual
  · subst p
    by_cases g : IndentFloor sc m ∧ NextIsSep sc ∧ (0 < scan.col ∨ m = 0)
    · exact .inl (actualParkFacts d.2.1 d.2.2 h0 clear t corr route g.1 g.2.1 hpark.1 g.2.2)
    · exact .inr ⟨block,scan,ec,eo,[],t,corr,.inr ⟨rfl,m,route,g⟩⟩
  · exact .inr ⟨block,scan,ec,eo,p,t,corr,.inl residual⟩


/-- Geometry supplied by the existing scanner-side pending witness, without
    identifying its hidden grammar width with the T-side width. -/
def SGeometryReady (sc : ScannerState) (scan : SurfPos) : Prop :=
  sc.needIndentCheck = false ∧ NextIsSep sc ∧ 0 < scan.col

/-- The other S-side park families remain explicit. They are not claimed
    disjoint from geometry readiness, or impossible at a real opening. -/
def SResidual (start block scan : SurfPos) (sc : ScannerState) : Prop :=
  (block = scan ∧ scan.col = 0 ∧ GStar SLDocumentPrefix start scan ∧
    sc.currentIndent < 0) ∨
  CompletedTail sc ∨
  (SCDocumentEnd block scan ∧ sc.currentIndent < 0) ∨
  (SLYamlStream start block ∧
    (sc.simpleKeyAllowed = true ∨ sc.simpleKey.possible = true))

lemma s_geometry_or_residual {start block scan : SurfPos} {sc : ScannerState}
    (h : PendingNode sc false start block scan) (hnf : sc.inFlow = false) :
    SGeometryReady sc scan ∨ SResidual start block scan sc := by
  cases h with
  | noPending _ _ hcol _ hprefix _ htop _ =>
    exact .inr (.inl ⟨rfl, hcol.resolve_right (by simp [hnf]), hprefix hnf, htop hnf⟩)
  | pendingContent => exact .inr (.inr (.inl (by assumption)))
  | pendingBlockContent => exact .inr (.inr (.inl (by assumption)))
  | pendingDocEnd => exact .inr (.inr (.inr (.inl ⟨by assumption, by assumption⟩)))
  | pendingFlow => exact .inr (.inr (.inr (.inr ⟨by assumption, by assumption⟩)))
  | pendingProps =>
    exact .inl ⟨by assumption, (show sc.inFlow = false → NextIsSep sc from by assumption) hnf,
      by assumption⟩
  | pendingDocStart _ _ scan _ hnic _ _ _ _ hnic0 =>
    refine .inl ⟨hnic, (show sc.inFlow = false → NextIsSep sc from by assumption) hnf, ?_⟩
    have hne : scan.col ≠ 0 := by
      intro hz
      have hbad := hnic0 hz
      rw [hnic] at hbad
      cases hbad
    omega
  | pendingBlock _ _ scan n _ _ hf _ hcol =>
    exact .inl ⟨hf.1, (show sc.inFlow = false → NextIsSep sc from by assumption) hnf,
      by omega⟩
  | pendingMapValue _ _ _ n _ hf =>
    exact .inl ⟨hf.1, (show sc.inFlow = false → NextIsSep sc from by assumption) hnf,
      by assumption⟩

/-- On the geometry-ready S families, the exact demand is an upper bound
    on the original T-side width, NOT equality with the S-side width.
    Preserve residual S families and T route families separately. -/
lemma open_or_width_debt {start : SurfPos} {sc prep : ScannerState} {c : Char}
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0) (hpark : OpenParked sc prep)
    (hc : c = '[' ∨ c = '{') :
    OpenFacts start sc prep c ∨
      (∃ block scan, ScannerSurfCorr sc scan ∧ SResidual start block scan sc) ∨
      (∃ block scan ec eo p, TSLYamlStream start sc block ec eo p ∧ ScannerSurfCorr sc scan ∧
        (ResidualRoute start block scan ec eo p ∨
          (p = [] ∧ ∃ m, ContentPark start scan c ec m eo ∧ minContentIndentOf sc < m))) := by
  obtain ⟨block,scan,ec,eo,p,t,corr,h⟩ := current_route_or_residual d clear hc
  obtain ⟨flag,g,bl,f,ss,hg,hf,hp,hd,hcorr,hbl⟩ := d.2.1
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
  have hnf : sc.inFlow = false := by
    unfold ScannerState.inFlow
    rw [h0]
    rfl
  rcases s_geometry_or_residual hp hnf with ⟨hnic,hnext,hpos⟩ | sr
  · rcases h with ⟨hp,m,route⟩ | residual
    · subst p
      by_cases hm : m ≤ minContentIndentOf sc
      · exact .inl (actualParkFacts d.2.1 d.2.2 h0 clear t corr route ⟨hnic,hm⟩
          hnext hpark.1 (.inl hpos))
      · exact .inr (.inr ⟨block,scan,ec,eo,[],t,corr,.inr ⟨rfl,m,route,by omega⟩⟩)
    · exact .inr (.inr ⟨block,scan,ec,eo,p,t,corr,.inl residual⟩)
  · exact .inr (.inl ⟨f,scan,corr,sr⟩)


/-- The current seed prefix pays the bare-document arm directly. -/
lemma bareFactsFromCurrent {start scan : SurfPos} {sc prep : ScannerState} {c : Char}
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0)
    (t : TSLYamlStream start sc scan [] [] [])
    (corr : ScannerSurfCorr sc scan) (hcol : scan.col = 0)
    (hprefix : GStar SLDocumentPrefix start scan) :
    OpenFacts start sc prep c := by
  obtain ⟨flag,g,bl,f,ss,hg,hf,hp,hd,hcorr,hbl⟩ := d.2.1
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
  refine ⟨g,bl,bl,f,scan,scan,[],[],0,hg,hbl,emptyTraceStack h0 hf,
    hp,corr,d.2.2,t,.inr (.inl ⟨rfl,hcol,?_⟩)⟩
  intro mid ev hn
  simpa using TLYamlStream.bareRoute hprefix mid ev hn

open L4YAML.Proofs.StructureCoupling L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.LandingTab L4YAML.Proofs.ScanStrictCoupling

/-- The current marker witness pays the marker arm with its actual separator
    and line-tail facts, without a preceding marker dispatcher premise. -/
lemma markerFactsFromCurrent {start block scan : SurfPos} {sc prep : ScannerState}
    {ec : List Event} {c : Char}
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0)
    (t : TSLYamlStream start sc block ec [.endDocument] [])
    (corr : ScannerSurfCorr sc scan) (marker : SCDocumentEnd block scan)
    (next : NextIsSep sc) (tail : LineTailSuffix scan.chars)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c))) :
    OpenFacts start sc prep c := by
  obtain ⟨flag,g,bl,f,ss,hg,hf,hp,hd,hcorr,hbl⟩ := d.2.1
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
  exact ⟨g,bl,bl,f,scan,block,ec,[.endDocument],0,hg,hbl,
    emptyTraceStack h0 hf,hp,corr,d.2.2,t,
    .inr (.inr ⟨rfl,marker,rfl,fun hc =>
      FlowBlockResearch.Depth0DocEndConsumer.route_of_preprocess t.stream marker corr next tail hpre hc⟩)⟩

/-- Preserve the same original T witness when a payment is missing. -/
def RemainingOpenDebt (start : SurfPos) (sc : ScannerState) (c : Char) : Prop :=
  ∃ block scan ec eo p, TSLYamlStream start sc block ec eo p ∧ ScannerSurfCorr sc scan ∧
    ((p = [] ∧ ∃ m, ContentPark start scan c ec m eo ∧
        ((∃ f, SResidual start f scan sc) ∨ minContentIndentOf sc < m)) ∨
     (SCDocumentEnd block scan ∧ eo = [.endDocument] ∧
        ¬ (p = [] ∧ NextIsSep sc ∧ LineTailSuffix scan.chars)) ∨
     (∃ gram, GStar SSWhite gram scan ∧
        (∀ mid, SSLComments gram mid → TLYamlStream start mid (ec ++ eo)) ∧ p = []))

lemma current_open_or_remaining {start : SurfPos} {sc prep : ScannerState} {c : Char}
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0) (hpark : OpenParked sc prep)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hc : c = '[' ∨ c = '{') :
    OpenFacts start sc prep c ∨ RemainingOpenDebt start sc c := by
  classical
  obtain ⟨block,scan,ec,eo,p,t,corr,h⟩ := current_route_or_residual d clear hc
  rcases h with ⟨hp,m,route⟩ | residual
  · subst p
    obtain ⟨flag,g,bl,f,ss,hg,hf,hp,hd,hcorr,hbl⟩ := d.2.1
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
    have hnf : sc.inFlow = false := by
      unfold ScannerState.inFlow
      rw [h0]
      rfl
    rcases s_geometry_or_residual hp hnf with ⟨hnic,hnext,hpos⟩ | sr
    · by_cases hm : m ≤ minContentIndentOf sc
      · exact .inl (actualParkFacts d.2.1 d.2.2 h0 clear t corr route ⟨hnic,hm⟩
          hnext hpark.1 (.inl hpos))
      · exact .inr ⟨block,scan,ec,eo,[],t,corr,.inl ⟨rfl,m,route,.inr (by omega)⟩⟩
    · exact .inr ⟨block,scan,ec,eo,[],t,corr,.inl ⟨rfl,m,route,.inl ⟨f,sr⟩⟩⟩
  · rcases residual with ⟨hb,hcol,hprefix,hec,heo,hp⟩ | ⟨marker,heo⟩ | done
    · subst block
      subst ec
      subst eo
      subst p
      exact .inl (bareFactsFromCurrent d clear h0 t corr hcol hprefix)
    · by_cases pay : p = [] ∧ NextIsSep sc ∧ LineTailSuffix scan.chars
      · rcases pay with ⟨hp,hn,ht⟩
        subst p
        subst eo
        exact .inl (markerFactsFromCurrent d clear h0 t corr marker hn ht hpre)
      · exact .inr ⟨block,scan,ec,eo,p,t,corr,.inr (.inl ⟨marker,heo,pay⟩)⟩
    · exact .inr ⟨block,scan,ec,eo,p,t,corr,.inr (.inr done)⟩

/-- A completed S-side park cannot be the actual token-gated opening.
    The last real token is the actual last token, not a skipped placeholder. -/
lemma completedTail_not_openParked {sc prep : ScannerState}
    (h : CompletedTail sc) (park : OpenParked sc prep) : False := by
  obtain ⟨real, t, hlast, hcomplete⟩ := h
  cases hb : sc.tokens.back? with
  | none =>
    have hp := park.2.2
    simp [hb] at hp
  | some tok =>
    have hp := park.2.2
    rw [hb] at hp
    have hget : sc.tokens[sc.tokens.size - 1]! = tok := by
      rw [Array.back?_eq_getElem?] at hb
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hb] <;> rfl
    rw [real.lastRealTokenVal, hget] at hlast
    have he : tok.val = t := Option.some.inj hlast
    rw [← he] at hcomplete
    cases hv : tok.val <;> simp [hv, YamlToken.completesFlowValue] at hp hcomplete

/-- The actual parked opening excludes completed S tails. Other S residual
    families remain explicit; no assertion about the T family is made. -/
def LiveSResidual (start block scan : SurfPos) (sc : ScannerState) : Prop :=
  (block = scan ∧ scan.col = 0 ∧ GStar SLDocumentPrefix start scan ∧
    sc.currentIndent < 0) ∨
  (SCDocumentEnd block scan ∧ sc.currentIndent < 0) ∨
  (SLYamlStream start block ∧
    (sc.simpleKeyAllowed = true ∨ sc.simpleKey.possible = true))

lemma s_residual_live {start block scan : SurfPos} {sc prep : ScannerState}
    (h : SResidual start block scan sc) (park : OpenParked sc prep) :
    LiveSResidual start block scan sc := by
  rcases h with seed | done | marker | flow
  · exact .inl seed
  · exact (completedTail_not_openParked done park).elim
  · exact .inr (.inl marker)
  · exact .inr (.inr flow)

/-- When the S-side witness is the current marker, its own constructor
    supplies the separator and line tail, without reconstructing a dispatcher.
    Keep the marker-family premise and the empty T handle premise explicit. -/
lemma s_marker_payment {block scan : SurfPos} {sc : ScannerState}
    (marker : SCDocumentEnd block scan)
    (line : scan.col = 0 ∨ LineTailSuffix scan.chars)
    (next : sc.inFlow = false → NextIsSep sc)
    (hnf : sc.inFlow = false) :
    NextIsSep sc ∧ LineTailSuffix scan.chars := by
  refine ⟨next hnf, line.resolve_left ?_⟩
  cases marker
  change (3 : Nat) ≠ 0
  decide

/-- Sharpen the qualified disjunction at the actual OpenParked guard,
    preserving the original T witness and all remaining debts. -/
def LiveOpenDebt (start : SurfPos) (sc : ScannerState) (c : Char) : Prop :=
  ∃ block scan ec eo p, TSLYamlStream start sc block ec eo p ∧ ScannerSurfCorr sc scan ∧
    ((p = [] ∧ ∃ m, ContentPark start scan c ec m eo ∧
        ((∃ f, LiveSResidual start f scan sc) ∨ minContentIndentOf sc < m)) ∨
     (SCDocumentEnd block scan ∧ eo = [.endDocument] ∧
        ¬ (p = [] ∧ NextIsSep sc ∧ LineTailSuffix scan.chars)) ∨
     (∃ gram, GStar SSWhite gram scan ∧
        (∀ mid, SSLComments gram mid → TLYamlStream start mid (ec ++ eo)) ∧ p = []))

lemma current_open_or_live_debt {start : SurfPos} {sc prep : ScannerState} {c : Char}
    (d : Depth0 start sc) (clear : sc.directivesPresent = false)
    (h0 : sc.flowLevel = 0) (park : OpenParked sc prep)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hc : c = '[' ∨ c = '{') :
    OpenFacts start sc prep c ∨ LiveOpenDebt start sc c := by
  rcases current_open_or_remaining d clear h0 park hpre hc with paid | debt
  · exact .inl paid
  · obtain ⟨block,scan,ec,eo,p,t,corr,h⟩ := debt
    refine .inr ⟨block,scan,ec,eo,p,t,corr,?_⟩
    rcases h with ⟨hp,m,route,hr⟩ | marker | done
    · refine .inl ⟨hp,m,route,?_⟩
      rcases hr with ⟨f,sr⟩ | width
      · exact .inl ⟨f,s_residual_live sr park⟩
      · exact .inr width
    · exact .inr (.inl marker)
    · exact .inr (.inr done)

#print axioms completedTail_not_openParked
#print axioms s_residual_live
#print axioms s_marker_payment
#print axioms current_open_or_live_debt

#print axioms bareFactsFromCurrent
#print axioms markerFactsFromCurrent
#print axioms current_open_or_remaining

#print axioms s_geometry_or_residual
#print axioms open_or_width_debt

#print axioms route_or_residual
#print axioms current_route_or_residual
#print axioms open_or_debt
end FlowBlockResearch.Depth0CurrentPark
