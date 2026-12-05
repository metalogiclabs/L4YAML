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

#print axioms route_or_residual
#print axioms current_route_or_residual
#print axioms open_or_debt
end FlowBlockResearch.Depth0CurrentPark
