/-!
Research-only compiler experiment against upstream PR #413, exact head
6160315825efeff4da45a5ce10c45a849d5fc7e0 (item 561).
Do not add a second carrier. Use the owner's Depth0 and actual preprocessor.
The remaining joint S/T park producer is explicitly NOT proved here.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import L4YAML.CapstoneAttr
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.ScalarProduction
import all L4YAML.Proofs.Scanner.ScannerProofs
import all L4YAML.Proofs.Production.StructureProduction
import all L4YAML.Proofs.Scanner.ScannerPlainScalar
import all L4YAML.Proofs.Scanner.BlockScalarIndentFloor
import all L4YAML.Proofs.Scanner.ScannerPlainContent
public section

namespace Depth0TransportResearch
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift StreamBridge.TPendingNode

/-- Any successful preprocessing that preserves the stack preserves
    the entire event/handle pair, for every pending handle list. -/
lemma events_of_indents_eq {sc prep : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hind : prep.indents = sc.indents) (p : List String) :
    goOut prep.tokens.toList p = goOut sc.tokens.toList p := by
  rcases preprocess_tokens_of_indents_eq hpre hind with he | ⟨t,ht,he⟩
  · rw [he]
  · have hs : ∀ r, goOut [t] r = ([], r) := fun r => by
      rw [goOut_silent t (by rw [ht]; rfl) (by rw [ht]; simp)
        (by intro a b; rw [ht]; simp)]
      rfl
    rw [he, Array.toList_push, Array.toList_push, goOut_append, goOut_append, hs, hs]
    simp

/-- Right of the ORIGINAL indentation, successful preprocessing cannot pop.
    This uses both the actual preprocessor's dichotomy and the bundle's
    monotone/sentinel stack facts, not an assumption that the stack survived. -/
lemma indents_of_right {sc prep : ScannerState} {c : Char}
    (b : ScanBundle sc)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hright : sc.currentIndent < (prep.col : Int)) :
    prep.indents = sc.indents := by
  rcases preprocess_indents_or_underIndent hpre with he | hle
  · exact he
  · have htop := preprocess_currentIndent_le hpre b.mono b.base
    omega

/-- Pay the actual silent-preprocess event transport on OpenParked's domain. -/
lemma events_of_parked {sc prep : ScannerState} {c : Char}
    (b : ScanBundle sc)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hpark : OpenParked sc prep) (p : List String) :
    goOut prep.tokens.toList p = goOut sc.tokens.toList p :=
  events_of_indents_eq hpre (indents_of_right b hpre hpark.1) p

/-- The owner's Depth0 supplies the original T park, cursor and closed
    stream. The transport preserves its exact events AND pending handles.
    No second S-side carrier and no new state invariant. -/
lemma depth0_events {start : SurfPos} {sc prep : ScannerState} {c : Char}
    (d : Depth0 start sc)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hpark : OpenParked sc prep) :
    ∃ flag block scan ec eo p, TSLYamlStream start sc block ec eo p ∧
      TPendingNode start flag block scan ec eo p ∧ ScannerSurfCorr sc scan ∧
      goOut prep.tokens.toList [] = (ec ++ eo,p) := by
  obtain ⟨ht, _, b⟩ := d
  obtain ⟨flag, block, scan, ec, eo, p, hstream, hnode, hcorr, _⟩ := ht
  exact ⟨flag, block, scan, ec, eo, p, hstream, hnode, hcorr,
    (events_of_parked b hpre hpark []).trans hstream.events⟩

/-- Equality of widths is sufficient but stronger than the bound needed
    for the IndentFloor conjunct. This does NOT derive the width ordering
    from independently existential S/T parks. -/
lemma floor_of_le {sc : ScannerState} {s t : Nat}
    (hfloor : IndentFloor sc s) (hle : t ≤ s) : IndentFloor sc t :=
  ⟨hfloor.1, Nat.le_trans hle hfloor.2⟩

/-- The actual preprocessing landing supplies the route at the park's
    reading index. Exclude the actual under-run disjunction locally:
    run end contradicts right-of-original-indent; tab contradicts the
    scanner's LandingTabFacts. At width zero no under-run is possible.
    This deliberately does not assert the stronger universal h_nur field
    of OpenFacts for arbitrary hypothetical SSLComments landings. -/
lemma route_of_right {start scan : SurfPos} {sc prep : ScannerState}
    {c : Char} {ec eo : List Event} {m : Nat}
    (park : ContentPark start scan c ec m eo)
    (floor : IndentFloor sc m) (next : NextIsSep sc)
    (corr : ScannerSurfCorr sc scan)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hright : sc.currentIndent < (prep.col : Int))
    (hpos : 0 < scan.col ∨ m = 0)
    (hc : c = '[' ∨ c = '{') :
    ∃ land, ScannerSurfCorr prep land ∧
      FlowRoute start land m (ec ++ eo) ∧ m ≤ minContentIndentOf prep := by
  obtain ⟨land, hcorr, hsep⟩ :=
    preprocess_some_separate_at_floor m sc scan prep c floor corr hpre (GStar.nil _)
      (fun _ _ => next.gate)
  rcases hsep with ⟨hs, hm⟩ | ⟨mid, _, hmid, hur, htabFacts, _, _⟩
  · exact ⟨land, hcorr,
      flow_route_park park (resolve_eps_of_next next corr hcorr (preprocess_some_peek hpre) hc hs), hm⟩
  · rcases hur with ⟨j, sx, hj, hind, _, hend | htab⟩
    · have hle := underRunEnd_col_le_currentIndent floor hmid hj hind hend hcorr
      omega
    · rcases hpos with hp | hm
      · exact (flowOpen_underRunTab_refuted floor htabFacts
          (fun he => by rw [he] at hmid; omega) hmid hj hind htab hc hpre).elim
      · omega

/-- The two consequential debts (events and actual separation) are
    delivered together to the flow-open consumer, conditional on the
    actual joint park producer and its S-side floor/separator. -/
lemma parked_route_and_events {start scan block : SurfPos} {sc prep : ScannerState}
    {c : Char} {ec eo : List Event} {m : Nat}
    (d : Depth0 start sc)
    (t : TSLYamlStream start sc block ec eo [])
    (park : ContentPark start scan c ec m eo)
    (floor : IndentFloor sc m) (next : NextIsSep sc)
    (corr : ScannerSurfCorr sc scan)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hpark : OpenParked sc prep) (hpos : 0 < scan.col ∨ m = 0)
    (hc : c = '[' ∨ c = '{') :
    ∃ land, ScannerSurfCorr prep land ∧ FlowRoute start land m (ec ++ eo) ∧
      m ≤ minContentIndentOf prep ∧ goOut prep.tokens.toList [] = (ec ++ eo, []) := by
  obtain ⟨land, hcorr, hroute, hm⟩ := route_of_right park floor next corr hpre hpark.1 hpos hc
  exact ⟨land, hcorr, hroute, hm, (events_of_parked d.2.2 hpre hpark []).trans t.events⟩

#print axioms events_of_indents_eq
#print axioms indents_of_right
#print axioms events_of_parked
#print axioms depth0_events
#print axioms floor_of_le
#print axioms route_of_right
#print axioms parked_route_and_events
end Depth0TransportResearch

open Lean Elab Command in
run_cmd do
  let names := [``Depth0TransportResearch.events_of_indents_eq,
    ``Depth0TransportResearch.indents_of_right,
    ``Depth0TransportResearch.events_of_parked,
    ``Depth0TransportResearch.depth0_events,
    ``Depth0TransportResearch.floor_of_le,
    ``Depth0TransportResearch.route_of_right,
    ``Depth0TransportResearch.parked_route_and_events]
  let mut checked : NameSet := {}
  for n in names do
    for a in (← liftCoreM (collectAxioms n)) do
      if [``propext,``Classical.choice,``Quot.sound].contains a then continue
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
  logInfo m!"Depth0 transport axiom replay passed: {checked.toList.length} nonstandard claims independently checked"
