import GrammarTrailingClosure
import NodePropertyAtStep
import UndefinedAliasAtStep
import GrammarFullPreprocessTab
import GrammarHistorySelection
import StreamFresh
import StreamLanding
import StreamGuardSource
import GrammarStreamClosure
import Section77Residual
import UniversalParserPaid
import CompleteParserCensus
import KeyContentComplete
open Lean Elab Command
open L4YAML
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.StreamCensus96
/- Exact upstream leaf census rerun on the original payer list plus the
actual proved shapes.27, .28 and .41, plus unconditional trace and the stream-derived scanner proofs, without changing upstream guards. -/
open Meta in
run_cmd do
  let payers := leafPayers ++ [("scans.30", ``L4YAML.Tests.Guards.GrammarTrailingClosure.leaf30_universal),("scans.19", ``L4YAML.Tests.Guards.NodePropertyAtStep.leaf19_universal),("scans.41", ``L4YAML.Tests.Guards.UndefinedAliasAtStep.leaf41_universal), ("scans.0", ``L4YAML.Tests.Guards.GrammarFullPreprocessTab.scan0), ("scans.25", ``L4YAML.Tests.Guards.GrammarHistorySelection.scan25), ("scans.26", ``L4YAML.Tests.Guards.GrammarHistorySelection.scan26), ("scans.1", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt1), ("scans.2", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt2), ("scans.3", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt3), ("scans.4", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt4), ("scans.5", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt5), ("scans.6", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt6), ("scans.7", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt7), ("scans.12", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt12), ("scans.14", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt14), ("scans.16", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt16), ("scans.17", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt17), ("scans.18", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt18), ("scans.20", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt20), ("scans.21", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt21), ("scans.22", ``L4YAML.Tests.Guards.StreamLanding.scansAt22), ("scans.23", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt23), ("scans.24", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt24), ("scans.32", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt32), ("scans.34", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt34), ("scans.35", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt35), ("scans.38", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt38), ("scans.40", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt40), ("scans.42", ``L4YAML.Tests.Guards.StreamLast.scansAt42), ("scans.44", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt44), ("scans.45", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt45), ("scans.46", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt46), ("scans.33", ``L4YAML.Tests.Guards.GrammarStreamClosure.scansAt33), ("shape.27", ``L4YAML.Tests.Guards.UniversalShape27.shape27), ("shape.28", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_28), ("shape.41", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_41), ("shape.30", ``L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_30), ("shape.36", ``L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_36), ("trace", ``L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal)]
  let expected := "leaves=97 paid=96 open=1 refuted=0 scans=46/47 shape=49/49 trace=1/1"
  let env ← getEnv
  let some (.inductInfo ii) := env.find? ``ScanError | throwError "IffGapCensus: no `ScanError`"
  let n := ii.ctors.length
  if n != errorCtors then
    throwError "IffGapCensus: `errorCtors` is {errorCtors}, `ScanError` has {n} constructors"
  let ks := List.range n
  let leaves : List (String × String × Expr) :=
    ks.map (fun k => (s!"scans.{k}", "scans", mkApp (mkConst ``ScansAt) (mkNatLit k))) ++
    [("shape.props", "shape", mkConst ``ShapeProps), ("shape.blocks", "shape", mkConst ``ShapeBlocks)] ++
    ks.map (fun k => (s!"shape.{k}", "shape", mkApp (mkConst ``ShapeAt) (mkNatLit k))) ++
    [("trace", "trace", mkConst ``TraceAll)]
  let stated (tag : String) (l : String) (d : Name) (neg : Bool) : CommandElabM Unit := do
    let some (_, _, p) := leaves.find? (·.1 == l) | throwError "IffGapCensus: `{l}` is not a leaf"
    let some ci := env.find? d | throwError "IffGapCensus: {tag} `{d}` of `{l}` is not declared"
    let want := if neg then mkApp (mkConst ``Not) p else p
    unless ← liftTermElabM (isDefEq ci.type want) do
      throwError "IffGapCensus: {tag} `{d}` does not state `{l}`"
    if (← liftCoreM (collectAxioms d)).contains ``sorryAx then
      throwError "IffGapCensus: {tag} `{d}` of `{l}` depends on `sorryAx`"
  for (l, d) in payers do stated "payer" l d false
  for (l, d) in leafRefuters do stated "refuter" l d true
  if let some (l, _) := payers.find? fun (l, _) => leafRefuters.any (·.1 == l) then
    throwError "IffGapCensus: `{l}` is both paid and refuted"
  let paidOf (leg : String) := (leaves.filter fun (l, g, _) => g == leg && payers.any (·.1 == l)).length
  let ofLeg (leg : String) := (leaves.filter (·.2.1 == leg)).length
  let paid := (leaves.filter fun (l, _, _) => payers.any (·.1 == l)).length
  let refuted := (leaves.filter fun (l, _, _) => leafRefuters.any (·.1 == l)).length
  let per := " ".intercalate (["scans", "shape", "trace"].map fun g => s!"{g}={paidOf g}/{ofLeg g}")
  let got := s!"leaves={leaves.length} paid={paid} open={leaves.length - paid} refuted={refuted} {per}"
  if got != expected then
    throwError "IffGapCensus leaves moved.\nexpected: {expected}\ngot:      {got}"

  logInfo got

open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

def residual := remainingScans.filter (fun k => k != 1 && k != 2 && k != 3 && k != 4 && k != 5 && k != 6 && k != 7 && k != 12 && k != 14 && k != 16 && k != 17 && k != 18 && k != 20 && k != 21 && k != 22 && k != 23 && k != 24 && k != 32 && k != 34 && k != 35 && k != 38 && k != 40 && k != 42 && k != 44 && k != 45 && k != 46 && k != 33 && k != 25 && k != 26 && k != 0 && k != 41 && k != 19 && k != 30)

example : residual.length=1 ∧ residual.Nodup := by decide
example : residual=[36] := by decide

theorem section77 : Section77 ↔ ∀ k, k ∈ residual → ScansAt k := by
  rw [section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal,scanner_iff_remaining]
  constructor
  · exact fun h k hk => h k (List.mem_filter.mp hk).1
  · intro h k hk
    by_cases h30 : k=30
    · subst k; exact GrammarTrailingClosure.leaf30_universal
    by_cases h19 : k=19
    · subst k; exact NodePropertyAtStep.leaf19_universal
    by_cases h41 : k=41
    · subst k; exact UndefinedAliasAtStep.leaf41_universal
    by_cases h0 : k=0
    · subst k; exact GrammarFullPreprocessTab.scan0
    by_cases h26 : k=26
    · subst k; exact GrammarHistorySelection.scan26
    by_cases h25 : k=25
    · subst k; exact GrammarHistorySelection.scan25
    by_cases he : k=33
    · subst k; exact GrammarStreamClosure.scansAt33
    by_cases h1 : k=1
    · subst k; exact StreamGuardSource.scansAt1
    by_cases h2 : k=2
    · subst k; exact StreamGuardSource.scansAt2
    by_cases h3 : k=3
    · subst k; exact StreamGuardSource.scansAt3
    by_cases h4 : k=4
    · subst k; exact StreamGuardSource.scansAt4
    by_cases h5 : k=5
    · subst k; exact StreamGuardSource.scansAt5
    by_cases h6 : k=6
    · subst k; exact StreamGuardSource.scansAt6
    by_cases h7 : k=7
    · subst k; exact StreamGuardSource.scansAt7
    by_cases h12 : k=12
    · subst k; exact StreamGuardSource.scansAt12
    by_cases h14 : k=14
    · subst k; exact StreamGuardSource.scansAt14
    by_cases h16 : k=16
    · subst k; exact StreamGuardSource.scansAt16
    by_cases h17 : k=17
    · subst k; exact StreamGuardSource.scansAt17
    by_cases h18 : k=18
    · subst k; exact StreamGuardSource.scansAt18
    by_cases h20 : k=20
    · subst k; exact StreamGuardSource.scansAt20
    by_cases h21 : k=21
    · subst k; exact StreamGuardSource.scansAt21
    by_cases h22 : k=22
    · subst k; exact StreamLanding.scansAt22
    by_cases h23 : k=23
    · subst k; exact StreamGuardSource.scansAt23
    by_cases h24 : k=24
    · subst k; exact StreamGuardSource.scansAt24
    by_cases h32 : k=32
    · subst k; exact StreamGuardSource.scansAt32
    by_cases h34 : k=34
    · subst k; exact StreamGuardSource.scansAt34
    by_cases h35 : k=35
    · subst k; exact StreamGuardSource.scansAt35
    by_cases h38 : k=38
    · subst k; exact StreamGuardSource.scansAt38
    by_cases h40 : k=40
    · subst k; exact StreamGuardSource.scansAt40
    by_cases h42 : k=42
    · subst k; exact StreamLast.scansAt42
    by_cases h44 : k=44
    · subst k; exact StreamGuardSource.scansAt44
    by_cases h45 : k=45
    · subst k; exact StreamGuardSource.scansAt45
    by_cases h46 : k=46
    · subst k; exact StreamGuardSource.scansAt46
    exact h k (List.mem_filter.mpr ⟨hk,by simp [h30,h19,h41,h0,he,h1,h2,h3,h4,h5,h6,h7,h12,h14,h16,h17,h18,h20,h21,h22,h23,h24,h25,h26,h32,h34,h35,h38,h40,h42,h44,h45,h46]⟩)

def LocalGuard (k : Nat) := ∀ i s e, Member i → ScanPrefix i s → ScanError.ctorIdx e=k →
  scanNextToken s≠.error e ∧ (scanNextToken s=.ok none → s.flowLevel=0 → ¬EndError s e)

theorem each (k : Nat) : ScansAt k ↔ LocalGuard k := by
  constructor
  · intro h i s e hm path he
    exact ⟨fun hs => h i e (site_implies_refusal ⟨s,path,.inl hs⟩) he hm,
      fun hn _ hd => h i e (site_implies_refusal ⟨s,path,.inr ⟨hn,hd⟩⟩) he hm⟩
  · intro h i e hs he hm
    obtain ⟨s,path,hx⟩ := refusal_local hs
    rcases hx with hx|⟨hn,hx⟩
    · exact (h i s e hm path he).1 hx
    · exact (h i s e hm path he).2 hn (GrammarStreamClosure.stream_eof hm path hn) hx

theorem all_guards : Section77 ↔ ∀ k, k ∈ residual → LocalGuard k :=
  section77.trans ⟨fun h k hk => (each k).mp (h k hk),fun h k hk => (each k).mpr (h k hk)⟩

#print axioms section77
#print axioms all_guards
end L4YAML.Tests.Guards.StreamCensus96
