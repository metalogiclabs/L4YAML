import Tests.Guards.Proofs.Section77
import Lean
import L4YAML.Capstones
import L4YAML.Proofs.Parser.TokenGrammar
open L4YAML L4YAML.Grammar L4YAML.CharPredicates
namespace Mutation
open L4YAML.TokenParser L4YAML.Scanner L4YAML.Surface L4YAML.Emit
open L4YAML.Proofs.RoundTrip L4YAML.Proofs.EmitterScannability
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.TokenGrammar


abbrev Docs := Array YamlDocument
abbrev Result := Except ScanError Docs
def erase (r : Result) : Result :=
  match r with
  | .error e => .error e
  | .ok _ => .ok #[]
def stream (ts : Toks) (track : Bool := false) := erase (parseStream ts track)
def raw (x : String) := erase (parseYamlRaw x)
def loadDocs (x : String) := erase (parseYaml x)

lemma success (x : String) :
    (∃ ds, loadDocs x = .ok ds) ↔ (∃ ds, parseYaml x = .ok ds) := by
  cases h : parseYaml x <;> simp [loadDocs, h, erase]
lemma empty (r : Result) (ds : Docs) (h : erase r = .ok ds) : ds.size = 0 := by
  cases r <;> simp [erase] at h
  subst ds
  rfl
lemma parseYaml_pipeline (x : String) (ts : Toks) (ds : Docs)
    (hs : scanFiltered x = .ok ts) (hp : stream ts = .ok ds) :
    loadDocs x = .ok (ds.map YamlDocument.compose) := by
  cases h : parseStream ts with
  | error e => simp [stream,erase,h] at hp
  | ok a =>
    simp [stream,erase,h] at hp
    subst ds
    simp [loadDocs,parseYaml,parseYamlRaw,hs,h,erase]

lemma parse_strict_proof (x : String) (ds : Docs) (hp : loadDocs x = .ok ds) :
    InYamlLanguage x := by
  obtain ⟨a,ha⟩ := (success x).mp ⟨ds,hp⟩
  exact L4YAML.Proofs.DocumentProduction.parse_strict_proof x a ha

lemma scanFiltered_parseStream_ok_checkFrom_full (x : String) (ts : Toks) (ds : Docs)
    (hs : scanFiltered x = .ok ts) (hp : stream ts = .ok ds) :
    checkFrom {} (tokenEvents ts) = true := by
  cases h : parseStream ts with
  | error e => simp [stream,erase,h] at hp
  | ok a =>
    exact L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_parseStream_ok_checkFrom_full x ts a hs h


lemma universal_roundtrip : ¬ (∀ (v : YamlValue), Grammable v false →
    ∃ ds, loadDocs (emit v) = .ok ds ∧ ds.size = 1 ∧ contentEq v ds[0]!.value = true) := by
  intro h
  have hg : Grammable (.sequence .flow #[] none none) false := by
    apply Grammable.sequence
    intro i
    have hi := i.isLt
    simp at hi
  obtain ⟨ds, hp, hs, _⟩ := h _ hg
  have hz := empty (parseYaml (emit (.sequence .flow #[] none none))) ds hp
  omega

lemma emit_roundtrip_content_eq (v : YamlValue) {b : Bool} (hg : Grammable v b)
    (ds : Docs) (hr : raw (emit v) = .ok ds) (hs : ds.size = 1) :
    contentEq v (ds.map YamlDocument.compose)[0]!.value = true := by
  have hz := empty (parseYamlRaw (emit v)) ds hr
  omega
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse

lemma raw_eq (x : String) :
    raw x = (match scanFiltered x with
             | .ok ts => stream ts
             | .error e => .error e) := by
  cases h : scanFiltered x <;> simp [raw, parseYamlRaw, stream, h, erase]

lemma public_eq (x : String) :
    loadDocs x = (match raw x with
                  | .ok ds => .ok (ds.map YamlDocument.compose)
                  | .error e => .error e) := by
  cases h : parseYamlRaw x <;> simp [loadDocs, parseYaml, raw, h, erase]

lemma parse_iff_grammar (x : String) :
    (∃ ds, loadDocs x = .ok ds) ↔ ExactSurfaceLanguage x ∧ TraceWellFormed x :=
  (success x).trans (L4YAML.Tests.Guards.Section77.parse_iff_grammar x)
end Mutation
#print axioms Mutation.raw_eq
#print axioms Mutation.public_eq
#print axioms Mutation.parse_iff_grammar
open Lean Meta
private def auditTypes : MetaM Unit := do
  let rows : List (Name × Option Name) := [
    (``L4YAML.Proofs.EndToEndCorrectness.parse_sound_deep, none),
    (``L4YAML.Proofs.ParserCompleteness.grammar_value_roundtrip, none),
    (``L4YAML.Proofs.ScanStrictCoupling.scan_full_consumption, none),
    (``L4YAML.Proofs.DocumentProduction.parse_strict_proof, some ``Mutation.parse_strict_proof),
    (``L4YAML.Proofs.EndToEndCorrectness.parse_complete, none),
    (``L4YAML.Proofs.Soundness.toYamlValue_correct, none),
    (``L4YAML.Proofs.SurfaceCoupling.SIndent_col, none),
    (``L4YAML.Proofs.DocumentProduction.scan_strict_proof, none),
    (``L4YAML.Proofs.SurfaceCoupling.GChar_col, none),
    (``L4YAML.Proofs.SurfaceCoupling.SIndent_all_spaces, none),
    (``L4YAML.Proofs.EndToEndCorrectness.parse_sound_shallow, none),
    (``L4YAML.Proofs.Composition.parseYaml_pipeline, some ``Mutation.parseYaml_pipeline),
    (``L4YAML.Align.format_whitespace_only, none),
    (``L4YAML.Proofs.SurfaceCoupling.SIndent_chars, none),
    (``L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_parseStream_ok_checkFrom_full, some ``Mutation.scanFiltered_parseStream_ok_checkFrom_full),
    (``L4YAML.Proofs.RoundTrip.escapeTag_roundtrip, none),
    (``L4YAML.Proofs.SurfaceCoupling.SIndent_succ, none),
    (``L4YAML.Proofs.EndToEndCorrectness.parse_deterministic, none),
    (``L4YAML.Proofs.Indexed.Completeness.grammar_value_roundtrip, none),
    (``L4YAML.Proofs.EndToEndCorrectness.parseStream_respects_grammar_unconditional, none),
    (``L4YAML.Proofs.Indexed.Completeness.soundness_completeness_compose, none),
    (``L4YAML.Proofs.ParserCompleteness.soundness_completeness_compose, none),
    (``L4YAML.Proofs.EmitterScannability.universal_roundtrip, some ``Mutation.universal_roundtrip),
    (``L4YAML.Proofs.EmitterScannability.emit_roundtrip_content_eq, some ``Mutation.emit_roundtrip_content_eq),
    (``L4YAML.Proofs.ScannerEmitBridge.canonical_roundtrip_conditional, none),
    (``L4YAML.Proofs.Soundness.validYaml_construct, none)]
  unless rows.length == 26 do throwError "inventory"
  let explicitRows := rows.filter (fun row => !(`L4YAML.Proofs.SurfaceCoupling).isPrefixOf row.1)
  let names := (explicitRows.map (fun row => row.1.getString!)).eraseDups
  unless explicitRows.length == 21 && names.length == 19 do throwError "explicit inventory"
  let unaffected := (explicitRows.filter (fun row => row.2.isNone)).map (fun row => row.1.getString!)
  unless unaffected.eraseDups.length == 14 do throwError "unaffected short names"
  logInfo "21 explicit rows, 19 short names, 14 unchanged short names"
  for (n, alt) in rows do
    let orig := (← getConstInfo n).type
    let target := orig.replace fun e =>
      if e.isConstOf ``L4YAML.TokenParser.parseStream then some (mkConst ``Mutation.stream)
      else if e.isConstOf ``L4YAML.TokenParser.parseYamlRaw then some (mkConst ``Mutation.raw)
      else if e.isConstOf ``L4YAML.TokenParser.parseYaml then some (mkConst ``Mutation.loadDocs)
      else none
    let reject := n == ``L4YAML.Proofs.EmitterScannability.universal_roundtrip
    let proof := mkConst (alt.getD n)
    let claim := if reject then mkApp (mkConst ``Not) target else target
    unless ← isDefEq (← inferType proof) claim do throwError "mismatch {n}"
    let label := if reject then "REFUTED" else if alt.isSome then "TRANSPORTED" else "UNCHANGED"
    logInfo m!"{label} {n}"
run_cmd Lean.Elab.Command.liftTermElabM do auditTypes
#print axioms L4YAML.Proofs.EndToEndCorrectness.parse_sound_deep
#print axioms L4YAML.Proofs.ParserCompleteness.grammar_value_roundtrip
#print axioms L4YAML.Proofs.ScanStrictCoupling.scan_full_consumption
#print axioms Mutation.parse_strict_proof
#print axioms L4YAML.Proofs.EndToEndCorrectness.parse_complete
#print axioms L4YAML.Proofs.Soundness.toYamlValue_correct
#print axioms L4YAML.Proofs.SurfaceCoupling.SIndent_col
#print axioms L4YAML.Proofs.DocumentProduction.scan_strict_proof
#print axioms L4YAML.Proofs.SurfaceCoupling.GChar_col
#print axioms L4YAML.Proofs.SurfaceCoupling.SIndent_all_spaces
#print axioms L4YAML.Proofs.EndToEndCorrectness.parse_sound_shallow
#print axioms Mutation.parseYaml_pipeline
#print axioms L4YAML.Align.format_whitespace_only
#print axioms L4YAML.Proofs.SurfaceCoupling.SIndent_chars
#print axioms Mutation.scanFiltered_parseStream_ok_checkFrom_full
#print axioms L4YAML.Proofs.RoundTrip.escapeTag_roundtrip
#print axioms L4YAML.Proofs.SurfaceCoupling.SIndent_succ
#print axioms L4YAML.Proofs.EndToEndCorrectness.parse_deterministic
#print axioms L4YAML.Proofs.Indexed.Completeness.grammar_value_roundtrip
#print axioms L4YAML.Proofs.EndToEndCorrectness.parseStream_respects_grammar_unconditional
#print axioms L4YAML.Proofs.Indexed.Completeness.soundness_completeness_compose
#print axioms L4YAML.Proofs.ParserCompleteness.soundness_completeness_compose
#print axioms Mutation.universal_roundtrip
#print axioms Mutation.emit_roundtrip_content_eq
#print axioms L4YAML.Proofs.ScannerEmitBridge.canonical_roundtrip_conditional
#print axioms L4YAML.Proofs.Soundness.validYaml_construct

