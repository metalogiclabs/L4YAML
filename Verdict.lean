import Tests.AdversarialInstantiation
import L4YAML.Proofs.Parser.StreamShapeScan
import L4YAML.Proofs.Serialization.TraceOf.Converse

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ScannerShape
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
open Tests.AdversarialInstantiation

namespace Verdict
abbrev Tokens := Array (Positioned YamlToken)
def Good (i : String) := ∃ ev, TraceOf i ev ∧ SerializationWellFormed ev
def Accept (i : String) := ∃ docs, parseYaml i = .ok docs

lemma good_iff (i : String) : Good i ↔ ExactSurfaceLanguage i ∧ TraceWellFormed i := by
  constructor
  · rintro ⟨e, he, hw⟩
    exact ⟨⟨e, he⟩, fun _ h => traceOf_det he h ▸ hw⟩
  · rintro ⟨⟨e, he⟩, hw⟩
    exact ⟨e, he, hw e he⟩

lemma atScan {i : String} {ts : Tokens} (hs : scanFiltered i = .ok ts) :
    Accept i ↔ TokenGrammar ts ∧ TokenStateOk ts := by
  constructor
  · rintro ⟨docs, h⟩
    cases hp : parseStream ts with
    | error e => simp [parseYaml, parseYamlRaw, hs, hp] at h
    | ok raw =>
      refine ⟨tokenGrammar_of_scan_accepted hs hp, ?_⟩
      unfold TokenStateOk
      rw [serializationWellFormed_iff_check]
      exact scanFiltered_parseStream_ok_checkFrom_full i ts raw hs hp
  · rintro ⟨g, w⟩
    obtain ⟨raw, h⟩ := parseStream_accepts _ g w
    exact ⟨raw.map YamlDocument.compose, by simp [parseYaml, parseYamlRaw, hs, h]⟩

lemma scanned {i : String} (a : Accept i) : ∃ ts, scanFiltered i = .ok ts := by
  obtain ⟨d, h⟩ := a
  cases hs : scanFiltered i with
  | error e => simp [parseYaml, parseYamlRaw, hs] at h
  | ok ts => exact ⟨ts, rfl⟩

/-- No parser acceptance, event equality or scanner continuation appears in these fields. -/
structure Evidence (i : String) : Prop where
  scan : Good i → ∃ ts, scanFiltered i = .ok ts
  shape : ∀ ts, scanFiltered i = .ok ts → Good i → TokenGrammar ts
  derive : ∀ ts, scanFiltered i = .ok ts → TokenGrammar ts → TokenStateOk ts →
    ExactSurfaceLanguage i
  agree : ∀ ts, scanFiltered i = .ok ts → TokenGrammar ts →
    ∀ ev, TraceOf i ev → (TokenStateOk ts ↔ SerializationWellFormed ev)

lemma exactEvidence (i : String) : P265.IffAt i ↔ Evidence i := by
  change (Accept i ↔ ExactSurfaceLanguage i ∧ TraceWellFormed i) ↔ Evidence i
  rw [← good_iff]
  constructor
  · intro eqv
    refine ⟨fun g => scanned (eqv.mpr g), fun _ hs g => ((atScan hs).mp (eqv.mpr g)).1,
      fun _ hs sh ok => ((good_iff i).mp (eqv.mp ((atScan hs).mpr ⟨sh, ok⟩))).1, ?_⟩
    intro ts hs sh ev tr
    exact ⟨fun ok => ((good_iff i).mp (eqv.mp ((atScan hs).mpr ⟨sh, ok⟩))).2 ev tr,
      fun wf => ((atScan hs).mp (eqv.mpr ⟨ev, tr, wf⟩)).2⟩
  · intro e
    constructor
    · intro a
      obtain ⟨ts, hs⟩ := scanned a
      obtain ⟨sh, ok⟩ := (atScan hs).mp a
      obtain ⟨ev, tr⟩ := e.derive ts hs sh ok
      exact ⟨ev, tr, (e.agree ts hs sh ev tr).mp ok⟩
    · intro g
      obtain ⟨ts, hs⟩ := e.scan g
      have sh := e.shape ts hs g
      obtain ⟨ev, tr, wf⟩ := g
      exact (atScan hs).mpr ⟨sh, (e.agree ts hs sh ev tr).mpr wf⟩

lemma universal : (∀ i, P265.IffAt i) ↔ ∀ i, Evidence i :=
  ⟨fun h i => (exactEvidence i).mp (h i), fun h i => (exactEvidence i).mpr (h i)⟩

/-- A direct trace witness suffices here even if the certified walk gets stuck. -/
lemma quietRoute {i : String} {ts : Tokens} (hs : scanFiltered i = .ok ts)
    (sh : TokenGrammar ts) (ok : TokenStateOk ts) (quiet : P265.quiet i.toList = true)
    (lang : ExactSurfaceLanguage i) : P265.IffAt i :=
  ⟨fun _ => ⟨lang, P265.traceWellFormed_of_quiet i quiet⟩, fun _ => (atScan hs).mpr ⟨sh, ok⟩⟩

open Tests.AdversarialInstantiation.P287 in
lemma missingWithEvidence :
    ∃ i ts, scan i = .ok ts ∧ MissingStep i ts ∧ Evidence i := by
  obtain ⟨i, ts, hs, hm, eqv⟩ := CompactValue.missing_compatible_with_iff
  exact ⟨i, ts, hs, hm, (exactEvidence i).mp eqv⟩

#print axioms universal
#print axioms missingWithEvidence
end Verdict

namespace Verdict.Abstract
-- Each bit is latent until its prerequisite succeeds. These examples establish
-- logical independence in the interface, not realizability by YAML strings.
def gates (scan shape state trace well : Bool) : List Bool :=
  [!(trace && well) || scan, !(scan && trace && well) || shape,
   !(scan && shape && state) || trace, !(scan && shape && trace) || (state == well)]

lemma truthTable (s g a t w : Bool) :
    (gates s g a t w).all id = true ↔ (s && g && a) = (t && w) := by
  cases s <;> cases g <;> cases a <;> cases t <;> cases w <;> decide

lemma irredundant :
    gates false false false true true = [false,true,true,true] ∧
    gates true false false true true = [true,false,true,true] ∧
    gates true true true false false = [true,true,false,true] ∧
    gates true true false true true = [true,true,true,false] ∧
    gates true true true true false = [true,true,true,false] := by decide
#print axioms truthTable
#print axioms irredundant
end Verdict.Abstract
