import Tests.TraceEnum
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

namespace Verdict
open L4YAML.Proofs.Serialization.TokenEvents

/-- Evidence only. No parser call. An inconclusive shape test never certifies rejection. -/
def compareTrace (i : String) (ev : List Event) : Option Bool :=
  let valid := checkFrom {} ev
  match scanFiltered i with
  | .error _ => some (!valid)
  | .ok ts =>
    if checkFrom {} (tokenEvents ts) then
      if checkTokenGrammar ts then some valid else none
    else some (!valid)

lemma compare_sound {i : String} {ev : List Event} {b : Bool}
    (tr : TraceOf i ev) (h : compareTrace i ev = some b) :
    P265.IffAt i ↔ b = true := by
  have hv : (ExactSurfaceLanguage i ∧ TraceWellFormed i) ↔ checkFrom {} ev = true := by
    rw [← serializationWellFormed_iff_check]
    exact ⟨fun g => g.2 ev tr, fun w => (good_iff i).mp ⟨ev, tr, w⟩⟩
  change (Accept i ↔ ExactSurfaceLanguage i ∧ TraceWellFormed i) ↔ b = true
  rw [hv]
  unfold compareTrace at h
  cases hs : scanFiltered i with
  | error e =>
    have ha : ¬ Accept i := by
      intro a
      obtain ⟨ts, ht⟩ := scanned a
      rw [hs] at ht
      contradiction
    simp only [hs, Option.some.injEq] at h
    subst b
    cases hc : checkFrom {} ev <;> simp [ha]
  | ok ts =>
    rw [atScan hs, TokenStateOk, serializationWellFormed_iff_check]
    cases hc : checkFrom {} (tokenEvents ts) with
    | false =>
      simp [hs, hc] at h
      cases b <;> simp [h]
    | true =>
      cases hg : checkTokenGrammar ts with
      | false => simp [hs, hc, hg] at h
      | true =>
        simp [hs, hc, hg] at h
        subst b
        simp [checkTokenGrammar_sound hg]

lemma aliasCheck : P265.IffAt "*a" :=
  (compare_sound (b := true) P260.traceOf_alias (by native_decide)).mpr rfl

open Tests.AdversarialInstantiation.P287.CompactValue in
lemma compactCheck : P265.IffAt subject := by
  have ht : TraceOf subject [] := ⟨3, P794.streamOf (explicitRoute [':'] colonValue) (by decide)⟩
  exact (compare_sound (b := true) ht (by native_decide)).mpr rfl

#print axioms compare_sound
end Verdict

namespace Verdict
open Tests.TraceEnum
open Tests.AdversarialInstantiation.P287.CompactValue

lemma questionCheck : P265.IffAt "?\n: ?" := by
  have ht : TraceOf "?\n: ?" [] := ⟨3, P794.streamOf (explicitRoute ['?'] questionValue) (by decide)⟩
  exact (compare_sound (b := true) ht (by native_decide)).mpr rfl

lemma dashCheck : P265.IffAt "?\n: -" := by
  have ht : TraceOf "?\n: -" [] := ⟨3, P794.streamOf (explicitRoute ['-'] dashValue) (by decide)⟩
  exact (compare_sound (b := true) ht (by native_decide)).mpr rfl

/-- Search only. Unknown derivations and unknown shape are separate outcomes.
The parser is consulted only after the prediction is fixed. -/
def audit (inputs : List String) : IO Unit := do
  let mut noTrace := 0
  let mut unknown := 0
  let mut decided := 0
  let mut stopped := 0
  let mut mismatches := 0
  let mut negatives := 0
  for i in inputs do
    match traces i with
    | [ev] =>
      match compareTrace i ev with
      | none => unknown := unknown + 1
      | some b =>
        decided := decided + 1
        if !P287.clearB i then stopped := stopped + 1
        if !b then negatives := negatives + 1
        if b != ((parseYaml i).toOption.isSome == wf ev) then
          IO.println s!"prediction mismatch {repr i}"
          mismatches := mismatches + 1
    | _ => noTrace := noTrace + 1
  IO.println s!"AUDIT n={inputs.length} noUniqueTrace={noTrace} unknown={unknown} decided={decided} walkStopped={stopped} negative={negatives} mismatches={mismatches}"
  if mismatches != 0 || decided == 0 then throw (IO.userError "invalid transfer")

def words (a : List Char) : Nat → List String
  | 0 => [""]
  | n+1 => (words a n).flatMap fun w => a.map fun c => w.push c

#eval audit (words ['a','*','&','!','[',']',' ',':'] 3)
#eval audit ((words ['-', '?', ':', ' ', 'a', '\n'] 3).map ("?\n: " ++ ·))
end Verdict
