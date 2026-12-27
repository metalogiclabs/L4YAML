import GrammarOwnedSelectedPlain
import GrammarOwnedCut
import GrammarSourceTapeSpan

open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Read)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
namespace L4YAML.Tests.Guards.GrammarDocumentPlan

/-- Split the original stream into its actual document bodies and material
between them. A body always retains the original [206] exclusion proof.
This is a source decomposition, not a scan of the text for marker-like bytes. -/
inductive Part : SurfPos → SurfPos → Prop where
  | comment {q r} : SLComment q r → Part q r
  | suffix {q r ev} : TLDocumentSuffix q r ev → Part q r
  | directives {q r ev} : TLDirectiveRun q r ev → Part q r
  | start {q r} : SCDirectivesEnd q r → Part q r
  | body {q r ev} : TLBareDocument q r ev → Part q r
  | empty {q r ev} : TSeq (Lift SENode) (Lift SSLComments) q r ev → Part q r

abbrev Plan := GStar Part

lemma single {q r : SurfPos} (h : Part q r) : Plan q r := .cons _ _ _ h (.nil _)

lemma explicit_body_plan {q r : SurfPos} {ev : List Event}
    (h : TLExplicitBody q r ev) : Plan q r := by
  cases h with
  | left _ _ _ h => exact single (.body h)
  | right _ _ _ h => exact single (.empty h)

lemma explicit_plan {q r : SurfPos} {ev : List Event}
    (h : TLExplicitDocument q r ev) : Plan q r := by
  cases h with
  | withContent _ _ _ _ hd hb => exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (single (.start hd)) (explicit_body_plan hb)

lemma any_plan {q r : SurfPos} {ev : List Event} (h : TLAnyDocument q r ev) : Plan q r := by
  cases h with
  | bare _ _ _ h => exact single (.body h)
  | explicit _ _ _ h => exact explicit_plan h
  | directive _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ _ hr hd hb =>
      exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (single (.directives hr)) (L4YAML.Proofs.Serialization.TraceOf.gstar_append (single (.start hd)) (explicit_body_plan hb))

lemma chain_plan {flag : Bool} {q r : SurfPos} {ev : List Event}
    (h : Chain flag q r ev) : Plan q r := by
  induction h with
  | nil => exact .nil _
  | skip _ _ _ _ _ hc _ ih => exact .cons _ _ _ (.comment hc) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact .cons _ _ _ (.suffix hs) ih
  | explicit _ _ _ _ _ _ hx _ ih => exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (explicit_plan hx) ih
  | doc _ _ _ _ _ hd _ ih => exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (any_plan hd) ih

/-- The exact original grammar prefix, including leading mark handling,
constructs a finite document plan for the entire input. -/
theorem source_plan {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, Plan (behindMark i.toList) ⟨[],col⟩ := by
  obtain ⟨col,ht⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain ht
  have hch := k (.nil false _)
  have hm := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  exact ⟨col,L4YAML.Proofs.Serialization.TraceOf.gstar_append (gstar_mono (fun _ _ h => Part.comment h) hm) (chain_plan hch)⟩

/-- Every body in that plan owns its own source-balanced tape, not a guessed
segment cut out of the scanner's output. -/
lemma part_balanced {q r : SurfPos} (h : Part q r) :
    Balanced false .quiet .any .any q r := by
  cases h with
  | comment h => exact oneSep (P:=.any) (.lineComment h)
  | suffix h => exact suffixDoc h
  | directives h => exact directiveRun h
  | start h => exact bcast (oneOutside (.docStart h))
  | body h => exact bareDoc h
  | empty h => exact explicitBody (.right _ _ _ h)

/-- A body resets only the grammar-local collection/entry state. The native
state relation is checked by the caller when entering the body. -/
theorem body_tape {b e : SurfPos} {ev : List Event} (h : TLBareDocument b e ev) :
    ∃ u, Tape b e [] [] .mid u [false] [false] [] [] 0 true := by
  obtain ⟨u,q,ht,_,he⟩ := bareDoc h [] rfl (by simp) .mid trivial false [] trivial
  have he' : q=false := he
  subst q
  exact ⟨u,ht⟩

#print axioms source_plan
#print axioms body_tape
end L4YAML.Tests.Guards.GrammarDocumentPlan
