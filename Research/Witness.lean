import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
namespace Witness

def observe (x : String) : Option (List Event × String) :=
  match scanFiltered x, parseYaml x with
  | .ok ts, .ok ds =>
    match ds.toList with
    | [{ value := .scalar s, .. }] => some (tokenEvents ts, s.content)
    | _ => none
  | _, _ => none

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

-- Test the kernel path first. Print dependencies to expose any native fallback.
theorem left : observe "a" = some ([], "a") := by first | rfl | native_decide
theorem right : observe "b" = some ([], "b") := by first | rfl | native_decide

theorem no_decoder :
    ¬ ∃ d : List Event → String, ∀ x e s, observe x = some (e,s) → d e = s := by
  rintro ⟨d,h⟩
  have bad := (h "a" [] "a" left).symm.trans (h "b" [] "b" right)
  exact (by decide : ("a" : String) ≠ "b") bad

#print axioms no_decoder
end Witness
