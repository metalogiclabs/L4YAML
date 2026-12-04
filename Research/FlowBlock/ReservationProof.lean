import L4YAML.Proofs.Production.StreamAccum
open L4YAML L4YAML.Scanner L4YAML.Proofs.StreamAccum
namespace FlowKeyReservationResearch
-- The strict inequality is not inferred from simpleKey.possible.
-- It is the discriminator selecting the inherit branch of real preprocessing.
lemma inherited_of_behind {sc p : ScannerState}
    (h : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (behind : p.simpleKey.pos.offset < p.offset) :
    p.simpleKey = sc.simpleKey := by
  rcases preprocess_some_savedKey_shape h with ⟨_, fresh⟩ | inherited
  · have he := congrArg YamlPos.offset fresh
    change p.simpleKey.pos.offset = p.offset at he
    omega
  · exact inherited

lemma inherited_live_origin {sc p : ScannerState}
    (h : scanNextToken_preprocess sc = .ok (some (p, ':')))
    (behind : p.simpleKey.pos.offset < p.offset)
    (live : p.simpleKey.possible = true) :
    sc.simpleKey.possible = true ∧
      p.simpleKey.pos.offset = sc.simpleKey.pos.offset ∧
      p.simpleKey.pos.line = sc.simpleKey.pos.line ∧
      p.simpleKey.pos.col = sc.simpleKey.pos.col := by
  have he := inherited_of_behind h behind
  rw [he] at live ⊢
  exact ⟨live, rfl, rfl, rfl⟩

#print axioms inherited_of_behind
#print axioms inherited_live_origin
end FlowKeyReservationResearch
