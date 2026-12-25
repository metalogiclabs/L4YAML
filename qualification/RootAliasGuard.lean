import RootHeadDepth
open L4YAML L4YAML.Scanner
namespace L4YAML.Tests.Guards.RootAliasGuard

/-- A successful non-flow alias validator with a preceding property
must see a colon after trailing spaces. This isolates the actual
scanner guard, not an assumption about the parser. -/
lemma alias_after_property_requires_colon {s : ScannerState} {p a : Positioned YamlToken}
    (hf : s.inFlow = false)
    (hp : (lastRealTokenIdx? s.tokens).bind (lastRealTokenBefore? s.tokens) = some p)
    (ha : lastRealToken? s.tokens = some a)
    (hprop : p.val.isNodeProperty = true)
    (h : validateAliasClose s = .ok ()) :
    (skipTrailingSpaces s (s.inputEnd - s.offset + 1)).peek? = some ':' := by
  unfold validateAliasClose at h
  simp only [hf,Bool.false_eq_true,ite_false,bind,Except.bind] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hn
      unfold aliasBehindPropertyPos? at hn
      rw [hp,ha] at hn
      simp [hprop] at hn
      exact hn

#print axioms alias_after_property_requires_colon
end L4YAML.Tests.Guards.RootAliasGuard
