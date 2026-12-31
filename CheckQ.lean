import RowQ
import Tests.AdversarialInstantiation.PhaseStepRows
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open Tests.AdversarialInstantiation.P1060

theorem outside {ts : Array (Positioned YamlToken)} {k : Nat}
    (hr : refusedWith ts = some k) (hk : k = 27 ∨ k = 30 ∨ k = 36) :
    ∀ input, scanFiltered input ≠ .ok ts := by
  intro input hs
  unfold refusedWith at hr
  cases hp : parseStream ts with
  | ok v => simp [hp] at hr
  | error e =>
    have h : e.ctorIdx = k := by simpa [hp] using hr
    obtain ⟨a,b,c⟩ := RowQ.excluded hs false e hp
    rcases hk with rfl | rfl | rfl
    · exact a h
    · exact b h
    · exact c h

#print axioms outside
#eval byRefusal 4
#guard rowRefusal
