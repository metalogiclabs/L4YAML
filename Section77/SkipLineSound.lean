import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
import L4YAML.Proofs.Coupling.CouplingBridge
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.SkipLineSound

/-- Greedy inline whitespace removal preserves the separator skip, with
a grammar proof of its prefix and an exact column/length relationship. -/
lemma split_white (cs : List Char) (col : Nat) :
    ∃ m : SurfPos, GStar SSWhite ⟨cs,col⟩ m ∧ skipSep m = skip false cs col ∧
      (∀ c ∈ m.chars.head?, c ≠ ' ' ∧ c ≠ '\t') ∧
      m.col = col + (cs.length - m.chars.length) ∧ m.chars.length ≤ cs.length := by
  induction cs generalizing col with
  | nil => exact ⟨⟨[],col⟩,.nil _,rfl,by simp,rfl,Nat.le_refl _⟩
  | cons c rest ih =>
    by_cases h : c = ' ' ∨ c = '\t'
    · obtain ⟨m,hw,he,hn,hcol,hlen⟩ := ih (col+1)
      have hstep : SSWhite ⟨c::rest,col⟩ ⟨rest,col+1⟩ := by
        rcases h with rfl | rfl
        · exact .space _ _
        · exact .tab _ _
      exact ⟨m,.cons _ _ _ hstep hw,by simpa [skip,h] using he,hn,by simp;omega,by simp;omega⟩
    · refine ⟨⟨c::rest,col⟩,.nil _,rfl,?_,by simp,Nat.le_refl _⟩
      intro d hd
      have he : c=d := by simpa using hd
      subst d
      exact ⟨fun he => h (.inl he),fun he => h (.inr he)⟩

lemma whites_at_colzero {a b : SurfPos} (h : GStar SSWhite a b) (hz : a.col = 0) :
    SSeparateInLine a b := by
  cases h with
  | nil => exact SSeparateInLine.startOfLine_of_col0 hz
  | cons a m b h1 h2 => exact .whites _ _ (.mk _ _ _ h1 h2)

/-- The old total comment skip counts a forbidden control as text.
    Only the whitespace lemmas above are used by the owner proof. -/
theorem invalidComment :
    skip false ['#', Char.ofNat 1, '\n', 'x'] 0 = ⟨['x'],0⟩ ∧
    ¬ isCommentTextChar (Char.ofNat 1) := by
  refine ⟨rfl, ?_⟩
  unfold isCommentTextChar isNbChar isPrintableProp isLineBreakProp isLineFeedProp isCarriageReturnProp
  decide +kernel

#print axioms invalidComment
end L4YAML.Tests.Guards.SkipLineSound
