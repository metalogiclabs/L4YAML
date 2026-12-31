import GrammarFlowFollowFrontier
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarPlainGuardTape
open L4YAML.Tests.Guards.GrammarPlainGuardReplay
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarGuardedNext
theorem tape_next {G : PlainGuard} {s f : SurfPos} {a b : List Bool} (h : Tape G s f a b) :
    (a = b ∧ skipSep s = skipSep f) ∨
      ∃ r k, (skipSep s).chars ≠ [] ∧ Fragment G (skipSep s) r a k ∧ Tape G r f k b := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | atom h =>
    rcases L4YAML.Tests.Guards.GrammarTapeNext.fragment_next (erase_old_fragment h) with h0 | ⟨hf,hn⟩
    · exact .inl h0
    · exact .inr ⟨_,_,by rw [hf]; exact hn,by rw [hf]; exact h,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,hskip⟩ | ⟨r,k,hn,hf,ht⟩
    · rcases ih2 with ⟨rfl,hh⟩ | ⟨r,k,hn,hf,ht⟩
      · exact .inl ⟨rfl,hskip.trans hh⟩
      · rw [← hskip] at hn hf
        exact .inr ⟨r,k,hn,hf,ht⟩
    · exact .inr ⟨r,k,hn,hf,.append ht hr⟩

/-- What a true grammar cut owes when native preprocessing has a significant
landing. The continuation is exact; no old cursor reconstruction is needed. -/
lemma next_of_tape_cut {G : PlainGuard} {i : String} {s : ScannerState} (h : TapeCut G i s)
    (hn : (skipSep (surf i s)).chars ≠ []) :
    ∃ r col k, Fragment G (skipSep (surf i s)) r s.flowStack.toList.reverse k ∧
      Tape G r ⟨[],col⟩ k [] := by
  obtain ⟨q,col,hq,ht⟩ := h
  rcases tape_next ht with ⟨_,he⟩ | ⟨r,k,_,hf,hr⟩
  · rw [hq] at he
    have he' := congrArg SurfPos.chars he
    simp [skipSep,skip] at he'
    exact (hn he').elim
  · rw [hq] at hf
    exact ⟨r,col,k,hf,hr⟩

/-- The remaining plain fragment at a flow cut already carries the
grammar stop proof needed by the cross-index span comparison. -/
theorem next_plain_stop {n : Nat} {c : YamlContext} {q m : SurfPos} {a : List Bool}
    (hflow : (!a.isEmpty) = true) (h : SNsPlain n c q m)
    (hctx : (!a.isEmpty) = inside c) (hguard : FlowGuard n c q m) : FStop n c m :=
  hguard (hctx.symm.trans hflow)

#print axioms next_of_tape_cut
#print axioms next_plain_stop
end L4YAML.Tests.Guards.GrammarGuardedNext
