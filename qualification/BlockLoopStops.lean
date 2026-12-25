import BoundaryOnlyFrontier
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.FuelClosure
namespace L4YAML.Tests.Guards.BlockLoopStops

/-- The actual document fuel budget prevents a successful block-sequence
loop from silently stopping with an unread entry. -/
lemma block_seq_stop {p q : ParseState} {fuel : Nat} {items vals : Array YamlValue}
    (hf : Bound p fuel 1) (h : parseBlockSequenceLoop p fuel items = .ok (vals,q)) :
    q.peek? ≠ some .blockEntry := by
  induction fuel generalizing p q items vals with
  | zero => unfold Bound at hf; omega
  | succ k ih =>
    unfold parseBlockSequenceLoop at h
    split at h
    · rename_i hp
      have hlt := pos_lt_of_peek hp
      have hL : Bound p.advance k 1 := by unfold Bound rem at *; simp [ParseState.advance]; omega
      dsimp only [] at h
      split at h
      · exact ih hL h
      · exact ih hL h
      · exact ih hL h
      · simp only [bind,Except.bind] at h
        split at h
        · contradiction
        · rename_i r hr
          obtain ⟨v,s⟩ := r
          dsimp only [] at h
          have cf := parseNode_cf _ _ _ _ hr
          have hs : Bound {s with currentPath := p.advance.currentPath} k 1 := bound_mono hL cf.1 cf.2.1
          exact ih hs h
    · rename_i he
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact he

/-- The implicit sequence loop has the same entry-exhaustion guarantee. -/
lemma implicit_seq_stop {p q : ParseState} {fuel : Nat} {items vals : Array YamlValue}
    (hf : Bound p fuel 1) (h : parseImplicitBlockSequenceLoop p fuel items = .ok (vals,q)) :
    q.peek? ≠ some .blockEntry := by
  induction fuel generalizing p q items vals with
  | zero => unfold Bound at hf; omega
  | succ k ih =>
    unfold parseImplicitBlockSequenceLoop at h
    split at h
    · rename_i hp
      have hlt := pos_lt_of_peek hp
      have hL : Bound p.advance k 1 := by unfold Bound rem at *; simp [ParseState.advance]; omega
      dsimp only [] at h
      split at h
      · exact ih hL h
      · exact ih hL h
      · exact ih hL h
      · exact ih hL h
      · simp only [bind,Except.bind] at h
        split at h
        · contradiction
        · rename_i r hr
          obtain ⟨v,s⟩ := r
          dsimp only [] at h
          have cf := parseNode_cf _ _ _ _ hr
          have hs : Bound {s with currentPath := p.advance.currentPath} k 1 := bound_mono hL cf.1 cf.2.1
          exact ih hs h
    · rename_i he
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact he

/-- The mapping loop cannot return with an unread key or value marker
when supplied its native document fuel allowance. -/
lemma block_map_stop {p q : ParseState} {fuel : Nat} {items vals : Array (YamlValue × YamlValue)}
    (hf : Bound p fuel 1) (h : parseBlockMappingLoop p fuel items = .ok (vals,q)) :
    q.peek? ≠ some .key ∧ q.peek? ≠ some .value := by
  induction fuel generalizing p q items vals with
  | zero => unfold Bound at hf; omega
  | succ k ih =>
    unfold parseBlockMappingLoop at h
    have h0 : Bound p k 0 := by unfold Bound at *; omega
    split at h
    · rename_i hp
      simp only [bind,Except.bind] at h
      split at h
      · contradiction
      · rename_i r hr
        obtain ⟨key,val,s⟩ := r
        dsimp only [] at h
        have hq := keyEntry_progress _ _ _ _ _ _ hr
        have hA : Bound p.advance k 1 := bound_adv h0 (pos_lt_of_peek hp) (by decide)
        exact ih (bound_mono hA hq.1 hq.2.1) h
    · rename_i hp
      simp only [bind,Except.bind] at h
      split at h
      · contradiction
      · rename_i r hr
        obtain ⟨val,s⟩ := r
        dsimp only [] at h
        have hq := valueEntry_progress _ _ _ _ _ hr
        have hA : Bound p.advance k 1 := bound_adv h0 (pos_lt_of_peek hp) (by decide)
        exact ih (bound_mono hA hq.1 hq.2.1) h
    · rename_i hkey hval
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨hkey,hval⟩

def BlockEndBefore (q : ParseState) : Prop :=
  ∃ i, ∃ hi : i < q.tokens.size, q.pos = i+1 ∧ q.tokens[i].val = .blockEnd

lemma block_end_advance {p : ParseState} (hp : p.peek? = some .blockEnd) :
    BlockEndBefore p.advance := by
  exact ⟨p.pos,pos_lt_of_peek hp,rfl,L4YAML.Tests.Guards.BlockParserFloor.peek_val hp⟩

/-- For a fully fuelled collection, the only remaining early-exit
possibility is an actual non-entry, non-closing scanner token. -/
lemma block_seq_endpoint {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hp : p.peek? = some .blockSequenceStart) (hf : Bound p fuel 3)
    (h : parseBlockSequence p fuel = .ok (v,q)) :
    BlockEndBefore q ∨ (q.peek? ≠ some .blockEntry ∧ q.peek? ≠ some .blockEnd) := by
  cases fuel with
  | zero => unfold Bound at hf; omega
  | succ k =>
    unfold parseBlockSequence at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hL : Bound p.advance k 1 := by
        have hlt := pos_lt_of_peek hp
        unfold Bound rem at *
        simp [ParseState.advance]; omega
      have hstop := block_seq_stop hL hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact .inl (block_end_advance he)
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact .inr ⟨hstop,he⟩

lemma block_map_endpoint {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hp : p.peek? = some .blockMappingStart) (hf : Bound p fuel 3)
    (h : parseBlockMapping p fuel = .ok (v,q)) :
    BlockEndBefore q ∨ (q.peek? ≠ some .key ∧ q.peek? ≠ some .value ∧ q.peek? ≠ some .blockEnd) := by
  cases fuel with
  | zero => unfold Bound at hf; omega
  | succ k =>
    unfold parseBlockMapping at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hL : Bound p.advance k 1 := by
        have hlt := pos_lt_of_peek hp
        unfold Bound rem at *
        simp [ParseState.advance]; omega
      have hstop := block_map_stop hL hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact .inl (block_end_advance he)
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact .inr ⟨hstop.1,hstop.2,he⟩

#print axioms block_seq_endpoint
#print axioms block_map_endpoint
#print axioms block_seq_stop
#print axioms implicit_seq_stop
#print axioms block_map_stop
end L4YAML.Tests.Guards.BlockLoopStops
