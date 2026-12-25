import FlowInterior
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
namespace L4YAML.Tests.Guards.FlowLoopNoSeparator

def Enough (ps : ParseState) (fuel count : Nat) : Prop :=
  ps.tokens.size - ps.pos + (if count = 0 then 2 else 1) ≤ fuel

lemma enoughNext {p q : ParseState} {k n m : Nat}
    (hb : Enough p (k+1) n) (hm : m ≠ 0) (hc : CF p q)
    (hp : n ≠ 0 → p.pos < q.pos ∧ p.pos < p.tokens.size) :
    Enough q k m := by
  unfold Enough at *
  simp only [hm, ↓reduceIte]
  rw [hc.1]
  have hpos := hc.2.1
  by_cases hn : n = 0
  · simp [hn] at hb; omega
  · simp [hn] at hb
    obtain ⟨ha, hlt⟩ := hp hn
    omega

lemma seq_noSeparator (ps : ParseState) (fuel : Nat) (items res : Array YamlValue)
    (q : ParseState) (hf : Enough ps fuel items.size)
    (h : parseFlowSequenceLoop ps fuel items = .ok (res,q)) : q.peek? ≠ some .flowEntry := by
  induction fuel generalizing ps items with
  | zero => unfold Enough at hf; split at hf <;> omega
  | succ k ih =>
    unfold parseFlowSequenceLoop at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    next he =>
      simp only [Except.ok.injEq] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj h
      rw [he]; decide
    next hne =>
      split at h
      · rename_i hi
        split at h
        next hfe =>
          have hlt := pos_lt_of_peek hfe
          have ha : CF ps ps.advance := CF.advance_neutral hfe rfl
          split at h
          next hk =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨mv,p'⟩ := r
              dsimp only [] at h
              have hk' : ParseState.peek? { ps.advance with currentPath := ps.advance.currentPath.push (.index items.size) } = some .key := hk
              have hc := parseSinglePairMapping_cf (parseNode_cf_all k) _ k (by omega) hk' mv p' hr
              have hstep : CF ps {p' with currentPath := ps.advance.currentPath} :=
                CF.trans ha (CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _)))
              exact ih _ _ (enoughNext hf (by simp) hstep (fun _ => by
                have := hc.2.1; change ps.pos+1 ≤ p'.pos at this
                exact ⟨by change ps.pos < p'.pos; omega,hlt⟩)) h
          next he =>
            simp only [Except.ok.injEq] at h
            obtain ⟨_,rfl⟩ := Prod.mk.inj h
            rw [he]; decide
          next hk he =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨v,p'⟩ := r
              dsimp only [] at h
              have hc := parseNode_cf _ k v p' hr
              have hstep : CF ps {p' with currentPath := ps.advance.currentPath} :=
                CF.trans ha (CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _)))
              exact ih _ _ (enoughNext hf (by simp) hstep (fun _ => by
                have := hc.2.1; change ps.pos+1 ≤ p'.pos at this
                exact ⟨by change ps.pos < p'.pos; omega,hlt⟩)) h
        next hfe =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          exact hfe
      · rename_i hi
        have hz : items.size = 0 := by omega
        split at h
        next hk =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨mv,p'⟩ := r
            dsimp only [] at h
            have hk' : ParseState.peek? {ps with currentPath := ps.currentPath.push (.index items.size)} = some .key := hk
            have hc := parseSinglePairMapping_cf (parseNode_cf_all k) _ k (by omega) hk' mv p' hr
            have hstep : CF ps {p' with currentPath := ps.currentPath} :=
              CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _))
            exact ih _ _ (enoughNext hf (by simp) hstep (fun hn => (hn hz).elim)) h
        next he =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          rw [he]; decide
        next hk he =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨v,p'⟩ := r
            dsimp only [] at h
            have hc := parseNode_cf _ k v p' hr
            have hstep : CF ps {p' with currentPath := ps.currentPath} :=
              CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _))
            exact ih _ _ (enoughNext hf (by simp) hstep (fun hn => (hn hz).elim)) h

lemma map_noSeparator (ps : ParseState) (fuel : Nat)
    (items res : Array (YamlValue × YamlValue)) (q : ParseState)
    (hf : Enough ps fuel items.size)
    (h : parseFlowMappingLoop ps fuel items = .ok (res,q)) : q.peek? ≠ some .flowEntry := by
  induction fuel generalizing ps items with
  | zero => unfold Enough at hf; split at hf <;> omega
  | succ k ih =>
    unfold parseFlowMappingLoop at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    next he =>
      simp only [Except.ok.injEq] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj h
      rw [he]; decide
    next hne =>
      have go (X p1 p2 : ParseState) (key val : YamlValue)
          (hc : CF ps X) (hc1 : CF X p1) (hc2 : CF p1 p2)
          (hg : items.size ≠ 0 → ps.pos < X.pos ∧ ps.pos < ps.tokens.size)
          (hl : parseFlowMappingLoop p2 k (items.push (key,val)) = .ok (res,q)) :
          q.peek? ≠ some .flowEntry := by
        have hc3 := CF.trans hc (CF.trans hc1 hc2)
        exact ih _ _ (enoughNext hf (by simp) hc3 (fun hn => by
          obtain ⟨hh,hlt⟩ := hg hn
          have hp := hc1.2.1
          have hp2 := hc2.2.1
          exact ⟨by omega,hlt⟩)) hl
      split at h
      · rename_i hi
        split at h
        next hfe =>
          have hlt := pos_lt_of_peek hfe
          have ha : CF ps ps.advance := CF.advance_neutral hfe rfl
          have hg : items.size ≠ 0 → ps.pos < ps.advance.pos ∧ ps.pos < ps.tokens.size :=
            fun _ => ⟨by simp [ParseState.advance], hlt⟩
          split at h
          next he =>
            simp only [Except.ok.injEq] at h
            obtain ⟨_,rfl⟩ := Prod.mk.inj h
            rw [he]; decide
          next hk =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨key,p1⟩ := r
              split at h
              next => simp at h
              next r' hr' =>
                obtain ⟨val,p2⟩ := r'
                dsimp only [] at h
                have hc1 := parseExplicitKey_cf (parseNode_cf_all k) ps.advance.advance k
                  (Nat.le_refl _) key p1 hr
                have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                  (Nat.le_refl _) _ _ val p2 hr'
                exact go ps.advance p1 p2 key val ha
                  (CF.trans (CF.advance_neutral hk rfl) hc1) hc2 hg h
          next hk he =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨key,p1⟩ := r
              split at h
              next => simp at h
              next r' hr' =>
                obtain ⟨val,p2⟩ := r'
                dsimp only [] at h
                have hc1 := parseNode_cf _ k key p1 hr
                have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                  (Nat.le_refl _) _ _ val p2 hr'
                exact go ps.advance p1 p2 key val ha hc1 hc2 hg h
        next hfe =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          exact hfe
      · rename_i hi
        have hz : items.size = 0 := by omega
        split at h
        next he =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          rw [he]; decide
        next hk =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨key,p1⟩ := r
            split at h
            next => simp at h
            next r' hr' =>
              obtain ⟨val,p2⟩ := r'
              dsimp only [] at h
              have hc1 := parseExplicitKey_cf (parseNode_cf_all k) ps.advance k
                (Nat.le_refl _) key p1 hr
              have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                (Nat.le_refl _) _ _ val p2 hr'
              exact go ps p1 p2 key val (CF.refl _)
                (CF.trans (CF.advance_neutral hk rfl) hc1) hc2 (fun hn => (hn hz).elim) h
        next hk he =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨key,p1⟩ := r
            split at h
            next => simp at h
            next r' hr' =>
              obtain ⟨val,p2⟩ := r'
              dsimp only [] at h
              have hc1 := parseNode_cf _ k key p1 hr
              have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                (Nat.le_refl _) _ _ val p2 hr'
              exact go ps p1 p2 key val (CF.refl _) hc1 hc2 (fun hn => (hn hz).elim) h

#print axioms map_noSeparator
#print axioms seq_noSeparator
end L4YAML.Tests.Guards.FlowLoopNoSeparator
