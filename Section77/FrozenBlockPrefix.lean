import ImplicitValueGate
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
namespace L4YAML.Tests.Guards.FrozenBlockPrefix

/-- No current or suspended reservation can write inside the frozen prefix. -/
def Frozen (s : ScannerState) (cut : Nat) : Prop :=
  cut ≤ s.tokens.size ∧ ∀ k ∈ liveKeys s, cut ≤ k.tokenIndex

lemma Frozen.step {input : String} {s q : ScannerState} {cut : Nat}
    (path : ScanPrefix input s) (h : scanNextToken s = .ok (some q))
    (hf : Frozen s cut) :
    Frozen q cut ∧ ∀ j, j < cut → q.tokens[j]? = s.tokens[j]? := by
  obtain ⟨p,n,hP,hD⟩ := step_halves path h
  have hp : p.simpleKey.possible = true → cut ≤ p.simpleKey.tokenIndex := by
    intro hk
    rcases hP.key with ⟨_,he⟩ | hfresh
    · rw [he] at hk ⊢
      exact hf.2 _ (mem_live.mpr ⟨.inl rfl,hk⟩)
    · rw [hfresh.idx]; have := hf.1; omega
  have hsz : cut ≤ p.tokens.size := by have := hP.size_le; have := hf.1; omega
  refine ⟨⟨by have := hD.size; omega,?_⟩,?_⟩
  · intro k hm
    obtain ⟨k',hm',he,_⟩ := hD.keys k hm
    rw [←he]
    obtain ⟨hk,hl⟩ := mem_live.mp hm'
    rcases hk with rfl | hk
    · exact hp hl
    · rw [hP.stack] at hk
      exact hf.2 _ (mem_live.mpr ⟨.inr hk,hl⟩)
  · intro j hj
    rcases hD.old j (by omega) with he | ⟨hk,v,he,hv⟩
    · exact he.trans (hP.old j (by have := hf.1; omega))
    · have := hp hk
      rcases hv with ⟨_,hidx⟩ | ⟨_,hidx,_,_⟩ <;> omega

/-- A suffix of actual successful scanner steps. -/
inductive Tail (start : ScannerState) : ScannerState → Prop where
  | refl : Tail start start
  | step {s q : ScannerState} : Tail start s → scanNextToken s = .ok (some q) → Tail start q

lemma frozen_tail {input : String} {start end_ : ScannerState} {cut : Nat}
    (hp : ScanPrefix input start) (h : Tail start end_) (hf : Frozen start cut) :
    ScanPrefix input end_ ∧ Frozen end_ cut ∧
      ∀ j, j < cut → end_.tokens[j]? = start.tokens[j]? := by
  induction h with
  | refl => exact ⟨hp,hf,fun _ _ => rfl⟩
  | step _ hs ih =>
    obtain ⟨hp',hf',he⟩ := ih
    obtain ⟨hf'',he'⟩ := hf'.step hp' hs
    exact ⟨.step hp' hs,hf'',fun j hj => (he' j hj).trans (he j hj)⟩

/-- Closing a block value drops the active simple key; outside flow
there are no suspended reservations. All existing tokens become frozen,
including placeholders, not only already-real markers. -/
lemma block_value_frozen {p q : ScannerState}
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hstack : p.simpleKeyStack = #[]) : Frozen q q.tokens.size := by
  have hk := scanValue_clears_simpleKey _ _ h
  have hs := scanValue_preserves_simpleKeyStack _ _ h
  refine ⟨Nat.le_refl _,?_⟩
  intro k hm
  obtain ⟨he,hposs⟩ := mem_live.mp hm
  rcases he with rfl | he
  · rw [hk] at hposs; cases hposs
  · rw [hs,hstack] at he
    simp at he

#print axioms Frozen.step
#print axioms frozen_tail
#print axioms block_value_frozen

/-- Frozen slots survive the actual scan loop through all future
preprocessing/dispatch steps and the final unwind/stream end. -/
lemma frozen_scanLoop {input : String} (fuel : Nat) (s : ScannerState)
    (ts : Array PT) {cut : Nat} (path : ScanPrefix input s)
    (hf : Frozen s cut) (h : scanLoop s fuel = .ok ts) :
    cut ≤ ts.size ∧ ∀ j, j < cut → ts[j]? = s.tokens[j]? := by
  induction fuel generalizing s ts with
  | zero => simp [scanLoop] at h
  | succ n ih =>
    unfold scanLoop at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · split at h
            · contradiction
            · cases h
              obtain ⟨E,hE,_⟩ := unwind_toks s (-1)
              have he : ((unwindIndents s (-1)).emit .streamEnd).tokens.toList =
                  s.tokens.toList ++ E ++ [⟨(unwindIndents s (-1)).currentPos,.streamEnd,(unwindIndents s (-1)).currentPos⟩] := by
                simp [ScannerState.emit,hE]
              have hsize := congrArg List.length he
              refine ⟨by simp at hsize; have := hf.1; omega,?_⟩
              intro j hj
              rw [←Array.getElem?_toList,he,List.getElem?_append_left (by simp; have := hf.1; omega),
                List.getElem?_append_left (by simp; have := hf.1; omega),Array.getElem?_toList]
    · rename_i q hq
      obtain ⟨hf',he⟩ := hf.step path hq
      obtain ⟨hb,he'⟩ := ih q ts (.step path hq) hf' h
      exact ⟨hb,fun j hj => (he' j hj).trans (he j hj)⟩

/-- In a reachable block dispatch the empty suspended-key stack is
derived from flow synchronisation, not supplied as an extra premise. -/
lemma value_receipt_frozen {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q) :
    Frozen q q.tokens.size := by
  have hf' : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hF := (L4YAML.Proofs.IndentReplay.repInv_of_prefix path).2
  have hF' := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre hF
  have hs := L4YAML.Proofs.BlockBalance.stack_empty hF' hf
  exact block_value_frozen h hf' (by unfold adOf; split <;> exact Array.eq_empty_of_size_eq_zero hs)

#print axioms frozen_scanLoop
#print axioms value_receipt_frozen

open L4YAML.Tests.Guards.FlowPropertyTransport
/-- A block value's entire raw prefix remains an exact prefix of the final
array, and placeholder filtering preserves that prefix. Thus the key and
value receipt can survive future scanner work without new slot edits. -/
lemma final_prefix_of_block_value {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (step : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q)
    (fuel : Nat) (ts : Array PT) (hscan : scanLoop q fuel = .ok ts) :
    q.tokens.toList <+: ts.toList ∧
      (q.tokens.filter keep).toList <+: (ts.filter keep).toList := by
  have hfr := value_receipt_frozen path hpre hf h
  have ⟨_,hkeep⟩ := frozen_scanLoop fuel q ts (.step path step) hfr hscan
  have hp : q.tokens.toList <+: ts.toList := by
    apply List.prefix_iff_getElem?.mpr
    intro j hj
    have hj' : j < q.tokens.size := by simpa using hj
    rw [Array.getElem?_toList,hkeep j hj',Array.getElem?_eq_getElem hj']
    rfl
  refine ⟨hp,?_⟩
  rw [Array.toList_filter,Array.toList_filter]
  exact hp.filter keep

#print axioms final_prefix_of_block_value

open L4YAML.Tests.Guards.ImplicitValueGate
/-- The positioned key/value pair emitted by a resolved simple-key colon
is present unmodified in every successful continuation, on the same line,
with the same mapping owner in the exact original token prefix. -/
lemma resolved_final_raw_receipt {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (step : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q)
    (hk : (scanValueClearKey (adOf p)).simpleKey.possible = true)
    (fuel : Nat) (ts : Array PT) (hscan : scanLoop q fuel = .ok ts) :
    ts[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ ∧
    (∃ v, ts[q.tokens.size-1]? = some v ∧ v.val = .value ∧ v.pos.line = p.simpleKey.pos.line) ∧
    q.tokens.toList <+: ts.toList ∧
    (q.tokens.filter keep).toList <+: (ts.filter keep).toList := by
  obtain ⟨hkey,⟨v,hv,hvv,hvl⟩,_,_,_⟩ := resolved_block_receipt path step hpre hf h hk
  have hfr := value_receipt_frozen path hpre hf h
  obtain ⟨_,he⟩ := frozen_scanLoop fuel q ts (.step path step) hfr hscan
  have hki : p.simpleKey.tokenIndex+1 < q.tokens.size := by
    by_cases hn : p.simpleKey.tokenIndex+1 < q.tokens.size
    · exact hn
    · rw [Array.getElem?_eq_none (by omega)] at hkey
      cases hkey
  have hqi : 0 < q.tokens.size := by omega
  have hlast : q.tokens[q.tokens.size-1]? = some v := by
    rwa [←Array.back?_eq_getElem?]
  refine ⟨(he _ hki).trans hkey, ⟨v,(he _ (by omega)).trans hlast,hvv,hvl⟩,
    final_prefix_of_block_value path step hpre hf h fuel ts hscan⟩

#print axioms resolved_final_raw_receipt

/-- Project the stable raw receipt to the actual filtered token stream.
Both application-facing indices are preserved by exact prefix inclusion. -/
lemma resolved_final_filtered_receipt {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (step : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q)
    (hk : (scanValueClearKey (adOf p)).simpleKey.possible = true)
    (fuel : Nat) (ts : Array PT) (hscan : scanLoop q fuel = .ok ts) :
    ∃ (i j : Nat), i < j ∧
      (ts.filter keep)[i]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ ∧
      (∃ v : PT, (ts.filter keep)[j]? = some v ∧ v.val = .value ∧
        v.pos.line = p.simpleKey.pos.line) := by
  obtain ⟨hkey,⟨v,hv,hvv,hvl⟩,_,_,_⟩ := resolved_block_receipt path step hpre hf h hk
  obtain ⟨_,hfilt⟩ := final_prefix_of_block_value path step hpre hf h fuel ts hscan
  let i := p.simpleKey.tokenIndex+1
  have hik : i < q.tokens.size := by
    by_cases hi : i < q.tokens.size
    · exact hi
    · have he : q.tokens[i]? = none := Array.getElem?_eq_none (by omega)
      change q.tokens[i]? = _ at hkey
      rw [he] at hkey; cases hkey
  have hj : q.tokens.size-1 < q.tokens.size := by omega
  let j := q.tokens.size-1
  have hkv : q.tokens[i].val = .key := by
    change q.tokens[i]? = _ at hkey
    rw [Array.getElem?_eq_getElem hik] at hkey
    exact congrArg Positioned.val (Option.some.inj hkey)
  have hje : q.tokens[j] = v := by
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem hj] at hv
    exact Option.some.inj hv
  have hij : i < j := by
    by_cases he : i = j
    · have hiEq : q.tokens[i]? = some v := by
        rw [he,Array.getElem?_eq_getElem hj,hje]
      rw [Array.getElem?_eq_getElem hik] at hiEq
      have e := congrArg Positioned.val (Option.some.inj hiEq)
      rw [hkv,hvv] at e; cases e
    · dsimp [j] at *; omega
  have hki : keep q.tokens[i] = true := by simp [keep,hkv]
  have hkj : keep q.tokens[j] = true := by simp [keep,hje,hvv]
  obtain ⟨hi,hei⟩ := array_filter_getElem_correspondence q.tokens keep i hik hki
  obtain ⟨hj',hej⟩ := array_filter_getElem_correspondence q.tokens keep j hj hkj
  have hp := List.prefix_iff_getElem?.mp hfilt
  let ii := L4YAML.Tests.Guards.FlowFollowTransport.countBefore q.tokens.toList keep i
  let jj := L4YAML.Tests.Guards.FlowFollowTransport.countBefore q.tokens.toList keep j
  have hm := L4YAML.Tests.Guards.FlowFollowTransport.count_mono q.tokens.toList keep (show i+1 ≤ j by omega)
  have hsi := L4YAML.Tests.Guards.FlowFollowTransport.count_succ_true q.tokens.toList keep i (by simpa using hik) (by simpa using hki)
  have hlt : ii < jj := by dsimp [ii,jj]; omega
  refine ⟨ii,jj,hlt,?_,v,?_,hvv,hvl⟩
  · rw [←Array.getElem?_toList,hp ii (by exact hi)]
    change some (q.tokens.filter keep)[ii] = _
    change (q.tokens.filter keep)[ii] = q.tokens[i] at hei
    rw [hei]
    change q.tokens[i]? = _ at hkey
    rw [Array.getElem?_eq_getElem hik] at hkey
    exact hkey
  · rw [←Array.getElem?_toList,hp jj (by exact hj')]
    change some (q.tokens.filter keep)[jj] = _
    change (q.tokens.filter keep)[jj] = q.tokens[j] at hej
    rw [hej,hje]

#print axioms resolved_final_filtered_receipt
end L4YAML.Tests.Guards.FrozenBlockPrefix
