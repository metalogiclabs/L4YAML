import BlockLoopStops
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.InitialExpect
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.DocumentProgress
namespace L4YAML.Tests.Guards.RootDepthBasis

lemma scanned_block_nonneg {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (i : Nat) : 0 ≤ df ts 0 i := by
  have h := df_eq_dep ts 0 i
  simp only [Nat.zero_add,List.take_zero,L4YAML.Proofs.BlockBalance.dep, List.map_nil,List.sum_nil,Int.sub_zero] at h
  rw [h]
  exact ((L4YAML.Proofs.BlockBalance.scanFiltered_closed_blocks input ts hs).1 i).1

lemma marker_flow_zero {input : String} {ts : Array (Positioned YamlToken)} {i : Nat} {t : YamlToken}
    (hs : scanFiltered input = .ok ts) (ht : tok ts i = some t)
    (hm : t = .documentStart ∨ t = .documentEnd ∨ t = .streamStart ∨ t = .streamEnd ∨
      (∃ a b, t = .versionDirective a b) ∨ (∃ a b, t = .tagDirective a b)) :
    flowNesting ts i = 0 ∧ flowNesting ts (i+1) = 0 := by
  have hii := tok_lt ht
  have hv : ts[i].val = t := by
    unfold tok at ht
    rw [Array.getElem?_eq_getElem hii] at ht
    exact Option.some.inj ht
  have hz : flowNesting ts i = 0 := by
    by_cases h : flowNesting ts i = 0
    · exact h
    have ha := alphabet_filtered hs i hii (by omega)
    rw [hv] at ha
    rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;>
      simp [Allowed,plainTok,isBracket] at ha
  have he := flowNesting_non_flow_step ts i hii
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
    (by rw [hv]; rcases hm with rfl | rfl | rfl | rfl | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ <;> simp)
  exact ⟨hz,he.trans hz⟩

lemma boundary_block_zero {input : String} {ts : Array (Positioned YamlToken)} {i : Nat}
    (hs : scanFiltered input = .ok ts) (hb : isBoundary (tok ts i) = true) :
    df ts 0 i = 0 := by
  have h1 := scanFiltered_BlocksClosed input ts hs 0 i (by omega) hb
  have h2 := scanned_block_nonneg hs i
  omega

lemma after_marker_depth_zero {input : String} {ts : Array (Positioned YamlToken)} {i : Nat} {t : YamlToken}
    (hs : scanFiltered input = .ok ts) (ht : tok ts i = some t)
    (hm : t = .documentStart ∨ t = .documentEnd) :
    df ts 0 (i+1) = 0 ∧ flowNesting ts (i+1) = 0 := by
  have hb : isBoundary (tok ts i) = true := by rw [ht]; rcases hm with rfl | rfl <;> rfl
  have hz := boundary_block_zero hs hb
  have hf := (marker_flow_zero hs ht (hm.imp_right Or.inl)).2
  rw [df_add ts (Nat.zero_le i) (Nat.le_succ i),df_one,hz]
  change 0 + wt (tok ts i) = 0 ∧ flowNesting ts (i+1) = 0
  rw [ht]
  exact ⟨by rcases hm with rfl | rfl <;> rfl,hf⟩

lemma initial_depth_zero {input : String} {ts : Array (Positioned YamlToken)} (hs : scanFiltered input = .ok ts) :
    df ts 0 1 = 0 ∧ flowNesting ts 1 = 0 := by
  have ht := filtered_head hs
  have hf := (marker_flow_zero hs ht (.inr (.inr (.inl rfl)))).2
  exact ⟨by rw [df_one]; change wt (tok ts 0) = 0; rw [ht]; rfl,hf⟩

/-- Non-afterDocument loop states sit either immediately after the initial
stream marker, or after a genuine document-end marker. -/
lemma reached_head_precise {input : String} {ts : Array (Positioned YamlToken)} {track : Bool}
    (hs : scanFiltered input = .ok ts) {p : ParseState} {docs : Array YamlDocument}
    {st : StreamState} (hr : StreamReach ts track p docs st) (hne : st ≠ .afterDocument) :
    p.pos = 1 ∨ (0 < p.pos ∧ tok ts (p.pos-1) = some .documentEnd) := by
  cases hr with
  | seed hex =>
    rw [expect_streamStart hs track] at hex
    obtain rfl := Except.ok.inj hex
    exact .inl rfl
  | suffix prev hp =>
    rename_i p0 st0
    rw [tryConsume_of_peek _ _ hp]
    refine .inr ⟨by simp [ParseState.advance],?_⟩
    have h := (shape_reach hs prev).1
    change tok ts (p0.pos+1-1) = some .documentEnd
    rw [Nat.add_sub_cancel]
    rw [peek_eq_tok,h] at hp
    exact hp
  | doc prev hp hne1 hne2 hv hdoc hprog =>
    rename_i p0 q0 docs0 st0 t0 d0
    obtain ⟨ht,hb,hd⟩ := shape_reach hs prev
    have hc := parseDocument_cf _ _ _ hdoc (by rw [ht]; exact hb)
      (ht ▸ L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_DirectivesClosed input ts hs)
      (ht ▸ L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_TagUsesShaped input ts hs) hd
    rcases tryConsume_eq (Reset q0) .documentEnd _ _ rfl with
      ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
    · change ((Reset q0).tryConsume .documentEnd).1 = false at h1
      rw [h1] at hne
      exact (hne rfl).elim
    · change ((Reset q0).tryConsume .documentEnd).2 = (Reset q0).advance at h3
      rw [h3]
      refine .inr ⟨by simp [ParseState.advance],?_⟩
      change tok ts (q0.pos+1-1) = some .documentEnd
      rw [Nat.add_sub_cancel,peek_eq_tok] at *
      change tok q0.tokens q0.pos = some .documentEnd at h2
      rwa [hc.1,ht] at h2

#print axioms reached_head_precise
#print axioms after_marker_depth_zero
#print axioms initial_depth_zero
end L4YAML.Tests.Guards.RootDepthBasis
