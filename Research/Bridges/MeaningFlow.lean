module
import all L4YAML.Proofs.Parser.StreamCompleteness
public import L4YAML.Proofs.Parser.TokenGrammar
import L4YAML.Proofs.Parser.ParserWellBehaved
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Proof skeleton adapted from L4YAML/Proofs/Parser/StreamCompleteness.lean
at f11dacc0. Semantic rules below are independent of parser execution.
-/
namespace L4YAML.Proofs.TokenGrammar

open L4YAML
open L4YAML.TokenParser
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
namespace MeaningFlow

@[expose] public section
inductive Mark (ts : Toks) : Nat → Nat → Option String → Prop where
  | props_none {i} : isProp (tok ts i) = false → Mark ts i i none
  | props_anchor {i n} : tok ts i = some (.anchor n) → isProp (tok ts (i+1)) = false →
      Mark ts i (i+1) (some n)

abbrev Nodes := Array YamlValue
structure Attr where
  val : NodeProperties → YamlValue := fun _ => emptyNode
  items : Nodes → Nodes := id

def decorate (v : YamlValue) (a : Option String) : YamlValue :=
  match v with
  | .sequence s xs none none => .sequence s xs none a
  | .mapping s xs none none => .mapping s xs none a
  | _ => v

inductive Yields (ts : Toks) : Sym → Nat → Nat → Attr → Prop where
  | node_alias {i n} : tok ts i = some (.alias n) →
      Yields ts .node i (i+1) {val := fun _ => .alias n}
  | node {i m j a c} :
      Mark ts i m a → PropsLineOk ts i m →
      TG ts (.content (isSeqEntryAt ts i)) m j →
      Yields ts (.content (isSeqEntryAt ts i)) m j c →
      Yields ts .node i j {val := fun _ => decorate (c.val {anchor := a}) a}
  | content_scalar {se i c s} : tok ts i = some (.scalar c s) →
      Yields ts (.content se) i (i+1)
        {val := fun p => .scalar {content := c, style := s, tag := p.tag, anchor := p.anchor}}
  | content_flowSeq {se i j c} : TG ts .flowSeq i j → Yields ts .flowSeq i j c →
      Yields ts (.content se) i j {val := fun _ => c.val {}}
  | flowSeq {i k a} :
      tok ts i = some .flowSequenceStart → TG ts (.flowSeqItems true) (i+1) k →
      tok ts k = some .flowSequenceEnd → Yields ts (.flowSeqItems true) (i+1) k a →
      Yields ts .flowSeq i (k+1) {val := fun _ => .sequence .flow (a.items #[])}
  | flowSeqItems_end {first i} :
      tok ts i = some .flowSequenceEnd → Yields ts (.flowSeqItems first) i i {}
  | flowSeqItems_trailing {i} :
      tok ts i = some .flowEntry → tok ts (i+1) = some .flowSequenceEnd →
      Yields ts (.flowSeqItems false) i (i+1) {}
  | flowSeqItems_node {first i q m j a b} :
      tok ts i ≠ some .flowSequenceEnd → FlowSep ts first i q →
      tok ts q ≠ some .key → tok ts q ≠ some .flowSequenceEnd →
      TG ts .node q m → TG ts (.flowSeqItems false) m j →
      Yields ts .node q m a → Yields ts (.flowSeqItems false) m j b →
      Yields ts (.flowSeqItems first) i j {items := fun xs => b.items (xs.push (a.val {}))}
end
lemma properties {ts : Toks} {ps : ParseState} {i j : Nat} (hS : PerTokenOk ts)
    {a : Option String} (hp : Mark ts i j a) (hinv : Inv ts ps i) :
    ∃ ps', parseNodeProperties ps = .ok ({anchor := a}, ps') ∧ Inv ts ps' j := by
  have hp2 : ps.advance.pos = i + 1 := by simp [ParseState.advance, hinv.pos]
  have hp3 : ps.advance.advance.pos = i + 2 := by simp [ParseState.advance, hinv.pos]
  have hpk2 : ps.advance.peek? = tok ts (i + 1) := by
    rw [peek_tok (ps := ps.advance) hinv.tokens, hp2]
  cases hp with
  | props_none hn =>
    refine ⟨ps, parseNodeProperties_skip ps ?_, hinv⟩
    rw [hinv.peek]
    cases ho : tok ts i with
    | none => trivial
    | some t => cases t <;> simp_all [isProp]
  | props_anchor hn hnext =>
    rename_i n
    unfold parseNodeProperties
    dsimp only []
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',
               Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
               show List.range' 0 2 1 = [0, 1] from by decide,
               List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    rw [hinv.peek, hn]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2]
    cases ho : tok ts (i + 1) with
    | none =>
      simp only []
      refine ⟨_, rfl, ?_⟩
      exact hinv.declare n hinv.tokens (by simp [hp2]) (tok_some_lt hn) rfl rfl (envAt_succ_anchor hn)
    | some t =>
      cases t <;> simp [isProp, ho] at hnext <;> simp only [] <;>
        exact ⟨_, rfl, hinv.declare n hinv.tokens (by simp [hp2]) (tok_some_lt hn) rfl rfl (envAt_succ_anchor hn)⟩

def Correct (ts : Toks) (a : Attr) : Sym → Nat → Nat → Prop
  | .node, i, j => ∀ ps fuel, Inv ts ps i → fuelReq .node (j-i) ≤ fuel →
      ∃ q, parseNode ps fuel = .ok (a.val {},q) ∧ Inv ts q j
  | .content se, i, j => ∀ ps fuel props, Inv ts ps i → fuelReq (.content se) (j-i) ≤ fuel →
      ∃ q, parseNodeContent ps fuel props se = .ok (a.val props,q) ∧ Inv ts q j
  | .flowSeq, i, j => ∀ ps fuel, Inv ts ps i → fuelReq .flowSeq (j-i) ≤ fuel →
      ∃ q, parseFlowSequence ps fuel = .ok (a.val {},q) ∧ Inv ts q j
  | .flowSeqItems first, i, j => ∀ ps fuel items, Inv ts ps i →
      fuelReq (.flowSeqItems first) (j-i) ≤ fuel → (first = true ↔ items.size = 0) →
      ∃ q, parseFlowSequenceLoop ps fuel items = .ok (a.items items,q) ∧ Inv ts q j
  | _,_,_ => False

lemma mark_le {ts i j a} (h : Mark ts i j a) : i ≤ j := by cases h <;> omega

lemma decor (v : YamlValue) (a : Option String) :
    applyNodeProps v {anchor := a} = decorate v a := by
  cases v <;> simp [applyNodeProps,decorate] <;> split <;> rfl

set_option maxHeartbeats 2500000 in
lemma sound {ts : Toks} (hS : PerTokenOk ts) {s : Sym} {i j : Nat} {a : Attr}
    (h : Yields ts s i j a) : Correct ts a s i j := by
  induction h with
  | node_alias ha =>
    intro ps fuel hinv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    have hpk := hinv.peek
    rw [ha] at hpk
    have hdecl : ps.declaredIndex.contains _ = true :=
      (DeclaredIndex.contains_iff _ _).2 (hinv.anchors _ (alias_ok hS ha))
    have hinv' := hinv.step ha rfl
    unfold parseNode
    simp only [hpk, hdecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure]
    split
    · exact ⟨_, rfl, hinv'.same rfl rfl rfl rfl⟩
    · exact ⟨_, rfl, hinv'⟩
  | @node i m j a c hp hl hc _ ihc =>
    intro ps fuel hinv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    obtain ⟨ps1, hprops, hinv1⟩ := properties hS hp hinv
    have hle := mark_le hp
    have hle2 := tg_le hc
    unfold parseNode
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hinv.peek]
    split
    · exfalso
      rename_i n ha
      cases hp with
      | props_none _ => exact content_not_alias hc ha
      | props_anchor h' _ => simp [ha] at h'

    · rw [hprops]
      simp only []
      rw [hinv.pos, validate_ok hinv1 hl (props := {anchor := a}) rfl]
      simp only []
      obtain ⟨ps2, hcont, hinv2⟩ := ihc ps1 f {anchor := a} hinv1 (by simp [fuelReq] at hf ⊢; omega)
      rw [← isSeqEntry_eq hinv] at hcont
      erw [hcont]
      refine ⟨_, ?_, hinv2.finalize (c.val {anchor := a}) {anchor := a} (ps.peekPos?.getD {offset := 0, line := 0, col := 0})⟩
      simp only [applyNodeFinalization,decor]
  | content_scalar hs =>
    intro ps fuel props hinv _
    unfold parseNodeContent
    rw [hinv.peek, hs]
    exact ⟨_, rfl, hinv.step hs rfl⟩
  | content_flowSeq hb _ ih =>
    intro ps fuel props hinv hf
    unfold parseNodeContent
    rw [hinv.peek]
    cases hb with
    | flowSeq hs _ _ =>
      rw [hs]
      exact ih ps fuel hinv (by simpa [fuelReq] using hf)
  | flowSeq hs hit hend _ ih =>
    intro ps fuel hinv hf
    have hle := tg_le hit
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseFlowSequence
    simp only [bind, Except.bind]
    obtain ⟨ps', hloop, hinv'⟩ := ih ps.advance f #[] (hinv.step hs rfl)
      (by simp [fuelReq] at hf ⊢; omega) (by simp)
    rw [hloop]
    simp only []
    rw [hinv'.peek, hend]
    exact ⟨_, rfl, hinv'.step hend rfl⟩
  | flowSeqItems_end he =>
    intro ps fuel items hinv _ _
    cases fuel with
    | zero => exact ⟨ps, by unfold parseFlowSequenceLoop; rfl, hinv⟩
    | succ f =>
      refine ⟨ps, ?_, hinv⟩
      unfold parseFlowSequenceLoop
      rw [hinv.peek, he]
  | flowSeqItems_trailing hfe he =>
    intro ps fuel items hinv hf hfirst
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    have hsz : items.size > 0 := by
      have := hfirst.2; by_cases h0 : items.size = 0
      · exact absurd (this h0) Bool.false_ne_true
      · omega
    unfold parseFlowSequenceLoop
    rw [hinv.peek, hfe]
    simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    rw [hinv.peek_advance, he]
    exact ⟨_, rfl, hinv.step hfe rfl⟩
  | flowSeqItems_node hne hsep hnk hnend hn hr _ _ ihn ihr =>
    rename_i i0 q0 m0 j0 a b
    intro ps fuel items hinv hf hfirst
    have hle1 := tg_le hn
    have hle2 := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseFlowSequenceLoop
    rw [hinv.peek]
    split
    · rename_i h; exact absurd h hne
    rcases hsep with ⟨hfirst', rfl⟩ | ⟨hfirst', hfe, rfl⟩
    · subst hfirst'
      have hsz : ¬ items.size > 0 := by have := hfirst.1 rfl; omega
      simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [hinv.peek]
      simp only
      rcases ho : tok ts q0 with _ | t <;> (try cases t)
      all_goals first
        | exact absurd ho hnk
        | exact absurd ho hnend
        | (obtain ⟨ps2, hnode, hinv2⟩ := ihn
             { ps with currentPath := (ps.currentPath.push (.index items.size)) } f
             (hinv.same rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           exact ihr { ps2 with currentPath := ps.currentPath } f (items.push (a.val {}))
             (hinv2.same rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega) (by simp))
    · subst hfirst'
      have hsz : items.size > 0 := by
        by_cases h0 : items.size = 0
        · exact absurd (hfirst.2 h0) Bool.false_ne_true
        · omega
      simp only [hsz, ↓reduceIte, hfe, bind, Except.bind, pure, Except.pure]
      rw [hinv.peek_advance]
      simp only
      rcases ho : tok ts (i0 + 1) with _ | t <;> (try cases t)
      all_goals first
        | exact absurd ho hnk
        | exact absurd ho hnend
        | (obtain ⟨ps2, hnode, hinv2⟩ := ihn
             { ps.advance with currentPath := (ps.advance.currentPath.push (.index items.size)) } f
             ((hinv.step hfe rfl).same rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           exact ihr { ps2 with currentPath := ps.advance.currentPath } f (items.push (a.val {}))
             (hinv2.same rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega) (by simp))

#print axioms sound
end MeaningFlow
end L4YAML.Proofs.TokenGrammar
