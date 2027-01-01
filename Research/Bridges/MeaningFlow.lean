module
public import Research.Assignment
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
abbrev Handles := Array (String × String)
def tagAt (hs : Handles) (h s : String) : Option String :=
  some (storedNodeTag hs h (resolveTag hs h s))
inductive Mark (ts : Toks) (hs : Handles) : Nat → Nat → NodeProperties → Prop where
  | props_none {i} : isProp (tok ts i) = false → Mark ts hs i i {}
  | props_anchor {i n} : tok ts i = some (.anchor n) → isProp (tok ts (i+1)) = false →
      Mark ts hs i (i+1) {anchor := some n}
  | props_tag {i h s} : tok ts i = some (.tag h s) → isProp (tok ts (i+1)) = false →
      Mark ts hs i (i+1) {tag := tagAt hs h s}
  | props_anchorTag {i n h s} : tok ts i = some (.anchor n) → tok ts (i+1) = some (.tag h s) →
      Mark ts hs i (i+2) {anchor := some n, tag := tagAt hs h s}
  | props_tagAnchor {i h s n} : tok ts i = some (.tag h s) → tok ts (i+1) = some (.anchor n) →
      Mark ts hs i (i+2) {anchor := some n, tag := tagAt hs h s}

abbrev Nodes := Array YamlValue
structure Attr where
  key : YamlValue := emptyNode
  val : NodeProperties → YamlValue := fun _ => emptyNode
  items : Nodes → Nodes := id
  pairs : Array (YamlValue × YamlValue) → Array (YamlValue × YamlValue) := id

def decorate (v : YamlValue) (a : NodeProperties) : YamlValue :=
  match v with
  | .sequence s xs none none => .sequence s xs a.tag a.anchor
  | .mapping s xs none none => .mapping s xs a.tag a.anchor
  | _ => v

inductive Yields (ts : Toks) (H : Handles) : Sym → Nat → Nat → Attr → Prop where
  | node_alias {i n} : tok ts i = some (.alias n) →
      Yields ts H .node i (i+1) {val := fun _ => .alias n}
  | node {i m j a c} :
      Mark ts H i m a → PropsLineOk ts i m →
      TG ts (.content (isSeqEntryAt ts i)) m j →
      Yields ts H (.content (isSeqEntryAt ts i)) m j c →
      Yields ts H .node i j {val := fun _ => decorate (c.val a) a}
  | content_scalar {se i c s} : tok ts i = some (.scalar c s) →
      Yields ts H (.content se) i (i+1)
        {val := fun p => .scalar {content := c, style := s, tag := p.tag, anchor := p.anchor}}
  | content_flowSeq {se i j c} : TG ts .flowSeq i j → Yields ts H .flowSeq i j c →
      Yields ts H (.content se) i j {val := fun _ => c.val {}}
  | flowSeq {i k a} :
      tok ts i = some .flowSequenceStart → TG ts (.flowSeqItems true) (i+1) k →
      tok ts k = some .flowSequenceEnd → Yields ts H (.flowSeqItems true) (i+1) k a →
      Yields ts H .flowSeq i (k+1) {val := fun _ => .sequence .flow (a.items #[])}
  | flowSeqItems_end {first i} :
      tok ts i = some .flowSequenceEnd → Yields ts H (.flowSeqItems first) i i {}
  | flowSeqItems_trailing {i} :
      tok ts i = some .flowEntry → tok ts (i+1) = some .flowSequenceEnd →
      Yields ts H (.flowSeqItems false) i (i+1) {}
  | flowSeqItems_node {first i q m j a b} :
      tok ts i ≠ some .flowSequenceEnd → FlowSep ts first i q →
      tok ts q ≠ some .key → tok ts q ≠ some .flowSequenceEnd →
      TG ts .node q m → TG ts (.flowSeqItems false) m j →
      Yields ts H .node q m a → Yields ts H (.flowSeqItems false) m j b →
      Yields ts H (.flowSeqItems first) i j {items := fun xs => b.items (xs.push (a.val {}))}
  | content_empty {se i} : emptyFollower (tok ts i) = true →
      Yields ts H (.content se) i i
        {val := fun p => .scalar {content := "", style := .plain, tag := p.tag, anchor := p.anchor}}
  | content_flowMap {se i j c} : TG ts .flowMap i j → Yields ts H .flowMap i j c →
      Yields ts H (.content se) i j {val := fun _ => c.val {}}
  | flowMap {i k a} :
      tok ts i = some .flowMappingStart → TG ts (.flowMapEntries true) (i+1) k →
      tok ts k = some .flowMappingEnd → Yields ts H (.flowMapEntries true) (i+1) k a →
      Yields ts H .flowMap i (k+1) {val := fun _ => .mapping .flow (a.pairs #[])}
  | flowMapEntries_end {first i} :
      tok ts i = some .flowMappingEnd → Yields ts H (.flowMapEntries first) i i {}
  | flowMapEntries_trailing {i} :
      tok ts i = some .flowEntry → tok ts (i+1) = some .flowMappingEnd →
      Yields ts H (.flowMapEntries false) i (i+1) {}
  | flowMapEntries_explicit {first i q r m j} {a b c : Attr} :
      tok ts i ≠ some .flowMappingEnd → FlowSep ts first i q → tok ts q = some .key →
      TG ts .node (q+1) r → TG ts .flowMapValue r m → TG ts (.flowMapEntries false) m j →
      (r = q+1 → a.val {} = emptyNode) →
      Yields ts H .node (q+1) r a → Yields ts H .flowMapValue r m b →
      Yields ts H (.flowMapEntries false) m j c →
      Yields ts H (.flowMapEntries first) i j {pairs := fun xs => c.pairs (xs.push (a.val {},b.val {}))}
  | flowMapEntries_implicit {first i q r m j} {a b c : Attr} :
      tok ts i ≠ some .flowMappingEnd → FlowSep ts first i q →
      tok ts q ≠ some .key → tok ts q ≠ some .flowMappingEnd →
      TG ts .node q r → TG ts .flowMapValue r m → TG ts (.flowMapEntries false) m j →
      Yields ts H .node q r a → Yields ts H .flowMapValue r m b →
      Yields ts H (.flowMapEntries false) m j c →
      Yields ts H (.flowMapEntries first) i j {pairs := fun xs => c.pairs (xs.push (a.val {},b.val {}))}
  | flowMapValue_value {r r' j} {a : Attr} :
      (tok ts r = some .key ∧ r' = r + 1) ∨ (tok ts r ≠ some .key ∧ r' = r) →
      tok ts r' = some .value → TG ts .node (r'+1) j →
      (j = r'+1 → a.val {} = emptyNode) → Yields ts H .node (r'+1) j a →
      Yields ts H .flowMapValue r j a
  | flowMapValue_none {r r'} :
      (tok ts r = some .key ∧ r' = r+1) ∨ (tok ts r ≠ some .key ∧ r' = r) →
      tok ts r' ≠ some .value → Yields ts H .flowMapValue r r' {}
  | flowSeqItems_pair {first i q m j a b} :
      tok ts i ≠ some .flowSequenceEnd → FlowSep ts first i q → tok ts q = some .key →
      TG ts .singlePair q m → TG ts (.flowSeqItems false) m j →
      Yields ts H .singlePair q m a → Yields ts H (.flowSeqItems false) m j b →
      Yields ts H (.flowSeqItems first) i j {items := fun xs => b.items (xs.push (a.val {}))}
  | singlePair_value {i r j} {a b : Attr} :
      tok ts i = some .key → TG ts .node (i+1) r → tok ts r = some .value →
      TG ts .node (r+1) j → (r = i+1 → a.val {} = emptyNode) →
      (j = r+1 → b.val {} = emptyNode) →
      Yields ts H .node (i+1) r a → Yields ts H .node (r+1) j b →
      Yields ts H .singlePair i j {val := fun _ => .mapping .flow #[(a.val {}, b.val {})]}
  | singlePair_noValue {i r} {a : Attr} :
      tok ts i = some .key → TG ts .node (i+1) r → tok ts r ≠ some .value →
      (r = i+1 → a.val {} = emptyNode) → Yields ts H .node (i+1) r a →
      Yields ts H .singlePair i r {val := fun _ => .mapping .flow #[(a.val {}, emptyNode)]}
  | content_seqEntryEmpty {i} : tok ts i = some .blockEntry →
      Yields ts H (.content true) i i
        {val := fun p => .scalar {content := "", style := .plain, tag := p.tag, anchor := p.anchor}}
  | content_implicitSeq {i j a} : tok ts i = some .blockEntry → TG ts .seqEntries i j →
      Yields ts H .seqEntries i j a →
      Yields ts H (.content false) i j {val := fun _ => .sequence .block (a.items #[])}
  | content_blockSeq {se i j c} : TG ts .blockSeq i j → Yields ts H .blockSeq i j c →
      Yields ts H (.content se) i j {val := fun _ => c.val {}}
  | blockSeq {i k a} :
      tok ts i = some .blockSequenceStart → TG ts .seqEntries (i+1) k →
      tok ts k = some .blockEnd → Yields ts H .seqEntries (i+1) k a →
      Yields ts H .blockSeq i (k+1) {val := fun _ => .sequence .block (a.items #[])}
  | seqEntries_nil {i} : tok ts i ≠ some .blockEntry → Yields ts H .seqEntries i i {}
  | seqEntries_cons {i m j} {a b : Attr} :
      tok ts i = some .blockEntry → TG ts .node (i+1) m → TG ts .seqEntries m j →
      (m = i+1 → a.val {} = emptyNode) → Yields ts H .node (i+1) m a → Yields ts H .seqEntries m j b →
      Yields ts H .seqEntries i j {items := fun xs => b.items (xs.push (a.val {}))}
  | content_blockMap {se i j c} : TG ts .blockMap i j → Yields ts H .blockMap i j c →
      Yields ts H (.content se) i j {val := fun _ => c.val {}}
  | blockMap {i k a} :
      tok ts i = some .blockMappingStart → TG ts .mapEntries (i+1) k →
      tok ts k = some .blockEnd → Yields ts H .mapEntries (i+1) k a →
      Yields ts H .blockMap i (k+1) {val := fun _ => .mapping .block (a.pairs #[])}
  | mapEntries_nil {i} :
      tok ts i ≠ some .key → tok ts i ≠ some .value → Yields ts H .mapEntries i i {}
  | mapEntries_key {i m j a b} :
      tok ts i = some .key → TG ts .keyEntry i m → TG ts .mapEntries m j →
      Yields ts H .keyEntry i m a → Yields ts H .mapEntries m j b →
      Yields ts H .mapEntries i j {pairs := fun xs => b.pairs (xs.push (a.key,a.val {}))}
  | mapEntries_value {i m j} {a b : Attr} :
      tok ts i = some .value → TG ts .node (i+1) m → TG ts .mapEntries m j →
      (m = i+1 → a.val {} = emptyNode) →
      Yields ts H .node (i+1) m a → Yields ts H .mapEntries m j b →
      Yields ts H .mapEntries i j {pairs := fun xs => b.pairs (xs.push (emptyNode,a.val {}))}
  | keyEntry {i m j} {a b : Attr} :
      tok ts i = some .key → TG ts .node (i+1) m →
      TG ts (.entryValue (keyHasContentAt ts (i+1)) (lineAt ts i) (colAt ts i)) m j →
      (m = i+1 → a.val {} = emptyNode) → Yields ts H .node (i+1) m a →
      Yields ts H (.entryValue (keyHasContentAt ts (i+1)) (lineAt ts i) (colAt ts i)) m j b →
      Yields ts H .keyEntry i j {key := a.val {}, val := b.val}
  | entryValue_value {khc kl kc m j} {a : Attr} :
      tok ts m = some .value → ValuePropsOk ts m kc → KeyLineOk ts (m+1) khc kl →
      TG ts .node (m+1) j → (j = m+1 → a.val {} = emptyNode) → Yields ts H .node (m+1) j a →
      Yields ts H (.entryValue khc kl kc) m j a
  | entryValue_retro {khc kl kc m j} {a : Attr} :
      tok ts m = some .key → tok ts (m+1) = some .value →
      TG ts .node (m+2) j → (j = m+2 → a.val {} = emptyNode) → Yields ts H .node (m+2) j a →
      Yields ts H (.entryValue khc kl kc) m j a
  | entryValue_none {khc kl kc m} :
      tok ts m ≠ some .value → ¬ (tok ts m = some .key ∧ tok ts (m+1) = some .value) →
      Yields ts H (.entryValue khc kl kc) m m {}
end
structure Context (ts : Toks) (H : Handles) (ps : ParseState) (i : Nat) : Prop extends Inv ts ps i where
  ctx : ps.tagHandles = H
  off : ps.trackPositions = false
  clean : ps.nodePositions = #[]

lemma Context.same {ts H ps i} (h : Context ts H ps i) {ps' : ParseState} (ht : ps'.tokens = ps.tokens)
    (hp : ps'.pos = ps.pos) (ha : ps'.declaredAnchors = ps.declaredAnchors)
    (hg : ps'.tagHandles = ps.tagHandles)
    (htp : ps'.trackPositions = ps.trackPositions) (hnp : ps'.nodePositions = ps.nodePositions) : Context ts H ps' i :=
  ⟨h.toInv.same ht hp ha hg, hg.trans h.ctx, htp.trans h.off, hnp.trans h.clean⟩

lemma Context.step {ts H ps i} (h : Context ts H ps i) {t : YamlToken}
    (ht : tok ts i = some t) (hc : contentTok t = true) : Context ts H ps.advance (i+1) :=
  ⟨h.toInv.step ht hc, h.ctx, h.off,h.clean⟩

lemma Context.finalize {ts H ps i} (h : Context ts H ps i) (v : YamlValue)
    (p : NodeProperties) (pos : YamlPos) :
    Context ts H (applyNodeFinalization v ps p pos).2 i :=
  by
    refine ⟨h.toInv.finalize v p pos, (applyNodeFinalization_tagHandles ..).trans h.ctx,?_,?_⟩ <;>
      cases he : p.anchor <;> simp [applyNodeFinalization,he,ParseState.addAnchor,h.off,h.clean]

lemma properties {ts : Toks} {ps : ParseState} {i j : Nat} (hS : PerTokenOk ts)
    {H : Handles} {a : NodeProperties} (hp : Mark ts H i j a) (hsync : Context ts H ps i) :
    ∃ ps', parseNodeProperties ps = .ok (a,ps') ∧ Context ts H ps' j := by
  obtain ⟨hinv,rfl,off,clean⟩ := hsync
  have hp2 : ps.advance.pos = i + 1 := by simp [ParseState.advance, hinv.pos]
  have hp3 : ps.advance.advance.pos = i + 2 := by simp [ParseState.advance, hinv.pos]
  have hpk2 : ps.advance.peek? = tok ts (i + 1) := by
    rw [peek_tok (ps := ps.advance) hinv.tokens, hp2]
  cases hp with
  | props_none hn =>
    refine ⟨ps, parseNodeProperties_skip ps ?_, hinv, rfl, off, clean⟩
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
      refine ⟨_, rfl, ?_, rfl, off, clean⟩
      exact hinv.declare n hinv.tokens (by simp [hp2]) (tok_some_lt hn) rfl rfl (envAt_succ_anchor hn)
    | some t =>
      cases t <;> simp [isProp, ho] at hnext <;> simp only [] <;>
        exact ⟨_, rfl, hinv.declare n hinv.tokens (by simp [hp2]) (tok_some_lt hn) rfl rfl (envAt_succ_anchor hn), rfl, off, clean⟩
  | props_tag hn hnext =>
    rename_i hd sfx
    have hg := tag_guard (tag_ok hS hn) hinv.tags
    unfold parseNodeProperties
    dsimp only []
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',
               Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
               show List.range' 0 2 1 = [0, 1] from by decide,
               List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    rw [hinv.peek, hn]
    have hinv' : Inv ts ps.advance (i + 1) :=
      hinv.advance (tok_some_lt hn) (envAt_succ_content (by simp [hn, isDirective])
        (by simp [hn]) (by simp [hn]) (by simp [hn, isAnchor]))
    by_cases hc : (hd != "" && hd != "!" && hd != "!!") = true
    · simp only [hc, hg hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpk2]
      cases ho : tok ts (i + 1) with
      | none => simp only []; exact ⟨_, rfl, hinv', rfl, off, clean⟩
      | some t =>
        cases t <;> simp [isProp, ho] at hnext <;> simp only [] <;> exact ⟨_, rfl, hinv', rfl, off, clean⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, hpk2]
      cases ho : tok ts (i + 1) with
      | none => simp only []; exact ⟨_, rfl, hinv', rfl, off, clean⟩
      | some t =>
        cases t <;> simp [isProp, ho] at hnext <;> simp only [] <;> exact ⟨_, rfl, hinv', rfl, off, clean⟩
  | props_anchorTag hn ht =>
    rename_i n hd sfx
    have hall : TagHandleAllowed (envAt ts i) hd := by
      have := tag_ok hS ht
      rwa [envAt_succ_anchor hn] at this
    have hg := tag_guard hall hinv.tags
    have hinv2 : Inv ts (ps.advance.advance.declareAnchor n) (i + 2) :=
      hinv.declare n hinv.tokens (by simp [hp3]) (tok_some_lt ht) rfl rfl
        (by rw [envAt_succ_content (p := i + 1) (by simp [ht, isDirective]) (by simp [ht])
              (by simp [ht]) (by simp [ht, isAnchor]), envAt_succ_anchor hn])
    unfold parseNodeProperties
    dsimp only []
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',
               Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
               show List.range' 0 2 1 = [0, 1] from by decide,
               List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    rw [hinv.peek, hn]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2, ht]
    by_cases hc : (hd != "" && hd != "!" && hd != "!!") = true
    · simp only [hc, show ps.advance.tagHandles = ps.tagHandles from rfl, hg hc, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hinv2, rfl, off, clean⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hinv2, rfl, off, clean⟩
  | props_tagAnchor ht hn =>
    rename_i hd sfx n
    have hg := tag_guard (tag_ok hS ht) hinv.tags
    have he1 : envAt ts (i + 1) = envAt ts i :=
      envAt_succ_content (by simp [ht, isDirective]) (by simp [ht]) (by simp [ht]) (by simp [ht, isAnchor])
    have hinv2 : Inv ts (ps.advance.advance.declareAnchor n) (i + 2) :=
      hinv.declare n hinv.tokens (by simp [hp3]) (tok_some_lt hn) rfl rfl
        (by rw [envAt_succ_anchor hn, he1])
    unfold parseNodeProperties
    dsimp only []
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',
               Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
               show List.range' 0 2 1 = [0, 1] from by decide,
               List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    rw [hinv.peek, ht]
    by_cases hc : (hd != "" && hd != "!" && hd != "!!") = true
    · simp only [hc, hg hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpk2, hn,
        Option.isSome_none]
      exact ⟨_, rfl, hinv2, rfl, off, clean⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, hpk2, hn, Option.isSome_none]
      exact ⟨_, rfl, hinv2, rfl, off, clean⟩

def Correct (ts : Toks) (H : Handles) (a : Attr) : Sym → Nat → Nat → Prop
  | .node, i, j => ∀ ps fuel, Context ts H ps i → fuelReq .node (j-i) ≤ fuel →
      ∃ q, parseNode ps fuel = .ok (a.val {},q) ∧ Context ts H q j
  | .content se, i, j => ∀ ps fuel props, Context ts H ps i → fuelReq (.content se) (j-i) ≤ fuel →
      ∃ q, parseNodeContent ps fuel props se = .ok (a.val props,q) ∧ Context ts H q j
  | .flowSeq, i, j => ∀ ps fuel, Context ts H ps i → fuelReq .flowSeq (j-i) ≤ fuel →
      ∃ q, parseFlowSequence ps fuel = .ok (a.val {},q) ∧ Context ts H q j
  | .flowSeqItems first, i, j => ∀ ps fuel items, Context ts H ps i →
      fuelReq (.flowSeqItems first) (j-i) ≤ fuel → (first = true ↔ items.size = 0) →
      ∃ q, parseFlowSequenceLoop ps fuel items = .ok (a.items items,q) ∧ Context ts H q j
  | .flowMap, i, j => ∀ ps fuel, Context ts H ps i → fuelReq .flowMap (j-i) ≤ fuel →
      ∃ q, parseFlowMapping ps fuel = .ok (a.val {},q) ∧ Context ts H q j
  | .flowMapEntries first, i, j => ∀ ps fuel pairs, Context ts H ps i →
      fuelReq (.flowMapEntries first) (j-i) ≤ fuel → (first = true ↔ pairs.size = 0) →
      ∃ q, parseFlowMappingLoop ps fuel pairs = .ok (a.pairs pairs,q) ∧ Context ts H q j
  | .flowMapValue, i, j => ∀ ps fuel path kc, Context ts H ps i → fuelReq .flowMapValue (j-i) ≤ fuel →
      ∃ q, parseFlowMappingValue ps fuel path kc = .ok (a.val {},q) ∧ Context ts H q j
  | .singlePair, i, j => ∀ ps fuel, Context ts H ps i → fuelReq .singlePair (j-i) ≤ fuel →
      ∃ q, parseSinglePairMapping ps fuel = .ok (a.val {},q) ∧ Context ts H q j
  | .blockSeq, i, j => ∀ ps fuel, Context ts H ps i → fuelReq .blockSeq (j-i) ≤ fuel →
      ∃ q, parseBlockSequence ps fuel = .ok (a.val {},q) ∧ Context ts H q j
  | .seqEntries, i, j => ∀ ps fuel items, Context ts H ps i → fuelReq .seqEntries (j-i) ≤ fuel →
      (∃ q, parseBlockSequenceLoop ps fuel items = .ok (a.items items,q) ∧ Context ts H q j) ∧
      (∃ q, parseImplicitBlockSequenceLoop ps fuel items = .ok (a.items items,q) ∧ Context ts H q j)
  | .blockMap, i, j => ∀ ps fuel, Context ts H ps i → fuelReq .blockMap (j-i) ≤ fuel →
      ∃ q, parseBlockMapping ps fuel = .ok (a.val {},q) ∧ Context ts H q j
  | .mapEntries, i, j => ∀ ps fuel pairs, Context ts H ps i → fuelReq .mapEntries (j-i) ≤ fuel →
      ∃ q, parseBlockMappingLoop ps fuel pairs = .ok (a.pairs pairs,q) ∧ Context ts H q j
  | .keyEntry, i, j => ∀ ps fuel idx, Context ts H ps i → fuelReq .keyEntry (j-i) ≤ fuel →
      ∃ q, handleBlockMappingKeyEntry ps fuel idx = .ok (a.key,a.val {},q) ∧ Context ts H q j
  | .entryValue khc kl kc, i, j => ∀ ps fuel, Context ts H ps i →
      fuelReq (.entryValue khc kl kc) (j-i) ≤ fuel →
      ∃ q, parseBlockMappingEntryValue ps fuel khc kl kc = .ok (a.val {},q) ∧ Context ts H q j
  | _,_,_ => False

lemma mark_le {ts H i j a} (h : Mark ts H i j a) : i ≤ j := by cases h <;> omega

lemma decor (v : YamlValue) (a : NodeProperties) :
    applyNodeProps v a = decorate v a := by
  cases v with
  | sequence _ _ t n => cases t <;> cases n <;> rfl
  | mapping _ _ t n => cases t <;> cases n <;> rfl
  | _ => rfl

set_option maxHeartbeats 6500000 in
lemma sound {ts : Toks} {H : Handles} (hS : PerTokenOk ts) {s : Sym} {i j : Nat} {a : Attr}
    (h : Yields ts H s i j a) : Correct ts H a s i j := by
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
    simp only [hinv'.off, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, hinv'⟩
  | @node i m j a c hp hl hc _ ihc =>
    intro ps fuel hinv hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    obtain ⟨ps1, hprops, hinv1⟩ := properties hS hp hinv
    have hdup : a.hadDuplicateAnchor = false := by cases hp <;> rfl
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
      | props_tag h' _ => simp [ha] at h'
      | props_anchorTag h' _ => simp [ha] at h'
      | props_tagAnchor h' _ => simp [ha] at h'

    · rw [hprops]
      simp only []
      rw [hinv.pos, validate_ok hinv1.toInv hl (props := a) hdup]
      simp only []
      obtain ⟨ps2, hcont, hinv2⟩ := ihc ps1 f a hinv1 (by simp [fuelReq] at hf ⊢; omega)
      rw [← isSeqEntry_eq hinv.toInv] at hcont
      erw [hcont]
      refine ⟨_, ?_, hinv2.finalize (c.val a) a (ps.peekPos?.getD {offset := 0, line := 0, col := 0})⟩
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
      rfl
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
  | @flowSeqItems_node first i0 q0 m0 j0 a b hne hsep hnk hnend hn hr _ _ ihn ihr =>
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
             (hinv.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           exact ihr { ps2 with currentPath := ps.currentPath } f (items.push (a.val {}))
             (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega) (by simp))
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
             ((hinv.step hfe rfl).same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           exact ihr { ps2 with currentPath := ps.advance.currentPath } f (items.push (a.val {}))
             (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega) (by simp))

  | content_flowMap hb _ ih =>
    intro ps fuel props hinv hf
    unfold parseNodeContent
    rw [hinv.peek]
    cases hb with
    | flowMap hs _ _ =>
      rw [hs]
      exact ih ps fuel hinv (by simpa [fuelReq] using hf)
  | content_empty he =>
    intro ps fuel props hinv _
    unfold parseNodeContent
    rw [hinv.peek]
    cases ho : tok ts _ with
    | none => exact ⟨_, rfl, hinv⟩
    | some t => cases t <;> simp [emptyFollower, ho] at he <;> exact ⟨_, rfl, hinv⟩
  | flowMap hs hit hend _ ih =>
    intro ps fuel hinv hf
    have hle := tg_le hit
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseFlowMapping
    simp only [bind, Except.bind]
    obtain ⟨ps', hloop, hinv'⟩ := ih ps.advance f #[] (hinv.step hs rfl)
      (by simp [fuelReq] at hf ⊢; omega) (by simp)
    rw [hloop]
    simp only []
    rw [hinv'.peek, hend]
    exact ⟨_, rfl, hinv'.step hend rfl⟩
  | flowMapEntries_end he =>
    intro ps fuel pairs hinv _ _
    cases fuel with
    | zero => exact ⟨ps, by unfold parseFlowMappingLoop; rfl, hinv⟩
    | succ f =>
      refine ⟨ps, ?_, hinv⟩
      unfold parseFlowMappingLoop
      rw [hinv.peek, he]
      rfl
  | flowMapEntries_trailing hfe he =>
    intro ps fuel pairs hinv hf hfirst
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    have hsz : pairs.size > 0 := by
      have := hfirst.2; by_cases h0 : pairs.size = 0
      · exact absurd (this h0) Bool.false_ne_true
      · omega
    unfold parseFlowMappingLoop
    rw [hinv.peek, hfe]
    simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    rw [hinv.peek_advance, he]
    exact ⟨_, rfl, hinv.step hfe rfl⟩
  | @flowMapValue_value r0 r0' j0 a hr' hv hn hz _ ih =>
    intro ps fuel path kc hinv hf
    have hle := tg_le hn
    unfold parseFlowMappingValue
    simp only [bind, Except.bind]
    have hinv0 : Context ts H ({ ps with currentPath := path.push (.key kc) } : ParseState) r0 :=
      hinv.same rfl rfl rfl rfl rfl rfl
    -- after the optional `?`, we sit at r0'
    have step1 : ∃ (b : Bool) (ps1 : ParseState), ({ ps with currentPath := path.push (.key kc) }
        : ParseState).tryConsume .key = (b, ps1) ∧ Context ts H ps1 r0' := by
      rcases hr' with ⟨hk, hq⟩ | ⟨hk, hq⟩
      · subst hq; exact ⟨_, _, tryConsume_hit hinv0.toInv hk rfl, hinv0.step hk rfl⟩
      · subst hq; exact ⟨_, _, tryConsume_key_miss hinv0.toInv hk, hinv0⟩
    obtain ⟨b, ps1, h1, hinv1⟩ := step1
    rw [h1]
    simp only []
    rw [tryConsume_hit hinv1.toInv hv rfl]
    simp only [↓reduceIte]
    have hinv2 := hinv1.step hv rfl
    rw [hinv2.peek]
    rcases ho : tok ts (r0' + 1) with _ | t <;> (try cases t)
    all_goals first
      | (have hj := node_empty_of hn (by rw [ho]; rfl)
         have he := hz hj
         subst hj
         rw [he]
         exact ⟨_, rfl, hinv2.same rfl rfl rfl rfl rfl rfl⟩)
      | (obtain ⟨ps3, hnode, hinv3⟩ := ih ps1.advance fuel hinv2 (by simp [fuelReq] at hf ⊢; omega)
         simp only [hnode]
         exact ⟨_, rfl, hinv3.same rfl rfl rfl rfl rfl rfl⟩)
  | flowMapValue_none hr' hnv =>
    rename_i r0 r0'
    intro ps fuel path kc hinv _
    unfold parseFlowMappingValue
    simp only [bind, Except.bind]
    have hinv0 : Context ts H ({ ps with currentPath := path.push (.key kc) } : ParseState) r0 :=
      hinv.same rfl rfl rfl rfl rfl rfl
    have step1 : ∃ (b : Bool) (ps1 : ParseState), ({ ps with currentPath := path.push (.key kc) }
        : ParseState).tryConsume .key = (b, ps1) ∧ Context ts H ps1 r0' := by
      rcases hr' with ⟨hk, hq⟩ | ⟨hk, hq⟩
      · subst hq; exact ⟨_, _, tryConsume_hit hinv0.toInv hk rfl, hinv0.step hk rfl⟩
      · subst hq; exact ⟨_, _, tryConsume_key_miss hinv0.toInv hk, hinv0⟩
    obtain ⟨b, ps1, h1, hinv1⟩ := step1
    rw [h1]
    simp only []
    rw [tryConsume_value_miss hinv1.toInv hnv]
    exact ⟨_, rfl, hinv1.same rfl rfl rfl rfl rfl rfl⟩
  | @flowMapEntries_explicit first i0 q0 r0 m0 j0 a b c hne hsep hk hn hv hr hz _ _ _ ihn ihv ihr =>
    intro ps fuel pairs hinv hf hfirst
    have hle1 := tg_le hn
    have hle2 := tg_le hv
    have hle3 := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseFlowMappingLoop
    rw [hinv.peek]
    split
    · rename_i h; exact absurd h hne
    rcases hsep with ⟨hfirst', rfl⟩ | ⟨hfirst', hfe, rfl⟩
    · subst hfirst'
      have hsz : ¬ pairs.size > 0 := by have := hfirst.1 rfl; omega
      simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [hinv.peek, hk]
      simp only
      unfold parseExplicitKey
      rw [(hinv.step hk rfl).peek]
      rcases ho : tok ts (q0 + 1) with _ | t <;> (try cases t)
      all_goals first
        | (have hr := node_empty_of hn (by rw [ho]; rfl)
           have he := hz hr
           subst hr
           simp only []
           obtain ⟨ps3, hval, hinv3⟩ := ihv ps.advance f ps.advance.currentPath (keyName emptyNode pairs.size) (hinv.step hk rfl)
             (by simp [fuelReq] at hf ⊢; omega)
           erw [hval]
           change ∃ q, _ = Except.ok (c.pairs (pairs.push (a.val {},b.val {})),q) ∧ _
           rw [he]
           exact ihr ps3 f (pairs.push (emptyNode, b.val {})) hinv3 (by simp [fuelReq] at hf ⊢; omega) (by simp))
        | (obtain ⟨ps2, hnode, hinv2⟩ := ihn ps.advance f (hinv.step hk rfl) (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           obtain ⟨ps3, hval, hinv3⟩ := ihv ps2 f ps2.currentPath (keyName (a.val {}) pairs.size) hinv2
             (by simp [fuelReq] at hf ⊢; omega)
           erw [hval]
           exact ihr ps3 f (pairs.push (a.val {}, b.val {})) hinv3 (by simp [fuelReq] at hf ⊢; omega) (by simp))
    · subst hfirst'
      have hsz : pairs.size > 0 := by
        by_cases h0 : pairs.size = 0
        · exact absurd (hfirst.2 h0) Bool.false_ne_true
        · omega
      simp only [hsz, ↓reduceIte, hfe, bind, Except.bind, pure, Except.pure]
      rw [hinv.peek_advance, hk]
      simp only
      unfold parseExplicitKey
      rw [((hinv.step hfe rfl).step hk rfl).peek]
      rcases ho : tok ts ((i0 + 1) + 1) with _ | t <;> (try cases t)
      all_goals first
        | (have hr := node_empty_of hn (by rw [ho]; rfl)
           have he := hz hr
           subst hr
           simp only []
           obtain ⟨ps3, hval, hinv3⟩ := ihv ps.advance.advance f ps.advance.advance.currentPath (keyName emptyNode pairs.size) ((hinv.step hfe rfl).step hk rfl)
             (by simp [fuelReq] at hf ⊢; omega)
           erw [hval]
           change ∃ q, _ = Except.ok (c.pairs (pairs.push (a.val {},b.val {})),q) ∧ _
           rw [he]
           exact ihr ps3 f (pairs.push (emptyNode, b.val {})) hinv3 (by simp [fuelReq] at hf ⊢; omega) (by simp))
        | (obtain ⟨ps2, hnode, hinv2⟩ := ihn ps.advance.advance f ((hinv.step hfe rfl).step hk rfl) (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           obtain ⟨ps3, hval, hinv3⟩ := ihv ps2 f ps2.currentPath (keyName (a.val {}) pairs.size) hinv2
             (by simp [fuelReq] at hf ⊢; omega)
           erw [hval]
           exact ihr ps3 f (pairs.push (a.val {}, b.val {})) hinv3 (by simp [fuelReq] at hf ⊢; omega) (by simp))
  | @flowMapEntries_implicit first i0 q0 r0 m0 j0 a b c hne hsep hnk hnend hn hv hr _ _ _ ihn ihv ihr =>
    intro ps fuel pairs hinv hf hfirst
    have hle1 := tg_le hn
    have hle2 := tg_le hv
    have hle3 := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseFlowMappingLoop
    rw [hinv.peek]
    split
    · rename_i h; exact absurd h hne
    rcases hsep with ⟨hfirst', rfl⟩ | ⟨hfirst', hfe, rfl⟩
    · subst hfirst'
      have hsz : ¬ pairs.size > 0 := by have := hfirst.1 rfl; omega
      simp only [hsz, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rw [hinv.peek]
      simp only
      rcases ho : tok ts q0 with _ | t <;> (try cases t)
      all_goals first
        | exact absurd ho hnend
        | exact absurd ho hnk
        | (obtain ⟨ps2, hnode, hinv2⟩ := ihn ps f hinv (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           obtain ⟨ps3, hval, hinv3⟩ := ihv ps2 f ps2.currentPath (keyName (a.val {}) pairs.size) hinv2
             (by simp [fuelReq] at hf ⊢; omega)
           erw [hval]
           exact ihr ps3 f (pairs.push (a.val {}, b.val {})) hinv3 (by simp [fuelReq] at hf ⊢; omega) (by simp))
    · subst hfirst'
      have hsz : pairs.size > 0 := by
        by_cases h0 : pairs.size = 0
        · exact absurd (hfirst.2 h0) Bool.false_ne_true
        · omega
      simp only [hsz, ↓reduceIte, hfe, bind, Except.bind, pure, Except.pure]
      rw [hinv.peek_advance]
      simp only
      rcases ho : tok ts (i0 + 1) with _ | t <;> (try cases t)
      all_goals first
        | exact absurd ho hnend
        | exact absurd ho hnk
        | (obtain ⟨ps2, hnode, hinv2⟩ := ihn ps.advance f (hinv.step hfe rfl) (by simp [fuelReq] at hf ⊢; omega)
           simp only [hnode]
           obtain ⟨ps3, hval, hinv3⟩ := ihv ps2 f ps2.currentPath (keyName (a.val {}) pairs.size) hinv2
             (by simp [fuelReq] at hf ⊢; omega)
           erw [hval]
           exact ihr ps3 f (pairs.push (a.val {}, b.val {})) hinv3 (by simp [fuelReq] at hf ⊢; omega) (by simp))

  | @flowSeqItems_pair first i0 q0 m0 j0 a b hne hsep hk hsp hr _ _ ihsp ihr =>
    intro ps fuel items hinv hf hfirst
    have hle1 := tg_le hsp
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
      rw [hinv.peek, hk]
      simp only
      obtain ⟨ps2, hsp, hinv2⟩ := ihsp
        { ps with currentPath := (ps.currentPath.push (.index items.size)) } f
        (hinv.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
      simp only [hsp]
      exact ihr { ps2 with currentPath := ps.currentPath } f (items.push (a.val {}))
        (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega) (by simp)
    · subst hfirst'
      have hsz : items.size > 0 := by
        by_cases h0 : items.size = 0
        · exact absurd (hfirst.2 h0) Bool.false_ne_true
        · omega
      simp only [hsz, ↓reduceIte, hfe, bind, Except.bind, pure, Except.pure]
      rw [hinv.peek_advance, hk]
      simp only
      obtain ⟨ps2, hsp, hinv2⟩ := ihsp
        { ps.advance with currentPath := (ps.advance.currentPath.push (.index items.size)) } f
        ((hinv.step hfe rfl).same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
      simp only [hsp]
      exact ihr { ps2 with currentPath := ps.advance.currentPath } f (items.push (a.val {}))
        (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega) (by simp)
  | @singlePair_value i0 r0 j0 a b hk hn hv hn2 hz hw _ _ ihn ihv =>
    intro ps fuel hinv hf
    have hle1 := tg_le hn
    have hle2 := tg_le hn2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    have hinv1 := hinv.step hk rfl
    unfold parseSinglePairMapping
    simp only []
    rw [hinv1.peek]
    rcases ho : tok ts (i0 + 1) with _ | t <;> (try cases t)
    all_goals first
      | (have hr := node_empty_of hn (by rw [ho]; rfl)
         have hz' := hz hr
         subst hr
         simp only [bind, Except.bind,hz']
         have hinv2' : Context ts H ({ ps.advance with currentPath := ps.advance.currentPath.push (.key (keyPathSegment emptyNode)) }
           : ParseState) _ := hinv1.same rfl rfl rfl rfl rfl rfl
         rw [tryConsume_hit hinv2'.toInv hv rfl]
         simp only [↓reduceIte]
         have hinv3 := hinv2'.step hv rfl
         rw [hinv3.peek]
         rcases ho2 : tok ts (i0 + 1 + 1) with _ | t2 <;> (try cases t2)
         all_goals first
           | (have hj := node_empty_of hn2 (by rw [ho2]; rfl)
              have hw' := hw hj
              subst hj
              simp only [hw']
              exact ⟨_, rfl, hinv3.same rfl rfl rfl rfl rfl rfl⟩)
           | (obtain ⟨ps4, hnode2, hinv4⟩ := ihv _ f hinv3 (by simp [fuelReq] at hf ⊢; omega)
              simp only [hnode2]
              exact ⟨_, rfl, hinv4.same rfl rfl rfl rfl rfl rfl⟩))
      | (have hr := node_empty_of hn (by rw [ho]; rfl)
         subst hr
         exact absurd (ho.symm.trans hv) nofun)
      | (obtain ⟨ps2, hnode, hinv2⟩ := ihn ps.advance f hinv1 (by simp [fuelReq] at hf ⊢; omega)
         simp only [bind, Except.bind, hnode]
         have hinv2' : Context ts H ({ ps2 with currentPath := ps2.currentPath.push (.key (keyPathSegment (a.val {}))) }
           : ParseState) _ := hinv2.same rfl rfl rfl rfl rfl rfl
         rw [tryConsume_hit hinv2'.toInv hv rfl]
         simp only [↓reduceIte]
         have hinv3 := hinv2'.step hv rfl
         rw [hinv3.peek]
         rcases ho2 : tok ts (r0 + 1) with _ | t2 <;> (try cases t2)
         all_goals first
           | (have hj := node_empty_of hn2 (by rw [ho2]; rfl)
              have hw' := hw hj
              subst hj
              simp only [hw']
              exact ⟨_, rfl, hinv3.same rfl rfl rfl rfl rfl rfl⟩)
           | (obtain ⟨ps4, hnode2, hinv4⟩ := ihv _ f hinv3 (by simp [fuelReq] at hf ⊢; omega)
              simp only [hnode2]
              exact ⟨_, rfl, hinv4.same rfl rfl rfl rfl rfl rfl⟩))
  | @singlePair_noValue i0 r0 a hk hn hnv hz _ ihn =>
    intro ps fuel hinv hf
    have hle1 := tg_le hn
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    have hinv1 := hinv.step hk rfl
    unfold parseSinglePairMapping
    simp only []
    rw [hinv1.peek]
    rcases ho : tok ts (i0 + 1) with _ | t <;> (try cases t)
    all_goals first
      | (have hr := node_empty_of hn (by rw [ho]; rfl)
         have hz' := hz hr
         subst hr
         simp only [bind, Except.bind,hz']
         have hinv2' : Context ts H ({ ps.advance with currentPath := ps.advance.currentPath.push (.key (keyPathSegment emptyNode)) }
           : ParseState) _ := hinv1.same rfl rfl rfl rfl rfl rfl
         rw [tryConsume_value_miss hinv2'.toInv hnv]
         exact ⟨_, rfl, hinv2'.same rfl rfl rfl rfl rfl rfl⟩)
      | (obtain ⟨ps2, hnode, hinv2⟩ := ihn ps.advance f hinv1 (by simp [fuelReq] at hf ⊢; omega)
         simp only [bind, Except.bind, hnode]
         have hinv2' : Context ts H ({ ps2 with currentPath := ps2.currentPath.push (.key (keyPathSegment (a.val {}))) }
           : ParseState) _ := hinv2.same rfl rfl rfl rfl rfl rfl
         rw [tryConsume_value_miss hinv2'.toInv hnv]
         exact ⟨_, rfl, hinv2'.same rfl rfl rfl rfl rfl rfl⟩)

  | content_blockSeq hb _ ih =>
    intro ps fuel props hinv hf
    unfold parseNodeContent
    rw [hinv.peek]
    cases hb with
    | blockSeq hs _ _ =>
      rw [hs]
      exact ih ps fuel hinv (by simpa [fuelReq] using hf)
  | content_seqEntryEmpty hb =>
    intro ps fuel props hinv _
    unfold parseNodeContent
    rw [hinv.peek, hb]
    exact ⟨_, rfl, hinv⟩
  | content_implicitSeq hb hent _ ih =>
    intro ps fuel props hinv hf
    have hlt := seqEntries_lt hent hb
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseNodeContent
    rw [hinv.peek, hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold parseImplicitBlockSequence
    simp only [bind, Except.bind]
    obtain ⟨_, ps', hloop, hinv'⟩ := ih ps f #[] hinv (by simp [fuelReq] at hf ⊢; omega)
    rw [hloop]
    exact ⟨_, rfl, hinv'⟩
  | blockSeq hs hent hend _ ih =>
    intro ps fuel hinv hf
    have hle := tg_le hent
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseBlockSequence
    simp only [bind, Except.bind]
    obtain ⟨⟨ps', hloop, hinv'⟩, _⟩ :=
      ih ps.advance f #[] (hinv.step hs rfl) (by simp [fuelReq] at hf ⊢; omega)
    rw [hloop]
    simp only []
    rw [hinv'.peek, hend]
    exact ⟨_, rfl, hinv'.step hend rfl⟩
  | seqEntries_nil hne =>
    intro ps fuel items hinv _
    cases fuel with
    | zero =>
      exact ⟨⟨ps, by unfold parseBlockSequenceLoop; rfl, hinv⟩,
        ⟨ps, by unfold parseImplicitBlockSequenceLoop; rfl, hinv⟩⟩
    | succ f =>
      refine ⟨⟨ps, ?_, hinv⟩, ⟨ps, ?_, hinv⟩⟩
      · unfold parseBlockSequenceLoop
        rw [hinv.peek]
        split
        · exact absurd ‹_› hne
        · rfl
      · unfold parseImplicitBlockSequenceLoop
        rw [hinv.peek]
        split
        · exact absurd ‹_› hne
        · rfl
  | @seqEntries_cons i m j a b hb hn hr hz _ _ ihn ihr =>
    intro ps fuel items hinv hf
    have hle1 := tg_le hn
    have hle2 := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    have hinv1 := hinv.step hb rfl
    constructor
    · unfold parseBlockSequenceLoop
      rw [hinv.peek, hb]
      simp only [bind, Except.bind]
      rw [hinv.peek_advance]
      split
      all_goals first
        | (have hm := node_after_entry_empty hb hn (by rename_i hnext; simp [hnext, startsNode])
           have he := hz hm
           subst hm
           simp only [he]
           exact (ihr ps.advance f _ hinv1 (by simp [fuelReq] at hf ⊢; omega)).1)
        | (obtain ⟨ps2, hnode, hinv2⟩ :=
             ihn { ps.advance with currentPath := ps.advance.currentPath.push (.index items.size) } f
               (hinv1.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
           rw [hnode]
           exact (ihr { ps2 with currentPath := ps.advance.currentPath } f _
             (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)).1)
    · unfold parseImplicitBlockSequenceLoop
      rw [hinv.peek, hb]
      simp only [bind, Except.bind]
      rw [hinv.peek_advance]
      split
      all_goals first
        | (have hm := node_after_entry_empty hb hn (by rename_i hnext; simp [hnext, startsNode])
           have he := hz hm
           subst hm
           simp only [he]
           exact (ihr ps.advance f _ hinv1 (by simp [fuelReq] at hf ⊢; omega)).2)
        | (obtain ⟨ps2, hnode, hinv2⟩ :=
             ihn { ps.advance with currentPath := ps.advance.currentPath.push (.index items.size) } f
               (hinv1.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
           rw [hnode]
           exact (ihr { ps2 with currentPath := ps.advance.currentPath } f _
             (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)).2)


  | content_blockMap hb _ ih =>
    intro ps fuel props hinv hf
    unfold parseNodeContent
    rw [hinv.peek]
    cases hb with
    | blockMap hs _ _ =>
      rw [hs]
      exact ih ps fuel hinv (by simpa [fuelReq] using hf)
  | blockMap hs hent hend _ ih =>
    intro ps fuel hinv hf
    have hle := tg_le hent
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseBlockMapping
    simp only [bind, Except.bind]
    obtain ⟨ps', hloop, hinv'⟩ :=
      ih ps.advance f #[] (hinv.step hs rfl) (by simp [fuelReq] at hf ⊢; omega)
    rw [hloop]
    simp only []
    rw [hinv'.peek, hend]
    exact ⟨_, rfl, hinv'.step hend rfl⟩
  | mapEntries_nil hk hv =>
    intro ps fuel pairs hinv _
    cases fuel with
    | zero => exact ⟨ps, by unfold parseBlockMappingLoop; rfl, hinv⟩
    | succ f =>
      refine ⟨ps, ?_, hinv⟩
      unfold parseBlockMappingLoop
      rw [hinv.peek]
      split
      · exact absurd ‹_› hk
      · exact absurd ‹_› hv
      · rfl
  | mapEntries_key hk hke hr _ _ ihk ihr =>
    intro ps fuel pairs hinv hf
    have hlt := keyEntry_lt hke
    have hle := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    unfold parseBlockMappingLoop
    rw [hinv.peek, hk]
    simp only [bind, Except.bind]
    obtain ⟨ps2, hent, hinv2⟩ := ihk ps f pairs.size hinv (by simp [fuelReq] at hf ⊢; omega)
    rw [hent]
    exact ihr ps2 f _ hinv2 (by simp [fuelReq] at hf ⊢; omega)
  | @mapEntries_value i0 m0 j0 a b hv hn hr hz _ _ ihn ihr =>
    intro ps fuel pairs hinv hf
    have hle1 := tg_le hn
    have hle2 := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [fuelReq] at hf; omega⟩
    have hinv1 := hinv.step hv rfl
    unfold parseBlockMappingLoop
    rw [hinv.peek, hv]
    simp only [bind, Except.bind]
    unfold handleBlockMappingValueEntry
    simp only [bind, Except.bind]
    have hpk : ({ ps.advance with currentPath := ps.advance.currentPath.push (.key s!"{pairs.size}") }
        : ParseState).peek? = tok ts (i0 + 1) := by
      rw [show ({ ps.advance with currentPath := ps.advance.currentPath.push (.key s!"{pairs.size}") }
        : ParseState).peek? = ps.advance.peek? from rfl, hinv.peek_advance]
    erw [hpk]
    rcases ho : tok ts (i0 + 1) with _ | t <;> (try cases t)
    all_goals first
      | (have hm := node_empty_of hn (by first | simp [ho, startsNode] | (rw [ho]; rfl))
         have hz' := hz hm
         subst hm
         simp only [hz']
         exact ihr { ps.advance with currentPath := ps.advance.currentPath } f
           (pairs.push (emptyNode, emptyNode)) (hinv1.same rfl rfl rfl rfl rfl rfl)
           (by simp [fuelReq] at hf ⊢; omega))
      | (obtain ⟨ps2, hnode, hinv2⟩ :=
           ihn { ps.advance with currentPath := ps.advance.currentPath.push (.key s!"{pairs.size}") } f
             (hinv1.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
         obtain ⟨ps', hloop, hinv'⟩ :=
           ihr { ps2 with currentPath := ps.advance.currentPath } f (pairs.push (emptyNode, a.val {}))
             (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
         refine ⟨ps', ?_, hinv'⟩
         simp only [hnode]
         exact hloop)
  | @keyEntry i0 m0 j0 a b hk hn hv hz _ _ ihn ihv =>
    intro ps fuel idx hinv hf
    have hle1 := tg_le hn
    have hle2 := tg_le hv
    have hinv1 := hinv.step hk rfl
    unfold handleBlockMappingKeyEntry
    simp only [bind, Except.bind]
    rw [peekPos_getD hinv.tokens, hinv.pos, hinv.peek_advance]
    rcases ho : tok ts (i0 + 1) with _ | t <;> (try cases t)
    all_goals first
      | (have hm := node_empty_of hn (by rw [ho]; rfl)
         have hz' := hz hm
         subst hm
         simp only [hz']
         obtain ⟨ps3, hval, hinv3⟩ := ihv
           { ps.advance with currentPath := (ps.advance.currentPath.push (.key (keyName emptyNode idx))) } fuel
           (hinv1.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
         simp only [keyHasContentAt, ho] at hval
         simp only [Bool.false_eq_true, ↓reduceIte]
         erw [hval]
         exact ⟨_, rfl, hinv3.same rfl rfl rfl rfl rfl rfl⟩)
      | (simp only [↓reduceIte]
         obtain ⟨ps2, hnode, hinv2⟩ := ihn ps.advance fuel hinv1 (by simp [fuelReq] at hf ⊢; omega)
         simp only [hnode]
         obtain ⟨ps3, hval, hinv3⟩ := ihv
           { ps2 with currentPath := (ps2.currentPath.push (.key (keyName (a.val {}) idx))) } fuel
           (hinv2.same rfl rfl rfl rfl rfl rfl) (by simp [fuelReq] at hf ⊢; omega)
         simp only [keyHasContentAt, ho] at hval
         erw [hval]
         exact ⟨_, rfl, hinv3.same rfl rfl rfl rfl rfl rfl⟩)
  | entryValue_value hv hvp hkl hn hz _ ih =>
    intro ps fuel hinv hf
    have hle := tg_le hn
    have hm := tok_some_lt hv
    have hinv1 := hinv.step hv rfl
    unfold parseBlockMappingEntryValue
    rw [tryConsume_hit hinv.toInv hv rfl]
    simp only [bind, Except.bind, pure, Except.pure, ↓reduceIte]
    erw [valueProps_loop_ok hinv1.toInv hvp hm]
    simp only []
    rw [hinv1.peek]
    split
    all_goals first
      | (have hj := node_empty_of hn (by rename_i hnext; simp [hnext, startsNode])
         have hz' := hz hj
         subst hj
         simp only [hz']
         exact ⟨_, rfl, hinv1⟩)
      | (rename_i hnext
         rw [peekPos_getD hinv1.tokens, hinv1.pos]
         split
         · rename_i hc
           exfalso
           rw [Bool.and_eq_true, beq_iff_eq] at hc
           exact hkl (by simp [hnext, isBlockStart]) hc.1 hc.2
         · exact ih ps.advance fuel hinv1 (by simp [fuelReq] at hf ⊢; omega))
      | exact ih ps.advance fuel hinv1 (by simp [fuelReq] at hf ⊢; omega)
  | entryValue_retro hk hv hn hz _ ih =>
    intro ps fuel hinv hf
    have hle := tg_le hn
    have hinv1 := hinv.step hk rfl
    have hinv2 := hinv1.step hv rfl
    unfold parseBlockMappingEntryValue
    rw [tryConsume_value_miss hinv.toInv (by simp [hk])]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hinv.peek, peekNext_tok hinv.tokens, hinv.pos, hk, hv]
    simp only []
    rw [tryConsume_hit hinv.toInv hk rfl, tryConsume_hit hinv1.toInv hv rfl]
    simp only []
    rw [hinv2.peek]
    split
    all_goals first
      | (have hj := node_empty_of hn (by rename_i hnext; simp [hnext, startsNode])
         have hz' := hz hj
         subst hj
         simp only [hz']
         exact ⟨_, rfl, hinv2⟩)
      | exact ih _ fuel hinv2 (by simp [fuelReq] at hf ⊢; omega)
  | entryValue_none hnv hnkv =>
    intro ps fuel hinv _
    unfold parseBlockMappingEntryValue
    rw [tryConsume_value_miss hinv.toInv hnv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hinv.peek, peekNext_tok hinv.tokens, hinv.pos]
    split
    · exact absurd ⟨‹_›, ‹_›⟩ hnkv
    · exact ⟨_, rfl, hinv⟩

#print axioms sound


lemma zero {ts H i j a} (h : Yields ts H .node i j a) (he : j = i) :
    a.val {} = emptyNode := by
  cases h with
  | node_alias _ => omega
  | node hp _ hc hy =>
    have h1 := mark_le hp
    have h2 := tg_le hc
    cases hp with
    | props_none =>
      generalize isSeqEntryAt ts i = se at hy
      cases hy with
      | content_scalar => omega
      | content_empty => rfl
      | content_seqEntryEmpty => rfl
      | content_implicitSeq hb hs => have := seqEntries_lt hs hb; omega
      | content_flowSeq hg => cases hg with | flowSeq _ hit _ => have := tg_le hit; omega
      | content_flowMap hg => cases hg with | flowMap _ hit _ => have := tg_le hit; omega
      | content_blockSeq hg => cases hg with | blockSeq _ hit _ => have := tg_le hit; omega
      | content_blockMap hg => cases hg with | blockMap _ hit _ => have := tg_le hit; omega
    | _ => omega

def Covered (ts : Toks) (H : Handles) (s : Sym) (i j : Nat) : Prop :=
  match s with
  | .stream _ | .document | .directives => True
  | .props => ∃ a, Mark ts H i j a
  | other => ∃ a, Yields ts H other i j a

lemma covers {ts : Toks} (H : Handles) {s i j} (h : TG ts s i j) : Covered ts H s i j := by
  induction h with
  | stream_end _ => trivial
  | stream_docEnd _ _ => trivial
  | stream_doc _ _ _ _ _ _ _ _ => trivial
  | stream_docTerminated _ _ _ _ _ _ _ => trivial
  | document _ _ _ _ => trivial
  | directives_nil _ => trivial
  | directives_cons _ _ => trivial
  | props_none x0 => exact ⟨_, Mark.props_none x0⟩
  | props_anchor x0 x1 => exact ⟨_, Mark.props_anchor x0 x1⟩
  | props_tag x0 x1 => exact ⟨_, Mark.props_tag x0 x1⟩
  | props_anchorTag x0 x1 => exact ⟨_, Mark.props_anchorTag x0 x1⟩
  | props_tagAnchor x0 x1 => exact ⟨_, Mark.props_tagAnchor x0 x1⟩
  | node_alias ha =>
    exact ⟨_, Yields.node_alias ha⟩
  | node hp hl hc ihp ihc =>
    obtain ⟨_,p⟩ := ihp
    obtain ⟨_,c⟩ := ihc
    exact ⟨_, Yields.node p hl hc c⟩
  | content_scalar hs =>
    exact ⟨_, Yields.content_scalar hs⟩
  | content_blockSeq hb ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.content_blockSeq hb d0⟩
  | content_blockMap hb ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.content_blockMap hb d0⟩
  | content_seqEntryEmpty hb =>
    exact ⟨_, Yields.content_seqEntryEmpty hb⟩
  | content_implicitSeq hb hent ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.content_implicitSeq hb hent d0⟩
  | content_flowSeq hb ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.content_flowSeq hb d0⟩
  | content_flowMap hb ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.content_flowMap hb d0⟩
  | content_empty he =>
    exact ⟨_, Yields.content_empty he⟩
  | blockSeq hs hent hend ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.blockSeq hs hent hend d0⟩
  | seqEntries_nil hne =>
    exact ⟨_, Yields.seqEntries_nil hne⟩
  | seqEntries_cons hb hn hr ihn ihr =>
    obtain ⟨_,d0⟩ := ihn
    obtain ⟨_,d1⟩ := ihr
    exact ⟨_, Yields.seqEntries_cons hb hn hr (zero d0) d0 d1⟩
  | blockMap hs hent hend ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.blockMap hs hent hend d0⟩
  | mapEntries_nil hk hv =>
    exact ⟨_, Yields.mapEntries_nil hk hv⟩
  | mapEntries_key hk hke hr ihk ihr =>
    obtain ⟨_,d0⟩ := ihk
    obtain ⟨_,d1⟩ := ihr
    exact ⟨_, Yields.mapEntries_key hk hke hr d0 d1⟩
  | mapEntries_value hv hn hr ihn ihr =>
    obtain ⟨_,d0⟩ := ihn
    obtain ⟨_,d1⟩ := ihr
    exact ⟨_, Yields.mapEntries_value hv hn hr (zero d0) d0 d1⟩
  | keyEntry hk hn hv ihn ihv =>
    obtain ⟨_,d0⟩ := ihn
    obtain ⟨_,d1⟩ := ihv
    exact ⟨_, Yields.keyEntry hk hn hv (zero d0) d0 d1⟩
  | entryValue_value hv hvp hkl hn ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.entryValue_value hv hvp hkl hn (zero d0) d0⟩
  | entryValue_retro hk hv hn ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.entryValue_retro hk hv hn (zero d0) d0⟩
  | entryValue_none hnv hnkv =>
    exact ⟨_, Yields.entryValue_none hnv hnkv⟩
  | flowSeq hs hit hend ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.flowSeq hs hit hend d0⟩
  | flowSeqItems_end he =>
    exact ⟨_, Yields.flowSeqItems_end he⟩
  | flowSeqItems_trailing hfe he =>
    exact ⟨_, Yields.flowSeqItems_trailing hfe he⟩
  | flowMap hs hit hend ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.flowMap hs hit hend d0⟩
  | flowMapEntries_end he =>
    exact ⟨_, Yields.flowMapEntries_end he⟩
  | flowMapEntries_trailing hfe he =>
    exact ⟨_, Yields.flowMapEntries_trailing hfe he⟩
  | flowMapValue_value hr' hv hn ih =>
    obtain ⟨_,d0⟩ := ih
    exact ⟨_, Yields.flowMapValue_value hr' hv hn (zero d0) d0⟩
  | flowMapValue_none hr' hnv =>
    exact ⟨_, Yields.flowMapValue_none hr' hnv⟩
  | flowSeqItems_pair hne hsep hk hsp hr ihsp ihr =>
    obtain ⟨_,d0⟩ := ihsp
    obtain ⟨_,d1⟩ := ihr
    exact ⟨_, Yields.flowSeqItems_pair hne hsep hk hsp hr d0 d1⟩
  | flowSeqItems_node hne hsep hnk hnend hn hr ihn ihr =>
    obtain ⟨_,d0⟩ := ihn
    obtain ⟨_,d1⟩ := ihr
    exact ⟨_, Yields.flowSeqItems_node hne hsep hnk hnend hn hr d0 d1⟩
  | singlePair_value hk hn hv hn2 ihn ihv =>
    obtain ⟨_,d0⟩ := ihn
    obtain ⟨_,d1⟩ := ihv
    exact ⟨_, Yields.singlePair_value hk hn hv hn2 (zero d0) (zero d1) d0 d1⟩
  | singlePair_noValue hk hn hnv ihn =>
    obtain ⟨_,d0⟩ := ihn
    exact ⟨_, Yields.singlePair_noValue hk hn hnv (zero d0) d0⟩
  | flowMapEntries_explicit hne hsep hk hn hv hr ihn ihv ihr =>
    obtain ⟨_,d0⟩ := ihn
    obtain ⟨_,d1⟩ := ihv
    obtain ⟨_,d2⟩ := ihr
    exact ⟨_, Yields.flowMapEntries_explicit hne hsep hk hn hv hr (zero d0) d0 d1 d2⟩
  | flowMapEntries_implicit hne hsep hnk hnend hn hv hr ihn ihv ihr =>
    obtain ⟨_,d0⟩ := ihn
    obtain ⟨_,d1⟩ := ihv
    obtain ⟨_,d2⟩ := ihr
    exact ⟨_, Yields.flowMapEntries_implicit hne hsep hnk hnend hn hv hr d0 d1 d2⟩

public lemma node_total {ts : Toks} (H : Handles) {i m} (h : TG ts .node i m) :
    ∃ a, Yields ts H .node i m a := covers H h
#print axioms node_total

@[expose] public def Plain (d : YamlDocument) : Prop := d.comments = #[] ∧ d.nodePositions = #[]

def Prepared (ts : Toks) (D : Meaning) : Prop :=
  ∀ i m (p q : ParseState) d, TG ts .document i m → p.tokens = ts → p.pos = i →
    BoundaryState ts p → p.trackPositions = false → 0 < i → DocPre ts i → m ≤ ts.size →
    parseDocument p = .ok (d,q) → q.pos = m → q.trackPositions = false ∧ Plain d ∧ D i m d

lemma addDoc {ts D st i j st' k a r d}
    (introDoc : ∀ ds, Assigned ts D st' k j ds → Assigned ts D st i j (d::ds))
    (h : Produces ts D st' k j (Array.push a d) r) : Produces ts D st i j a r := by
  obtain ⟨out, ds, hr, he, hd⟩ := h
  exact ⟨out, d::ds, hr, by simpa using he, introDoc ds hd⟩

set_option maxHeartbeats 2000000 in
lemma stream_values {ts : Toks} {D : Meaning} (okD : Prepared ts D) {s : Sym} {i j : Nat} (hS : PerTokenOk ts) (h : TG ts s i j) :
    (match s with
      | .stream st => ∀ ps docs fuel, SInv ts ps i st → j - i ≤ fuel → j ≤ ts.size → BoundaryState ts ps → ps.trackPositions = false →
          Produces ts D st i j docs (parseStreamLoop ps docs st fuel)
      | _ => True) := by
  induction h with
  | stream_end he =>
    rename_i st i0
    intro ps docs fuel hinv _ _ _ _
    have endProof := Assigned.done (D := D) (st := st) he
    cases fuel with
    | zero => exact ⟨docs, [], rfl, by simp, endProof⟩
    | succ f =>
      unfold parseStreamLoop
      rw [peek_tok hinv.1, hinv.2.1]
      rcases he with he | he <;> rw [he] <;> exact ⟨docs, [], rfl, by simp, endProof⟩
  | stream_docEnd he hr ih =>
    rename_i st i0 j0
    intro ps docs fuel hinv hf hj hbnd hoff
    have hle := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold parseStreamLoop
    rw [peek_tok hinv.1, hinv.2.1, he]
    simp only [tryConsume_docEnd_hit' hinv.1 hinv.2.1 he]
    have hlt := tok_some_lt he
    obtain ⟨out, ds, hr0, ho, hd⟩ := ih ps.advance docs f
      ⟨by simp [ParseState.advance, hinv.1], by simp [ParseState.advance, hinv.2.1], by omega,
       by omega, notDirBefore_of he rfl, envReset_after_docEnd he⟩ (by omega) hj (.suffix hbnd (by rw [peek_tok hinv.1, hinv.2.1, he])) hoff
    exact ⟨out, ds, hr0, ho, .suffix he hd⟩
  | stream_doc ht hne1 hne2 hvalid hdoc hlt hnde hr _ ihr =>
    rename_i i0 m0 j0 t st
    intro ps docs fuel hinv hf hj hbnd hoff
    have hle := tg_le hr
    have hdm := tg_le hdoc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hpre : DocPre ts i0 := docPre_of hinv hvalid ht hdoc (Or.inl hlt)
    obtain ⟨doc, ps', hpd, htk', hp'⟩ :=
      parseDocument_ok hS hdoc hinv.1 hinv.2.1 (by omega) hinv.2.2.2.1 hpre
    have result := okD _ _ _ _ _ hdoc hinv.1 hinv.2.1 hbnd hoff hinv.2.2.2.1 hpre (by omega) hpd hp'
    have hafter := doc_after hdoc hlt
    unfold parseStreamLoop
    rw [peek_tok hinv.1, hinv.2.1, ht]
    cases t
    all_goals first
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | (simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpd]
         rw [tryConsume_docEnd_miss' (ps := resetDoc ps') htk' hp' hnde]
         simp only [Bool.false_eq_true, ↓reduceIte]
         split
         · rename_i hst
           exfalso
           have h2 : ps'.pos = i0 := by simpa [resetDoc] using hst
           omega
         · refine addDoc (d := doc) (fun _ tail => .more ht hne1 hne2 hvalid hdoc hlt hnde
             result.2.2 tail) ?_
           refine ihr _ (docs.push doc) f ?_ (by omega) hj (.next hbnd hpd) result.1
           exact ⟨htk', hp', by omega, by omega, hafter⟩)
  | stream_docTerminated ht hne1 hne2 hvalid hdoc hend hr _ ihr =>
    rename_i i0 m0 j0 t st
    intro ps docs fuel hinv hf hj hbnd hoff
    have hle := tg_le hr
    have hdm := tg_le hdoc
    have hlt := tok_some_lt hend
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hpre : DocPre ts i0 := docPre_of hinv hvalid ht hdoc (Or.inr ⟨hend, hne1⟩)
    obtain ⟨doc, ps', hpd, htk', hp'⟩ :=
      parseDocument_ok hS hdoc hinv.1 hinv.2.1 (by omega) hinv.2.2.2.1 hpre
    have result := okD _ _ _ _ _ hdoc hinv.1 hinv.2.1 hbnd hoff hinv.2.2.2.1 hpre (by omega) hpd hp'
    unfold parseStreamLoop
    rw [peek_tok hinv.1, hinv.2.1, ht]
    cases t
    all_goals first
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | (simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpd]
         rw [tryConsume_docEnd_hit' (ps := resetDoc ps') htk' hp' hend]
         simp only [↓reduceIte]
         split
         · rename_i hst
           exfalso
           have h2 : ps'.pos + 1 = i0 := by simpa [resetDoc, ParseState.advance] using hst
           omega
         · refine addDoc (d := doc) (fun _ tail => .closed ht hne1 hne2 hvalid hdoc hend
             result.2.2 tail) ?_
           refine ihr _ (docs.push doc) f ?_ (by omega) hj
             (.suffix (.next hbnd hpd) (by
               exact (peek_tok (ps := resetDoc ps') htk').trans
                 (show tok ts ps'.pos = some .documentEnd by rw [hp',hend]))) result.1
           exact ⟨htk', by simp [ParseState.advance, hp'], by omega, by omega,
             notDirBefore_of hend rfl, envReset_after_docEnd hend⟩)
  | _ => trivial

lemma parseStream_ready (ts : Array (Positioned YamlToken))
    (h_shape : TokenGrammar ts) (h_state : TokenStateOk ts) :
    ∀ D, Prepared ts D → Produces ts D .initial 1 (ts.size - 1) #[] (parseStream ts) := by
  intro D okD
  have h_state := perTokenOk_of_tokenStateOk h_shape h_state
  obtain ⟨h0, j, hstream, hj⟩ := h_shape
  unfold parseStream
  simp only [bind, Except.bind]
  unfold ParseState.expect
  rw [peek_tok (ts := ts) rfl]
  simp only []
  rw [h0]
  simp only [show (BEq.beq YamlToken.streamStart YamlToken.streamStart) = true from rfl,
    ↓reduceIte]
  have hnd : NotDirBefore ts 1 := by unfold NotDirBefore; simp [h0, isDirective]
  rw [show ts.size - 1 = j by omega]
  exact stream_values okD h_state hstream _ #[] ts.size
    ⟨rfl, rfl, by omega, by omega, hnd, envReset_one h0⟩ (by omega) (by omega) .initial rfl



@[expose] public def handles (dirs : Array Directive) : Handles :=
  dirs.filterMap fun
    | .tag handle tagPrefix => some (handle, tagPrefix)
    | _ => none

lemma prepared_handles {ts : Toks} {ps : ParseState} {i d e : Nat} (hd : TG ts .directives i d)
    (hunique : DirectiveHandlesUnique ts i d) (hds : DocStart ts i d e)
    (htk : ps.tokens = ts) (hp : ps.pos = i) (hb : d ≤ ts.size)
    (henv : DirEnvOk ts i e) :
    ∃ dirs ps', prepareDocumentState ps = .ok (dirs, ps') ∧ Inv ts ps' e ∧ ps'.tagHandles = handles dirs ∧ ps'.trackPositions = ps.trackPositions ∧ ps'.nodePositions = ps.nodePositions := by
  obtain ⟨dirs, hdirs, hhandles, hmem⟩ := parseDirectives_ok hd htk hp hb
  have hguard : TagDirectivesUnique dirs := by
    unfold TagDirectivesUnique
    rw [hhandles]
    exact hunique
  have hde : e ≤ d + 1 := by rcases hds with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  unfold prepareDocumentState
  rw [hdirs]
  simp only [hguard, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind]
  generalize hT : Array.filterMap _ dirs = T
  have htags : ∀ h, h ∈ (envAt ts e).tagHandles → T.any (·.1 == h) = true := by
    intro h hm
    obtain ⟨p, pre, h1, h2, h3⟩ := henv.2 h hm
    have h2' : p < d := by
      rcases Nat.lt_or_eq_of_le (show p ≤ d by omega) with h' | h'
      · exact h'
      · subst h'; have := directives_last hd; rw [h3] at this; cases this
    have hin := hmem p h pre h1 h2' h3
    rw [← hT]
    exact Array.any_eq_true'.2 ⟨(h, pre), Array.mem_filterMap.2 ⟨Directive.tag h pre, hin, rfl⟩, by simp⟩
  have hanc : ∀ n, n ∈ (envAt ts e).anchors → False := fun n hn => by
    rw [henv.1] at hn; cases hn
  rcases hds with ⟨hds, rfl, hline⟩ | ⟨hne, rfl, _⟩
  · have hlt : d < ts.size := tok_some_lt hds
    have hpkR : ({ ps with pos := d, tagHandles := T } : ParseState).peek? = tok ts d := by rw [peek_tok (ps := ({ ps with pos := d, tagHandles := T } : ParseState)) htk]
    have hpp : ({ ps with pos := d, tagHandles := T } : ParseState).peekPos? = some (posAt ts d) := peekPos_some htk hlt
    have htc : ({ ps with pos := d, tagHandles := T } : ParseState).tryConsume .documentStart = (true, ({ ps with pos := d, tagHandles := T } : ParseState).advance) :=
      tryConsume_docStart_hit' htk rfl hds
    have hpk2 : ({ ps with pos := d, tagHandles := T } : ParseState).advance.peek? = tok ts (d + 1) := by
      rw [peek_tok (ps := ({ ps with pos := d, tagHandles := T } : ParseState).advance) htk]
      rfl
    have hgd : ({ ps with pos := d, tagHandles := T } : ParseState).advance.peekPos?.getD { offset := 0, line := 0, col := 0 } = posAt ts (d + 1) := by
      rw [peekPos_getD (ps := ({ ps with pos := d, tagHandles := T } : ParseState).advance) htk]
      rfl
    have hinv' : Inv ts ({ ps with pos := d, tagHandles := T } : ParseState).advance (d + 1) :=
      { tokens := htk, pos := rfl, bound := hlt, anchors := fun n hn => (hanc n hn).elim,
        tags := htags }
    rw [hpkR, hds]
    simp only [show (some YamlToken.documentStart == some YamlToken.documentStart) = true from rfl,
      ↓reduceIte, hpp, Option.map, htc, hpk2, hgd]
    rcases ho : tok ts (d + 1) with _ | t <;> (try cases t)
    all_goals first
      | (have hl := hline (by rw [ho]; rfl)
         unfold lineAt at hl
         simp only [beq_eq_false_iff_ne.2 hl, Bool.false_eq_true, ↓reduceIte]
         exact ⟨dirs, _, rfl, hinv', hT.symm,rfl,rfl⟩)
      | exact ⟨dirs, _, rfl, hinv', hT.symm,rfl,rfl⟩
  · have hR : Inv ts ({ ps with pos := e, tagHandles := T } : ParseState) e :=
      { tokens := htk, pos := rfl, bound := hb, anchors := fun n hn => (hanc n hn).elim,
        tags := htags }
    rw [hR.peek, beq_docStart_false hne, tryConsume_docStart_miss' hR.tokens hR.pos hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨dirs, _, rfl, hR, hT.symm,rfl,rfl⟩

@[expose] public def Facts (ts : Toks) : Meaning := fun i m doc =>
  RootFacts ts i m doc ∧
  ∀ d e, TG ts .directives i d → DirectiveHandlesUnique ts i d → DocStart ts i d e →
    TG ts .node e m → ∀ a, Yields ts (handles doc.directives) .node e m a → doc.value = a.val {}

/-- The right side reads no parser state or returned document. -/
@[expose] public def Spells (ts : Toks) (i m : Nat) (dirs : Array Directive) (v : YamlValue) : Prop :=
  ∃ d e, TG ts .directives i d ∧ DirectiveHandlesUnique ts i d ∧ DocStart ts i d e ∧
    TG ts .node e m ∧ dirs.toList = directiveView ts i d ∧
    ∃ a, Yields ts (handles dirs) .node e m a ∧ v = a.val {}

public lemma spells {ts : Toks} {i m : Nat} {doc : YamlDocument} (hm : m ≤ Array.size ts)
    (h : TG ts .document i m) (evidence : Facts ts i m doc) :
    Spells ts i m doc.directives doc.value := by
  cases h with
  | document hd hu hs hn =>
    rename_i d e
    have hde : d ≤ e := by rcases hs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
    have hem := tg_le hn
    obtain ⟨a,ha⟩ := node_total (handles doc.directives) hn
    exact ⟨d,e,hd,hu,hs,hn,(evidence.1 d e hd hu hs hn (by omega)).1,
      a,ha,evidence.2 d e hd hu hs hn a ha⟩

#print axioms spells
set_option maxHeartbeats 1900000 in
lemma flow_ready {ts : Toks} (hS : PerTokenOk ts) : Prepared ts (Facts ts) := by
  intro i m ps q doc hg htk hp bnd off hi hpre hm hread hq
  have allValues : ∀ d e, TG ts .directives i d → DirectiveHandlesUnique ts i d →
      DocStart ts i d e → TG ts .node e m → ∀ a, Yields ts (handles doc.directives) .node e m a →
      q.trackPositions = false ∧ Plain doc ∧ doc.value = a.val {} := by
    intro d e hd hunique hds hn a ha
    have hid := tg_le hd
    have hem := tg_le hn
    have hde : d ≤ e := by rcases hds with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
    have hb : d ≤ ts.size := by omega
    have henv : DirEnvOk ts i e := doc_env hi hd hds (fun _ => hpre.1) (fun hie => by
      rcases hpre.2 with h | h | h
      · exact h
      · exfalso
        rcases hds with ⟨_, he, _⟩ | ⟨hne, he⟩
        · omega
        · exact hne (by rw [show d = i by omega]; exact h)
      · exfalso
        cases hd with
        | directives_nil hn' => rw [hn'] at h; cases h
        | directives_cons _ hr => have := tg_le hr; omega)
    obtain ⟨dirs, ps1, hprep, hinv1,hctx,htp,hnp⟩ := prepared_handles hd hunique hds htk hp hb henv
    have dirEq : doc.directives = dirs := by
      have hr := hread
      unfold parseDocument at hr
      simp only [hprep,bind,Except.bind] at hr
      cases hn' : parseNode ps1 (4 * ps1.tokens.size + 4) with
      | error err =>
        rcases he : ps1.peek? with _ | t <;> (try cases t) <;>
          simp [he, hn'] at hr <;> simp [← hr.1]
      | ok pair =>
        obtain ⟨v,r'⟩ := pair
        rcases he : ps1.peek? with _ | t <;> (try cases t) <;>
          simp [he, hn'] at hr <;> simp [← hr.1]
    rw [dirEq] at ha
    obtain ⟨ps2,hnode,doneInv⟩ := sound hS ha ps1 (4 * ps1.tokens.size + 4) ⟨hinv1,hctx,htp.trans off,hnp.trans (clean_start bnd).1⟩
      (by simp only [fuelReq]; rw [hinv1.tokens]; omega)
    unfold parseDocument at hread
    simp only [hprep, bind, Except.bind] at hread
    rw [hinv1.peek] at hread
    rcases ho : tok ts e with _ | t <;> (try cases t)
    all_goals first
      | (have hme := node_empty_of hn (by rw [ho]; rfl)
         rw [zero ha hme]
         simp only [ho,Except.ok.injEq,Prod.mk.injEq] at hread
         rw [← hread.1, ← hread.2]
         exact ⟨htp.trans off, ⟨rfl,hnp.trans (clean_start bnd).1⟩,rfl⟩)
      | (simp only [ho, hnode, Except.ok.injEq, Prod.mk.injEq] at hread
         rw [← hread.1, ← hread.2]
         exact ⟨doneInv.off,⟨rfl,doneInv.clean⟩,rfl⟩)
  have roots := scalar_adequate ts i m ps q doc hg htk hp hread hq
  cases hg with
  | document hd hu hs hn =>
    obtain ⟨a,ha⟩ := node_total (handles doc.directives) hn
    obtain ⟨ht,hp0,_⟩ := allValues _ _ hd hu hs hn a ha
    exact ⟨ht,hp0,roots,fun d e x y z u b v => (allValues d e x y z u b v).2.2⟩

public lemma ordered_values (ts : Toks) (hg : TokenGrammar ts) (hw : TokenStateOk ts) :
    Produces ts (Facts ts) .initial 1 (ts.size - 1) #[] (parseStream ts) :=
  parseStream_ready ts hg hw _ (flow_ready (perTokenOk_of_tokenStateOk hg hw))

#print axioms ordered_values


@[expose] public def denotation (ts : Toks) : Meaning :=
  fun i m doc => Spells ts i m doc.directives doc.value

@[expose] public def rawView (d : YamlDocument) := (d.directives,d.value)

lemma agrees {ts : Toks} {i m : Nat} {doc ref : YamlDocument} (hm : m ≤ ts.size)
    (f : Facts ts i m doc) (h : denotation ts i m ref) :
    rawView doc = rawView ref := by
  obtain ⟨d,e,hd,hu,hs,hn,dirs,a,ha,va⟩ := h
  have hde : d ≤ e := by rcases hs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  have hem := tg_le hn
  have td : doc.directives = ref.directives := by
    have hl := (f.1 d e hd hu hs hn (by omega)).1.trans dirs.symm
    simpa using congrArg List.toArray hl
  rw [← td] at ha
  exact Prod.ext td ((f.2 d e hd hu hs hn a ha).trans va.symm)

lemma forget {ts D st i j ds} (h : Assigned ts D st i j ds) : TG ts (.stream st) i j := by
  induction h with
  | done e => exact .stream_end e
  | suffix he _ ih => exact .stream_docEnd he ih
  | more t u v w d lt ne _ _ ih => exact .stream_doc t u v w d lt ne ih
  | closed t u v w d he _ _ ih => exact .stream_docTerminated t u v w d he ih

def Emits (a : Array YamlDocument) (ds : List YamlDocument)
    (r : Except ScanError (Array YamlDocument)) : Prop :=
  ∃ out, r = .ok out ∧ out.toList.map rawView = a.toList.map rawView ++ ds.map rawView

lemma emit_cons {a d ref ds r} (eq : rawView d = rawView ref)
    (h : Emits (Array.push a d) ds r) : Emits a (ref::ds) r := by
  obtain ⟨out,hr,ho⟩ := h
  exact ⟨out,hr,by simpa [eq] using ho⟩

set_option maxHeartbeats 2500000 in
lemma realize {ts st i j ds} (hS : PerTokenOk ts)
    (h : Assigned ts (denotation ts) st i j ds) :
    ∀ ps docs fuel, SInv ts ps i st → j - i ≤ fuel → j ≤ ts.size → BoundaryState ts ps → ps.trackPositions = false →
        Emits docs ds (parseStreamLoop ps docs st fuel) := by
  induction h with
  | done he =>
    intro ps docs fuel hinv _ _ _ _
    cases fuel with
    | zero => exact ⟨docs,rfl,by simp⟩
    | succ f =>
      unfold parseStreamLoop
      rw [peek_tok hinv.1, hinv.2.1]
      rcases he with he | he <;> rw [he] <;> exact ⟨docs,rfl,by simp⟩
  | suffix he hr ih =>
    intro ps docs fuel hinv hf hj hbnd hoff
    have hle := tg_le (forget hr)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold parseStreamLoop
    rw [peek_tok hinv.1, hinv.2.1, he]
    simp only [tryConsume_docEnd_hit' hinv.1 hinv.2.1 he]
    have hlt := tok_some_lt he
    obtain ⟨out, hr0, ho⟩ := ih ps.advance docs f
      ⟨by simp [ParseState.advance, hinv.1], by simp [ParseState.advance, hinv.2.1], by omega,
       by omega, notDirBefore_of he rfl, envReset_after_docEnd he⟩ (by omega) hj (.suffix hbnd (by rw [peek_tok hinv.1, hinv.2.1, he])) hoff
    exact ⟨out,hr0,ho⟩
  | @more st i0 m0 j0 t ref tail ht hne1 hne2 hvalid hdoc hlt hnde hd hr ihr =>
    intro ps docs fuel hinv hf hj hbnd hoff
    have hle := tg_le (forget hr)
    have hdm := tg_le hdoc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hpre : DocPre ts i0 := docPre_of hinv hvalid ht hdoc (Or.inl hlt)
    obtain ⟨doc, ps', hpd, htk', hp'⟩ :=
      parseDocument_ok hS hdoc hinv.1 hinv.2.1 (by omega) hinv.2.2.2.1 hpre
    have result := flow_ready hS _ _ _ _ _ hdoc hinv.1 hinv.2.1 hbnd hoff hinv.2.2.2.1 hpre (by omega) hpd hp'
    have hafter := doc_after hdoc hlt
    have eq := agrees (m := m0) (by omega)
      result.2.2 hd
    unfold parseStreamLoop
    rw [peek_tok hinv.1, hinv.2.1, ht]
    cases t
    all_goals first
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | (simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpd]
         rw [tryConsume_docEnd_miss' (ps := resetDoc ps') htk' hp' hnde]
         simp only [Bool.false_eq_true, ↓reduceIte]
         split
         · rename_i hst
           exfalso
           have h2 : ps'.pos = i0 := by simpa [resetDoc] using hst
           omega
         · refine emit_cons eq ?_
           refine ihr _ (docs.push doc) f ?_ (by omega) hj (.next hbnd hpd) result.1
           exact ⟨htk', hp', by omega, by omega, hafter⟩)
  | @closed st i0 m0 j0 t ref tail ht hne1 hne2 hvalid hdoc hend hd hr ihr =>
    intro ps docs fuel hinv hf hj hbnd hoff
    have hle := tg_le (forget hr)
    have hdm := tg_le hdoc
    have hlt := tok_some_lt hend
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hpre : DocPre ts i0 := docPre_of hinv hvalid ht hdoc (Or.inr ⟨hend, hne1⟩)
    obtain ⟨doc, ps', hpd, htk', hp'⟩ :=
      parseDocument_ok hS hdoc hinv.1 hinv.2.1 (by omega) hinv.2.2.2.1 hpre
    have result := flow_ready hS _ _ _ _ _ hdoc hinv.1 hinv.2.1 hbnd hoff hinv.2.2.2.1 hpre (by omega) hpd hp'
    have eq := agrees (m := m0) (by omega)
      result.2.2 hd
    unfold parseStreamLoop
    rw [peek_tok hinv.1, hinv.2.1, ht]
    cases t
    all_goals first
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | (simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpd]
         rw [tryConsume_docEnd_hit' (ps := resetDoc ps') htk' hp' hend]
         simp only [↓reduceIte]
         split
         · rename_i hst
           exfalso
           have h2 : ps'.pos + 1 = i0 := by simpa [resetDoc, ParseState.advance] using hst
           omega
         · refine emit_cons eq ?_
           refine ihr _ (docs.push doc) f ?_ (by omega) hj
             (.suffix (.next hbnd hpd) (by
               exact (peek_tok (ps := resetDoc ps') htk').trans
                 (show tok ts ps'.pos = some .documentEnd by rw [hp',hend]))) result.1
           exact ⟨htk', by simp [ParseState.advance, hp'], by omega, by omega,
             notDirBefore_of hend rfl, envReset_after_docEnd hend⟩)




public lemma every_reading {ts : Toks} (hg : TokenGrammar ts) (hw : TokenStateOk ts)
    {ds : List YamlDocument} (h : Assigned ts (denotation ts) .initial 1 (ts.size-1) ds) :
    ∃ raw, parseStream ts = .ok raw ∧ raw.toList.map rawView = ds.map rawView := by
  have hS := perTokenOk_of_tokenStateOk hg hw
  obtain ⟨h0,j,hstream,hj⟩ := hg
  have hle := tg_le hstream
  unfold parseStream
  simp only [bind, Except.bind]
  unfold ParseState.expect
  rw [peek_tok (ts := ts) rfl]
  simp only []
  rw [h0]
  simp only [show (BEq.beq YamlToken.streamStart YamlToken.streamStart) = true from rfl,
    ↓reduceIte]
  have hnd : NotDirBefore ts 1 := by unfold NotDirBefore; simp [h0, isDirective]
  have hr := realize hS h ({tokens := ts, pos := 1} : ParseState) #[] ts.size
    ⟨rfl,rfl,by omega,by omega,hnd,envReset_one h0⟩ (by omega) (by omega) .initial rfl
  simpa [Emits,ParseState.advance] using hr

public lemma some_reading (ts : Toks) (hg : TokenGrammar ts) (hw : TokenStateOk ts) :
    Produces ts (denotation ts) .initial 1 (ts.size-1) #[] (parseStream ts) := by
  apply parseStream_ready ts hg hw
  intro i m p q d h ht hi hb off hz pre hm hr hq
  obtain ⟨no,pl,f⟩ := flow_ready (perTokenOk_of_tokenStateOk hg hw) i m p q d h ht hi hb off hz pre hm hr hq
  exact ⟨no,pl,spells hm h f⟩

public lemma metadata (ts : Toks) (hg : TokenGrammar ts) (hw : TokenStateOk ts)
    {raw : Array YamlDocument} (hr : parseStream ts = .ok raw) : ∀ d ∈ raw.toList, Plain d := by
  have ready : Prepared ts (fun _ _ d => Plain d) := by
    intro i m p q d h ht hi hb off hz pre hm hread hq
    obtain ⟨no,pl,_⟩ := flow_ready (perTokenOk_of_tokenStateOk hg hw) i m p q d h ht hi hb off hz pre hm hread hq
    exact ⟨no,pl,pl⟩
  have all : ∀ {st i j ds}, Assigned ts (fun _ _ d => Plain d) st i j ds → ∀ d ∈ ds, Plain d := by
    intro st i j ds hs
    induction hs with
    | done => simp
    | suffix _ _ ih => exact ih
    | more _ _ _ _ _ _ _ hp _ ih | closed _ _ _ _ _ _ hp _ ih => simp [hp]; exact ih
  obtain ⟨out,ds,ho,he,ha⟩ := parseStream_ready ts hg hw _ ready
  have eq := Except.ok.inj (hr.symm.trans ho)
  subst out
  rw [he]
  exact all ha
#print axioms metadata
#print axioms some_reading
#print axioms every_reading

end MeaningFlow
end L4YAML.Proofs.TokenGrammar
