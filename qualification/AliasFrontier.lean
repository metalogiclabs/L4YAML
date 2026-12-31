import Tests.Guards.Proofs.NodeWalk
import L4YAML.Proofs.Parser.StreamShapeScan
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.NodeWalk
namespace L4YAML.Tests.Guards.AliasFrontier
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-! The anchor-only projection of the serialization checker, carried at the
current parser cursor. Document markers reset the anchor table. The success
postcondition retains the remaining suffix's anchor validity. -/
def anchorOk : List (Positioned YamlToken) → List String → Prop
  | [], _ => True
  | t :: ts, names =>
    match t.val with
    | .anchor n => anchorOk ts (n :: names)
    | .alias n => n ∈ names ∧ anchorOk ts names
    | .documentStart | .documentEnd => anchorOk ts []
    | _ => anchorOk ts names

def good (ps : ParseState) : Prop :=
  anchorOk (ps.tokens.toList.drop ps.pos) ps.declaredAnchors.toList

lemma anchorOk_mono (ts : List (Positioned YamlToken)) (a b : List String)
    (hsub : ∀ n, n ∈ a → n ∈ b) (h : anchorOk ts a) : anchorOk ts b := by
  induction ts generalizing a b with
  | nil => trivial
  | cons t ts ih =>
    cases ht : t.val
    all_goals simp only [anchorOk,ht] at h ⊢
    case anchor n => exact ih _ _ (by intro m hm; simp only [List.mem_cons] at hm ⊢; exact hm.elim Or.inl (fun hm => Or.inr (hsub m hm))) h
    case alias n => exact ⟨hsub _ h.1,ih _ _ hsub h.2⟩
    all_goals first | exact h | exact ih _ _ hsub h

lemma good_advance {ps : ParseState} {t : YamlToken}
    (h : good ps) (hp : ps.peek? = some t)
    (hno : ∀ n, t ≠ .anchor n) : good ps.advance := by
  obtain ⟨p,hp',hv⟩ := peek_some hp
  have hl : ps.pos < ps.tokens.toList.length := by simpa using pos_lt_of_peek hp
  have heq : ps.tokens.toList.drop ps.pos = p :: ps.tokens.toList.drop (ps.pos+1) := by
    rw [List.drop_eq_getElem_cons hl]
    have hg := Array.getElem?_eq_some_iff.mp hp'
    obtain ⟨_,rfl⟩ := hg
    simp
  unfold good at *
  rw [heq] at h
  have hm : ps.advance.declaredAnchors = ps.declaredAnchors := rfl
  change anchorOk (ps.tokens.toList.drop (ps.pos+1)) ps.declaredAnchors.toList
  rw [anchorOk,hv] at h
  cases t <;> simp only at h
  all_goals first | exact h | exact h.2 | exact False.elim (hno _ rfl) |
    exact anchorOk_mono _ [] _ (by simp) h

lemma good_anchor {ps : ParseState} {n : String}
    (h : good ps) (hp : ps.peek? = some (.anchor n)) : good (ps.advance.declareAnchor n) := by
  obtain ⟨p,hp',hv⟩ := peek_some hp
  have hl : ps.pos < ps.tokens.toList.length := by simpa using pos_lt_of_peek hp
  unfold good at *
  have heq : ps.tokens.toList.drop ps.pos = p :: ps.tokens.toList.drop (ps.pos+1) := by
    rw [List.drop_eq_getElem_cons hl]
    have hg := Array.getElem?_eq_some_iff.mp hp'
    obtain ⟨_,rfl⟩ := hg
    simp
  rw [heq,anchorOk,hv] at h
  change anchorOk (ps.tokens.toList.drop (ps.pos+1)) (ps.declaredAnchors.push n).toList
  refine anchorOk_mono _ _ _ ?_ h
  intro m hm
  simpa [List.mem_cons,Array.toList_push,List.mem_append,or_comm] using hm

lemma alias_allowed {ps : ParseState} {n : String} (h : good ps)
    (hp : ps.peek? = some (.alias n)) : ps.declaredIndex.contains n = true := by
  obtain ⟨p,hp',hv⟩ := peek_some hp
  have hl : ps.pos < ps.tokens.toList.length := by simpa using pos_lt_of_peek hp
  unfold good at h
  have heq : ps.tokens.toList.drop ps.pos = p :: ps.tokens.toList.drop (ps.pos+1) := by
    rw [List.drop_eq_getElem_cons hl]
    have hg := Array.getElem?_eq_some_iff.mp hp'
    obtain ⟨_,rfl⟩ := hg
    simp
  rw [heq,anchorOk,hv] at h
  apply (DeclaredIndex.contains_iff _ _).2
  simpa using h.1

lemma props_good {ts : L4YAML.Proofs.TokenGrammar.Toks} {ps ps' : ParseState} {props : NodeProperties}
    (h : parseNodeProperties ps = .ok (props, ps')) (ht : ps.tokens = ts) (hP : PropsShaped ts) (hg : good ps) : good ps' := by
  have hpk1 : ps.peek? = L4YAML.Proofs.TokenGrammar.tok ts ps.pos := peek_tok ht
  have hpk2 : ps.advance.peek? = L4YAML.Proofs.TokenGrammar.tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
  have hP0 := hP ps.pos
  unfold parseNodeProperties at h
  dsimp only [] at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
             Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
             show List.range' 0 2 1 = [0, 1] from by decide,
             List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure] at h
  rw [hpk1] at h
  cases h1 : L4YAML.Proofs.TokenGrammar.tok ts ps.pos with
  | none =>
    simp only [h1] at h
    simp only [ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hg
  | some t =>
    simp only [h1] at h
    cases t
    case anchor n =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2] at h
      cases h2 : L4YAML.Proofs.TokenGrammar.tok ts (ps.pos + 1) with
      | none =>
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact good_anchor hg (hpk1.trans h1)
      | some t2 =>
        cases t2 <;> simp only [h2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at h
        case anchor => exact absurd ⟨by simp [h1, isAnchor], by simp [h2, isAnchor]⟩ hP0.1
        case tag hd2 sf2 =>
          rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
              with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
            · simp at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact good_advance (good_anchor hg (hpk1.trans h1)) (by exact hpk2.trans h2) (by intro n h; cases h)
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact good_advance (good_anchor hg (hpk1.trans h1)) (by exact hpk2.trans h2) (by intro n h; cases h)
        all_goals
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact good_anchor hg (hpk1.trans h1)
    case tag hd sf =>
      simp only [] at h
      rcases Decidable.em ((hd != "" && hd != "!" && hd != "!!") = true) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      · rcases Decidable.em ((!ps.tagHandles.any fun x => x.fst == hd) = true) with hany | hany <;>
          simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
        · simp at h
        · simp only [hpk2] at h
          cases h2 : L4YAML.Proofs.TokenGrammar.tok ts (ps.pos + 1) with
          | none =>
            simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact good_advance hg (hpk1.trans h1) (by intro n h; cases h)
          | some t2 =>
            cases t2 <;> simp only [h2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at h
            case tag => exact absurd ⟨by simp [h1, isTag], by simp [h2, isTag]⟩ hP0.2
            case anchor n2 =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact good_anchor (good_advance hg (hpk1.trans h1) (by intro n h; cases h)) (hpk2.trans h2)
            all_goals
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact good_advance hg (hpk1.trans h1) (by intro n h; cases h)
      · simp only [hpk2] at h
        cases h2 : L4YAML.Proofs.TokenGrammar.tok ts (ps.pos + 1) with
        | none =>
          simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact good_advance hg (hpk1.trans h1) (by intro n h; cases h)
        | some t2 =>
          cases t2 <;> simp only [h2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte] at h
          case tag => exact absurd ⟨by simp [h1, isTag], by simp [h2, isTag]⟩ hP0.2
          case anchor n2 =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact good_anchor (good_advance hg (hpk1.trans h1) (by intro n h; cases h)) (hpk2.trans h2)
          all_goals
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact good_advance hg (hpk1.trans h1) (by intro n h; cases h)
    all_goals
      simp only [ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hg

lemma good_tc {ps : ParseState} {t : YamlToken} (h : good ps)
    (hne : ∀ n, t ≠ .anchor n) : good (ps.tryConsume t).2 := by
  unfold ParseState.tryConsume
  split
  · rename_i t' hp
    split
    · rename_i ht
      have eq : t' = t := eq_of_beq ht
      subst t'
      exact good_advance h hp hne
    · exact h
  · exact h

lemma good_tc_eq {ps q : ParseState} {t : YamlToken} {b : Bool} (h : ps.tryConsume t = (b,q))
    (hg : good ps) (hne : ∀ n, t ≠ .anchor n) : good q := by
  have hh := good_tc hg hne
  rw [h] at hh
  exact hh

lemma final_good (v : YamlValue) (p : ParseState) (props : NodeProperties) (pos : YamlPos)
    (h : good p) : good (applyNodeFinalization v p props pos).2 := by
  unfold applyNodeFinalization
  split <;> dsimp only [] <;> split <;> exact h

def AK {α : Type} [Last α] (ts : L4YAML.Proofs.TokenGrammar.Toks) (a : α) : Prop :=
  (Last.st a).tokens = ts ∧ good (Last.st a)

abbrev AO {α : Type} (Q : α → Prop) (r : Except ScanError α) := Ok 41 Q r

lemma prop_ok {ps : ParseState} {ts : L4YAML.Proofs.TokenGrammar.Toks} (ht : AK ts ps)
    (hP : PropsShaped ts) : AO (AK ts) (parseNodeProperties ps) := by
  have h : AO (fun _ => True) (parseNodeProperties ps) := by
    unfold parseNodeProperties
    change Ok 41 (fun _ => True) _
    dokw0 ts
    all_goals dsimp only []
    all_goals dokw0 ts
  exact ⟨h.err, fun a ha =>
    ⟨(parseNodeProperties_tokens _ _ _ ha).trans ht.1, props_good ha ht.1 hP ht.2⟩⟩

lemma val_ok {ps : ParseState} {pre : Nat} {props : NodeProperties} :
    AO (fun _ => True) (validateNodeProps ps pre props) := by
  generalize ht : ps.tokens = ts
  unfold validateNodeProps
  change Ok 41 (fun _ => True) _
  dokw0 ts
  all_goals dsimp only []
  all_goals dokw0 ts

lemma ak_adv {ps : ParseState} {t : YamlToken} {ts : L4YAML.Proofs.TokenGrammar.Toks}
    (h : AK ts ps) (hp : ps.peek? = some t) (hn : ∀ n, t ≠ .anchor n) : AK ts ps.advance :=
  ⟨h.1, good_advance h.2 hp hn⟩

lemma ak_tc {ps : ParseState} {t : YamlToken} {ts : L4YAML.Proofs.TokenGrammar.Toks}
    (h : AK ts ps) (hn : ∀ n, t ≠ .anchor n) : AK ts (ps.tryConsume t).2 :=
  ⟨(tryConsume_tokens ps t).trans h.1, good_tc h.2 hn⟩

lemma ak_tc_eq {ps q : ParseState} {t : YamlToken} {b : Bool} {ts : L4YAML.Proofs.TokenGrammar.Toks}
    (h : ps.tryConsume t = (b,q)) (hg : AK ts ps) (hn : ∀ n, t ≠ .anchor n) : AK ts q := by
  have hh := ak_tc hg hn
  rw [h] at hh
  exact hh

lemma ak_final {ts : L4YAML.Proofs.TokenGrammar.Toks} (v : YamlValue) (p : ParseState) (props : NodeProperties) (pos : YamlPos)
    (h : AK ts p) : AK ts (applyNodeFinalization v p props pos) :=
  ⟨(applyNodeFinalization_tokens v p props pos).trans h.1,final_good v p props pos h.2⟩

lemma ok_bindAK {α β : Type} [Last α] (ts : L4YAML.Proofs.TokenGrammar.Toks) {Q : β → Prop}
    {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok 41 (AK ts) f) (hg : ∀ a, f = .ok a → AK ts a → Ok 41 Q (g a)) :
    Ok 41 Q (f >>= g) := ok_bind hf hg

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out (its states read `ts`), any other value is put in -/
elab "alias_have " t:ident : tactic => do
  let tsE ← elabTerm t none
  liftMetaTactic fun g => g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    unless tgt.isAppOfArity ``Ok 4 do throwError "alias_have: not `Ok`"
    let okf := tgt.appFn!
    let arg := tgt.appArg!.consumeMData
    if arg.isHeadBetaTarget then
      return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
    let .letE n t v b _ := arg | throwError "alias_have: no `have`"
    let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
    unless isJp do
      return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
    let claim (f : Expr) : MetaM Expr := forallTelescope t fun xs _ => do
      let mut body := mkApp okf (mkAppN f xs).headBeta
      for x in xs.reverse do
        try
          let k ← mkAppOptM ``AK #[none, none, tsE, x]
          body ← mkArrow k body
        catch _ => pure ()
      mkForallFVars xs body
    let hT ← claim v
    let g1 ← mkFreshExprSyntheticOpaqueMVar hT
    let newT ← withLocalDeclD n t fun jp => do
      mkForallFVars #[jp] (← mkArrow (← claim jp) (mkApp okf (b.instantiate1 jp)))
    let g2 ← mkFreshExprSyntheticOpaqueMVar newT
    g.assign (mkApp2 g2 v g1)
    return [g1.mvarId!, g2.mvarId!]


syntax "akcarry" : tactic
macro_rules
  | `(tactic| akcarry) => `(tactic| (
  first
  | trivial
  | assumption
  | (apply ak_final; akcarry)
  | (refine ak_adv ?_ (by assumption) ?_; akcarry; intro n h; cases h)
  | (refine ak_tc ?_ ?_; akcarry; intro n h; cases h)
  | (refine ak_tc_eq (by assumption) ?_ ?_; akcarry; intro n h; cases h)
  | (split <;> akcarry)
  ))

macro "akwalk" ts:ident : tactic => `(tactic| (
  repeat' first
    | alias_have $ts
    | ((with_reducible refine ok_ok ?_) <;> akcarry)
    | ((with_reducible refine ok_pure ?_) <;> akcarry)
    | ((with_reducible refine ok_err ?_) <;> walk_ne)
    | ((with_reducible refine ok_throw ?_) <;> walk_ne)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (apply_assumption <;> akcarry)
    | ((with_reducible refine prop_ok ?_ ?_) <;> first | akcarry | assumption)
    | (with_reducible exact val_ok)
    | ((with_reducible refine @ok_bindAK _ _ ?inst $ts _ _ _ ?_ ?_); case inst => infer_instance)
    | (with_reducible refine ok_bind (Q' := fun _ => True) ?_ ?_)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

variable {ts : L4YAML.Proofs.TokenGrammar.Toks}
structure AllAliasOk (ts : L4YAML.Proofs.TokenGrammar.Toks) (fuel : Nat) : Prop where
  node : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps fuel)
  content : ∀ (ps : ParseState) props b, AK ts ps → Ok 41 (AK ts) (parseNodeContent ps fuel props b)
  bseq : ∀ (ps : ParseState), ps.peek? = some .blockSequenceStart → AK ts ps → Ok 41 (AK ts) (parseBlockSequence ps fuel)
  bseqLoop : ∀ (ps : ParseState) items, AK ts ps → Ok 41 (AK ts) (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ (ps : ParseState) items, AK ts ps → Ok 41 (AK ts) (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → AK ts ps → Ok 41 (AK ts) (parseBlockMapping ps fuel)
  entryValue : ∀ (ps : ParseState) b l c, AK ts ps → Ok 41 (AK ts) (parseBlockMappingEntryValue ps fuel b l c)
  keyEntry : ∀ (ps : ParseState) i, ps.peek? = some .key → AK ts ps → Ok 41 (AK ts) (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ (ps : ParseState) i, ps.peek? = some .value → AK ts ps → Ok 41 (AK ts) (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ (ps : ParseState) pairs, AK ts ps → Ok 41 (AK ts) (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ (ps : ParseState), ps.peek? = some .flowSequenceStart → AK ts ps → Ok 41 (AK ts) (parseFlowSequence ps fuel)
  fseqLoop : ∀ (ps : ParseState) items, AK ts ps → Ok 41 (AK ts) (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ (ps : ParseState), ps.peek? = some .flowMappingStart → AK ts ps → Ok 41 (AK ts) (parseFlowMapping ps fuel)
  fmapValue : ∀ (ps : ParseState) p key, AK ts ps → Ok 41 (AK ts) (parseFlowMappingValue ps fuel p key)
  explicitKey : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseExplicitKey ps fuel)
  fmapLoop : ∀ (ps : ParseState) pairs, AK ts ps → Ok 41 (AK ts) (parseFlowMappingLoop ps fuel pairs)
  single : ∀ (ps : ParseState), ps.peek? = some .key → AK ts ps → Ok 41 (AK ts) (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

lemma content_ok {fuel : Nat} (_ : ∀ (ps : ParseState), ps.peek? = some .blockSequenceStart → AK ts ps → Ok 41 (AK ts) (parseBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → AK ts ps → Ok 41 (AK ts) (parseBlockMapping ps fuel)) (_ : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseImplicitBlockSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.peek? = some .flowSequenceStart → AK ts ps → Ok 41 (AK ts) (parseFlowSequence ps fuel)) (_ : ∀ (ps : ParseState), ps.peek? = some .flowMappingStart → AK ts ps → Ok 41 (AK ts) (parseFlowMapping ps fuel)) :
    ∀ (ps : ParseState) props b, AK ts ps → Ok 41 (AK ts) (parseNodeContent ps fuel props b) := by
  intros; unfold parseNodeContent; akwalk ts
lemma entryValue_ok {fuel : Nat} (_ : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) b l c, AK ts ps → Ok 41 (AK ts) (parseBlockMappingEntryValue ps fuel b l c) := by
  intros; unfold parseBlockMappingEntryValue; akwalk ts
lemma keyEntry_ok {fuel : Nat} (_ : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps fuel)) (_ : ∀ (ps : ParseState) b l c, AK ts ps → Ok 41 (AK ts) (parseBlockMappingEntryValue ps fuel b l c)) :
    ∀ (ps : ParseState) i, ps.peek? = some .key → AK ts ps → Ok 41 (AK ts) (handleBlockMappingKeyEntry ps fuel i) := by
  intros; unfold handleBlockMappingKeyEntry; akwalk ts
lemma valueEntry_ok {fuel : Nat} (_ : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) i, ps.peek? = some .value → AK ts ps → Ok 41 (AK ts) (handleBlockMappingValueEntry ps fuel i) := by
  intro ps i hp hg
  have ha := ak_adv hg hp (by intro name h; cases h)
  unfold handleBlockMappingValueEntry; akwalk ts
lemma fmapValue_ok {fuel : Nat} (_ : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState) p key, AK ts ps → Ok 41 (AK ts) (parseFlowMappingValue ps fuel p key) := by
  intros; unfold parseFlowMappingValue; akwalk ts
lemma explicitKey_ok {fuel : Nat} (_ : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps fuel)) :
    ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseExplicitKey ps fuel) := by
  intros; unfold parseExplicitKey; akwalk ts

/-- The joint induction on fuel. -/
lemma all_ok (hP : PropsShaped ts) : ∀ fuel, AllAliasOk ts fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps 0) := by
      intros; unfold parseNode; akwalk ts
    have bseq : ∀ (ps : ParseState), ps.peek? = some .blockSequenceStart → AK ts ps → Ok 41 (AK ts) (parseBlockSequence ps 0) := by
      intros; unfold parseBlockSequence; akwalk ts
    have iseq : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseImplicitBlockSequence ps 0) := by
      intros; unfold parseImplicitBlockSequence; akwalk ts
    have bmap : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → AK ts ps → Ok 41 (AK ts) (parseBlockMapping ps 0) := by
      intros; unfold parseBlockMapping; akwalk ts
    have fseq : ∀ (ps : ParseState), ps.peek? = some .flowSequenceStart → AK ts ps → Ok 41 (AK ts) (parseFlowSequence ps 0) := by
      intros; unfold parseFlowSequence; akwalk ts
    have fmap : ∀ (ps : ParseState), ps.peek? = some .flowMappingStart → AK ts ps → Ok 41 (AK ts) (parseFlowMapping ps 0) := by
      intros; unfold parseFlowMapping; akwalk ts
    have entryValue := entryValue_ok node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; akwalk ts
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; akwalk ts
        bmapLoop := by intros; unfold parseBlockMappingLoop; akwalk ts
        fseqLoop := by intros; unfold parseFlowSequenceLoop; akwalk ts
        fmapLoop := by intros; unfold parseFlowMappingLoop; akwalk ts
        single := by intros; unfold parseSinglePairMapping; akwalk ts }
  | succ n ih =>
    have n_node := ih.node
    have n_content := ih.content
    have n_bseqLoop := ih.bseqLoop
    have n_iseqLoop := ih.iseqLoop
    have n_keyEntry := ih.keyEntry
    have n_valueEntry := ih.valueEntry
    have n_bmapLoop := ih.bmapLoop
    have n_fseqLoop := ih.fseqLoop
    have n_fmapValue := ih.fmapValue
    have n_explicitKey := ih.explicitKey
    have n_fmapLoop := ih.fmapLoop
    have n_single := ih.single
    have node : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseNode ps (n + 1)) := by
      intro ps hps; unfold parseNode; akwalk ts
      have allowed := alias_allowed hps.2 (by assumption : ps.peek? = some (.alias _))
      change ps.declaredIndex.contains _ = true at allowed
      simp_all
    have bseq : ∀ (ps : ParseState), ps.peek? = some .blockSequenceStart → AK ts ps → Ok 41 (AK ts) (parseBlockSequence ps (n + 1)) := by
      intros; unfold parseBlockSequence; akwalk ts
    have iseq : ∀ (ps : ParseState), AK ts ps → Ok 41 (AK ts) (parseImplicitBlockSequence ps (n + 1)) := by
      intros; unfold parseImplicitBlockSequence; akwalk ts
    have bmap : ∀ (ps : ParseState), ps.peek? = some .blockMappingStart → AK ts ps → Ok 41 (AK ts) (parseBlockMapping ps (n + 1)) := by
      intros; unfold parseBlockMapping; akwalk ts
    have fseq : ∀ (ps : ParseState), ps.peek? = some .flowSequenceStart → AK ts ps → Ok 41 (AK ts) (parseFlowSequence ps (n + 1)) := by
      intros; unfold parseFlowSequence; akwalk ts
    have fmap : ∀ (ps : ParseState), ps.peek? = some .flowMappingStart → AK ts ps → Ok 41 (AK ts) (parseFlowMapping ps (n + 1)) := by
      intros; unfold parseFlowMapping; akwalk ts
    have entryValue := entryValue_ok node
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        bseqLoop := by intros; unfold parseBlockSequenceLoop; akwalk ts
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; akwalk ts
        bmapLoop := by intros; unfold parseBlockMappingLoop; akwalk ts
        fseqLoop := by intros; unfold parseFlowSequenceLoop; akwalk ts
        fmapLoop := by intros; unfold parseFlowMappingLoop; akwalk ts
        single := by intros; unfold parseSinglePairMapping; akwalk ts }

lemma suffix_peek {p : ParseState} {t : YamlToken} (hp : p.peek? = some t) :
    ∃ x, p.tokens.toList.drop p.pos = x :: p.tokens.toList.drop (p.pos+1) ∧ x.val = t := by
  obtain ⟨x,hx,hv⟩ := peek_some hp
  have hl : p.pos < p.tokens.toList.length := by simpa using pos_lt_of_peek hp
  refine ⟨x,?_,hv⟩
  rw [List.drop_eq_getElem_cons hl]
  obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
  simp

lemma dir_advance_names {p : ParseState} {t : YamlToken} {names : List String}
    (hp : p.peek? = some t)
    (hd : (∃ m n, t = .versionDirective m n) ∨ (∃ h s, t = .tagDirective h s))
    (h : anchorOk (p.tokens.toList.drop p.pos) names) :
    anchorOk (p.advance.tokens.toList.drop p.advance.pos) names := by
  obtain ⟨x,hx,hv⟩ := suffix_peek hp
  rw [hx,anchorOk,hv] at h
  rcases hd with ⟨m,n,rfl⟩ | ⟨m,n,rfl⟩ <;> exact h

lemma dirLoop_names (l : List Nat) (p : ParseState) (ds : Array Directive) (q : ParseState)
    (es : Array Directive) (names : List String)
    (h : (forIn l (p,ds) dirBody : Id _) = (q,es))
    (hg : anchorOk (p.tokens.toList.drop p.pos) names) :
    anchorOk (q.tokens.toList.drop q.pos) names := by
  induction l generalizing p ds with
  | nil =>
    simp only [List.forIn_nil,pure] at h
    cases h
    exact hg
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases hp : p.peek? with
    | none =>
      simp only [dirBody,hp,pure,bind] at h
      cases h
      exact hg
    | some t =>
      cases t
      case versionDirective m n =>
        simp only [dirBody,hp,pure,bind] at h
        exact ih _ _ h (dir_advance_names hp (.inl ⟨m,n,rfl⟩) hg)
      case tagDirective m n =>
        simp only [dirBody,hp,pure,bind] at h
        exact ih _ _ h (dir_advance_names hp (.inr ⟨m,n,rfl⟩) hg)
      all_goals simp only [dirBody,hp,pure,bind] at h; cases h; exact hg

lemma directives_names (p : ParseState) (names : List String)
    (hg : anchorOk (p.tokens.toList.drop p.pos) names) :
    anchorOk ((parseDirectives p).2.tokens.toList.drop (parseDirectives p).2.pos) names := by
  generalize h : parseDirectives p = pr
  obtain ⟨dirs,q⟩ := pr
  unfold parseDirectives at h
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  have h' : (forIn (List.range' 0 (p.tokens.size - p.pos)) (p, #[]) dirBody : Id _) = (q, dirs) := by
    obtain ⟨s,hs⟩ : ∃ s, (forIn (List.range' 0 (p.tokens.size - p.pos)) (p,(#[] : Array Directive)) dirBody : Id _) = s := ⟨_,rfl⟩
    have he : (s.2,s.1) = (dirs,q) := by rw [← hs]; exact h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact hs
  exact dirLoop_names _ _ _ _ _ _ h' hg

lemma runToks_anchorOk {l : List (Positioned YamlToken)} {s q : CS}
    (h : runToks l s = some q) : anchorOk l s.1.anchors := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih =>
    simp only [runToks] at h
    cases hx : x.val
    all_goals simp only [stepTok,hx,Option.bind_some] at h
    all_goals simp only [anchorOk,hx]
    case documentStart =>
      split at h
      · simp only [Option.bind_some] at h
        have h' := ih h
        have anchors_empty (env : Env) (hs : List String) : (declareAll env hs).anchors = env.anchors := by
          induction hs generalizing env with
          | nil => rfl
          | cons a l ih => exact ih _
        rw [anchors_empty] at h'
        exact h'
      · cases h
    case alias n =>
      split at h
      · rename_i ha
        exact ⟨ha, ih h⟩
      · cases h
    case tag h sfx =>
      split at h
      · exact ih h
      · split at h
        · exact ih h
        · cases h
    all_goals have hh := ih h; exact hh

lemma directives_fields (p : ParseState) :
    (parseDirectives p).2.tokens = p.tokens ∧ (parseDirectives p).2.declaredAnchors = p.declaredAnchors := by
  generalize h : parseDirectives p = pr
  obtain ⟨dirs,q⟩ := pr
  unfold parseDirectives at h
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  have h' : (forIn (List.range' 0 (p.tokens.size - p.pos)) (p, #[]) dirBody : Id _) = (q, dirs) := by
    obtain ⟨s,hs⟩ : ∃ s, (forIn (List.range' 0 (p.tokens.size - p.pos)) (p,(#[] : Array Directive)) dirBody : Id _) = s := ⟨_,rfl⟩
    have he : (s.2,s.1) = (dirs,q) := by rw [← hs]; exact h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact hs
  have hh := dirLoop _ _ _ _ _ h'
  exact ⟨hh.1,hh.2.2.2.1⟩

lemma directives_ak (p : ParseState) (hp : AK ts p) :
    AK ts (parseDirectives p).2 := by
  have h := directives_fields p
  refine ⟨h.1.trans hp.1,?_⟩
  change anchorOk ((parseDirectives p).2.tokens.toList.drop (parseDirectives p).2.pos) (parseDirectives p).2.declaredAnchors.toList
  rw [h.2]
  exact directives_names _ _ hp.2

lemma prepare_ak (p : ParseState) (hp : AK ts p) :
    Ok 41 (AK ts) (prepareDocumentState p) := by
  have hd := directives_ak p hp
  unfold prepareDocumentState
  generalize hpd : parseDirectives p = pr at hd ⊢
  rcases pr with ⟨dirs,q⟩
  dsimp only [] at hd ⊢
  akwalk ts

lemma doc_ak (p : ParseState) (hp : AK ts p) (hP : PropsShaped ts) :
    Ok 41 (AK ts) (parseDocument p) := by
  unfold parseDocument
  refine ok_bindAK ts (prepare_ak p hp) ?_
  intro a ha haK
  rcases a with ⟨dirs,q⟩
  have hnode := (all_ok hP (4*q.tokens.size+4)).node
  dsimp only []
  akwalk ts

lemma noAlias_of_goodDoc (p : ParseState) (hp : PropsShaped p.tokens) (hg : good p)
    (e : ScanError) (h : parseDocument p = .error e) : e.ctorIdx ≠ 41 :=
  (doc_ak p ⟨rfl,hg⟩ hp).err _ h
#print axioms noAlias_of_goodDoc

lemma directives_skip (p : ParseState) (h : isDirectiveTok p.peek? = false) :
    parseDirectives p = (#[],p) := by
  unfold parseDirectives
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  cases hr : p.tokens.size - p.pos with
  | zero => rfl
  | succ n =>
    rw [List.range'_succ, List.forIn_cons]
    cases hp : p.peek? with
    | none => simp [hp,pure,bind]
    | some t =>
      cases t <;> simp [hp,pure,bind,isDirectiveTok] at h ⊢


lemma deadNode_pos (p : ParseState) (h : deadTok p.peek? = true) (fuel : Nat) :
    ∃ v q, parseNode p (fuel+1) = .ok (v,q) ∧ q.pos = p.pos ∧ q.peek? = p.peek? := by
  rw [parseNode.eq_2]
  have step : ∀ t, p.peek? = some t → deadTok (some t) = true →
      ∃ v q, (parseNode p (fuel+1)) = .ok (v,q) ∧ q.pos = p.pos ∧ q.peek? = p.peek? := by
    intro t hp hd
    rw [parseNode.eq_2]
    cases t <;> simp [deadTok] at hd
    all_goals
      simp only [hp,bind,Except.bind,parseNodeProperties,Std.Legacy.Range.forIn_eq_forIn_range',
        Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,
        show List.range' 0 2 1 = [0,1] from by decide,List.forIn_cons,List.forIn_nil,pure,Except.pure,
        ParseState.declareAnchorOpt_none,validateNodeProps,parseNodeContent,applyNodeFinalization,
        applyNodeProps]
      split <;> cases ht : p.trackPositions <;> simp [ht,ParseState.peek?] at * <;> (refine ⟨_,_,⟨rfl,rfl⟩,rfl,?_⟩; exact hp)
  cases hp : p.peek? with
  | none =>
    simp only [hp,bind,Except.bind,parseNodeProperties,Std.Legacy.Range.forIn_eq_forIn_range',
        Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,
        show List.range' 0 2 1 = [0,1] from by decide,List.forIn_cons,List.forIn_nil,pure,Except.pure,
        ParseState.declareAnchorOpt_none,validateNodeProps,parseNodeContent,applyNodeFinalization,
        applyNodeProps]
    split <;> cases ht : p.trackPositions <;> simp [ht,ParseState.peek?] at * <;> (refine ⟨_,_,⟨rfl,rfl⟩,rfl,?_⟩; exact hp)
  | some t =>
    have hstep := step t hp (by rwa [←hp])
    rw [parseNode.eq_2,hp] at hstep
    exact hstep

lemma deadDoc_pos (p : ParseState) (h : deadTok p.peek? = true) :
    ∃ d q, parseDocument p = .ok (d,q) ∧ q.pos = p.pos ∧ q.peek? = p.peek? := by
  have hnd : isDirectiveTok p.peek? = false := by
    cases hp : p.peek? with
    | none => rfl
    | some t => cases t <;> simp [hp,deadTok,isDirectiveTok] at h ⊢
  have hdp := directives_skip p hnd
  let q : ParseState := {p with tagHandles := #[]}
  have hqpk : q.peek? = p.peek? := rfl
  have hn : p.peek? ≠ some .documentStart := by intro he; rw [he] at h; cases h
  have hnq : q.peek? ≠ some .documentStart := by rw [hqpk]; exact hn
  have hpq : q.pos = p.pos := rfl
  have hprep : prepareDocumentState p = .ok (#[],q) := by
    unfold prepareDocumentState
    rw [hdp]
    have hu : TagDirectivesUnique (#[] : Array Directive) := by decide
    simp only [hu,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,Array.filterMap_empty]
    change (do
      let docStartLine := if q.peek? == some YamlToken.documentStart then q.peekPos?.map YamlPos.line else none
      let (_, r) := q.tryConsume YamlToken.documentStart
      if let some dsLine := docStartLine then
        match r.peek? with
        | some .blockMappingStart | some .blockSequenceStart =>
          let pos := r.peekPos?.getD {offset := 0, line := 0, col := 0}
          if pos.line == dsLine then throw (ScanError.contentOnDocumentStartLine pos.line pos.col)
        | _ => pure ()
      Except.ok (#[],r) : Except ScanError (Array Directive × ParseState)) = Except.ok (#[],q)
    have htc : q.tryConsume .documentStart = (false,q) := tc_miss rfl (by rwa [← L4YAML.Proofs.StreamShape.peek_tok rfl])
    rw [htc]
    simp [hnq]
  unfold parseDocument
  rw [hprep]
  simp only [bind,Except.bind]
  split
  · exact ⟨_,q,rfl,hpq,hqpk⟩
  · exact ⟨_,q,rfl,hpq,hqpk⟩
  · exact ⟨_,q,rfl,hpq,hqpk⟩
  · obtain ⟨v,r,hv,hpos,hpeek⟩ := deadNode_pos q (by rwa [hqpk]) (4*q.tokens.size+3)
    rw [show 4*q.tokens.size+4 = 4*q.tokens.size+3+1 by omega,hv]
    exact ⟨_,r,rfl,hpos.trans hpq,hpeek.trans hqpk⟩

lemma anchorOk_marker (p : ParseState) (t : YamlToken)
    (hp : p.peek? = some t) (hm : t = .documentStart ∨ t = .documentEnd)
    (names other : List String) (h : anchorOk (p.tokens.toList.drop p.pos) names) :
    anchorOk (p.tokens.toList.drop p.pos) other := by
  obtain ⟨x,hx,hv⟩ := suffix_peek hp
  rw [hx,anchorOk,hv] at h ⊢
  rcases hm with rfl | rfl <;> exact h

lemma directive_independent (p : ParseState) (names other : List String)
    (hD : DirectivesClosed p.tokens) (hdir : isDirectiveTok p.peek? = true)
    (hg : anchorOk (p.tokens.toList.drop p.pos) names) :
    anchorOk (p.tokens.toList.drop p.pos) other := by
  generalize he : p.tokens.size - p.pos = fuel
  induction fuel generalizing p with
  | zero =>
    have hnone : p.peek? = none := by
      unfold ParseState.peek?
      split
      · exfalso; omega
      · rfl
    rw [hnone] at hdir
    cases hdir
  | succ n ih =>
    cases hp : p.peek? with
    | none => rw [hp] at hdir; cases hdir
    | some t =>
      have ht : (∃ m n, t = .versionDirective m n) ∨ (∃ h s, t = .tagDirective h s) := by
        rw [hp] at hdir
        cases t <;> simp [isDirectiveTok] at hdir
        · exact .inl ⟨_,_,rfl⟩
        · exact .inr ⟨_,_,rfl⟩
      have hnext := hD p.pos (by rwa [←peek_eq_tok])
      have hg' := dir_advance_names hp ht hg
      have heq : p.advance.tokens.size - p.advance.pos = n := by
        simp [ParseState.advance]; omega
      have hnext' : isDirectiveTok p.advance.peek? = true ∨ p.advance.peek? = some .documentStart := by
        rw [peek_eq_tok]
        exact hnext
      have htail : anchorOk (p.advance.tokens.toList.drop p.advance.pos) other := by
        rcases hnext' with hd | hm
        · exact ih _ hD hd hg' heq
        · exact anchorOk_marker _ _ hm (.inl rfl) _ _ hg'
      obtain ⟨x,hx,hv⟩ := suffix_peek hp
      rw [hx,anchorOk,hv]
      rcases ht with ⟨m,k,rfl⟩ | ⟨m,k,rfl⟩ <;> exact htail

def LoopEvidence (p : ParseState) (st : StreamState) : Prop :=
  good p ∨ (st = .afterDocument ∧ ∃ names, anchorOk (p.tokens.toList.drop p.pos) names)

lemma loop_names {p : ParseState} {st : StreamState} (he : LoopEvidence p st) :
    ∃ names, anchorOk (p.tokens.toList.drop p.pos) names := by
  rcases he with h | ⟨_,h⟩
  · exact ⟨_,h⟩
  · exact h

lemma good_or_dead_at_admitted (p : ParseState) (st : StreamState) (t : YamlToken)
    (he : LoopEvidence p st) (hD : DirectivesClosed p.tokens)
    (hp : p.peek? = some t) (hv : st.validNextToken t = true) :
    good p ∨ deadTok p.peek? = true := by
  rcases he with h | ⟨rfl,names,hn⟩
  · exact .inl h
  · by_cases hd : isDirectiveTok p.peek? = true
    · exact .inl (directive_independent _ _ _ hD hd hn)
    · by_cases hm : t = .documentStart ∨ t = .documentEnd
      · exact .inl (anchorOk_marker _ _ hp hm _ _ hn)
      · right
        rw [hp] at hd ⊢
        cases t <;> simp_all [StreamState.validNextToken,isDirectiveTok,deadTok]

lemma suffix_after_end {p : ParseState} (hp : p.peek? = some .documentEnd)
    (names : List String) (h : anchorOk (p.tokens.toList.drop p.pos) names) :
    anchorOk (p.tokens.toList.drop (p.pos+1)) [] := by
  obtain ⟨x,hx,hv⟩ := suffix_peek hp
  rw [hx,anchorOk,hv] at h
  exact h

def reset_state (p : ParseState) : ParseState :=
  { p with anchors := #[], anchorIndex := .empty, declaredAnchors := #[], declaredIndex := .empty,
           nodePositions := #[], currentPath := #[] }

lemma loop_after_success {p : ParseState} (h : good p) :
    LoopEvidence ((reset_state p).tryConsume .documentEnd).2
      (if ((reset_state p).tryConsume .documentEnd).1 then .afterDocumentEnd else .afterDocument) := by
  cases ht : (reset_state p).tryConsume .documentEnd with
  | mk b q =>
    rcases tryConsume_eq _ _ _ _ ht with ⟨rfl,rfl,hn⟩ | ⟨rfl,hp,rfl⟩
    · exact .inr ⟨rfl,_,h⟩
    · exact .inl (suffix_after_end (p := reset_state p) hp _ h)

lemma loop_noAlias (p : ParseState) (docs : Array YamlDocument) (st : StreamState) (fuel : Nat)
    (hP : PropsShaped p.tokens) (hD : DirectivesClosed p.tokens) (hE : LoopEvidence p st)
    (e : ScanError) (he : parseStreamLoop p docs st fuel = .error e) : e.ctorIdx ≠ 41 := by
  induction fuel generalizing p docs st with
  | zero => unfold parseStreamLoop at he; cases he
  | succ k ih =>
    unfold parseStreamLoop at he
    split at he
    · cases he
    · cases he
    · rename_i hp
      rw [tryConsume_of_peek p _ hp] at he
      dsimp only [] at he
      obtain ⟨names,hn⟩ := loop_names hE
      have hnil := suffix_after_end hp _ hn
      have hg : good p.advance := anchorOk_mono _ [] _ (by simp) hnil
      exact ih p.advance docs .afterDocumentEnd hP hD (.inl hg) he
    · rename_i tok hnotEnd hnotDoc hp
      split at he
      · cases he; exact Nat.ne_of_beq_eq_false rfl
      · rename_i hvalid
        have hv : st.validNextToken tok = true := by
          cases hv : st.validNextToken tok <;> simp_all
        rcases good_or_dead_at_admitted p st tok hE hD hp hv with hg | hdead
        · have hdoc := doc_ak p ⟨rfl,hg⟩ hP
          generalize hdocOk : parseDocument p = pr at he
          rcases pr with err | ⟨d,q⟩
          · cases he
            exact hdoc.err _ hdocOk
          · have qK := hdoc.post (d,q) hdocOk
            have hq : good q := qK.2
            have hqt : q.tokens = p.tokens := qK.1
            dsimp only [] at he
            split at he
            · cases he; exact Nat.ne_of_beq_eq_false rfl
            · have hh := loop_after_success hq
              have hqt' : ((reset_state q).tryConsume .documentEnd).2.tokens = p.tokens := by
                rw [tryConsume_tokens]; exact hqt
              exact ih _ _ _ (by rwa [hqt']) (by rwa [hqt']) hh he
        · obtain ⟨d,q,hd,hpos,hpeek⟩ := deadDoc_pos p hdead
          rw [hd] at he
          dsimp only [] at he
          have hmiss : (reset_state q).peek? ≠ some .documentEnd := by
            change q.peek? ≠ _
            rw [hpeek,hp]
            intro hh
            exact hnotDoc (Option.some.inj hh)
          have ht : (reset_state q).tryConsume .documentEnd = (false,reset_state q) :=
            tc_miss rfl (by rwa [←L4YAML.Proofs.StreamShape.peek_tok rfl])
          change (if ((reset_state q).tryConsume .documentEnd).2.pos == p.pos then _ else _) = _ at he
          rw [ht] at he
          change (if q.pos == p.pos then _ else _) = _ at he
          rw [hpos] at he
          simp only [beq_self_eq_true,↓reduceIte] at he
          cases he
          exact Nat.ne_of_beq_eq_false rfl

lemma parser_noAlias (ts : L4YAML.Proofs.TokenGrammar.Toks) (track : Bool)
    (hp : PropsShaped ts) (hd : DirectivesClosed ts)
    (ha : anchorOk ts.toList []) (e : ScanError) (he : parseStream ts track = .error e) :
    e.ctorIdx ≠ 41 := by
  unfold parseStream at he
  simp only [bind,Except.bind] at he
  split at he
  · rename_i err hErr
    cases he
    unfold ParseState.expect at hErr
    split at hErr
    · split at hErr <;> first | cases hErr | contradiction
      all_goals exact Nat.ne_of_beq_eq_false rfl
    · cases hErr; exact Nat.ne_of_beq_eq_false rfl
  · rename_i p hOk
    let p0 : ParseState := {tokens := ts, trackPositions := track}
    have hgood : good p0 := by simpa [good,p0] using ha
    change p0.expect .streamStart "STREAM-START" = .ok p at hOk
    unfold ParseState.expect at hOk
    split at hOk
    · rename_i t hp0
      split at hOk
      · rename_i ht
        have ht' : t = .streamStart := eq_of_beq ht
        subst t
        cases hOk
        exact loop_noAlias _ _ _ _ hp hd (.inl (good_advance hgood hp0 (by intro n h; cases h))) _ he
      · cases hOk
    · cases hOk
#print axioms parser_noAlias

/-- Refusing a shape-valid token array with an undefined alias implies that
the serialization checker itself refuses the array's token events. -/
lemma refused {ts : L4YAML.Proofs.TokenGrammar.Toks} {e : ScanError}
    (hP : PropsShaped ts) (hD : DirectivesClosed ts)
    (hp : parseStream ts = .error e) (he : e.ctorIdx = 41) :
    checkFrom {} (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents ts) = false := by
  cases hc : checkFrom {} (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents ts)
  · rfl
  · exfalso
    unfold L4YAML.Proofs.Serialization.TokenEvents.tokenEvents at hc
    obtain ⟨s',hr,_⟩ := (checkFrom_go_iff ts.toList {} []).1 hc
    have ha : anchorOk ts.toList [] := runToks_anchorOk hr
    exact parser_noAlias ts false hP hD ha e hp he
#print axioms refused

end L4YAML.Tests.Guards.AliasFrontier
