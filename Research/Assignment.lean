module
import all L4YAML.Proofs.Parser.StreamCompleteness
public import L4YAML.Proofs.Parser.TokenGrammar
import L4YAML.Proofs.Parser.ParserWellBehaved
public import L4YAML.Parser.Composition

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Induction adapted from L4YAML/Proofs/Parser/StreamCompleteness.lean
at f11dacc0. The new conclusion accounts for each output in order.
-/
namespace L4YAML.Proofs.TokenGrammar
open L4YAML L4YAML.TokenParser L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents

@[expose] public section Definitions
abbrev Meaning := Nat → Nat → YamlDocument → Prop

/-- The remaining document obligation on grammar spans. -/
def Adequate (ts : Toks) (D : Meaning) : Prop :=
  ∀ i m (p q : ParseState) d, TG ts .document i m → p.tokens = ts → p.pos = i →
    parseDocument p = .ok (d,q) → q.pos = m → D i m d

/-- Grammar only. No scanner, parse state or parser call. -/
inductive Assigned (ts : Toks) (D : Meaning) : StreamState → Nat → Nat → List YamlDocument → Prop where
  | done {st i} : (tok ts i = some .streamEnd ∨ tok ts i = none) → Assigned ts D st i i []
  | suffix {st i j ds} : tok ts i = some .documentEnd →
      Assigned ts D .afterDocumentEnd (i+1) j ds → Assigned ts D st i j ds
  | more {st : StreamState} {i m j t d ds} :
      tok ts i = some t → t ≠ .documentEnd → t ≠ .streamEnd →
      st.validNextToken t = true → TG ts .document i m → i < m →
      tok ts m ≠ some .documentEnd → D i m d →
      Assigned ts D .afterDocument m j ds → Assigned ts D st i j (d::ds)
  | closed {st : StreamState} {i m j t d ds} :
      tok ts i = some t → t ≠ .documentEnd → t ≠ .streamEnd →
      st.validNextToken t = true → TG ts .document i m →
      tok ts m = some .documentEnd → D i m d →
      Assigned ts D .afterDocumentEnd (m+1) j ds → Assigned ts D st i j (d::ds)

def Produces (ts : Toks) (D : Meaning) (st : StreamState) (i j : Nat)
    (a : Array YamlDocument) (r : Except ScanError (Array YamlDocument)) : Prop :=
  ∃ out ds, r = .ok out ∧ out.toList = a.toList ++ ds ∧ Assigned ts D st i j ds

/-- Overapproximation of reachable document boundaries. Only the initial
state, consuming a document suffix and the actual post-document reset
are allowed. No output-equality hypothesis is put into this invariant. -/
def cleared (p : ParseState) : ParseState :=
  { p with anchors := #[], anchorIndex := .empty, declaredAnchors := #[],
           declaredIndex := .empty, nodePositions := #[], currentPath := #[] }

inductive BoundaryState (ts : Toks) : ParseState → Prop where
  | initial : BoundaryState ts {tokens := ts, pos := 1}
  | suffix {p} : BoundaryState ts p → p.peek? = some .documentEnd → BoundaryState ts p.advance
  | next {p q d} : BoundaryState ts p → parseDocument p = .ok (d,q) → BoundaryState ts (cleared q)

lemma clean_start {ts p} (h : BoundaryState ts p) :
    p.nodePositions = #[] ∧ p.anchors = #[] ∧ p.declaredAnchors = #[] ∧ p.currentPath = #[] := by
  induction h with
  | initial => exact ⟨rfl,rfl,rfl,rfl⟩
  | suffix _ _ ih => exact ih
  | next => exact ⟨rfl,rfl,rfl,rfl⟩

def BoundaryAdequate (ts : Toks) (D : Meaning) : Prop :=
  ∀ i m (p q : ParseState) d, TG ts .document i m → p.tokens = ts → p.pos = i →
    BoundaryState ts p → parseDocument p = .ok (d,q) → q.pos = m → D i m d

end Definitions

lemma prepend_doc {ts D st i j st' k a r d}
    (introDoc : ∀ ds, Assigned ts D st' k j ds → Assigned ts D st i j (d::ds))
    (h : Produces ts D st' k j (Array.push a d) r) : Produces ts D st i j a r := by
  obtain ⟨out, ds, hr, he, hd⟩ := h
  exact ⟨out, d::ds, hr, by simpa using he, introDoc ds hd⟩

set_option maxHeartbeats 2000000 in
lemma stream_assigned {ts : Toks} {D : Meaning} (okD : BoundaryAdequate ts D) {s : Sym} {i j : Nat} (hS : PerTokenOk ts) (h : TG ts s i j) :
    (match s with
      | .stream st => ∀ ps docs fuel, SInv ts ps i st → j - i ≤ fuel → j ≤ ts.size → BoundaryState ts ps →
          Produces ts D st i j docs (parseStreamLoop ps docs st fuel)
      | _ => True) := by
  induction h with
  | stream_end he =>
    rename_i st i0
    intro ps docs fuel hinv _ _ _
    have endProof := Assigned.done (D := D) (st := st) he
    cases fuel with
    | zero => exact ⟨docs, [], rfl, by simp, endProof⟩
    | succ f =>
      unfold parseStreamLoop
      rw [peek_tok hinv.1, hinv.2.1]
      rcases he with he | he <;> rw [he] <;> exact ⟨docs, [], rfl, by simp, endProof⟩
  | stream_docEnd he hr ih =>
    rename_i st i0 j0
    intro ps docs fuel hinv hf hj hbnd
    have hle := tg_le hr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold parseStreamLoop
    rw [peek_tok hinv.1, hinv.2.1, he]
    simp only [tryConsume_docEnd_hit' hinv.1 hinv.2.1 he]
    have hlt := tok_some_lt he
    obtain ⟨out, ds, hr0, ho, hd⟩ := ih ps.advance docs f
      ⟨by simp [ParseState.advance, hinv.1], by simp [ParseState.advance, hinv.2.1], by omega,
       by omega, notDirBefore_of he rfl, envReset_after_docEnd he⟩ (by omega) hj (.suffix hbnd (by rw [peek_tok hinv.1, hinv.2.1, he]))
    exact ⟨out, ds, hr0, ho, .suffix he hd⟩
  | stream_doc ht hne1 hne2 hvalid hdoc hlt hnde hr _ ihr =>
    rename_i i0 m0 j0 t st
    intro ps docs fuel hinv hf hj hbnd
    have hle := tg_le hr
    have hdm := tg_le hdoc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hpre : DocPre ts i0 := docPre_of hinv hvalid ht hdoc (Or.inl hlt)
    obtain ⟨doc, ps', hpd, htk', hp'⟩ :=
      parseDocument_ok hS hdoc hinv.1 hinv.2.1 (by omega) hinv.2.2.2.1 hpre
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
         · refine prepend_doc (d := doc) (fun _ tail => .more ht hne1 hne2 hvalid hdoc hlt hnde
             (okD _ _ _ _ _ hdoc hinv.1 hinv.2.1 hbnd hpd hp') tail) ?_
           refine ihr _ (docs.push doc) f ?_ (by omega) hj (.next hbnd hpd)
           exact ⟨htk', hp', by omega, by omega, hafter⟩)
  | stream_docTerminated ht hne1 hne2 hvalid hdoc hend hr _ ihr =>
    rename_i i0 m0 j0 t st
    intro ps docs fuel hinv hf hj hbnd
    have hle := tg_le hr
    have hdm := tg_le hdoc
    have hlt := tok_some_lt hend
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hpre : DocPre ts i0 := docPre_of hinv hvalid ht hdoc (Or.inr ⟨hend, hne1⟩)
    obtain ⟨doc, ps', hpd, htk', hp'⟩ :=
      parseDocument_ok hS hdoc hinv.1 hinv.2.1 (by omega) hinv.2.2.2.1 hpre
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
         · refine prepend_doc (d := doc) (fun _ tail => .closed ht hne1 hne2 hvalid hdoc hend
             (okD _ _ _ _ _ hdoc hinv.1 hinv.2.1 hbnd hpd hp') tail) ?_
           refine ihr _ (docs.push doc) f ?_ (by omega) hj
             (.suffix (.next hbnd hpd) (by
               exact (peek_tok (ps := resetDoc ps') htk').trans
                 (show tok ts ps'.pos = some .documentEnd by rw [hp',hend])))
           exact ⟨htk', by simp [ParseState.advance, hp'], by omega, by omega,
             notDirBefore_of hend rfl, envReset_after_docEnd hend⟩)
  | _ => trivial

public lemma parseStream_boundary (ts : Array (Positioned YamlToken))
    (h_shape : TokenGrammar ts) (h_state : TokenStateOk ts) :
    ∀ D, BoundaryAdequate ts D → Produces ts D .initial 1 (ts.size - 1) #[] (parseStream ts) := by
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
  exact stream_assigned okD h_state hstream _ #[] ts.size
    ⟨rfl, rfl, by omega, by omega, hnd, envReset_one h0⟩ (by omega) (by omega) .initial

public lemma parseStream_assigned (ts : Toks) (hg : TokenGrammar ts) (hw : TokenStateOk ts)
    (D : Meaning) (h : Adequate ts D) :
    Produces ts D .initial 1 (ts.size - 1) #[] (parseStream ts) :=
  parseStream_boundary ts hg hw D (fun i m p q d g ht hp _ => h i m p q d g ht hp)

#print axioms parseStream_boundary

#print axioms parseStream_assigned

@[expose] public def decodeDirective : Option YamlToken → Option Directive
  | some (.versionDirective a b) => some (.yaml (toString a ++ toString "." ++ toString b))
  | some (.tagDirective h pre) => some (.tag h pre)
  | _ => none

@[expose] public def directiveView (ts : Toks) (i d : Nat) : List Directive :=
  (List.range' i (d-i)).filterMap fun p => decodeDirective (tok ts p)

lemma directiveView_step (ts : Toks) {i d : Nat} (h : i < d) :
    directiveView ts i d =
      (decodeDirective (tok ts i)).toList ++ directiveView ts (i+1) d := by
  unfold directiveView
  rw [show d - i = (d - (i + 1)) + 1 by omega, List.range'_succ]
  cases he : decodeDirective (tok ts i) <;> simp [he]

lemma exactDirLoop {ts : Toks} {s : Sym} {i d : Nat} (h : TG ts s i d) :
    (match s with
      | .directives =>
        ∀ (f : Nat → ParseState × Array Directive → Id (ForInStep (ParseState × Array Directive)))
          (_ : ∀ k ps dirs a b, ps.peek? = some (.versionDirective a b) →
            f k (ps, dirs) = .yield (ps.advance,
              dirs.push (.yaml (toString a ++ toString "." ++ toString b))))
          (_ : ∀ k ps dirs h pre, ps.peek? = some (.tagDirective h pre) →
            f k (ps, dirs) = .yield (ps.advance, dirs.push (.tag h pre)))
          (_ : ∀ k ps dirs, isDirective ps.peek? = false → f k (ps, dirs) = .done (ps, dirs))
          (ps : ParseState) (dirs : Array Directive) (n k : Nat),
          ps.tokens = ts → ps.pos = i → d - i ≤ n →
          ∃ dirs', forIn (List.range' k n) (ps, dirs) f = (({ ps with pos := d } : ParseState), dirs') ∧
            dirs'.toList = dirs.toList ++ directiveView ts i d
      | _ => True) := by
  induction h with
  | directives_nil hn =>
    rename_i i0
    intro f _ _ hother ps dirs n k htk hp _
    have hpk : ps.peek? = tok ts i0 := by rw [peek_tok htk, hp]
    refine ⟨dirs, ?_, by simp [directiveView]⟩
    subst hp
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.range'_succ, List.forIn_cons, hother k ps dirs (by rw [hpk]; exact hn)]
      rfl
  | directives_cons hd hr ih =>
    rename_i i0 d0
    intro f hver htag hother ps dirs n k htk hp hn
    have hle := tg_le hr
    have hpk : ps.peek? = tok ts i0 := by rw [peek_tok htk, hp]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [List.range'_succ, List.forIn_cons]
    have hadv : ps.advance.pos = i0 + 1 := by simp [ParseState.advance, hp]
    rcases ho : tok ts i0 with _ | t <;> (try cases t) <;> simp [ho, isDirective] at hd
    · -- %YAML
      rename_i a b
      obtain ⟨dirs', hrec, eq⟩ := ih f hver htag hother ps.advance
        (dirs.push (.yaml (toString a ++ toString "." ++ toString b))) n' (k + 1) htk hadv (by omega)
      rw [hver k ps dirs a b (hpk.trans ho)]
      refine ⟨dirs', hrec, ?_⟩
      rw [directiveView_step ts (by omega), ho]
      simpa [decodeDirective, List.append_assoc] using eq
    · -- %TAG
      rename_i h0 pre0
      obtain ⟨dirs', hrec, eq⟩ := ih f hver htag hother ps.advance
        (dirs.push (.tag h0 pre0)) n' (k + 1) htk hadv (by omega)
      rw [htag k ps dirs h0 pre0 (hpk.trans ho)]
      refine ⟨dirs', hrec, ?_⟩
      rw [directiveView_step ts (by omega), ho]
      simpa [decodeDirective, List.append_assoc] using eq
  | _ => trivial

lemma directives_exact {ts : Toks} {ps : ParseState} {i d : Nat} (hd : TG ts .directives i d)
    (htk : ps.tokens = ts) (hp : ps.pos = i) (hb : d ≤ ts.size) :
    ∃ dirs : Array Directive, parseDirectives ps = (dirs, ({ ps with pos := d } : ParseState)) ∧
      dirs.toList = directiveView ts i d := by
  have key := exactDirLoop hd
  simp only [] at key
  obtain ⟨dirs', hloop, eq⟩ := key
    (fun _ (s : ParseState × Array Directive) => match s.1.peek? with
      | some (.versionDirective major minor) =>
        ForInStep.yield (s.1.advance,
          s.2.push (.yaml (toString major ++ toString "." ++ toString minor)))
      | some (.tagDirective handle tagPrefix) =>
        ForInStep.yield (s.1.advance, s.2.push (.tag handle tagPrefix))
      | _ => ForInStep.done (s.1, s.2))
    (by intro k ps dirs a b hpk; simp only [hpk])
    (by intro k ps dirs h pre hpk; simp only [hpk])
    (by
      intro k ps dirs hnd
      rcases ho : ps.peek? with _ | t <;> (try cases t) <;> simp [isDirective, ho] at hnd ⊢)
    ps #[] (ps.tokens.size - ps.pos) 0 htk hp (by rw [htk, hp]; omega)
  refine ⟨dirs', ?_, by simpa using eq⟩
  unfold parseDirectives
  simp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel, Nat.sub_zero]
  erw [hloop]


/-- The parser-independent part of a document contract. This currently
constrains the unadorned scalar and the explicit empty document cases. -/
@[expose] public def RootFacts (ts : Toks) : Meaning := fun i m doc =>
  ∀ d e, TG ts .directives i d → DirectiveHandlesUnique ts i d →
    DocStart ts i d e → TG ts .node e m → d ≤ ts.size →
      doc.directives.toList = directiveView ts i d ∧
      (∀ c style, tok ts e = some (.scalar c style) →
        doc.value = .scalar { content := c, style }) ∧
      (tok ts e = some .streamEnd ∨ tok ts e = some .documentEnd ∨ tok ts e = none →
        doc.value = .scalar { content := "", style := .plain })

lemma prepare_view {ts : Toks} {ps : ParseState} {i d e : Nat} (hd : TG ts .directives i d)
    (hunique : DirectiveHandlesUnique ts i d) (hds : DocStart ts i d e)
    (htk : ps.tokens = ts) (hp : ps.pos = i) (hb : d ≤ ts.size)
     :
    ∃ dirs ps', prepareDocumentState ps = .ok (dirs, ps') ∧ ps'.peek? = tok ts e ∧ dirs.toList = directiveView ts i d := by
  obtain ⟨dirs, hdirs, hhandles, hmem⟩ := parseDirectives_ok hd htk hp hb
  obtain ⟨ys,hy,ey⟩ := directives_exact hd htk hp hb
  have hfull : dirs.toList = directiveView ts i d := by
    have eq := congrArg Prod.fst (hdirs.symm.trans hy)
    exact (congrArg Array.toList (show dirs = ys from eq)).trans ey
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
    rw [hpkR, hds]
    simp only [show (some YamlToken.documentStart == some YamlToken.documentStart) = true from rfl,
      ↓reduceIte, hpp, Option.map, htc, hpk2, hgd]
    rcases ho : tok ts (d + 1) with _ | t <;> (try cases t)
    all_goals first
      | (have hl := hline (by rw [ho]; rfl)
         unfold lineAt at hl
         simp only [beq_eq_false_iff_ne.2 hl, Bool.false_eq_true, ↓reduceIte]
         exact ⟨dirs, _, rfl, hpk2.trans ho, hfull⟩)
      | exact ⟨dirs, _, rfl, hpk2.trans ho, hfull⟩
  · let r : ParseState := { ps with pos := e, tagHandles := T }
    have hr : r.peek? = tok ts e := peek_tok (ps := r) htk
    rw [hr, beq_docStart_false hne, tryConsume_docStart_miss' (ps := r) htk rfl hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨dirs, r, rfl, hr, hfull⟩


lemma scalar_node {r : ParseState} {n c style} (hk : r.peek? = some (.scalar c style)) :
    ∃ q, parseNode r (n+1) = .ok (.scalar { content := c, style },q) := by
  have hskip : parseNodeProperties r = .ok ({},r) := by
    apply parseNodeProperties_skip
    rw [hk]
    simp
  have hv : validateNodeProps r r.pos {} = .ok () := by
    unfold validateNodeProps
    rw [hk]
    rfl
  unfold parseNode
  simp only [hk, hskip, bind, Except.bind, hv]
  unfold parseNodeContent
  rw [hk]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 1200000 in
public lemma scalar_adequate (ts : Toks) : Adequate ts (RootFacts ts) := by
  intro i m p q doc _ ht hi hread _ d e hd hu hstart _ hb
  obtain ⟨dirs,r,hr,hk,hdirs⟩ := prepare_view hd hu hstart ht hi hb
  unfold parseDocument at hread
  simp only [hr, bind, Except.bind] at hread
  constructor
  · cases hn : parseNode r (4 * r.tokens.size + 4) with
    | error err =>
      rcases he : r.peek? with _ | t <;> (try cases t) <;>
        simp [he, hn] at hread <;> simp [← hread.1, hdirs]
    | ok pair =>
      obtain ⟨v,r'⟩ := pair
      rcases he : r.peek? with _ | t <;> (try cases t) <;>
        simp [he, hn] at hread <;> simp [← hread.1, hdirs]
  rw [hk] at hread
  constructor
  · intro c style hc
    obtain ⟨z,hz⟩ := scalar_node (n := 4 * r.tokens.size + 3) (hk.trans hc)
    simp only [hc, hz, Except.ok.injEq, Prod.mk.injEq] at hread
    exact congrArg YamlDocument.value hread.1.symm
  · intro he
    rcases he with he | he | he <;>
      simp only [he, Except.ok.injEq, Prod.mk.injEq] at hread <;>
      exact congrArg YamlDocument.value hread.1.symm

public lemma scalar_stream (ts : Toks) (hg : TokenGrammar ts) (hw : TokenStateOk ts) :
    Produces ts (RootFacts ts) .initial 1 (ts.size - 1) #[] (parseStream ts) :=
  parseStream_assigned ts hg hw _ (scalar_adequate ts)
#print axioms scalar_stream


namespace Boundary
def mark (t : YamlToken) : Positioned YamlToken := ⟨default,t,default⟩
def tokens : Toks := #[mark .streamStart, mark .documentStart, mark .streamEnd]
def clean : ParseState := {tokens := tokens, pos := 1}
def stale : ParseState := {clean with nodePositions := #[(#[],default,default)]}

lemma stale_unreachable : ¬ BoundaryState tokens stale := by
  intro h
  have eq := congrArg Array.size (clean_start h).1
  change 1 = 0 at eq
  contradiction
#print axioms stale_unreachable

lemma span : TG tokens .document 1 2 := by
  refine TG.document (d := 1) (e := 2) (.directives_nil rfl) ?_
    (Or.inl ⟨rfl,rfl,?_⟩) (.node (.props_none rfl) ?_ (.content_empty rfl))
  · exact (List.nodup_nil)
  · intro h
    change false = true at h
    contradiction
  · intro h
    omega

def observation (p : ParseState) : Option (Nat × Nat) :=
  match parseDocument p with
  | .ok (d,q) => some (q.pos,d.nodePositions.size)
  | .error _ => none

/-- A diagnostic only. No public run starts from the stale state. -/
lemma observed : observation clean = some (2,0) ∧ observation stale = some (2,1) := by
  native_decide

lemma realizes {D : Meaning} (h : Adequate tokens D) {p : ParseState} (ht : p.tokens = tokens)
    (hp : p.pos = 1) {n : Nat} (ho : observation p = some (2,n)) :
    ∃ d, D 1 2 d ∧ d.nodePositions.size = n := by
  cases hd : parseDocument p with
  | error e => simp [observation,hd] at ho
  | ok pair =>
    obtain ⟨d,q⟩ := pair
    simp [observation,hd] at ho
    exact ⟨d,h _ _ _ _ _ span ht hp hd ho.1,ho.2⟩

lemma not_functional (D : Meaning) (h : Adequate tokens D) :
    ¬ ∀ a b, D 1 2 a → D 1 2 b → a = b := by
  intro unique
  obtain ⟨a,ha,h0⟩ := realizes h rfl rfl observed.1
  obtain ⟨b,hb,h1⟩ := realizes h rfl rfl observed.2
  rw [unique a b ha hb, h1] at h0
  contradiction
#print axioms not_functional
end Boundary

end L4YAML.Proofs.TokenGrammar
