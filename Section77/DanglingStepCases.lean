import DanglingContentRelay
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.ExplicitLineClosure
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.DanglingStepCases

/-- The exact successful landing from a dangling property park is on its
same line and preserves its token array, indentation and reservation. -/
lemma dangling_stale_landing {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hr : LastTokenReal s.tokens) (hd : danglingNodePos? s ≠ none) :
    p.line = s.line ∧ s.col ≤ p.col ∧ p.tokens = s.tokens ∧
      p.indents = s.indents ∧ p.simpleKey = s.simpleKey ∧ p.inFlow = false := by
  letI : L4YAML.Proofs.StreamContinuation.CanStep s := ⟨_, hstep⟩
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hc : 0 < sp.col := by rw [hcorr.col_eq]; exact hcol
  have hlev := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hf' : p.inFlow = false := by simpa [ScannerState.inFlow,hlev] using hf
  have hsflag := successful_dangling_next hd hpre hstep
  obtain ⟨mid,ws,land,hcases,_,_,_,_,_⟩ :=
    preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  rcases hcases with ⟨_,_,_,hland⟩ | ⟨_,hline,hind,hstale,_⟩
  · have hh := (hland (by omega) hf').2.2.1
    rw [hh] at hsflag; cases hsflag
  · have hh := hline hnic hr
    have hst := hstale hnic hska
    exact ⟨hh.1,preprocess_col_same hpre hh.1,hst.2.1,hind hnic,hst.1,hf'⟩

lemma flow_from_block_open_only {s q : ScannerState} {c : Char}
    (hf : s.inFlow = false)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some q)) :
    c = '[' ∨ c = '{' := by
  have hl : s.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals try contradiction
  all_goals simp_all

/-- The scanner's real next step from a dangling property park cannot
introduce a structural marker, block dash, explicit key, or flow closer.
The only alternatives are ordinary content, opening one flow collection,
or the colon's value processing. -/
lemma dangling_property_next_cases {input : String} {s p q : ScannerState} {c : Char} {t : PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hr : LastTokenReal s.tokens) (hd : danglingNodePos? s ≠ none)
    (ht : lastRealToken? s.tokens = some t) (htp : t.val.isNodeProperty = true) (htl : t.pos.line = s.line) :
    scanNextToken_dispatchContent (adOf p) c = .ok q ∨
    ((c = '[' ∨ c = '{') ∧ scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q)) ∨
    (c = ':' ∧ scanValue (adOf p) = .ok q) := by
  obtain ⟨hline,hc,htok,hind,hkey,hpf⟩ := dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have hadf := hadflow.trans hpf
  have hpLast : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
    rw [hadtok,htok,hadline,hline]
    exact L4YAML.Proofs.PropsRunLineCoupling.lastTokenIsNodePropertyOnLine_of_last ht htp htl
  obtain ⟨p',c',he,harms⟩ := step_arms hstep
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · have hz := structural_some_col hstr
    omega
  · exact .inr (.inl ⟨flow_from_block_open_only hadf hflow,hflow⟩)
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,hb⟩ | ⟨_,hb⟩ | ⟨hc,hb⟩
    · have hfalse := scanBlockEntry_ok_sameLine_false hb hadf
      simp [hpLast] at hfalse
    · have hfalse := scanKey_ok_sameLine_false hb hadf
      simp [hpLast] at hfalse
    · exact .inr (.inr ⟨hc,hb⟩)
  · exact .inl hcontent

/-- A reservation already filled on the colon's own line is not one of
the two phantom explicit-key cases that the scanner drops. -/
lemma filled_same_line_clear_keeps {s : ScannerState}
    (hp : s.simpleKey.possible = true)
    (hl : s.simpleKey.pos.line = s.line)
    (ho : s.simpleKey.pos.offset < s.offset) :
    (scanValueClearKey s).simpleKey.possible = true := by
  unfold scanValueClearKey
  split
  · rename_i l he
    have hne : (s.simpleKey.pos.offset == s.offset) = false := by
      simp; omega
    simp [hp,hne,hl]
  · exact hp

/-- Resolving a filled simple-key reservation at a later colon creates
a real key in the original reserved slot; no later scan can erase it. -/
lemma colon_resolution_writes_final_key {input : String} {s p q end_ : ScannerState}
    {raw : Array PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hp : p.simpleKey.possible = true)
    (hl : p.simpleKey.pos.line = p.line)
    (ho : p.simpleKey.pos.offset < p.offset)
    (hb : p.simpleKey.tokenIndex+1 < p.tokens.size)
    (htail : Tail q end_) (hpref : end_.tokens.toList <+: raw.toList) :
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  have hclear := filled_same_line_clear_keeps hp hl ho
  have hget := resolved_key_token h hf hclear hb
  let i := p.simpleKey.tokenIndex+1
  have hi : i < q.tokens.size := by
    by_cases hh : i < q.tokens.size
    · exact hh
    · rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ p.simpleKey.tokenIndex+1)] at hget
      cases hget
  have hslots := exact_trans (tail_exact (.step path hstep) htail).2 (prefix_exact hpref)
  have hir : i < raw.size := by obtain ⟨hsz,_⟩ := hslots; omega
  change q.tokens[i]? = _ at hget
  rw [Array.getElem?_eq_getElem hi] at hget
  rw [show p.simpleKey.tokenIndex+1 = i by rfl,Array.getElem?_eq_getElem hir]
  rcases hslots.2 i hi with he | ⟨hph,_⟩
  · rw [he]; exact hget
  · rw [Option.some.inj hget] at hph; cases hph

#print axioms filled_same_line_clear_keeps
#print axioms colon_resolution_writes_final_key
#print axioms dangling_stale_landing
#print axioms dangling_property_next_cases
end L4YAML.Tests.Guards.DanglingStepCases
