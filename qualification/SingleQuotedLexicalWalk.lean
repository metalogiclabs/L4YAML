import Tests.Guards.Proofs.DoubleQuotedWalk
import L4YAML.Proofs.Production.Acceptance.Quoted
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction (peek_some_sp peek_some_has_more foldQuotedNewlines_prod)
open L4YAML.Proofs.Acceptance (peek_of_corr fuel_of_corr)
open L4YAML.Tests.Guards.QuotedSites (break_cases)
open L4YAML.Tests.Guards.DoubleQuotedWalk (fold_lt fold_ctors trailing_ctors chars_nil)
namespace L4YAML.Tests.Guards.SingleQuotedLexicalWalk

/-- Reading a single-quoted scalar's text up to its own closing quote.
    Doubled quotes consume two characters; all other characters retain
    exactly their local lexical predicate. -/
structure SQLex where
  eof : Bool
  ch : Char → Bool

namespace SQLex
def scan (L : SQLex) : List Char → Bool
  | [] => L.eof
  | '\'' :: '\'' :: cs => scan L cs
  | '\'' :: _ => true
  | c :: cs => L.ch c && scan L cs
def pos (L : SQLex) (s : SurfPos) : SurfPos := ⟨[],(L.scan s.chars).toNat⟩

structure Reads (L : SQLex) : Prop where
  ch : ∀ c, isNbJsonProp c ∨ c='\n' ∨ c='\r' → L.ch c=true

structure Raises (L : SQLex) (k : Nat) : Prop where
  eof : k=2 → L.eof=false
  ch : ∀ c, k=23 → isLineBreakBool c=false → isNbJsonBool c=false → L.ch c=false
  off : k≠0 ∧ k≠14 ∧ k≠20 ∧ k≠30

variable {L : SQLex}
lemma scan_cons {c : Char} (hn : c≠'\'') (cs : List Char) :
    L.scan (c::cs)=(L.ch c && L.scan cs) := by
  cases cs <;> simp [scan,hn]

lemma pos_eq {a m : SurfPos} (h : L.pos a=L.pos m) : L.scan a.chars=L.scan m.chars := by
  have h' := congrArg SurfPos.col h
  simp only [pos] at h'
  cases ha : L.scan a.chars <;> cases hm : L.scan m.chars <;> simp_all

lemma pos_ws (R : L.Reads) : WsInv L.pos := by
  constructor <;> intro cs col <;>
    simp [pos, scan_cons (by decide : ' '≠'\''),
      scan_cons (by decide : '\t'≠'\''),
      scan_cons (by decide : '\n'≠'\''),
      scan_cons (by decide : '\r'≠'\''),
      R.ch ' ' (.inl (by decide)),R.ch '\t' (.inl (by decide)),
      R.ch '\n' (.inr (.inl rfl)),R.ch '\r' (.inr (.inr rfl))]

lemma char_pos (R : L.Reads) {a m : SurfPos} (h : SNbSingleChar a m) : L.pos a=L.pos m := by
  cases h with
  | plain c rest col hj hn => simp [pos,scan_cons hn,R.ch c (.inl hj)]
  | escapedQuote rest col => rfl

lemma line_pos (R : L.Reads) {a m : SurfPos} (h : SNbSingleOneLine a m) : L.pos a=L.pos m := by
  induction h with
  | nil => rfl
  | cons => rename_i h1 _ ih; exact (char_pos R h1).trans ih

lemma text_pos (R : L.Reads) {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SNbSingleText n c a m) :
    L.pos a=L.pos m := by
  have hw := pos_ws R
  have multi : ∀ {a m : SurfPos}, SNbSingleMultiLine n a m → L.pos a=L.pos m := by
    intro a m h
    induction h with
    | single => exact line_pos R ‹SNbSingleOneLine _ _›
    | multi =>
      rename_i ih
      exact (line_pos R ‹SNbSingleOneLine _ _›).trans
        ((hw.sbbreak ‹SBBreak _ _›).trans ((hw.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›).trans
          ((hw.flowLinePrefix ‹SFlowLinePrefix n _ _›).trans ih)))
  cases c <;> simp only [SNbSingleText] at h
  all_goals first | exact multi h | exact line_pos R h

lemma notQuote_head {m : SurfPos} (h : NotQuote m) : m.chars.head? ≠ some '\'' := by
  intro he
  obtain ⟨cs,k⟩ := m
  cases cs with
  | nil => cases he
  | cons c r =>
    simp at he; subst c
    exact h r k rfl

lemma sq_reads (R : L.Reads) {n : Nat} {c : YamlContext} {rest : List Char} {col : Nat} {m : SurfPos}
    (h : SCSingleQuoted n c ⟨'\''::rest,col⟩ m) (hn : NotQuote m) : L.scan rest=true := by
  cases h with
  | mk =>
    cases ‹GLit '\'' ⟨'\''::rest,col⟩ _›
    have h1 := pos_eq (text_pos R ‹SNbSingleText n c _ _›)
    cases ‹GLit '\'' _ m›
    have hn' := notQuote_head hn
    simp only at hn'
    cases ‹List Char› with
    | nil => simpa [scan] using h1
    | cons x xs =>
      have hx : x≠'\'' := by simpa using hn'
      simpa [scan,hx] using h1
end SQLex

/-- The native single-quoted loop consumes a doubled quote exactly as the
    grammar does. A refused continuation or trailing check has a different
    constructor and cannot be confused with the two lexical refusals. -/
lemma loop_walk {L : SQLex} {k : Nat} (hw : WsInv L.pos) (hr : L.Raises k) (fuel : Nat) :
    ∀ (sc : ScannerState) (sp : SurfPos) (content : String) (startPos : YamlPos) (inFlow : Bool)
      (ci : Int) (ie : Nat) (e : ScanError), ScannerSurfCorr sc sp → sp.chars.length<fuel →
      collectSingleQuotedLoop sc content fuel startPos inFlow ci ie=.error e → e.ctorIdx=k →
      L.scan sp.chars=false := by
  induction fuel with
  | zero => intro sc sp content startPos inFlow ci ie e _ hl; exact absurd hl (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro sc sp content startPos inFlow ci ie e hcorr hl h hk
    unfold collectSingleQuotedLoop at h
    split at h
    · rename_i hpeek
      cases h; rw [chars_nil hcorr hpeek]; exact hr.eof hk.symm
    · rename_i hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hc1 := advance_non_newline_corr sc _ rest hcorr (peek_some_has_more hpeek) (by decide) (by decide)
      dsimp only [] at h
      split at h
      · rename_i hpeek2
        obtain ⟨rest2,hrest⟩ := peek_some_sp hc1 hpeek2
        obtain rfl : rest='\''::rest2 := congrArg SurfPos.chars hrest
        have hc2 := L4YAML.Proofs.Acceptance.advance_corr hc1 (by decide) (by decide)
        have hfalse := ih _ _ _ _ _ _ _ e hc2 (by simp only [List.length_cons] at hl; simp; omega) h hk
        simpa [SQLex.scan] using hfalse
      · cases h
    · rename_i c hne_quote hpeek
      obtain ⟨rest,rfl⟩ := peek_some_sp hcorr hpeek
      have hq : c≠'\'' := by rintro rfl; exact hne_quote rfl
      simp only [List.length_cons] at hl
      split at h
      · rename_i hlb
        simp only [bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
        split at h
        · rename_i hfold; cases h; exact absurd ((fold_ctors hfold).symm.trans hk).symm hr.off.1
        · rename_i fold_result hfold
          obtain ⟨folded,s_fold⟩ := fold_result
          obtain ⟨_,_,sp3,hbr,hem,hpre,hc3⟩ := foldQuotedNewlines_prod sc _ c hcorr hpeek hlb hfold
          have hinv := (hw.sbbreak hbr).trans ((hw.gstar_slEmpty hem).trans (hw.flowLinePrefix hpre))
          have hlt := fold_lt hbr hem hpre
          split at h
          · cases h; exact absurd hk.symm hr.off.2.1
          · split at h
            · cases h; exact absurd hk.symm hr.off.2.2.1
            · exact (SQLex.pos_eq hinv).trans
                (ih _ sp3 _ _ _ _ _ e hc3 (by simp only [List.length_cons] at hlt; omega) h hk)
      · rename_i hlb
        split at h
        · rename_i hctl; cases h
          rw [SQLex.scan_cons hq,hr.ch c hk.symm (by simpa using hlb) (by simpa using hctl),Bool.false_and]
        · have hc1 := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek)
            (by rintro rfl; exact hlb (by decide)) (by rintro rfl; exact hlb (by decide))
          rw [SQLex.scan_cons hq,ih _ _ _ _ _ _ _ e hc1 (by simp only []; omega) h hk,Bool.and_false]

lemma dispatch_walk {L : SQLex} {k : Nat} (hw : WsInv L.pos) (hr : L.Raises k) {p : ScannerState} {q : SurfPos}
    {e : ScanError} (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '\'')
    (h : scanNextToken_dispatchContent p '\''=.error e) (hk : e.ctorIdx=k) :
    ∃ rest, q=⟨'\''::rest,p.col⟩ ∧ L.scan rest=false := by
  obtain ⟨rest,rfl⟩ := peek_some_sp hq hpk
  refine ⟨rest,rfl,?_⟩
  have hc1 := advance_non_newline_corr p _ rest hq (peek_some_has_more hpk) (by decide) (by decide)
  cases hs : scanSingleQuoted p with
  | ok s' => simp [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] at h
  | error e' =>
    obtain rfl : e'=e := by
      simpa [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] using h
    unfold scanSingleQuoted at hs
    simp only [bind,Except.bind] at hs
    split at hs
    · rename_i hloop; cases hs
      exact loop_walk hw hr _ _ _ _ _ _ _ _ _ hc1 (advance_inputEnd p ▸ fuel_of_corr hc1) hloop hk
    · repeat' split at hs
      all_goals first
        | (cases hs; done)
        | (rename_i ht; cases hs; exact absurd ((trailing_ctors ht).symm.trans hk).symm hr.off.2.2.2)

lemma actual_walk {L : SQLex} {k n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos} {e : ScanError}
    (hR : L.Reads) (hr : L.Raises k) (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '\'')
    (hg : SCSingleQuoted n ctx q r) (hn : NotQuote r) (h : scanNextToken_dispatchContent p '\''=.error e) :
    e.ctorIdx≠k := by
  intro hk
  obtain ⟨rest,rfl,hf⟩ := dispatch_walk (SQLex.pos_ws hR) hr hq hpk h hk
  exact absurd (SQLex.sq_reads hR hg hn) (by simp [hf])

theorem single_two_sites {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '\'') (hg : SCSingleQuoted n ctx q r)
    (hn : NotQuote r) (h : scanNextToken_dispatchContent p '\''=.error e) :
    e.ctorIdx≠2 ∧ e.ctorIdx≠23 := by
  constructor
  · exact actual_walk (L:=⟨false,fun _ => true⟩) ⟨fun _ _ => rfl⟩
      ⟨fun _ => rfl,(fun _ hk _ _ => by cases hk),by decide⟩ hq hpk hg hn h
  · let L : SQLex := ⟨true,fun c => isNbJsonBool c || isLineBreakBool c⟩
    have hR : L.Reads := by
      constructor
      intro c hc
      rcases hc with hc|rfl|rfl
      · simp [L,(isNbJson_iff c).2 hc]
      · decide
      · decide
    exact actual_walk hR ⟨(fun hk => by cases hk),(fun c _ hb hj => by simp [L,hb,hj]),by decide⟩ hq hpk hg hn h

#print axioms single_two_sites
end L4YAML.Tests.Guards.SingleQuotedLexicalWalk

