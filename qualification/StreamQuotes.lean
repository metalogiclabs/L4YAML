import GrammarQuoteAcceptance
import GrammarStreamClosure
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Acceptance
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarQuoteAcceptance
namespace L4YAML.Tests.Guards.StreamQuotes

/-- Whitespace transport, with the same transitions as UniqueFlow.WsInv,
    specialized to predicates on the unconsumed suffix. -/
structure Stable (f : SurfPos → Prop) : Prop where
  space : ∀ cs col, f ⟨' ' :: cs, col⟩ = f ⟨cs, col + 1⟩
  tab : ∀ cs col, f ⟨'\t' :: cs, col⟩ = f ⟨cs, col + 1⟩
  lf : ∀ cs col, f ⟨'\n' :: cs, col⟩ = f ⟨cs, 0⟩
  cr : ∀ cs col, f ⟨'\r' :: cs, col⟩ = f ⟨cs, 0⟩

namespace Stable

variable {f : SurfPos → Prop} (hf : Stable f)
include hf

lemma sswhite {a m : SurfPos} (h : SSWhite a m) : f a = f m := by
  cases h
  · exact hf.space _ _
  · exact hf.tab _ _

lemma gstar_sswhite {a m : SurfPos} (h : GStar SSWhite a m) : f a = f m := by
  induction h with
  | nil => rfl
  | cons => rename_i h₁ _ ih; exact (hf.sswhite h₁).trans ih

lemma sbbreak {a m : SurfPos} (h : SBBreak a m) : f a = f m := by
  cases h
  · exact (hf.cr _ _).trans (hf.lf _ _)
  · exact hf.cr _ _
  · exact hf.lf _ _

lemma sindent {n : Nat} {a m : SurfPos} (h : SIndent n a m) : f a = f m := by
  induction h with
  | zero => rfl
  | succ => rename_i ih; exact (hf.space _ _).trans ih

lemma sepInLine {a m : SurfPos} (h : SSeparateInLine a m) : f a = f m := by
  cases h with
  | whites => cases ‹GPlus SSWhite _ _› with
    | mk => exact (hf.sswhite ‹SSWhite _ _›).trans (hf.gstar_sswhite ‹GStar SSWhite _ _›)
  | startOfLine => rfl

lemma flowLinePrefix {n : Nat} {a m : SurfPos} (h : SFlowLinePrefix n a m) : f a = f m := by
  cases h with
  | mk =>
    refine (hf.sindent ‹SIndent n _ _›).trans ?_
    cases ‹GOpt SSeparateInLine _ _› with
    | none => rfl
    | some => exact hf.sepInLine ‹SSeparateInLine _ _›

lemma slEmpty {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SLEmpty n c a m) : f a = f m := by
  cases h with
  | block =>
    refine Eq.trans ?_ (hf.sbbreak ‹SBBreak _ _›)
    cases ‹GOpt (SIndentLe n) _ _› with
    | none => rfl
    | some => obtain ⟨_, _, h⟩ := ‹SIndentLe n _ _›; exact hf.sindent h
  | flow =>
    refine Eq.trans ?_ (hf.sbbreak ‹SBBreak _ _›)
    cases ‹GOpt (SFlowLinePrefix n) _ _› with
    | none => rfl
    | some => exact hf.flowLinePrefix ‹SFlowLinePrefix n _ _›
  | flowLt =>
    obtain ⟨_, _, h⟩ := ‹SIndentLt n _ _›
    exact (hf.sindent h).trans (hf.sbbreak ‹SBBreak _ _›)

lemma gstar_slEmpty {n : Nat} {c : YamlContext} {a m : SurfPos} (h : GStar (SLEmpty n c) a m) :
    f a = f m := by
  induction h with
  | nil => rfl
  | cons => rename_i h₁ _ ih; exact (hf.slEmpty h₁).trans ih

end Stable

inductive Valid : Bool → SurfPos → Prop where
  | double {q r} : DQCharOk q r → Valid true r → Valid true q
  | single {q r} : SQCharOk q r → Valid false r → Valid false q
  | newline {m c cs col} : isLineBreakBool c=true → Valid m ⟨cs,0⟩ → Valid m ⟨c::cs,col⟩
  | escaped {c cs col} : isLineBreakBool c=true → Valid true ⟨c::cs,col+1⟩ →
      Valid true ⟨'\\'::c::cs,col⟩
  | dq {cs col} : Valid true ⟨'"'::cs,col⟩
  | sq {cs col} : cs.head?≠some '\'' → Valid false ⟨'\''::cs,col⟩

lemma stable (m : Bool) : Stable (Valid m) := by
  constructor
  · intro cs col
    apply propext
    constructor
    · intro h
      cases h with
      | double h ht => cases h; exact ht
      | single h ht => cases h; exact ht
      | newline h _ => cases h
    · intro h
      cases m
      · exact .single (.plain _ _ _ (by decide) (by decide)) h
      · exact .double (.plain _ _ _ (by decide) (by decide) (by decide)) h
  · intro cs col
    apply propext
    constructor
    · intro h
      cases h with
      | double h ht => cases h; exact ht
      | single h ht => cases h; exact ht
      | newline h _ => cases h
    · intro h
      cases m
      · exact .single (.plain _ _ _ (by decide) (by decide)) h
      · exact .double (.plain _ _ _ (by decide) (by decide) (by decide)) h
  · intro cs col
    apply propext
    constructor
    · intro h
      cases h with
      | double h ht => cases h with | plain _ _ _ hj _ _ => exact (isNbJson_ne_lf hj rfl).elim
      | single h ht => cases h with | plain _ _ _ hj _ => exact (isNbJson_ne_lf hj rfl).elim
      | newline _ ht => exact ht
    · exact .newline (by decide)
  · intro cs col
    apply propext
    constructor
    · intro h
      cases h with
      | double h ht => cases h with | plain _ _ _ hj _ _ => exact (isNbJson_ne_cr hj rfl).elim
      | single h ht => cases h with | plain _ _ _ hj _ => exact (isNbJson_ne_cr hj rfl).elim
      | newline _ ht => exact ht
    · exact .newline (by decide)

lemma folded {m : Bool} {n : Nat} {q a b r : SurfPos} (hl : SBBreak q a)
    (he : GStar (SLEmpty n .flowIn) a b) (hp : SFlowLinePrefix n b r) :
    Valid m q=Valid m r :=
  ((stable m).sbbreak hl).trans (((stable m).gstar_slEmpty he).trans ((stable m).flowLinePrefix hp))

lemma double_break {n : Nat} {q r : SurfPos} (h : SSDoubleBreak n q r) (ht : Valid true r) : Valid true q := by
  cases h with
  | flowFold _ _ _ hl he hp => rwa [folded hl he hp]
  | escaped _ h =>
    cases h with
    | mk _ _ _ _ _ hw hs hl he hp =>
      rw [(stable true).gstar_sswhite hw]
      rw [←folded hl he hp] at ht
      cases hs; cases hl <;> exact .escaped (by decide) ht

lemma double_line {q r : SurfPos} (h : SNbDoubleOneLine q r) (ht : Valid true r) : Valid true q := by
  induction h with
  | nil => exact ht
  | cons _ _ _ h _ ih => exact .double (dq_char_ok h) (ih ht)

lemma double_multi {q r : SurfPos} {n : Nat} (h : SNbDoubleMultiLine n q r) (ht : Valid true r) : Valid true q := by
  induction h with
  | single _ _ h => exact double_line h ht
  | multi _ _ _ _ _ h hl _ ih => exact double_line h (double_break hl (ih ht))

lemma double_text {q r : SurfPos} {n : Nat} {ctx : YamlContext} (h : SNbDoubleText n ctx q r) (ht : Valid true r) : Valid true q := by
  cases ctx <;> first | exact double_line h ht | exact double_multi h ht

lemma single_line {q r : SurfPos} (h : SNbSingleOneLine q r) (ht : Valid false r) : Valid false q := by
  induction h with
  | nil => exact ht
  | cons _ _ _ h _ ih => exact .single (sq_char_ok h) (ih ht)

lemma single_multi {q r : SurfPos} {n : Nat} (h : SNbSingleMultiLine n q r) (ht : Valid false r) : Valid false q := by
  induction h with
  | single _ _ h => exact single_line h ht
  | multi _ _ _ _ _ _ h hl he hp _ ih => apply single_line h; rw [folded hl he hp]; exact ih ht

lemma single_text {q r : SurfPos} {n : Nat} {ctx : YamlContext} (h : SNbSingleText n ctx q r) (ht : Valid false r) : Valid false q := by
  cases ctx <;> first | exact single_line h ht | exact single_multi h ht


lemma fold_progress {m : Bool} {s u : ScannerState} {q : SurfPos} {c : Char} {f : String}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some c) (hl : isLineBreakBool c=true)
    (hf : foldQuotedNewlines s=.ok (f,u)) (hv : Valid m q) :
    ∃ r, ScannerSurfCorr u r ∧ Valid m r ∧ r.chars.length<q.chars.length := by
  obtain ⟨a,b,r,h1,h2,h3,hr⟩ := L4YAML.Proofs.ScalarProduction.foldQuotedNewlines_prod s q c hc hp hl hf
  rw [folded h1 h2 h3] at hv
  have hlt : a.chars.length<q.chars.length := by cases h1 <;> simp <;> omega
  exact ⟨r,hr,hv,Nat.lt_of_le_of_lt ((sFlowLinePrefix_suffix h3).trans
    (gstar_suffix (fun _ _ => sLEmpty_suffix) h2)).length_le hlt⟩

def Remaining (e : ScanError) : Prop := e.ctorIdx=0 ∨ e.ctorIdx=14 ∨ e.ctorIdx=20 ∨ e.ctorIdx=30

lemma fold_error {s : ScannerState} {e : ScanError} (h : foldQuotedNewlines s=.error e) : Remaining e := by
  unfold foldQuotedNewlines at h
  simp only [bind,Except.bind,throw,pure,Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals rename_i he; cases he; exact .inl rfl

lemma double_loop {s : ScannerState} {q : SurfPos} {e : ScanError} {fuel : Nat}
    (hc : ScannerSurfCorr s q) (hv : Valid true q) (hf : q.chars.length<fuel)
    (v : String) (start : YamlPos) (flow : Bool) (ind : Int) (iend pl : Nat)
    (h : collectDoubleQuotedLoop s v fuel start flow ind iend pl=.error e) : Remaining e := by
  induction fuel generalizing s q v pl with
  | zero => omega
  | succ fuel ih =>
    cases hv with
    | double ha ht =>
      obtain ⟨_,_,_,he,hc',_⟩ := collectDoubleQuotedLoop_step s ha hc v fuel start flow ind iend pl
      rw [he] at h
      exact ih hc' ht (by have := ha.length_lt; omega) _ _ h
    | dq => rw [collectDoubleQuotedLoop,(peek_of_corr hc).1] at h; contradiction
    | @newline _ c cs col hl ht =>
      have hp := (peek_of_corr hc).1
      have hn : c≠'"' := by intro hh; subst c; cases hl
      have hb : c≠'\\' := by intro hh; subst c; cases hl
      rw [collectDoubleQuotedLoop,hp] at h
      simp [hl,bind,Except.bind] at h
      cases he : foldQuotedNewlines s with
      | error e' => rw [he] at h; cases h; exact fold_error he
      | ok a =>
        obtain ⟨f,u⟩ := a
        obtain ⟨r,hr,hv',hlt⟩ := fold_progress hc hp hl he (.newline hl ht)
        rw [he] at h
        simp only at h
        split at h
        · cases h; exact .inr (.inl rfl)
        split at h
        · cases h; exact .inr (.inr (.inl rfl))
        exact ih hr hv' (by omega) _ _ h
    | @escaped c cs col hl ht =>
      have ha := advance_corr hc (by decide) (by decide)
      have hp := (peek_of_corr ha).1
      simp only [collectDoubleQuotedLoop,(peek_of_corr hc).1,hp,hl,ite_true,bind,Except.bind] at h
      cases he : foldQuotedNewlines s.advance with
      | error e' => rw [he] at h; cases h; exact fold_error he
      | ok a =>
        obtain ⟨f,u⟩ := a
        obtain ⟨r,hr,hv',hlt⟩ := fold_progress ha hp hl he ht
        rw [he] at h
        simp only at h
        split at h
        · cases h; exact .inr (.inl rfl)
        split at h
        · cases h; exact .inr (.inr (.inl rfl))
        exact ih hr hv' (by simp at hlt hf; omega) _ _ h

lemma single_loop {s : ScannerState} {q : SurfPos} {e : ScanError} {fuel : Nat}
    (hc : ScannerSurfCorr s q) (hv : Valid false q) (hf : q.chars.length<fuel)
    (v : String) (start : YamlPos) (flow : Bool) (ind : Int) (iend : Nat)
    (h : collectSingleQuotedLoop s v fuel start flow ind iend=.error e) : Remaining e := by
  induction fuel generalizing s q v with
  | zero => omega
  | succ fuel ih =>
    cases hv with
    | single ha ht =>
      obtain ⟨_,_,he,hc',_⟩ := collectSingleQuotedLoop_step s ha hc v fuel start flow ind iend
      rw [he] at h
      exact ih hc' ht (by have := ha.length_lt; omega) _ h
    | sq hn =>
      have ha := advance_corr hc (by decide) (by decide)
      rw [collectSingleQuotedLoop,(peek_of_corr hc).1] at h
      have hn' : s.advance.peek?≠some '\'' := by rw [peek_eq_head_of_corr ha]; exact hn
      simp only at h
      contradiction
    | @newline _ c cs col hl ht =>
      have hp := (peek_of_corr hc).1
      have hn : c≠'\'' := by intro hh; subst c; cases hl
      rw [collectSingleQuotedLoop,hp] at h
      simp [hl,bind,Except.bind] at h
      cases he : foldQuotedNewlines s with
      | error e' => rw [he] at h; cases h; exact fold_error he
      | ok a =>
        obtain ⟨f,u⟩ := a
        obtain ⟨r,hr,hv',hlt⟩ := fold_progress hc hp hl he (.newline hl ht)
        rw [he] at h
        simp only at h
        split at h
        · cases h; exact .inr (.inl rfl)
        split at h
        · cases h; exact .inr (.inr (.inl rfl))
        exact ih hr hv' (by omega) _ h

lemma trail_error {s : ScannerState} {n : Nat} {e : ScanError}
    (h : validateTrailingContent s n=.error e) : Remaining e := by
  simp only [validateTrailingContent] at h
  repeat' split at h
  all_goals cases h <;> exact .inr (.inr (.inr rfl))

theorem double_errors {n : Nat} {ctx : YamlContext} {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hg : SCDoubleQuoted n ctx q r)
    (e : ScanError) (h : scanDoubleQuoted s=.error e) : Remaining e := by
  cases hg with
  | mk _ _ _ h1 ht h2 =>
    cases h1; cases h2
    have ha := advance_corr hc (by decide) (by decide)
    have hv := double_text (ctx:=ctx) (n:=n) ht .dq
    have hf := fuel_of_corr ha
    rw [(keeps_advance s).2.1] at hf
    unfold scanDoubleQuoted at h
    simp only [bind,Except.bind] at h
    split at h
    · rename_i he; cases h
      exact double_loop ha hv hf _ _ _ _ _ _ he
    · repeat' split at h
      all_goals cases h
      all_goals exact trail_error (by assumption)

#print axioms double_errors

theorem single_errors {n : Nat} {ctx : YamlContext} {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hg : SCSingleQuoted n ctx q r) (hn : NotQuote r)
    (e : ScanError) (h : scanSingleQuoted s=.error e) : Remaining e := by
  cases hg with
  | mk _ _ _ h1 ht h2 =>
    cases h1; cases h2
    have ha := advance_corr hc (by decide) (by decide)
    have hv := single_text (ctx:=ctx) (n:=n) ht (.sq (notQuote_head hn))
    have hf := fuel_of_corr ha
    rw [(keeps_advance s).2.1] at hf
    unfold scanSingleQuoted at h
    simp only [bind,Except.bind] at h
    split at h
    · rename_i he; cases h
      exact single_loop ha hv hf _ _ _ _ _ he
    · repeat' split at h
      all_goals cases h
      all_goals exact trail_error (by assumption)

#print axioms single_errors
end L4YAML.Tests.Guards.StreamQuotes
