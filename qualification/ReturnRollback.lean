import L4YAML.Proofs.Scanner.ScalarWalkColFloor
import ReturnImplicit
import L4YAML.Proofs.Production.ScalarFoldAt
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance L4YAML.Proofs.ScalarFoldAt
open L4YAML.Proofs.ScalarCoupling L4YAML.Proofs.ScalarProduction
open L4YAML.Tests.Guards.GrammarFlowCommentNative
namespace L4YAML.Tests.Guards.ReturnRollback

lemma blanks {n : Nat} {a b : SurfPos} (h : GStar (SLEmpty n .flowIn) a b) :
    skipSep a=skipSep b := by
  induction h with
  | nil => rfl
  | cons a b c hl _ ih =>
    refine Eq.trans ?_ ih
    cases hl with
    | block _ _ _ _ hc _ _ => simp at hc
    | flow _ _ _ _ _ ho hb =>
      refine Eq.trans ?_ (sbbreak_skip hb)
      cases ho with
      | none => rfl
      | some => rename_i h; exact sflowLinePrefix_skip h
    | flowLt _ _ _ _ _ hi hb =>
      obtain ⟨_,_,hi⟩ := hi
      exact (sindent_skip hi).trans (sbbreak_skip hb)

lemma white_zero (s : ScannerState) (fuel : Nat)
    (h : (skipWhitespaceLoop s fuel).col=0) : skipWhitespaceLoop s fuel=s := by
  induction fuel generalizing s with
  | zero => unfold skipWhitespaceLoop; rfl
  | succ fuel ih =>
    unfold skipWhitespaceLoop at h ⊢
    split at h <;> rename_i hpk
    · rename_i c
      by_cases hw : isWhiteSpaceBool c=true
      · simp only [hw,ite_true] at h
        have hnb : isLineBreakBool c = false := by
          simp only [isWhiteSpaceBool,isSpaceBool,isTabBool,Bool.or_eq_true,beq_iff_eq] at hw
          rcases hw with rfl|rfl <;> decide
        rw [ih _ h,L4YAML.Proofs.ScalarWalkColFloor.advance_col_succ_of_peek hpk hnb] at h
        omega
      · simp [hw]
    · rfl

lemma no_marker {s t : ScannerState} {n : Nat} {u v : String}
    (hf : collectPlainScalar_handleBlockLineBreak s u n s.inputEnd=some (v,t))
    (hz : t.col=0) : atDocumentBoundary t=false := by
  unfold collectPlainScalar_handleBlockLineBreak at hf
  dsimp only at hf
  split at hf
  · cases hf
  split at hf
  · cases hf
  rename_i h
  cases hf
  unfold skipWhitespace at hz ⊢
  rw [white_zero _ _ hz]
  exact Bool.eq_false_iff.mpr h

def Exit (n : Nat) (p : SurfPos) := BStopAt n p ∨ (p.col=0 ∧ DocMarkerAt p)

lemma landing {n : Nat} {q : SurfPos} {s t : ScannerState} {c : Char} {u v : String}
    (hc : ScannerSurfCorr s q) (hpk : s.peek?=some c) (hb : isLineBreakBool c=true)
    (hi : n=(max 0 (s.currentIndent+1)).toNat)
    (hstop : Exit n (skipSep q))
    (hf : collectPlainScalar_handleBlockLineBreak s u n s.inputEnd=some (v,t)) :
    t.peek?=none ∨ t.peek?=some '#' := by
  obtain ⟨a,b,z,hbr,hblank,hpre,hz⟩ := handleBlockLineBreak_prod_at n s q c u n s.inputEnd
    hc hpk hb hf (by omega) (by omega)
  have hskip := (sbbreak_skip hbr).trans ((blanks hblank).trans (sflowLinePrefix_skip hpre))
  have hcol := L4YAML.Proofs.Acceptance.flowLinePrefix_col hpre
  cases he : t.peek? with
  | none => exact .inl rfl
  | some d =>
    by_cases hd : d='#'
    · subst d; exact .inr rfl
    have hhead := (peek_eq_head_of_corr hz).symm.trans he
    obtain ⟨hw,hl⟩ := handleBlockLineBreak_landing (by omega)
      (handleBlockLineBreak_gate_false (by omega) hf) hf d he
    have hs : SepStop z := by
      cases hz' : z.chars with
      | nil => simp [hz'] at hhead
      | cons x xs =>
        simp [hz'] at hhead
        subst x
        unfold SepStop; rw [hz']
        exact ⟨by rintro (rfl|rfl) <;> exact absurd hw (by decide), by rintro (rfl|rfl) <;> exact absurd hl (by decide),hd⟩
    rw [hskip,skipSep_stop hs] at hstop
    rcases hstop with (hnil|hlt)|⟨hzero,hm⟩
    · simp [hnil] at hhead
    · omega
    · have hbound := atDocumentBoundary_true_of_marker hz hm hzero
      rw [no_marker hf (by have := hz.col_eq; omega)] at hbound
      cases hbound

def Stop (n ci : Nat) (p : SurfPos) : Prop :=
  PlainBreakStopOk n ci p ∨ ((∃ a, SBBreakOk p a) ∧ Exit ci (skipSep p))

lemma rewind (sc : ScannerState) {n ci : Nat} {sp : SurfPos}
    (hc : ScannerSurfCorr sc sp) (h : Stop n ci sp) (hfloor : (n : Int) > sc.currentIndent)
    (hci : ci ≤ n) (hi : ci=(max 0 (sc.currentIndent+1)).toNat)
    (f : Nat) (u w : String) :
    collectPlainScalarLoop sc u w (f+1) false ci sc.inputEnd =
      .ok {content:=u,spaces:=w,state:=sc,terminated:=true} := by
  rcases h with h|⟨⟨a,hb⟩,hs⟩
  · exact collectPlainScalarLoop_breakStop sc hc h hfloor hci f u w
  obtain ⟨c,hp,hl,ht⟩ := break_peek_term hb hc false
  simp only [collectPlainScalarLoop,hp,ht,hl,ite_true,Bool.false_eq_true,ite_false]
  cases hf : collectPlainScalar_handleBlockLineBreak sc u ci sc.inputEnd with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    rcases landing hc hp hl hi hs hf with he|he
    · cases f <;> simp [he,collectPlainScalarLoop]
    · simp [he]
#print axioms landing
#print axioms rewind

def Tail (n : Nat) (r : SurfPos) : Prop :=
  ∃ z hw, GStar SSWhite r z ∧ (hw=true → z.chars.length < r.chars.length) ∧
    (PlainStopOk false hw z.chars ∨ ∀ m, Stop m n z)

lemma white_plus {a c : SurfPos} (hw : GPlus SSWhite a c) :
    GStar SSWhite a c ∧ c.chars.length < a.chars.length := by
  cases hw with
  | mk =>
    rename_i h1 h2
    refine ⟨.cons _ _ _ h1 h2,?_⟩
    have hh := GStar_SSWhite_length h2
    cases h1 <;> simp_all <;> omega

lemma after_white {n : Nat} {r z e : SurfPos} (hw : GStar SSWhite r z)
    (h : SBComment z e) (hb : Exit n (skipSep r)) : Tail n r := by
  refine ⟨z,false,hw,by simp,?_⟩
  rw [gstar_sswhite_skip hw] at hb
  cases h with
  | eof => exact .inl (by trivial)
  | «break» =>
    rename_i h
    refine .inr (fun _ => .inr ⟨?_,hb⟩)
    rcases break_normalize h with h|⟨_,_,h⟩ <;> exact ⟨_,h⟩

lemma from_comments {n : Nat} {r : SurfPos} (hc : 0<r.col)
    {e : SurfPos} (h : SSLComments r e) (hb : Exit n (skipSep r)) : Tail n r := by
  cases h with
  | startOfLine => simp at hc
  | withComment =>
    rename_i h _
    cases h with
    | noSep => rename_i h; exact after_white (.nil _) h hb
    | withSep =>
      rename_i hs ht he
      cases hs with
      | startOfLine => simp at hc
      | whites =>
        rename_i hw
        obtain ⟨hh,hlt⟩ := white_plus hw
        cases ht with
        | none => exact after_white hh he hb
        | some =>
          rename_i ht
          refine ⟨_,true,hh,fun _ => hlt,.inl ?_⟩
          cases ht
          simp [PlainStopOk]
lemma follow {n : Nat} {r : SurfPos} (hc : 0<r.col)
    (h : PlainFollow n r) : Tail n r := by
  obtain ⟨_,hs,hb⟩ := h
  exact from_comments hc hs (.inl (by rw [sslComments_skip hs]; exact hb))
#print axioms follow
end L4YAML.Tests.Guards.ReturnRollback
