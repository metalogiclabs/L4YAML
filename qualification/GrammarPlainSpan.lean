import GrammarFlowFollowTape
import GrammarContextFrontier
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
namespace L4YAML.Tests.Guards.GrammarPlainSpan

lemma pstep_fstop_cross {n n' : Nat} {c c' : YamlContext} (hc : FlowCtx c) {m z : SurfPos}
    (hcol : 1 ≤ m.col) (hs : PStep n c m z) (hf : FStop n' c' m) : False := by
  obtain ⟨t, hopt, hl⟩ := hf
  have ht : t = skipSep m := gopt_sep_det hopt (litStop_sepStop hl)
  -- the step's plain character sits exactly where the separator stops
  have key : ∀ {e z}, skipSep m = skipSep e → SNsPlainChar c e z → False := by
    intro e z he hch
    obtain ⟨p, rest, col, rfl, -, h1, h2, h3⟩ := plainChar_pos hch
    have hstop : SepStop ⟨p :: rest, col⟩ := ⟨h1, h2, h3⟩
    rw [he, skipSep_stop hstop] at ht
    subst ht
    cases hch with
    | safe _ _ _ hsafe hnc _ =>
      have hfi := plainSafe_flow hc hsafe
      simp only [LitStop] at hl
      rcases hl with rfl | rfl | rfl | ⟨rfl, -⟩
      · exact hfi (by simp [isFlowIndicatorProp])
      · exact hfi (by simp [isFlowIndicatorProp])
      · exact hfi (by simp [isFlowIndicatorProp])
      · exact hnc rfl
    | colonSafe _ next _ _ hsafe =>
      simp only [LitStop] at hl
      rcases hl with h | h | h | ⟨-, hcf⟩
      · simp at h
      · simp at h
      · simp at h
      · obtain ⟨hw, hb⟩ := nsChar_facts (plainSafe_nsChar hsafe)
        have hfi := plainSafe_flow hc hsafe
        simp only [ColonFollow] at hcf
        rcases hcf with h | h | h | h | h
        · exact hw (Or.inl h)
        · exact hw (Or.inr h)
        · exact hb (Or.inl h)
        · exact hb (Or.inr h)
        · exact hfi h
  cases hs with
  | entry he =>
    cases he with
    | mk => exact key (skipSep_ws.gstar_sswhite ‹GStar SSWhite m _›) ‹SNsPlainChar c _ _›
    | hash =>
      cases ‹GLit '#' m z›
      cases hopt with
      | none => simp [LitStop] at hl
      | some =>
        rcases sep_shape ‹SSeparate n' c' _ _› with heq | hh
        · subst heq; simp [LitStop] at hl
        · simp [SepHead] at hh; simp at hcol; omega
  | line hw hb hl' hp hch =>
    exact key ((skipSep_ws.gstar_sswhite hw).trans ((skipSep_ws.sbbreak hb).trans
      ((skipSep_ws.gstar_slEmpty hl').trans (skipSep_ws.flowLinePrefix hp)))) hch

lemma first_cross {c d : YamlContext} {s u v : SurfPos}
    (a : SNsPlainFirst c s u) (b : SNsPlainFirst d s v) : u = v := by
  cases a <;> cases b <;> rfl

lemma pstep_cross {n k : Nat} {c d : YamlContext} {s u v : SurfPos}
    (a : PStep n c s u) (b : PStep k d s v) : u = v := by
  rw [pstep_end a,pstep_end b]

/-- A maximal grammar span cannot be passed by another plain walk,
even with a different indentation index and lexical context. -/
lemma native_prefix {n k : Nat} {c d : YamlContext} {s m t : SurfPos}
    (h : GStar (PStep n c) s m) (hstop : ∀ z, ¬ PStep k d m z)
    (h' : GStar (PStep k d) s t) : GStar (PStep n c) t m := by
  induction h' with
  | nil => exact h
  | cons _ _ _ hs hr ih =>
    cases h with
    | nil => exact (hstop _ hs).elim
    | cons _ _ _ hg hrest =>
      cases pstep_cross hg hs
      exact ih hrest

theorem plain_no_overshoot {n k : Nat} {c d : YamlContext} {s m t : SurfPos}
    (hc : FlowCtx d) (h : SNsPlain n c s m) (hf : FStop n c m)
    (h' : SNsPlain k d s t) : GStar (PStep n c) t m := by
  obtain ⟨a,hfirst,hsteps⟩ := plain_steps h
  obtain ⟨b,hfirst',hsteps'⟩ := plain_steps h'
  have he := first_cross hfirst hfirst'
  subst b
  exact native_prefix hsteps (fun _ hs => pstep_fstop_cross hc (plain_col h) hs hf) hsteps'

/-- The successful native scanner's flow-plain span is a prefix of the
actual grammar span. This is not a sample/corpus comparison, and does not
equate the native and grammar indentation indices. -/
theorem actual_flow_plain_no_overshoot {n : Nat} {c : YamlContext}
    {s t : ScannerState} {q m : SurfPos} {ch : Char}
    (hcorr : ScannerSurfCorr s q) (hpeek : s.peek? = some ch)
    (hflow : s.inFlow = true) (hstart : canStartPlainScalarBool ch (s.peekAt? 1) s.inFlow = true)
    (hdoc : s.col = 0 → atDocumentBoundary s = false)
    (hscan : scanPlainScalar s = .ok t)
    (hgram : SNsPlain n c q m) (hstop : FStop n c m) :
    ∃ g p, GStar (PStep n c) g m ∧ GStar SSWhite g p ∧ ScannerSurfCorr t p := by
  obtain ⟨g,p,hg,hw,_,hp⟩ := scanPlainScalar_to_multiLine_native s q hcorr hpeek hstart hdoc hscan
  have hctx : ctxOfInFlow s.inFlow = .flowIn := by rw [hflow]; rfl
  rw [hctx] at hg
  exact ⟨g,p,plain_no_overshoot (Or.inl rfl) hgram hstop (show SNsPlain 0 .flowIn q g from hg),hw,hp⟩

/-- Two guarded spans agree even when their grammar indices differ. This
makes the remaining native question a stop certificate, not index equality. -/
theorem plain_exact_of_cross_stops {n k : Nat} {c d : YamlContext} {s m t : SurfPos}
    (hc : FlowCtx c) (hd : FlowCtx d)
    (h : SNsPlain n c s m) (hf : FStop n c m)
    (h' : SNsPlain k d s t) (hf' : FStop k d t) : m = t := by
  have hmt := plain_no_overshoot hc h' hf' h
  cases hmt with
  | nil => rfl
  | cons _ _ _ hs _ => exact (pstep_fstop_cross hd (plain_col h) hs hf).elim

#print axioms plain_exact_of_cross_stops

#print axioms plain_no_overshoot
#print axioms actual_flow_plain_no_overshoot
end L4YAML.Tests.Guards.GrammarPlainSpan
