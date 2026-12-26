import GrammarPlainSpan
import L4YAML.Proofs.Production.Acceptance.Plain
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Acceptance
namespace L4YAML.Tests.Guards.GrammarPlainAcceptance

lemma safe_flow_bool {c : YamlContext} {ch : Char} (hc : FlowCtx c)
    (h : isNsPlainSafe c ch) : isPlainSafeBool ch true = true := by
  apply (isPlainSafe_iff ch true).2
  rcases hc with rfl | rfl
  all_goals exact ⟨h.1.2.1,h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩

lemma flow_first_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNsPlainFirst c s m) : PlainFirstOk true s m := by
  cases h with
  | nonIndicator ch rest col hs hi =>
    exact .nonIndicator ch rest col (safe_flow_bool hc hs) (Bool.eq_false_iff.mpr
      (fun h => hi ((isIndicator_iff ch).mp h)))
  | dashSafe ch rest col hs => exact .indicator '-' ch rest col (Or.inl rfl) (safe_flow_bool hc hs)
  | colonSafe ch rest col hs => exact .indicator ':' ch rest col (Or.inr (Or.inr rfl)) (safe_flow_bool hc hs)
  | questionSafe ch rest col hs => exact .indicator '?' ch rest col (Or.inr (Or.inl rfl)) (safe_flow_bool hc hs)

lemma flow_char_ok {c : YamlContext} {b : Bool} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNsPlainChar c s m) : PlainCharOk true b s m := by
  cases h with
  | safe ch rest col hs hn hh => exact .safe b ch rest col (safe_flow_bool hc hs) hn hh
  | colonSafe p ch rest col hs => exact .colonSafe b ch rest col (safe_flow_bool hc hs)

lemma flow_entry_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNbNsPlainInLineEntry c s m) (hcol : 1 ≤ s.col) : PlainEntryOk true s m := by
  cases h with
  | mk _ _ hw hch =>
    cases hw with
    | nil => exact .noWhite _ _ (flow_char_ok hc hch)
    | cons _ _ _ hn hr => exact .white _ _ _ (.mk _ _ _ hn hr) (flow_char_ok hc hch)
  | hash _ hl =>
    cases hl
    exact .noWhite _ _ (.hash _ _ (by simp at hcol; omega))

lemma flow_entries_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : GStar (SNbNsPlainInLineEntry c) s m) (hcol : 1 ≤ s.col) :
    GStar (PlainEntryOk true) s m := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ h1 _ ih =>
    exact .cons _ _ _ (flow_entry_ok hc h1 hcol) (ih (pstep_col (PStep.entry (n := 0) h1)))

theorem flow_one_line_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNsPlainOneLine c s m) : PlainOneLineOk true s m := by
  cases h with
  | mk _ _ hf hs => exact .mk _ _ _ (flow_first_ok hc hf) (flow_entries_ok hc hs (first_col hf))

theorem actual_flow_plain_one_line_exact {c : YamlContext} {s t : ScannerState}
    {q m p : SurfPos} {b : Bool}
    (hc : FlowCtx c) (hflow : s.inFlow = true) (hcorr : ScannerSurfCorr s q)
    (hg : SNsPlainOneLine c q m) (hw : GStar SSWhite m p)
    (hstop : PlainStopOk true b p.chars) (hhw : b = true → p.chars.length < m.chars.length)
    (hdoc : s.col = 0 → atDocumentBoundary s = false)
    (hscan : scanPlainScalar s = .ok t) :
    ScannerSurfCorr t p := by
  have hder := flow_one_line_ok hc hg
  rw [← hflow] at hder hstop
  obtain ⟨t',_,hscan',ht',_⟩ := scanPlainScalar_accepts s hcorr hder hw hstop hhw hdoc
  rw [hscan] at hscan'
  cases hscan'
  exact ht'

lemma lit_stop_ok {p : SurfPos} (h : LitStop p) :
    PlainStopOk true false p.chars := by
  obtain ⟨xs,k⟩ := p
  cases xs with
  | nil => simp [LitStop] at h
  | cons ch r =>
    simp only [LitStop] at h
    rcases h with rfl | rfl | rfl | ⟨rfl,hf⟩
    · simp [PlainStopOk,isFlowIndicatorBool]
    · simp [PlainStopOk,isFlowIndicatorBool]
    · simp [PlainStopOk,isFlowIndicatorBool]
    · cases r with
      | nil => simp [PlainStopOk]
      | cons x xs =>
        simp only [ColonFollow] at hf
        simp only [PlainStopOk,List.head?_cons,true_and]
        refine Or.inr (Or.inl ?_)
        rcases hf with rfl | rfl | rfl | rfl | hf
        all_goals first | exact Or.inl (by decide) | exact Or.inr ((isFlowIndicator_iff x).mpr hf)

theorem actual_flow_key_plain_exact {n : Nat} {s t : ScannerState} {q m : SurfPos}
    (hf : s.inFlow = true) (hcorr : ScannerSurfCorr s q)
    (hg : SNsPlain n .flowKey q m) (hstop : FStop n .flowKey m)
    (hdoc : s.col = 0 → atDocumentBoundary s = false)
    (hscan : scanPlainScalar s = .ok t) :
    ∃ p, GStar SSWhite m p ∧ ScannerSurfCorr t p := by
  obtain ⟨p,hsep,hl⟩ := hstop
  have hw := GOpt_sepInLine_to_gstar (show GOpt SSeparateInLine m p from hsep)
  exact ⟨p,hw,actual_flow_plain_one_line_exact (Or.inr rfl) hf hcorr hg hw
    (lit_stop_ok hl) (by simp) hdoc hscan⟩

/-- All flow-context one-line grammar scalars followed by an inline
literal stop (including the adjacent validated colon) replay exactly. -/
theorem actual_flow_plain_inline_exact {c : YamlContext} {s t : ScannerState}
    {q m p : SurfPos} (hc : FlowCtx c) (hf : s.inFlow = true)
    (hcorr : ScannerSurfCorr s q) (hg : SNsPlainOneLine c q m)
    (hsep : GOpt SSeparateInLine m p) (hl : LitStop p)
    (hdoc : s.col = 0 → atDocumentBoundary s = false)
    (hscan : scanPlainScalar s = .ok t) :
    GStar SSWhite m p ∧ ScannerSurfCorr t p := by
  have hw := GOpt_sepInLine_to_gstar hsep
  exact ⟨hw,actual_flow_plain_one_line_exact hc hf hcorr hg hw
    (lit_stop_ok hl) (by simp) hdoc hscan⟩

#print axioms actual_flow_plain_inline_exact
#print axioms actual_flow_key_plain_exact
#print axioms flow_one_line_ok
#print axioms actual_flow_plain_one_line_exact
end L4YAML.Tests.Guards.GrammarPlainAcceptance
