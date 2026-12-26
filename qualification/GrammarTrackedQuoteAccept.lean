import GrammarTrackedQuoteSeek
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarTrackedSpanTape L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarTrackedCut L4YAML.Tests.Guards.GrammarTrackedContent
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarQuoteAcceptance
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
namespace L4YAML.Tests.Guards.GrammarTrackedQuoteAccept

/-- Quote obligations mention only the scanner's real fold floor and the
original narrowed lexical grammar, never an assumed successful scan. -/
inductive QuoteReady (p : ScannerState) : Char → SurfPos → SurfPos → Prop where
  | double {q r} : SCDoubleQuotedOk q r → QuoteReady p '"' q r
  | single {q r} : SCSingleQuotedOk q r → NotQuote r → QuoteReady p '\'' q r
  | doubleMulti {n q r} : SCDoubleQuotedMultiOk n q r → (n : Int) > p.currentIndent → QuoteReady p '"' q r
  | singleMulti {n q r} : SCSingleQuotedMultiOk n q r → NotQuote r → (n : Int) > p.currentIndent → QuoteReady p '\'' q r

lemma ready_double_key {p : ScannerState} {n : Nat} {q r : SurfPos} (h : SCDoubleQuoted n .flowKey q r) :
    QuoteReady p '"' q r := .double (dq_key_ok (.inl rfl) h)
lemma ready_single_key {p : ScannerState} {n : Nat} {q r : SurfPos} (h : SCSingleQuoted n .flowKey q r) (hn : NotQuote r) :
    QuoteReady p '\'' q r := .single (sq_key_ok (.inl rfl) h) hn

/-- Multi-line native dispatch is constructed from the exact original fold
witness; the same endLine update is used as the native content dispatcher. -/
theorem native_quote_ready {p : ScannerState} {c : Char} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (hf : p.inFlow=true) (h : QuoteReady p c q r) :
    ∃ t, scanNextToken_dispatchContent p c=.ok t ∧ ScannerSurfCorr t r ∧ nativeRole t=.json ∧ LastTokenReal t.tokens := by
  cases h with
  | double h => exact native_dq_dispatch hc h (.inl hf)
  | single h hn => exact native_sq_dispatch hc h hn (.inl hf)
  | doubleMulti h hfloor =>
    obtain ⟨t,content,hscan,hcorr,htoks⟩ := scanDoubleQuoted_accepts_multi p hc h hfloor (.inl hf)
    let u := if t.simpleKey.possible then {t with simpleKey := {t.simpleKey with endLine := t.line}} else t
    have hu : u.tokens=t.tokens := by unfold u; split <;> rfl
    have hcu : ScannerSurfCorr u r := by unfold u; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
    refine ⟨u,?_,hcu,?_,?_⟩
    · simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,u]
    · unfold nativeRole; rw [hu,htoks,lastRealTokenVal_push (by simp)]; rfl
    · rw [hu,htoks]; exact lastTokenReal_push (by simp)
  | singleMulti h hn hfloor =>
    obtain ⟨t,content,hscan,hcorr,htoks⟩ := scanSingleQuoted_accepts_multi p hc h (notQuote_head hn) hfloor (.inl hf)
    let u := if t.simpleKey.possible then {t with simpleKey := {t.simpleKey with endLine := t.line}} else t
    have hu : u.tokens=t.tokens := by unfold u; split <;> rfl
    have hcu : ScannerSurfCorr u r := by unfold u; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
    refine ⟨u,?_,hcu,?_,?_⟩
    · simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,u]
    · unfold nativeRole; rw [hu,htoks,lastRealTokenVal_push (by simp)]; rfl
    · rw [hu,htoks]; exact lastTokenReal_push (by simp)

/-- From the actual synchronized original source cut, seek the exact
quote, then a narrowed lexical witness produces the whole native recipe
and next synchronized cut. -/
theorem plan_tracked_quote {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TrackedCut i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hqchar : QuoteChar c)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ q r, QuoteLex c q r ∧ ScannerSurfCorr p q ∧
      (QuoteReady p c q r → ∃ t, Recipe s (some t) ∧ TrackedCut i t) := by
  obtain ⟨q,col,u,v,ps,live,ks,o,hq,hrole,hTape,hphase,hAlign,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing=landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; rcases hqchar with rfl|rfl <;> simp [skipSep,skip]
  have hland : skipSep q=landing := by rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hnonempty : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at hh
  rcases seek hTape hnonempty hland hhead hqchar with ⟨_,_,_,hempty,_⟩ | ⟨r,nextLive,hcan,hlex,hrest,hdelta⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · refine ⟨landing,r,hlex,hcl,?_⟩
    intro hready
    have hf' : p.inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have hprep := (role_prepare_preserves hf (hreal hnonempty) hp).trans (hrole.resolve_left hnonempty)
    have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hprep]
    have hstack : agrees p s.flowStack.toList.reverse := by
      unfold agrees; rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have halen : s.flowStack.toList.reverse.length=s.flowLevel := by
      have hh := agreesSize hstack (FlowSync_preprocess s p c hp hsync)
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp] at hh
      exact hh.symm
    rw [halen] at hdelta
    have hz : p.peekAt? 0=p.peek? := rfl
    have hm : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
      intro _; rcases hqchar with rfl|rfl <;> simp [atDocumentStart,atDocumentEnd,hz,hpk]
    have hdir : c ≠ '%' := by rcases hqchar with rfl|rfl <;> decide
    have hflow : scanNextToken_dispatchFlowIndicators p c=.ok none := by
      rcases hqchar with rfl|rfl <;> simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan']
    have hblock : scanNextToken_dispatchBlockIndicators p c=.ok none := by
      rcases hqchar with rfl|rfl <;> simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure]
    obtain ⟨t,hd,hcorr,hout,hreal'⟩ := native_quote_ready hcl hf' hready
    exact ⟨t,replay_content path hf hp hcl hfloor hrole hphase hAlign (hreal hnonempty) (hfresh hf) hrest hdelta hm hdir hflow hblock hd hcorr hout hreal' (by decide)⟩

#print axioms plan_tracked_quote
end L4YAML.Tests.Guards.GrammarTrackedQuoteAccept
