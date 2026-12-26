import ReturnGrammar
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.ReturnScalar
open L4YAML.Tests.Guards.ReturnBlock
open L4YAML.Tests.Guards.ReturnGuards
open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.ReturnSelection (Window)
open L4YAML.Tests.Guards.GrammarOwnedCut
namespace L4YAML.Tests.Guards.ReturnGap

/- Track only a loss that has never recovered. A new valid cut
   cancels all earlier alignment debt. -/
inductive Lost (i : String) : ScannerState → Prop where
  | first {s t} : ScanPrefix i s → OwnedCut i s → scanNextToken s=.ok (some t) →
      Gap i s t → ¬OwnedCut i t → Lost i t
  | later {s t} : Lost i s → scanNextToken s=.ok (some t) → ¬OwnedCut i t → Lost i t

lemma Lost.path {i s} (h : Lost i s) : ScanPrefix i s := by
  induction h with
  | first path _ hn _ _ => exact .step path hn
  | later _ hn _ ih => exact .step ih hn

lemma split_prefix {i s out} (hm : Member i) (path : ScanPrefix i s)
    (hn : scanNextToken s=.ok out) : OwnedCut i s ∨ Lost i s := by
  induction path generalizing out with
  | seed => exact .inl (cut_seed hm)
  | @step s t path hs ih =>
    by_cases ht : OwnedCut i t
    · exact .inl ht
    right
    rcases ih hs with h|h
    · exact .first path h hs (Classical.byContradiction fun hgap =>
        ht (transport_unless_gap hm path h hs hn hgap)) ht
    · exact .later h hs ht

lemma at_end {i s} (path : ScanPrefix i s) (ht : OwnedCut i s)
    (hn : scanNextToken s=.ok none) : s.flowLevel=0 := by
  obtain ⟨_,hu⟩ := unpack ht
  exact GrammarDocumentEndCut.document_eof_closed path hn hu

lemma exact33 : ScansAt 33 ↔ ∀ i s, Member i → Lost i s →
    scanNextToken s=.ok none → s.flowLevel=0 := by
  constructor
  · intro h i s hm hl hn
    by_cases hz : s.flowLevel=0
    · exact hz
    exact (h i (.unterminatedFlowCollection '[' s.line)
      (site_implies_refusal ⟨s,hl.path,.inr ⟨hn,.inl ⟨by omega,rfl⟩⟩⟩) rfl hm).elim
  · intro h i e hr he hm
    obtain ⟨s,path,hx⟩ := refusal_local hr
    rcases hx with hx|⟨hn,hx⟩
    · exact FlowEofLeaf.step_no_flow_eof path hx he
    apply FlowEofLeaf.end_no_flow_eof hx _ he
    exact (split_prefix hm path hn).elim (fun ht => at_end path ht hn) (fun hl => h i s hm hl hn)

def After (k : Nat) : Prop :=
  ∀ i s, Member i → Lost i s → ∀ e : ScanError, e.ctorIdx=k →
    (∀ t, scanNextToken s=.ok (some t) → scanNextToken t ≠ .error e) ∧
    (scanNextToken s=.ok none → ¬EndError s e)

lemma each (k : Nat) : ScansAt k ↔ Window k ∧ After k := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro _ i hm s e path _ he
      exact ⟨fun hx => h i e (site_implies_refusal ⟨s,path,.inl hx⟩) he hm,
        fun t hn hx => h i e (site_implies_refusal ⟨t,.step path hn,.inl hx⟩) he hm⟩
    · intro _ i hm s e path _ he hn hx
      exact h i e (site_implies_refusal ⟨s,path,.inr ⟨hn,hx⟩⟩) he hm
    · intro i s hm hl e he
      exact ⟨fun t hn hx => h i e (site_implies_refusal ⟨t,.step hl.path hn,.inl hx⟩) he hm,
        fun hn hx => h i e (site_implies_refusal ⟨s,hl.path,.inr ⟨hn,hx⟩⟩) he hm⟩
  · rintro ⟨h,ha⟩ i e hr he hm
    obtain ⟨s,path,hx⟩ := refusal_local hr
    rcases hx with hx|⟨hn,hx⟩
    · have hk : k≠33 := fun eq => FlowEofLeaf.step_no_flow_eof path hx (he.trans eq)
      cases path with
      | seed => exact (h.1 hk i hm _ e .seed (cut_seed hm) he).1 hx
      | step path hn =>
        rcases split_prefix hm path hn with ht|hl
        · exact (h.1 hk i hm _ e path ht he).2 _ hn hx
        · exact (ha i _ hm hl e he).1 _ hn hx
    · rcases split_prefix hm path hn with ht|hl
      · have hk := end_support hm path (at_end path ht hn) hn hx
        rw [he] at hk
        exact h.2 hk i hm s e path ht he hn hx
      · exact (ha i _ hm hl e he).2 hn hx

lemma section77 : Section77 ↔ ∀ k, k ∈ remainingScans → Window k ∧ After k := by
  rw [section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal,scanner_iff_remaining]
  exact ⟨fun h k hk => (each k).mp (h k hk), fun h k hk => (each k).mpr (h k hk)⟩
#print axioms exact33
#print axioms section77

open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
lemma zero_after_gap {i s t} (hg : Gap i s t) : t.flowLevel=0 := by
  obtain ⟨hz,p,c,hp,_,h|h,_⟩ := hg
  · rw [scanBlockScalar_preserves_flowLevel _ _ h,adOf_flowLevel,
      preprocess_preserves_flowLevel _ _ _ hp,hz]
  · rw [scanPlainScalar_preserves_flowLevel _ _ h,adOf_flowLevel,
      preprocess_preserves_flowLevel _ _ _ hp,hz]

def Reentry (i : String) : Prop :=
  ∃ s p t c, Lost i s ∧ s.flowLevel=0 ∧ scanNextToken_preprocess s=.ok (some (p,c)) ∧
    (c='[' ∨ c='{') ∧ scanNextToken s=.ok (some t) ∧ ¬OwnedCut i t

lemma reentry {i s} (h : Lost i s) (hz : s.flowLevel≠0) : Reentry i := by
  induction h with
  | first _ _ _ hg _ => exact (hz (zero_after_gap hg)).elim
  | @later s t hl hs hn ih =>
    by_cases h0 : s.flowLevel=0
    · obtain ⟨p,c,hp,_⟩ := step_kind hs
      refine ⟨s,p,t,c,hl,h0,hp,?_,hs,hn⟩
      exact Classical.byContradiction fun hno =>
        hz ((ReturnLaw.return_law hp hs).mpr (.inl ⟨h0,not_or.mp hno⟩))
    · exact ih h0

lemma required_reentry {i : String} {e : ScanError}
    (hm : Member i) (hr : scan i=.error e) (he : e.ctorIdx=33) : Reentry i := by
  obtain ⟨s,path,hx⟩ := refusal_local hr
  rcases hx with hx|⟨hn,hx⟩
  · exact (FlowEofLeaf.step_no_flow_eof path hx he).elim
  have hz : s.flowLevel≠0 := fun h => FlowEofLeaf.end_no_flow_eof hx h he
  rcases split_prefix hm path hn with ht|hl
  · exact (hz (at_end path ht hn)).elim
  · exact reentry hl hz
#print axioms required_reentry
end L4YAML.Tests.Guards.ReturnGap
