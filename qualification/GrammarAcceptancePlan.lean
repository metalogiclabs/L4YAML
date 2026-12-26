import GrammarPlainAcceptance
import GrammarFlowFollowFrontier
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarAcceptancePlan

/-- Source-level witnesses of the common guards, shared by all grammar arms.
These concern only the native preprocessed and incoming states. -/
structure LandingGuards (s p : ScannerState) : Prop where
  dangling : scanNextToken_checkDanglingNode s p = .ok ()
  flowIndent : scanNextToken_checkFlowValueIndent s p = .ok ()

structure ContentGuards (p : ScannerState) : Prop where
  directives : scanNextToken_checkNoPendingDirectives p = .ok ()
  bare : scanNextToken_checkBareDocument p = .ok ()

/-- The grammar executable plan, not a proof that a successful step was
well-formed. Each constructor supplies the actual source dispatch evidence
BEFORE running the whole scanner step. -/
inductive Recipe (s : ScannerState) : Option ScannerState → Prop where
  | endOfInput : scanNextToken_preprocess s = .ok none → Recipe s none
  | structural {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok (some t) → Recipe s (some t)
  | flow {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok none → ContentGuards p →
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some t) → Recipe s (some t)
  | indicator {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok none → ContentGuards p →
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok none →
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some t) → Recipe s (some t)
  | content {p c t} :
      scanNextToken_preprocess s = .ok (some (p,c)) → LandingGuards s p →
      scanNextToken_dispatchStructural p c = .ok none → ContentGuards p →
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok none →
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none →
      scanNextToken_checkAdjacentValue (adOf p) c = .ok () →
      scanNextToken_dispatchContent (adOf p) c = .ok t → Recipe s (some t)

theorem Recipe.run {s : ScannerState} {out : Option ScannerState} (h : Recipe s out) :
    scanNextToken s = .ok out := by
  cases h with
  | endOfInput hp => simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp]
  | structural hp hg hd => simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd]
  | flow hp hg hd hc hf => simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd,hc.directives,hc.bare,hf]
  | indicator hp hg hd hc hf hi =>
    simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd,hc.directives,hc.bare,hf,hi]
  | content hp hg hd hc hf hi ha ht =>
    simp [scanNextToken,bind,Except.bind,pure,Except.pure,hp,hg.dangling,hg.flowIndent,hd,hc.directives,hc.bare,hf,hi,ha,ht]

/-- The four final checks are separated from the scanner token emission. -/
structure EndRecipe (s : ScannerState) : Prop where
  closedFlow : s.flowLevel = 0
  closedDirectives : s.directivesPresent = false
  noDangling : scanLoop_checkDanglingNode s = .ok ()
  noUnderIndent : scanLoop_checkFlowValueIndent s = .ok ()

theorem EndRecipe.noError {s : ScannerState} {e : ScanError} (h : EndRecipe s) : ¬ EndError s e := by
  rintro (⟨hf,_⟩ | ⟨_,hd,_⟩ | ⟨_,_,hd⟩ | ⟨_,_,_,hd⟩)
  · have := h.closedFlow; omega
  · simp [h.closedDirectives] at hd
  · simp [h.noDangling] at hd
  · simp [h.noUnderIndent] at hd

/-- One grammar invariant is enough if every reached member state gives a
native plan: either a complete grammar end, or one actual planned step whose
successor preserves the same invariant. No successful whole-step hypothesis. -/
structure GrammarSimulation (I : String → ScannerState → Prop) : Prop where
  seed : ∀ i, Member i → I i (scanSeed i)
  next : ∀ i s, Member i → ScanPrefix i s → I i s →
    (Recipe s none ∧ EndRecipe s) ∨ ∃ t, Recipe s (some t) ∧ I i t

theorem GrammarSimulation.prefix {I : String → ScannerState → Prop}
    (h : GrammarSimulation I) {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : I i s := by
  induction path with
  | seed => exact h.seed i hm
  | step path hn ih =>
    rcases h.next i _ hm path ih with ⟨hr,_⟩ | ⟨t,hr,ht⟩
    · rw [hr.run] at hn
      cases hn
    · rw [hr.run] at hn
      cases hn
      exact ht

theorem GrammarSimulation.safety {I : String → ScannerState → Prop}
    (h : GrammarSimulation I) : StepSafety ∧ EndSafety := by
  refine ⟨?_,?_⟩
  · intro i hm s e path he
    rcases h.next i s hm path (h.prefix hm path) with ⟨hr,_⟩ | ⟨t,hr,_⟩
    all_goals rw [hr.run] at he; cases he
  · intro i hm s e path he
    rcases h.next i s hm path (h.prefix hm path) with ⟨_,hend⟩ | ⟨t,hr,_⟩
    · exact hend.noError
    · rw [hr.run] at he
      cases he

/-- Exact full scanner leg, with no change to the original statement or grammar. -/
theorem GrammarSimulation.all_scans {I : String → ScannerState → Prop} (h : GrammarSimulation I) :
    ∀ k, k < L4YAML.Tests.Guards.IffGapCensus.errorCtors → L4YAML.Tests.Guards.IffGapCensus.ScansAt k :=
  all_leaves_iff_local.mpr h.safety

theorem GrammarSimulation.accepts {I : String → ScannerState → Prop} (h : GrammarSimulation I)
    {i : String} (hm : Member i) : ∃ ts, scan i = .ok ts := by
  cases hs : scan i with
  | ok ts => exact ⟨ts,rfl⟩
  | error e =>
    exact (h.all_scans e.ctorIdx (L4YAML.Tests.Guards.IffGapCensus.ctorIdx_lt e) i e hs rfl hm).elim

#print axioms GrammarSimulation.all_scans
#print axioms GrammarSimulation.accepts
end L4YAML.Tests.Guards.GrammarAcceptancePlan
