import ReturnKey
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.ReturnInduction
open L4YAML.Tests.Guards.ReturnKey
open L4YAML.Tests.Guards.ReturnGuards
namespace L4YAML.Tests.Guards.ReturnFrontier
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarRoleTape (Can Demand)
open L4YAML.Tests.Guards.GrammarOwnedPlainUntil

/- A flow-in source that loses ownership must fail the column bound,
   the indent bound, or marker freedom for every admissible choice of n. -/
def Fault (i : String) (s p : ScannerState) (c : Char) (e : SurfPos) : Prop :=
  ∃ src : UntilSourceStep i s p c e,
    src.nextStack=s.flowStack.toList.reverse ∧ src.nextPhase=src.phase ∧
    src.after=.yaml ∧ Can true .starter src.before ∧
    (∃ n, SNsPlain n .flowIn src.landing src.finish ∧ FStop n .flowIn src.finish) ∧
    ∀ n, SNsPlain n .flowIn src.landing src.finish → FStop n .flowIn src.finish →
      src.landing.col < n ∨ (n : Int) ≤ p.currentIndent ∨ ¬ SForbiddenFree src.landing src.finish

lemma fault {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (hb : BreakAt i s p t c) (hf : s.inFlow=true) (hm : Multi i s p c e) : Fault i s p c e := by
  obtain ⟨src,n,ha,hs,hy,hcan,hg,hstop⟩ := hm
  refine ⟨src,ha,hs,hy,hcan,⟨n,hg,hstop⟩,?_⟩
  intro m hg' hstop'
  by_cases hq : src.landing.col < m
  · exact .inl hq
  by_cases hi : (m : Int) ≤ p.currentIndent
  · exact .inr (.inl hi)
  refine .inr (.inr ?_)
  intro hfree
  obtain ⟨path,hp,hr,hl,_⟩ := hb
  have rest := src.rest
  rw [ha,hs,hy] at rest
  obtain ⟨u,_,hu,hout,_⟩ := replay_owned_plain_until path hf hp src.corr
    (Nat.le_of_not_lt hq) (by omega : (m : Int)>p.currentIndent) hfree
    src.role src.phaseSync src.align src.explicitAlign (src.real hf) (src.fresh hf)
    rest src.delta src.explicitDelta hcan hg' hstop'
  rw [hu.run] at hr
  cases hr
  exact hl (.inr ⟨e,hout⟩)


/- Trace backwards only to the LAST loss. A transient loss repaired before
   the refusal never creates an obligation. -/
inductive Gap (i : String) (a : ScannerState) : ScannerState → Prop where
  | start : ¬ Active i a → Gap i a a
  | step {u v} : Gap i a u → scanNextToken u=.ok (some v) → ¬ Active i v → Gap i a v

lemma last_loss {i : String} {z : ScannerState} (path : ScanPrefix i z) (hz : ¬ Active i z) :
    ∃ s p t c, BreakAt i s p t c ∧ Gap i t z := by
  induction path with
  | seed => exact (hz (.inl (scanSeed_depth0 i).1)).elim
  | @step a t path hn ih =>
    by_cases ha : Active i a
    · obtain ⟨p,c,hp,_⟩ := step_kind hn
      exact ⟨a,p,t,c,classify path hp hn ha hz,.start hz⟩
    · obtain ⟨s,p,u,c,hb,hg⟩ := ih ha
      exact ⟨s,p,u,c,hb,.step hg hn hz⟩

lemma gap_end {i : String} {a z : ScannerState} (path : ScanPrefix i a) (g : Gap i a z) :
    ScanPrefix i z ∧ ¬ Active i z := by
  induction g with
  | start h => exact ⟨path,h⟩
  | step _ hn h ih => exact ⟨.step ih.1 hn,h⟩

def Missing (i : String) (s p : ScannerState) (c : Char) : Prop :=
    (s.flowLevel=0 ∧ (c='[' ∨ c='{') ∧ ¬ ReturnEntry.Window i s) ∨
    ∃ e, s.inFlow=true ∧ GrammarOwnedUntil.OwnedUntil i s e ∧ Fault i s p c e ∧ ¬ Selected i s p c e
lemma missing_of_break {i : String} {s p t : ScannerState} {c : Char}
    (hb : BreakAt i s p t c) : Missing i s p c := by
  rcases narrow hb with h | ⟨d,hf,ht,hmu,hns⟩
  · exact .inl h
  · exact .inr ⟨d,hf,ht,fault hb hf hmu,hns⟩

/- This version can be discharged from pre-state source facts without
   reasoning about the rest of the run or any refusal constructor. -/
def LocalCoverage : Prop := ∀ i, Member i → ∀ s p t c, ScanPrefix i s →
    scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken s=.ok (some t) →
    ¬ Missing i s p c

lemma stable_of_coverage (h : LocalCoverage) : Stable := by
  intro i hm s p t c hb
  exact h i hm s p t c hb.1 hb.2.1 hb.2.2.1 (missing_of_break hb)

lemma leaf_of_coverage (h : LocalCoverage) : ScansAt 33 :=
  leaf33 (stable_of_coverage h)


def AfterLoss (k : Nat) : Prop :=
  ∀ i, Member i → ∀ s p t c z, ScanPrefix i s →
    scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken s=.ok (some t) →
    Missing i s p c → Gap i t z → ∀ e : ScanError, e.ctorIdx=k →
    ¬ (scanNextToken z=.error e ∨ (scanNextToken z=.ok none ∧ EndError z e))

def AtActive (k : Nat) : Prop :=
  (k ≠ 33 → StepAt k) ∧ (k=22 ∨ k=36 → EndAt k)

lemma each (k : Nat) : ScansAt k ↔ AtActive k ∧ AfterLoss k := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro _ i hm s e path _ he hn
      exact h i e (site_implies_refusal ⟨s,path,.inl hn⟩) he hm
    · intro _ i hm s e path _ he hn hend
      exact h i e (site_implies_refusal ⟨s,path,.inr ⟨hn,hend⟩⟩) he hm
    · intro i hm s p t c z path _ hn _ hg e he hr
      exact h i e (site_implies_refusal ⟨z,(gap_end (.step path hn) hg).1,hr⟩) he hm
  · rintro ⟨ha,hl⟩ i e hs he hm
    obtain ⟨z,path,hr⟩ := refusal_local hs
    by_cases hz : Active i z
    · rcases hr with hn|⟨hn,hend⟩
      · exact ha.1 (fun h => FlowEofLeaf.step_no_flow_eof path hn (he.trans h)) i hm z e path hz he hn
      · have hzero : z.flowLevel=0 := by
          rcases hz with h|⟨_,ht⟩
          · exact h
          · exact GrammarDocumentEndCut.document_eof_closed path hn ht
        have hk := end_support hm path hzero hn hend
        rw [he] at hk
        exact ha.2 hk i hm z e path hzero he hn hend
    · obtain ⟨s,p,t,c,hb,hg⟩ := last_loss path hz
      exact hl i hm s p t c z hb.1 hb.2.1 hb.2.2.1 (missing_of_break hb) hg e he hr

lemma exact33 : ScansAt 33 ↔ AfterLoss 33 :=
  (each 33).trans ⟨And.right,fun h => ⟨⟨fun h => (h rfl).elim,fun h => (by omega)⟩,h⟩⟩

lemma all34 : ScannerComplete ↔ Checks ∧ ∀ k, k ∈ remainingScans → AfterLoss k := by
  rw [scanner_iff_remaining]
  constructor
  · exact fun h => ⟨checks_needed h,fun k hk => ((each k).mp (h k hk)).2⟩
  · rintro ⟨hc,hl⟩ k hk
    refine (each k).mpr ⟨⟨hc.1 k hk,?_⟩,hl k hk⟩
    rintro (rfl|rfl)
    · exact hc.2.1
    · exact hc.2.2

#print axioms leaf_of_coverage
#print axioms exact33
#print axioms all34
end L4YAML.Tests.Guards.ReturnFrontier
