import ReturnLookahead
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.ReturnInduction
open L4YAML.Tests.Guards.ReturnGuards
open L4YAML.Tests.Guards.ReturnLookahead
open L4YAML.Tests.Guards.ReturnFrontier
open L4YAML.Tests.Guards.GrammarOwnedUntil
namespace L4YAML.Tests.Guards.ReturnOneStep

/- Exact alternative to the sufficient Openers hypothesis. Only an actual
   outer entry that never recovers before EOF can give a 33 witness. -/
def Stranded : Prop :=
  ∃ i, Member i ∧ ∃ s p t c z, ScanPrefix i s ∧ s.flowLevel=0 ∧
    scanNextToken_preprocess s=.ok (some (p,c)) ∧ scanNextToken s=.ok (some t) ∧
    (c='[' ∨ c='{') ∧ ¬ ReturnEntry.Window i s ∧ Gap i t z ∧ scanNextToken z=.ok none

lemma exact_stranded : ScansAt 33 ↔ ¬ Stranded := by
  constructor
  · rintro h ⟨i,hm,s,p,t,c,z,path,_,_,hn,_,_,hg,he⟩
    obtain ⟨pz,hl⟩ := gap_end (.step path hn) hg
    have hz : z.flowLevel>0 := Nat.pos_of_ne_zero (fun h => hl (.inl h))
    have hs : scan i=.error (.unterminatedFlowCollection '[' z.line) :=
      site_implies_refusal ⟨z,pz,.inr ⟨he,.inl ⟨hz,rfl⟩⟩⟩
    exact h i _ hs rfl hm
  · intro h i e hs he hm
    obtain ⟨z,pz,hr⟩ := refusal_local hs
    rcases hr with hr | ⟨hn,hend⟩
    · exact FlowEofLeaf.step_no_flow_eof pz hr he
    have hz : z.flowLevel≠0 := fun h => FlowEofLeaf.end_no_flow_eof hend h he
    have hl : ¬ Active i z := by
      rintro (h|⟨_,ht⟩)
      · exact hz h
      · exact hz (GrammarDocumentEndCut.document_eof_closed pz hn ht)
    obtain ⟨s,p,t,c,hb,hg⟩ := last_loss pz hl
    have hx : ∃ out, scanNextToken t=.ok out := by
      clear pz hl hz hend
      generalize (none : Option ScannerState) = last at hn
      induction hg generalizing last with
      | start _ => exact ⟨_,hn⟩
      | step _ hr _ ih => exact ih _ hr
    obtain ⟨out,hout⟩ := hx
    obtain ⟨h0,hc,hw⟩ := break_is_entry hb hout
    exact h ⟨i,hm,s,p,t,c,z,hb.1,h0,hb.2.1,hb.2.2.1,hc,hw,hg,hn⟩

/- No unbounded continuation. A non-active step error under Openers has
   to occur immediately after the flow-in scalar that lost ownership. -/
def NextAt (k : Nat) : Prop :=
  ∀ i, Member i → ∀ s p t c d, ScanPrefix i s → s.inFlow=true →
    scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken s=.ok (some t) →
    OwnedUntil i s d → Fault i s p c d → ¬ Selected i s p c d →
    ∀ e : ScanError, e.ctorIdx=k → scanNextToken t ≠ .error e

lemma each (h : Openers) (k : Nat) : ScansAt k ↔ AtActive k ∧ (k≠33 → NextAt k) := by
  constructor
  · intro hk
    refine ⟨((ReturnFrontier.each k).mp hk).1,?_⟩
    intro _ i hm s p t c d path _ _ hn _ _ _ e he hr
    exact hk i e (site_implies_refusal ⟨t,.step path hn,.inl hr⟩) he hm
  · rintro ⟨ha,hnext⟩ i e hs he hm
    obtain ⟨z,path,hr⟩ := refusal_local hs
    rcases hr with herr|⟨hn,hend⟩
    · have hk : k≠33 := fun h => FlowEofLeaf.step_no_flow_eof path herr (he.trans h)
      by_cases hz : Active i z
      · exact ha.1 hk i hm z e path hz he herr
      cases path with
      | seed => exact hz (.inl (scanSeed_depth0 i).1)
      | @step s t path hn =>
        obtain ⟨p,c,hp,_⟩ := step_kind hn
        have hb := classify path hp hn (active_if_next h hm path hn) hz
        rcases missing_of_break hb with ⟨h0,hc,hw⟩|⟨d,hf,ht,hmu,hns⟩
        · exact hw (h i hm s p z c path h0 hp hn hc)
        · exact hnext hk i hm s p z c d path hf hp hn ht hmu hns e he herr
    · have hzero : z.flowLevel=0 := by
        rcases active_if_next h hm path hn with h|⟨_,ht⟩
        · exact h
        · exact GrammarDocumentEndCut.document_eof_closed path hn ht
      have hk := end_support hm path hzero hn hend
      rw [he] at hk
      exact ha.2 hk i hm z e path hzero he hn hend

lemma all34 (h : Openers) : ScannerComplete ↔ Checks ∧
    ∀ k, k ∈ remainingScans → k≠33 → NextAt k := by
  rw [scanner_iff_remaining]
  constructor
  · exact fun hr => ⟨checks_needed hr,fun k hk => ((each h k).mp (hr k hk)).2⟩
  · rintro ⟨hc,hl⟩ k hk
    refine (each h k).mpr ⟨⟨hc.1 k hk,?_⟩,hl k hk⟩
    rintro (rfl|rfl)
    · exact hc.2.1
    · exact hc.2.2

#print axioms exact_stranded
#print axioms all34
end L4YAML.Tests.Guards.ReturnOneStep
