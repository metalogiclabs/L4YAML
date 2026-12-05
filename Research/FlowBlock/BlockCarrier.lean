/- Candidate: carry the exact S-side witnesses on every real scanner step.
The S/T cursors must agree; equality of park widths is NOT claimed.
Root origin construction consumes the actual hprefix and optional key head;
general nested mapping continuation and R2 coverage remain separate debts. -/
module
public import Research.FlowBlock.MappingContinuation
public import Research.FlowBlock.ProofPacket
import all Research.FlowBlock.ProofPacket
public import Research.FlowBlock.FrozenFlow
public section
namespace FlowBlockResearch.BlockCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift
open OwnerWitness.P158

@[expose] def SAccum (start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ gram block flow scan b,
    SLYamlStream start gram ∧ BlockStack gram block ∧
    FlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block flow ∧
    (sc.flowLevel = 0 → PendingNode sc b start flow scan) ∧
    (b = true → sc.directivesPresent = true) ∧ ScannerSurfCorr sc scan ∧
    (sc.flowLevel ≥ 1 → InteriorGap sc (tailOf sc.tokens) flow scan ∧
      LastTokenReal sc.tokens ∧ sc.allowDirectives = false) ∧ ScanBundle sc

lemma seed (input : String) : SAccum ⟨input.toList,0⟩ (scanSeed input) := by
  obtain ⟨sp, hs, hk, hscf, hf, hp, hc, hz, hb, hm, hsound, hcf, hlkt⟩ :=
    seed_accum input (scanSeed input) rfl
  obtain ⟨hpsv,hni,hak⟩ := seed_flow_inv input (scanSeed input) rfl
  exact ⟨sp,sp,sp,sp,false,hs,.nil sp,hf,fun _ => hp,nofun,hc,
    fun h => False.elim (hz h),⟨hk,hscf,hb,hm,hsound,hcf,hlkt,hak,hpsv,hni⟩⟩

lemma step {start : SurfPos} {sc out : ScannerState} (h : SAccum start sc)
    (hok : scanNextToken sc = .ok (some out)) : SAccum start out := by
  obtain ⟨g,bl,f,s,b,hs,hbl,hf,hp,hdir,hc,hi,bundle⟩ := h
  obtain ⟨g',bl',f',s',b',hs',hbl',hf',hp',hd',hc',hi',_,_,_⟩ :=
    scanNextToken_accum_step sc start g bl f s out hs bundle.kbc bundle.scf hbl hf hp
      hdir hc hi bundle.base bundle.mono bundle.sound bundle.cf bundle.lkt hok
  exact ⟨g',bl',f',s',b',hs',hbl',hf',hp',hd',hc',hi',bundle.step hok⟩

/-- Every successful finite scanner hprefix, not just first-open walks. -/
lemma reachable (input : String) (k : Nat) (sc : ScannerState)
    (h : stateAt input k = some sc) : SAccum ⟨input.toList,0⟩ sc := by
  induction k generalizing sc with
  | zero =>
    rw [stateAt] at h
    cases h
    exact seed input
  | succ k ih =>
    obtain ⟨prev,hprev,hok⟩ := stateAt_succ h
    exact step (ih prev hprev) hok

/-- The returned T park and actual S park share the same cursor. No assertion
that the grammar's two park widths already agree. -/
lemma aligned {start : SurfPos} {sc : ScannerState}
    (s : SAccum start sc) (t : TDepth0 start sc) :
    ∃ gram block flow scan b tb tblock ec eo p,
      SLYamlStream start gram ∧ BlockStack gram block ∧
      FlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block flow ∧
      (sc.flowLevel = 0 → PendingNode sc b start flow scan) ∧
      (b = true → sc.directivesPresent = true) ∧
      TSLYamlStream start sc tblock ec eo p ∧ TPendingNode start tb tblock scan ec eo p ∧
      ScannerSurfCorr sc scan ∧ ScanBundle sc := by
  obtain ⟨g,bl,f,ss,b,hg,hbl,hf,hp,hd,hc,_,bundle⟩ := s
  obtain ⟨tb,tbl,ts,ec,eo,p,ht,hpark,htc,_⟩ := t
  have he := ScannerSurfCorr_unique hc htc
  subst ts
  exact ⟨g,bl,f,ss,b,tb,tbl,ec,eo,p,hg,hbl,hf,hp,hd,ht,hpark,hc,bundle⟩

/-- Actual base close now returns both sides, not only TDepth0. -/
lemma close {start base : SurfPos} {events : List Event} {sc out : ScannerState}
    (s : SAccum start sc) (f : FlowInvAt start base events sc)
    (hok : scanNextToken sc = .ok (some out)) (hi : 1 ≤ sc.flowLevel)
    (hz : out.flowLevel = 0) :
    SAccum start out ∧ TDepth0 start out ∧ ScanBundle out ∧ ClosedFlowAt start base events out :=
  ⟨step s hok,(flow_fold_step_pinned start base events sc out hok hi f).2 hz⟩

/-- General root route, including a grammatical property head. It consumes
the hprefix already produced before the key, not a completed TImplicitKey. -/
lemma rootOrigin {start keyStart base : SurfPos} {headEvents : List Event}
    (hprefix : GStar SLDocumentPrefix start keyStart) (column : keyStart.col = 0)
    (head : KeyHead keyStart base headEvents) :
    MappingOrigin start keyStart base headEvents := by
  refine ⟨keyStart,keyStart,[],[],headEvents,?_,?_,head,by simp,?_⟩
  · exact .single _ keyStart keyStart keyStart [] [] hprefix (.none _) (.nil _)
  · rw [column]
    exact .zero _
  · rw [column]
    intro finish events entries
    have hself : SSLComments keyStart keyStart := by
      cases keyStart with
      | mk chars col =>
        change col = 0 at column
        subst col
        exact .startOfLine _ _ (.nil _)
    simpa using TLYamlStream.bareRoute hprefix finish events
      (TBlockNode.blockMap 0 .blockIn 0 keyStart keyStart keyStart finish [] events
        (.none _) hself entries)

/-- Actual seed hprefix supplies a bare mapping origin at its own cursor.
Later preprocess moves and reachable property heads are not assumed away. -/
lemma seedRootOrigin (input : String) :
    ∃ keyStart, ScannerSurfCorr (scanSeed input) keyStart ∧
      MappingOrigin ⟨input.toList,0⟩ keyStart keyStart [] := by
  obtain ⟨sp,_,corr,col,hprefix⟩ := initial_stream_and_prefix input
  exact ⟨sp,corr,rootOrigin hprefix col (.bare rfl)⟩

#print axioms seed
#print axioms step
#print axioms reachable
#print axioms aligned
#print axioms close
#print axioms rootOrigin
#print axioms seedRootOrigin
end FlowBlockResearch.BlockCarrier
