import GrammarSignificant
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarTrackedCut L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarBracketReplay
namespace L4YAML.Tests.Guards.GrammarSourceStep

/-- Exact source-directed step after native preparation. This preserves the
original grammar's selected constructor and exact next tape, rather than
asking every native branch to seek the grammar independently. -/
structure SourceStep (i : String) (s p : ScannerState) (c : Char) where
  landing : SurfPos
  finish : SurfPos
  finalCol : Nat
  nextStack : List Bool
  before : Role
  after : Role
  finalRole : Role
  phase : List Bool
  nextPhase : List Bool
  live : List Origin
  nextLive : List Origin
  parked : Array (Option SurfPos)
  active : Option SurfPos
  corr : ScannerSurfCorr p landing
  byte : landing.chars.head?=some c
  role : RoleRel s.flowStack.toList.reverse (nativeRole s) before
  phaseSync : Sync s phase (activeMark s)
  align : Aligned s parked active live
  real : s.inFlow=true → LastTokenReal s.tokens
  fresh : s.inFlow=true → nativeRole s=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none
  fragment : Significant landing finish s.flowStack.toList.reverse nextStack before after phase nextPhase
  rest : Tape finish ⟨[],finalCol⟩ nextStack [] after finalRole nextPhase [false] nextLive 0 true
  delta : Delta s.flowLevel landing before live nextLive
  liveQuiet : ∀ n ∈ nextLive, QuietAt n.depth s.flowStack.toList.reverse nextStack before after phase nextPhase

theorem source_step {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TrackedCut i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hstop : ∀ landing, ScannerSurfCorr p landing → skipSep landing=landing) :
    Nonempty (SourceStep i s p c) := by
  obtain ⟨q,col,u,v,ps,live,ks,o,hq,hrole,hTape,hphase,hAlign,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hland : skipSep q=landing := by rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop landing hcl]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hstack : agrees s s.flowStack.toList.reverse := rfl
  have halen : s.flowStack.toList.reverse.length=s.flowLevel := (agreesSize hstack hsync).symm
  rcases L4YAML.Tests.Guards.GrammarSignificant.next hTape with ⟨_,_,_,hempty,_⟩ | ⟨r,k,x,y,rs,ls,hrel,hn,hfrag,hrest,hdelta,_,hquiet⟩
  · rw [hland] at hempty
    have hh := congrArg (fun v : SurfPos => v.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · rw [hland,halen] at hdelta
    rw [hland] at hfrag
    have hreal' : s.inFlow=true → LastTokenReal s.tokens := by
      intro hf
      apply hreal
      intro he
      have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
      simp [he,hf] at hfa
    exact ⟨⟨landing,r,col,k,x,y,v,ps,rs,live,ls,ks,o,hcl,hhead,hrole.trans hrel,hphase,hAlign,hreal',hfresh,hfrag,hrest,hdelta,hquiet⟩⟩

#print axioms source_step
end L4YAML.Tests.Guards.GrammarSourceStep
