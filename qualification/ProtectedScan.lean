import qualification.Future
import qualification.FlowHash

open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.Scanner.Indexed.ScannerStateIx

namespace CursorBridge
variable {i : String} {s t : ScannerState} {y z : ScannerStateIx i}

def FlowLanding (s : ScannerState) (y : ScannerStateIx i)
    (t : ScannerState) (z : ScannerStateIx i) : Prop :=
  ∃ u v c, scanNextToken_preprocess s = .ok (some (u,c)) ∧
    scanNextTokenIx_preprocess y = .ok (some (v,c)) ∧ Nested u v ∧
    scanNextToken_checkDanglingNode s u = .ok () ∧
    scanNextToken_checkFlowValueIndent s u = .ok () ∧
    scanNextToken_dispatchStructural u c = .ok none ∧
    scanNextToken_checkNoPendingDirectives u = .ok () ∧
    scanNextToken_checkBareDocument u = .ok () ∧
    scanNextToken_dispatchFlowIndicators (markL u) c = .ok (some t) ∧
    scanNextTokenIx_dispatchFlowIndicators (markR v) c = .ok (some z)

theorem closingRoom {c : Char}
    (q : scanNextTokenIx_dispatchStructural y c = .ok none)
    (p : y.cursor.peek? = some c)
    (close : c = ']' ∨ c = '}')
    (hit : scanNextTokenIx_dispatchFlowIndicators (markR y) c = .ok (some z)) :
    (markR y).currentIndent < ((markR y).cursor.advance.pos.col : Int) := by
  have nz : y.flowLevel ≠ 0 := by
    intro zero
    have f : (markR y).flowLevel = 0 := by unfold markR; split <;> exact zero
    unfold scanNextTokenIx_dispatchFlowIndicators at hit
    cases e : scanNextTokenIx_checkFlowAdjacency (markR y) c <;>
      rw [e] at hit
    all_goals rcases close with rfl | rfl <;>
      simp [f,bind,Except.bind,pure,Except.pure,throw] at hit
  have fl : y.inFlow = true := by simp [ScannerStateIx.inFlow]; omega
  have le : y.currentIndent ≤ (y.cursor.pos.col : Int) := by
    apply Classical.byContradiction
    intro no
    have ge : y.currentIndent ≥ 0 := by omega
    have lo : (y.cursor.pos.col : Int) ≤ y.currentIndent := by omega
    simp [scanNextTokenIx_dispatchStructural,fl,ge,lo,bind,Except.bind,throw] at q
  have inc : y.cursor.advance.pos.col = y.cursor.pos.col + 1 := by
    unfold IxCursor.peek? at p
    split at p
    next lt =>
      have e := Option.some.inj p
      rcases close with rfl | rfl <;> simp [IxCursor.advance,lt,e]
    · contradiction
  have lt : y.currentIndent < (y.cursor.advance.pos.col : Int) := by omega
  unfold markR
  split <;> exact lt

theorem FlowLanding.safe {n : Nat} (land : FlowLanding s y t z)
    (casesOpen : OpenCases n s y) (post : Nested t z) : Guarded t := by
  obtain ⟨u,v,c,l,r,pair,d,f,q,p,g,left,right⟩ := land
  obtain ⟨directive,_,plain⟩ := casesOpen u v c l r pair d f
  have structural := pair.structuralPair c directive
  have qr : scanNextTokenIx_dispatchStructural v c = .ok none := by
    cases rx : scanNextTokenIx_dispatchStructural v c with
    | error => simp [q,rx,Outcome] at structural
    | ok w => cases w <;> first | rfl | simp [q,rx,Outcome,Opt] at structural
  have dirs : (markR v).directivesPresent = false := by
    have no : u.directivesPresent = false := by
      cases a : u.directivesPresent <;> simp [scanNextToken_checkNoPendingDirectives,a] at p ⊢
    have dv := pair.live.ready.1.dirs.symm.trans no
    unfold markR
    split <;> exact dv
  by_cases close : c = ']' ∨ c = '}'
  · exact hashAfterFlow dirs (closingRoom qr (prePeek r) close right) left right post
  · exact hashAfterPush dirs (spaceAfterChecks qr (prePeek r) (plain q p g).1)
      (fun a => close (.inl a)) (fun b => close (.inr b)) right post
#print axioms FlowLanding.safe

theorem openStep {n : Nat} (loose : Loose s y) (safe : Guarded s)
    (rest : OpenCases n s y) : ObservedStep n s y := by
  apply loose.reduce n (hashGuard loose safe)
  intro u v c l r pair d f
  apply dispatchToken loose.1.live.ready.1 u v c l r pair d f
  obtain ⟨directive,docFlag,plain⟩ := rest u v c l r pair d f
  have structural := pair.structuralPair c directive
  refine ⟨?_,?_,?_⟩
  · intro a b no
    have k := directive a b no
    cases x : scanDirective u <;> cases y : scanDirectiveIx v <;>
      simp only [x,y,Outcome] at k <;> try contradiction
    case error.error => exact k
    case ok.ok => exact k.live.ready.1
  · intro m j a b _
    simp only [a,b,Outcome,Opt] at structural
    exact .inl ⟨structural,docFlag m j a b⟩
  · intro q p g
    have qr : scanNextTokenIx_dispatchStructural v c = .ok none := by
      cases rx : scanNextTokenIx_dispatchStructural v c with
      | error => simp [q,rx,Outcome] at structural
      | ok w => cases w <;> first | rfl | simp [q,rx,Outcome,Opt] at structural
    obtain ⟨outside,other⟩ := plain q p g
    exact ⟨spaceAfterChecks qr (prePeek r) outside,
      fun a => other a (Future.refusal pair.marked c a)⟩

def OtherHash (n : Nat) (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  ∀ t z, scanNextToken s = .ok (some t) → scanNextTokenIx y = .ok (some z) →
    Loose t z → 0 < n → ¬ FlowLanding s y t z → Guarded t

def Residual (i : String) : Prop :=
  ∀ n s (y : ScannerStateIx i), AtFuel i (n+1) s y → Loose s y → Guarded s →
    OpenCases n s y ∧ OtherHash n s y

theorem protectedScan (rest : Residual i) (n : Nat)
    (hr : AtFuel i n s y) (h : Loose s y) (safe : Guarded s) : Related s y n n := by
  induction n generalizing s y with
  | zero =>
    have p := h.1.live.ready.1.pair.pos
    unfold Related
    rw [scanLoop,scanLoopIx,p.line,p.col]
    rfl
  | succ n ih =>
    obtain ⟨ops,other⟩ := rest n s y hr h safe
    rcases openStep h safe ops with a|a|⟨p,a⟩|⟨t,z,l,r,b⟩
    · exact matchedFailure a
    · exact a.agree _
    · cases n with
      | zero => omega
      | succ n => exact matchedDelay a
    · unfold Related
      rw [scanLoop,scanLoopIx,l,r]
      rcases b with live|last|⟨pos,err⟩
      · by_cases pos : 0 < n
        · apply ih (.next hr l r) live
          by_cases flow : FlowLanding s y t z
          · exact flow.safe ops live.1
          · exact other t z l r live pos flow
        · have zero : n = 0 := by omega
          have p := live.1.live.ready.1.pair.pos
          change scanLoop t n = project (scanLoopIx z n)
          rw [zero,scanLoop,scanLoopIx,p.line,p.col]
          rfl
      · exact last.agree _
      · cases n with
        | zero => omega
        | succ n => exact matchedFailure err

theorem from_residual (input : String) (rest : Residual input) :
    scan input = project (scanIx input) ∧
    scanFiltered input = project (scanFilteredIx input) := by
  have a := Frame.beginScan input
  have raw : scan input = project (scanIx input) :=
    protectedScan rest _ .start ⟨a.nest,.inl a.check⟩ (guardedStart input)
  exact ⟨raw,filtered input raw⟩
#print axioms from_residual
end CursorBridge
