import qualification.ProtectedScan
import L4YAML.Proofs.Scanner.ColFloor

open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.Scanner.Indexed.ScannerStateIx
open L4YAML.Proofs.ColFloor L4YAML.Proofs.IndentStackBase

namespace CursorBridge
variable {i : String} {s u : ScannerState} {y v : ScannerStateIx i} {n : Nat}

lemma AtFuel.cursorFacts (hr : AtFuel i n s y) : ColFloor s ∧ SentinelBase s := by
  induction hr with
  | start =>
    unfold initL
    dsimp only
    split
    next p =>
      refine ⟨seed_bom_colfloor _ p, ?_⟩
      simp [SentinelBase, ScannerState.consumeBOM, ScannerState.advance,
        ScannerState.emit, ScannerState.mk']
      all_goals repeat' split
      all_goals rfl
    · exact ⟨seed_colfloor _, rfl⟩
  | next _ l _ ih =>
    exact ⟨scanNextToken_colfloor l ih.1 ih.2, scanNextToken_base l ih.2⟩

lemma AtFuel.floorAfterSkip (hr : AtFuel i n s y) {c : Char}
    (l : scanNextToken_preprocess s = .ok (some (u,c)))
    (pair : Nested u v) (nf : v.inFlow = false) :
    v.currentIndent ≤ (v.cursor.pos.col : Int) := by
  obtain ⟨cf,base⟩ := hr.cursorFacts
  have b := pair.live.ready.1
  have old : u.inFlow = false := by
    simpa only [ScannerState.inFlow, ScannerStateIx.inFlow,b.flow] using nf
  have le := preprocessFloor cf base _ _ l old
  rw [(indent_eq b.columns).1,b.pair.pos.col] at le
  exact le

def DispatchOnly (n : Nat) (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  ∀ (u : ScannerState) (v : ScannerStateIx i) (c : Char),
    scanNextToken_preprocess s = .ok (some (u,c)) →
    scanNextTokenIx_preprocess y = .ok (some (v,c)) →
    Nested u v →
    scanNextToken_checkDanglingNode s u = .ok () →
    scanNextToken_checkFlowValueIndent s u = .ok () →
    (c = '%' → u.col = 0 → atDocumentBoundary u = false →
       Outcome Nested (scanDirective u) (scanDirectiveIx v)) ∧
    (∀ t z, scanNextToken_dispatchStructural u c = .ok (some t) →
      scanNextTokenIx_dispatchStructural v c = .ok (some z) → ReadFlag t z) ∧
    (scanNextToken_dispatchStructural u c = .ok none →
    scanNextToken_checkNoPendingDirectives u = .ok () →
    scanNextToken_checkBareDocument u = .ok () →
    (scanNextToken_dispatchFlowIndicators (markL u) c = .ok none →
      scanNextTokenIx_dispatchFlowIndicators (markR v) c = .ok none → AfterFlow n (markL u) (markR v) c))


lemma AtFuel.supplyFloor (hr : AtFuel i (n+1) s y) (d : DispatchOnly n s y) :
    OpenCases n s y := by
  intro a b c l r pair x z
  obtain ⟨one,two,three⟩ := d a b c l r pair x z
  exact ⟨one,two,fun q p g => ⟨fun _ nf => hr.floorAfterSkip l pair nf,three q p g⟩⟩

#print axioms AtFuel.cursorFacts
#print axioms AtFuel.floorAfterSkip
#print axioms AtFuel.supplyFloor
end CursorBridge
