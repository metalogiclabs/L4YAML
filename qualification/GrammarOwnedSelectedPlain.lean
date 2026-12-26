import GrammarOwnedPlainUntil
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarOwnedPlainUntil
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarAcceptancePlan
namespace L4YAML.Tests.Guards.GrammarOwnedSelectedPlain

/-- The flow-in plain case of the actual source selection. The indices
guarantee that neither the stack nor the entry phase changes. -/
inductive PlainSelection (n : Nat) : SurfPos → SurfPos → List Bool → List Bool →
    Role → Role → List Bool → List Bool → Prop where
  | mk {q r : SurfPos} {a : List Bool} {u : Role} {ps : List Bool} :
      SNsPlain n .flowIn q r → FStop n .flowIn r → Can true .starter u →
      PlainSelection n q r a a u .yaml ps ps

lemma plain_strict {n : Nat} {q r : SurfPos} (h : SNsPlain n .flowIn q r) :
    r.chars.length < q.chars.length := by
  change SNsPlainMultiLine n .flowIn q r at h
  cases h with
  | mk _ _ hfirst hnext =>
    have hlt := first_line_lt hfirst
    have hle := (gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) hnext).length_le
    omega

/-- Compose the complete original lexical proof at the chosen document
fragment. Its marker-free condition follows from its actual document window
and the suffix of the very same source tape. -/
theorem replay_selected {i : String} {s p : ScannerState} {c : Char} {b e : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (src : UntilSourceStep i s p c e)
    (hdoc : DocumentWindow i b e)
    (hinside : src.landing.chars.length < b.chars.length)
    (hq : n≤src.landing.col) (hi : (n : Int)>p.currentIndent)
    (hplain : PlainSelection n src.landing src.finish s.flowStack.toList.reverse src.nextStack
      src.before src.after src.phase src.nextPhase) :
    ∃ t landed, Recipe s (some t) ∧ OwnedUntil i t e ∧
      GStar SSWhite src.finish landed ∧ ScannerSurfCorr t landed := by
  have hip : p.input=i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans
    (L4YAML.Tests.Guards.RefusalLocal.prefix_input path)
  have hr := src.rest
  have delta := src.delta
  have explicitDelta := src.explicitDelta
  obtain ⟨hstk,ha,hph,hg,hstop,hcan⟩ :
      src.nextStack=s.flowStack.toList.reverse ∧ src.after=.yaml ∧ src.nextPhase=src.phase ∧
      SNsPlain n .flowIn src.landing src.finish ∧ FStop n .flowIn src.finish ∧
      Can true .starter src.before := by
    generalize src.landing = q at hplain
    generalize src.finish = r at hplain
    generalize s.flowStack.toList.reverse = a at hplain
    generalize src.nextStack = a' at hplain
    generalize src.before = u at hplain
    generalize src.after = v at hplain
    generalize src.phase = ps at hplain
    generalize src.nextPhase = ps' at hplain
    cases hplain with
    | mk h hstop hcan => exact ⟨rfl,rfl,rfl,h,hstop,hcan⟩
  have hfree := selected_document_free src hdoc hip hinside (plain_strict hg)
  rw [hstk,ha,hph] at hr
  exact replay_owned_plain_until path hf hp src.corr hq hi hfree src.role src.phaseSync
    src.align src.explicitAlign (src.real hf) (src.fresh hf) hr delta explicitDelta hcan hg hstop

#print axioms replay_selected
end L4YAML.Tests.Guards.GrammarOwnedSelectedPlain
