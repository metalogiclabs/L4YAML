/-
Item 560 NEXT(3), exact item 561 head. Price the shared entry index at
the real dash, question and inherited implicit-key colon dispatches.
The T-side route is retained before its index disappears into TPendingNode.
This is not a proof of arbitrary Depth0 alignment or all OpenFacts.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import all L4YAML.Proofs.Production.StreamAccum
public section
set_option autoImplicit false
namespace FlowBlockResearch.Depth0IndicatorParkWidth
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling

def armed (s : ScannerState) : ScannerState :=
  if s.allowDirectives then { s with allowDirectives := false, documentEverStarted := true } else s

/-- The S-side pendingBlock and pendingMapValue both carry these two bounds.
    They determine the entry index, not just an admissible lower bound. -/
lemma entry_index {s : ScannerState} {n : Nat}
    (hf : IndentFloor s (n + 1)) (ht : s.currentIndent ≤ (n : Int)) :
    s.currentIndent = (n : Int) := by
  have hl := IndentFloor.int_le_of_succ hf
  omega

lemma same_entry_index {s : ScannerState} {n k : Nat}
    (hf : IndentFloor s (n + 1)) (ht : s.currentIndent ≤ (n : Int))
    (hf' : IndentFloor s (k + 1)) (ht' : s.currentIndent ≤ (k : Int)) :
    n = k := by
  have h1 := entry_index hf ht
  have h2 := entry_index hf' ht'
  omega

/-- Retain the T route AND its exact scanner floor at birth. -/
def PaidPark (start scan : SurfPos) (s : ScannerState)
    (ec eo : List Event) (n : Nat) : Prop :=
  (∀ c : Char, ContentPark start scan c ec (n + 1) eo) ∧
  IndentFloor s (n + 1) ∧ s.currentIndent = (n : Int) ∧ NextIsSep s

/-- The retained witness supplies the existing parked OpenFacts side, with
    the geometrical under-run exclusion still explicitly owed. -/
lemma park_side {start scan : SurfPos} {s prep : ScannerState}
    {ec eo : List Event} {n : Nat} {c : Char}
    (h : PaidPark start scan s ec eo n) :
    ContentPark start scan c ec (n + 1) eo ∧
      IndentFloor s (n + 1) ∧ NextIsSep s :=
  ⟨h.1 c, h.2.1, h.2.2.2⟩

lemma dash_birth {sc prep out : ScannerState} {start block atInd : SurfPos}
    {ec eo : List Event} {n : Nat}
    (hS : TSLYamlStream start (armed prep) block ec eo [])
    (hc : ScannerSurfCorr prep atInd) (hn : atInd.col = n)
    (hnf : prep.inFlow = false) (ht : prep.currentIndent ≤ (prep.col : Int))
    (hp : scanNextToken_preprocess sc = .ok (some (prep, '-')))
    (hd : scanNextToken_dispatchBlockIndicators (armed prep) '-' = .ok (some out))
    (hr : ∀ sp' sp_k ev, GLit '-' atInd sp' → GNot SNsChar sp' →
      TBlockIndented n .blockIn sp' sp_k ev → TLYamlStream start sp_k (ec ++ eo ++ ev)) :
    ∃ scan, ScannerSurfCorr out scan ∧ TSLYamlStream start out block ec eo [] ∧
      TPendingNode start false block scan ec eo [] ∧ PaidPark start scan out ec eo n := by
  have pk := preprocess_some_peek hp
  have pk' : (armed prep).peek? = some '-' := by unfold armed; split <;> exact pk
  obtain ⟨scan, lit, notns, corr, stream, park⟩ :=
    TPendingNode.dash_step hS (corr_of_allowDirectives_update hc) pk' hd hr
  have floor := indicator_floor_dash_at_col hn hc hp hd
  have top := indicator_top_dash_at_col hn hc ht hd
  exact ⟨scan, corr, stream, park,
    fun c => ContentPark.block n eo (fun sp_mid ev h => hr _ _ _ lit notns h),
    floor, entry_index floor top, dispatchBlock_next_of_some hnf pk hd⟩

lemma question_birth {sc prep out : ScannerState} {start block atInd : SurfPos}
    {ec eo : List Event} {n : Nat}
    (hS : TSLYamlStream start (armed prep) block ec eo [])
    (hc : ScannerSurfCorr prep atInd) (hn : atInd.col = n)
    (hnf : prep.inFlow = false) (ht : prep.currentIndent ≤ (prep.col : Int))
    (hsave : prep.simpleKey.pos.col = prep.col)
    (hp : scanNextToken_preprocess sc = .ok (some (prep, '?')))
    (hd : scanNextToken_dispatchBlockIndicators (armed prep) '?' = .ok (some out))
    (hr : ∀ sp_k ev, TBlockMapEntry n atInd sp_k ev → TLYamlStream start sp_k (ec ++ eo ++ ev)) :
    ∃ scan, ScannerSurfCorr out scan ∧ TSLYamlStream start out block ec eo [] ∧
      TPendingNode start false block scan ec eo [] ∧ PaidPark start scan out ec eo n := by
  have pk := preprocess_some_peek hp
  have pk' : (armed prep).peek? = some '?' := by unfold armed; split <;> exact pk
  obtain ⟨scan, lit, corr, stream, park⟩ :=
    TPendingNode.question_step hS (corr_of_allowDirectives_update hc) pk' hd hr
  have floor := indicator_floor_question_at_col hn hc (noflow_disp_of_noflow hnf) hp hd
  have top := indicator_top_kv_at_col (Or.inr rfl : '?' = ':' ∨ '?' = '?') hn hc hsave
    (noflow_disp_of_noflow hnf) ht hd
  exact ⟨scan, corr, stream, park,
    fun c => ContentPark.mapValue n eo (fun sp_mid ev h =>
      hr _ _ (.explicitEmpty n _ _ _ _ lit (.node n .blockOut _ _ _ h))),
    floor, entry_index floor top, dispatchBlock_next_of_some hnf pk hd⟩

lemma implicit_colon_birth {sc prep out : ScannerState} {start block atInd : SurfPos}
    {ec eo : List Event} {n : Nat}
    (hS : TSLYamlStream start (armed prep) block ec eo [])
    (hc : ScannerSurfCorr prep atInd) (bundle : ScanBundle sc)
    (hnf : prep.inFlow = false)
    (hposs : sc.simpleKey.possible = true)
    (hn : sc.simpleKey.pos.col = n)
    (hinh : prep.simpleKey = sc.simpleKey)
    (hline : prep.simpleKey.pos.line = prep.line)
    (hbehind : prep.simpleKey.pos.offset ≠ prep.offset)
    (hp : scanNextToken_preprocess sc = .ok (some (prep, ':')))
    (hd : scanNextToken_dispatchBlockIndicators (armed prep) ':' = .ok (some out))
    (hslots : (armed prep).simpleKey.possible = true → ∀ i t,
      i = (armed prep).simpleKey.tokenIndex ∨ i = (armed prep).simpleKey.tokenIndex + 1 →
      (armed prep).tokens.toList[i]? = some t → t.val = .placeholder)
    (hr : ∀ sp' sp_k ev, GLit ':' atInd sp' →
      TBlockNode (n + 1) .blockOut sp' sp_k ev → TLYamlStream start sp_k (ec ++ eo ++ ev)) :
    ∃ scan, ScannerSurfCorr out scan ∧ TSLYamlStream start out block ec eo [] ∧
      TPendingNode start false block scan ec eo [] ∧ PaidPark start scan out ec eo n := by
  have pk := preprocess_some_peek hp
  have pk' : (armed prep).peek? = some ':' := by unfold armed; split <;> exact pk
  obtain ⟨scan, lit, corr, stream, park⟩ :=
    TPendingNode.colon_step hS (corr_of_allowDirectives_update hc) pk' hd hslots hr
  have floor := implicit_key_floor hposs hn hinh hline hbehind hnf hp hd
  have hp' : prep.simpleKey.possible = true := by rw [hinh]; exact hposs
  have hn' : prep.simpleKey.pos.col = n := by rw [hinh]; exact hn
  have top := implicit_colon_top_le bundle.lkt bundle.cf hp hp' hline hbehind hn' hnf hd
  exact ⟨scan, corr, stream, park,
    fun c => ContentPark.mapValue n eo (fun sp_mid ev h => hr _ _ _ lit h),
    floor, entry_index floor top, dispatchBlock_next_of_some hnf pk hd⟩

#print axioms entry_index
#print axioms same_entry_index
#print axioms park_side
#print axioms dash_birth
#print axioms question_birth
#print axioms implicit_colon_birth
end FlowBlockResearch.Depth0IndicatorParkWidth
