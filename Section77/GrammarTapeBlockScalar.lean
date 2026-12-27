import GrammarTapeGuardedFrontier
import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarReceiptTape
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeBlockScalar

/-- The grammar proof now retains BlockScalarEnd, including the computed
scanner stop and legal trailing comments. Only the native owner-indent
correspondence is needed at the block-scalar dispatch. -/
theorem replay_block_scalar_cut {i : String} {s p t : ScannerState} {c : Char}
    {q r : SurfPos} {col n : Nat} {P : SurfPos → SurfPos → Prop}
    (path : ScanPrefix i s) (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hchar : c = '|' ∨ c = '>')
    (hder : BlockScalarEnd P n q r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hmin : n = (max 0 ((adOf p).currentIndent + 1)).toNat)
    (hd : scanNextToken_dispatchContent (adOf p) c = .ok t) : TapeCut i t := by
  obtain ⟨rr,hcr⟩ := corr_of_prefix (.step path hn)
  obtain ⟨st,hstop,_,hcomment⟩ := hder
  have hc' : ScannerSurfCorr (adOf p) q := by
    unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some c := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
    unfold adOf; split <;> exact hpk
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base
  have hb' : L4YAML.Proofs.IndentStackBase.SentinelBase (adOf p) := by
    unfold adOf; split <;> exact hb
  have hlo := currentIndent_ge_of_base hb' hc'
  have hstop' := dispatchContent_blockScalar_at hc' hcr hpk hchar hlo hd
  rw [← hmin,hstop] at hstop'
  obtain rfl := Option.some.inj hstop'
  have hs := L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack (adOf p) c t hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack s p c hp] at hs
  refine ⟨r,col,?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hcr]
    exact (sslComments_skip hcomment).symm
  · rwa [hs]

#print axioms replay_block_scalar_cut
end L4YAML.Tests.Guards.GrammarTapeBlockScalar
