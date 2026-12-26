import ReturnCutWitness
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.ReturnRollback
open L4YAML.Tests.Guards.ReturnSelection
open L4YAML.Tests.Guards.Section77Residual
namespace L4YAML.Tests.Guards.ReturnGrammar

/- A grammar scalar belongs either to a mapping key or to a flow node
   in block context. The latter has a comment production, then a sibling,
   a document boundary or EOF. The exit must clear the native floor, while every continuation must reach the grammar floor. These floors may differ. -/
def Body (s : ScannerState) (_ : Char) (q r : SurfPos) : Prop :=
  SForbiddenFree q r ∧
  ((∃ n, SNsPlain n .blockKey q r ∧ KeyFollow r) ∨
   ∃ n e, SNsPlain n .flowOut q r ∧ (n : Int)>s.currentIndent ∧
     SSLComments r e ∧ Exit (max 0 (s.currentIndent+1)).toNat (skipSep e))

lemma lower {s : ScannerState} {c : Char} {q r : SurfPos} (h : Body s c q r) : Plain s c q r := by
  obtain ⟨hf,hg⟩ := h
  refine ⟨hf,?_⟩
  rcases hg with h|⟨n,e,hg,hi,hc,he⟩
  · exact .inl h
  rw [←sslComments_skip hc] at he
  obtain ⟨z,hw,hh,hl,hs⟩ := from_comments (plain_col hg) hc he
  refine .inr ⟨n,z,hw,hg,by omega,hh,hl,?_⟩
  exact hs.imp_right (fun h => h n)

lemma body_replay : Replay scanPlainScalar Body := by
  intro i s p t c q r path hz hp hn hd hs hc h
  exact plain path hz hp hn hd hs hc (lower h)

lemma outside_endpoint {s : ScannerState} {q r : SurfPos} {n : Nat}
    (hc : ScannerSurfCorr s q) (hf : s.inFlow=false) (hg : SNsPlain n .flowOut q r)
    (hi : (n : Int)>s.currentIndent)
    (hfree : SForbiddenFree q r) {e : SurfPos} (hcom : SSLComments r e)
    (hex : Exit (max 0 (s.currentIndent+1)).toNat (skipSep e)) :
    ∃ t z, scanPlainScalar s=.ok t ∧ ScannerSurfCorr t z ∧ GStar SSWhite r z ∧ skipSep z=skipSep e := by
  rw [←sslComments_skip hcom] at hex
  obtain ⟨z,hw,hh,hl,hs⟩ := from_comments (plain_col hg) hcom hex
  obtain ⟨t,_,ht,hz,_⟩ := ReturnOutside.outside_scalar s hf hc hg hh hw hl (hs.imp_right (fun h => h n)) hi hfree
  exact ⟨t,z,ht,hz,hh,(gstar_sswhite_skip hh).symm.trans (sslComments_skip hcom)⟩

lemma align_both (hp : Select scanPlainScalar Body) (hb : Select scanBlockScalar Block) :
    ReturnScalar.Scalars := ⟨align hp body_replay,align hb block⟩
lemma flow_end (hp : Select scanPlainScalar Body) (hb : Select scanBlockScalar Block) :
    IffGapCensus.ScansAt 33 := ReturnScalar.leaf33_of_scalars (align_both hp hb)
lemma section77 (hp : Select scanPlainScalar Body) (hb : Select scanBlockScalar Block) :
    Section77 ↔ ∀ k, k ∈ remainingScans → Window k := by
  apply windows _ hb
  intro i hm s p t c path hz ht hpre hn hd hs out ho
  obtain ⟨q,r,k,y,v,hc,hg,hrest⟩ := hp i hm s p t c path hz ht hpre hn hd hs out ho
  exact ⟨q,r,k,y,v,hc,lower hg,hrest⟩

#print axioms outside_endpoint
#print axioms flow_end
#print axioms section77
end L4YAML.Tests.Guards.ReturnGrammar
