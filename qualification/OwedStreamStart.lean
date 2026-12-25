import OwedSeedClosure
import Tests.Guards.Proofs.OwedStart
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedStart
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf replay)
namespace L4YAML.Tests.Guards.OwedStreamStart

lemma prefix_append_comments {a b c : SurfPos} (hp : SLDocumentPrefix a b)
    (hc : GStar SLComment b c) : SLDocumentPrefix a c := by
  cases hp with
  | comments _ _ g => exact .comments _ _ (GStar_trans g hc)
  | bom rest col _ g => exact .bom _ _ _ (GStar_trans g hc)

/-- A rewind to byte zero can read the original prefix, including a BOM.
Unlike the actual scanner seed, it has not consumed the mark yet. -/
lemma cursor_at_stream_zero {i : String} {s : ScannerState}
    (hM : ∃ ev, TraceOf i ev)
    (ho : s.offset = 0) (hc : s.col = 0)
    (hp : parkOf s = .streamStart) (hpr : propsOf s = [])
    (hl : levelsOf s = []) (hf : s.flowLevel = 0) : Cursor i s := by
  obtain ⟨ev,col,h⟩ := hM
  obtain ⟨s₀,hpre,k⟩ := stream_chain h
  have hch := k (.nil false _)
  obtain ⟨e,hr⟩ := (OwedHere.chain_rest hch).2
  cases hr; rename_i mid e1 e2 hcomments hr
  cases hr; rename_i a e _ hd hr
  have hprefix : SLDocumentPrefix ⟨i.toList,0⟩ mid := by
    exact prefix_append_comments hpre hcomments.1
  have hh : OwedStatement.Head i s ⟨i.toList, 0⟩ a e := by
    simpa [OwedStatement.Head,BlockHead,Node,hf,hpr,hp] using TSeq.mk (P:=Lift SLDocumentPrefix) _ _ _ _ _ ⟨hprefix,rfl⟩ hd
  have hsurf : surf i s = ⟨i.toList,0⟩ := by
    unfold surf surfAt
    rw [ho,hc]
    cases i.toList <;> rfl
  exact ⟨_,_,by rw [hsurf,hl]; exact .mk _ _ _ _ _ hh (.mk _ _ _ _ _ ⟨rfl,rfl⟩ hr),rfl⟩

/-- All seven content dispatches directly behind the stream marker now
owe a valid rewind, including the leading-BOM case left open in item 900. -/
lemma start_behind_stream_marker {a : Arm} (hm : a ∈ content)
    {i : String} {s p s' : ScannerState} {c : Char}
    (hM : ∃ ev, TraceOf i ev)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (ha : a.At p c s')
    {v : PT} (htok : s.tokens.toList = [v]) (hv : v.val = .streamStart)
    (hvo : v.pos.offset = 0) (hflow : s.flowLevel = 0) :
    Field.start.Holds i s' := by
  intro hpend
  obtain ⟨N,T,ht,hr',hT,hfl,hfs⟩ := content_step hm hpre ha
  have hvR : isReal v = true := by simp [isReal,hv]
  have hR : realToks s = [v] := by simp [realToks,htok,hvR]
  have hk : target s' = 1 := by
    rw [target_push hr' hT,hR]
    simp [hv,YamlToken.isNodeProperty]
  have hcut : cutAt s'.tokens.toList (target s') = [v] := by
    rw [ht,htok,hk]
    simp [cutAt,hvR]
  have hoff : startOff s'.tokens.toList [v] v = some 0 := by simp [startOff,hv,hvo]
  have hrw : rewind i s' = some (startAt i s' [v] 0) := by
    have hp' : ¬ target s' = (realToks s').length := hpend
    rw [rewind_eq]; simp [hp',hcut,hoff]
  refine ⟨_,hrw,cursor_at_stream_zero hM rfl ?_ ?_ ?_ ?_ ?_⟩
  · change (cursorOf i 0).2 = 0
    simp [cursorOf,Std.Legacy.Range.forIn_eq_forIn_range']
  · simp [startAt,parkOf,propsOf,hv,YamlToken.isNodeProperty,isDirective]
  · simp [startAt,propsOf,hv,YamlToken.isNodeProperty]
  · simp [startAt,levelsOf,replay,hv,L4YAML.Proofs.IndentReplay.replayL,
      L4YAML.Proofs.IndentReplay.act]
  · exact hfl.trans hflow

#print axioms cursor_at_stream_zero
#print axioms start_behind_stream_marker
end L4YAML.Tests.Guards.OwedStreamStart
