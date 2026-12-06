module
public import SequenceMapPrefix
public import TracePrefix
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed
open OwnerSource

/-- Event-bearing sequence completion at the actual selected row width.
    An indentless entry can occupy a mapping row. -/
def TSeqFill (sc : ScannerState) (level : Fin sc.indents.size)
    (slot ending : SurfPos) (events : List Event) : Prop :=
  ∃ value before after, TBlockIndented (width sc level) .blockIn slot value before ∧
    TCompactSeqTail (width sc level) value ending after ∧ events = before ++ after

lemma OwnerSource.MapOpening.traceEmbed {sc parent child p first e events context}
    (opening : MapOpening sc parent child p first)
    (body : TCompactMap (width sc child) first e events) :
    TBlockIndented (width sc parent) context p e events := by
  cases opening with
  | compact widths ind =>
    rw [widths] at body
    exact .compactMap _ _ _ _ _ _ _ ind body
  | landed fits comments ind =>
    exact .node _ _ _ _ _ (compactMap_to_blockNode fits comments ind body)

lemma OwnerSource.MapOpening.traceSeqEmbed {sc parent child p first e events}
    (opening : MapOpening sc parent child p first)
    (body : TCompactMap (width sc child) first e events) :
    TSeqFill sc parent p e events :=
  ⟨e,events,[],opening.traceEmbed body,.nil _ _,by simp⟩

lemma implicit_sequence_trace_entry {sc : ScannerState} {mapping : Fin sc.indents.size}
    {key colon value line dash slot e : SurfPos} {keyEvents events : List Event}
    (parsed : TImplicitKey key colon keyEvents) (delimiter : GLit ':' colon value)
    (comments : SSLComments value line) (indent : SIndent (width sc mapping) line dash)
    (dashToken : GLit '-' dash slot) (safe : GNot SNsChar slot)
    (filled : TSeqFill sc mapping slot e events) :
    TBlockMapEntry (width sc mapping) key e (keyEvents ++ events) := by
  obtain ⟨v,before,after,item,tail,rfl⟩ := filled
  have entries := StreamBridge.seqEntries_of_tail indent dashToken safe item tail
  have node : TBlockNode (width sc mapping+1) .blockOut value e (before ++ after) :=
    .blockSeq _ _ 0 value value line e [] _ (.none _) comments
      (by simpa [seqSpaces] using entries)
  exact .implicitKeyNode _ _ _ _ _ _ _ parsed delimiter node

/-- The source sequence context and its completed child-map history produce
    the route consumed by the real question dispatcher. No current-entry
    route or output pending node is assumed. Universal production of the
    original source context/history is still open. -/
lemma sequence_question_step_from_history
    {sc : ScannerState} {parent child : Fin sc.indents.size}
    {start block slot first question : SurfPos} {before after : ScannerState}
    {closed openEvents prior past : List Event}
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (corr : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr before question)
    (peek : before.peek? = some '?')
    (step : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (source : ∀ e events, TSeqFill sc parent slot e events →
      TLYamlStream start e (prior ++ events))
    (opening : MapOpening sc parent child slot first)
    (history : TMapPrefix (width sc child) first question past)
    (coupled : closed ++ openEvents = prior ++ past)
    (floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after (width sc child+1))
    (next : L4YAML.Proofs.StreamAccum.NextIsSep after) :
    ∃ keySlot, GLit '?' question keySlot ∧
      L4YAML.Proofs.CouplingBridge.ScannerSurfCorr after keySlot ∧
      DocBridge.TSLYamlStream start after block closed openEvents [] ∧
      StreamBridge.TPendingNode start after false block keySlot closed openEvents [] :=
  question_step_from_history state corr peek step
    (fun e events body => source e events (opening.traceSeqEmbed body))
    history coupled floor next

end L4YAML.Proofs.Serialization.TraceOf
end
