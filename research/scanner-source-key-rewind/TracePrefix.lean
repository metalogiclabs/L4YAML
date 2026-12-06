module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed

/- Actual event-indexed grammar history for the retained-parent B frame.
   This private experiment does not establish universal scanner production. -/
abbrev TMapPrefix (width : Nat) (first current : SurfPos) (past : List Event) : Prop :=
  TStar (TSeq (TBlockMapEntry width) (Lift (SIndent width))) first current past

lemma prependMapEntry {width first line next e before after}
    (entry : TBlockMapEntry width first line before) (ind : SIndent width line next)
    (body : TCompactMap width next e after) : TCompactMap width first e (before ++ after) := by
  cases body with
  | mk _ _ _ _ evHead evTail current tail =>
    simpa only [List.append_assoc] using
      TCompactMap.mk _ _ _ _ _ _ entry (TCompactMapTail.cons _ _ _ _ _ _ _ ind current tail)

lemma TMapPrefix.complete {width first current v e past live rest}
    (history : TMapPrefix width first current past)
    (entry : TBlockMapEntry width current v live) (tail : TCompactMapTail width v e rest) :
    TCompactMap width first e (past ++ live ++ rest) := by
  induction history with
  | nil => simpa using TCompactMap.mk _ _ _ _ _ _ entry tail
  | cons _ _ _ _ _ step more ih =>
    cases step with
    | mk _ _ _ _ _ previous whitespace =>
      rcases whitespace with ⟨ind,rfl⟩
      simpa only [List.append_nil, List.append_assoc] using prependMapEntry previous ind (ih entry)

lemma TMapPrefix.push {width first current line next past live}
    (history : TMapPrefix width first current past)
    (entry : TBlockMapEntry width current line live) (ind : SIndent width line next) :
    TMapPrefix width first next (past ++ live) := by
  induction history with
  | nil =>
    simpa using TStar.cons _ _ _ _ _
      (TSeq.mk _ _ _ _ _ entry (show Lift (SIndent width) line next [] from ⟨ind,rfl⟩)) (TStar.nil next)
  | cons _ _ _ _ _ step more ih =>
    simpa only [List.append_assoc] using TStar.cons _ _ _ _ _ step (ih entry)

lemma TMapPrefix.compact {parent context offset p first current v e past live rest}
    (ind : SIndent offset p first)
    (history : TMapPrefix (parent+1+offset) first current past)
    (entry : TBlockMapEntry (parent+1+offset) current v live)
    (tail : TCompactMapTail (parent+1+offset) v e rest) :
    TBlockIndented parent context p e (past ++ live ++ rest) :=
  .compactMap _ _ _ _ _ _ _ ind (history.complete entry tail)

lemma compactMap_to_blockNode {base context width p line first e events}
    (fits : base ≤ width) (comments : SSLComments p line) (ind : SIndent width line first)
    (body : TCompactMap width first e events) : TBlockNode base context p e events := by
  cases body with
  | mk _ _ _ _ before after firstEntry more =>
    have entries := StreamBridge.mapEntries_of_tail ind firstEntry more
    have shift : base+(width-base) = width := by omega
    exact .blockMap base context (width-base)
      p p line e [] (before++after) (.none _) comments (shift.symm ▸ entries)

lemma TMapPrefix.landed {parent context width p line first current v e past live rest}
    (fits : parent+1 ≤ width) (comments : SSLComments p line) (ind : SIndent width line first)
    (history : TMapPrefix width first current past)
    (entry : TBlockMapEntry width current v live) (tail : TCompactMapTail width v e rest) :
    TBlockIndented parent context p e (past ++ live ++ rest) :=
  .node _ _ _ _ _ (compactMap_to_blockNode fits comments ind (history.complete entry tail))

/-- Feed the retained original map context to the existing real question-step
producer. The current entry route is derived, not another caller premise.
Universal production of the original context/history remains the B residual. -/
lemma question_step_from_history {width : Nat} {start block first question : SurfPos}
    {before after : L4YAML.Scanner.ScannerState} {closed openEvents prior past : List Event}
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (corr : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr before question)
    (peek : before.peek? = some '?')
    (step : L4YAML.Scanner.scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (original : ∀ e events, TCompactMap width first e events →
      TLYamlStream start e (prior ++ events))
    (history : TMapPrefix width first question past)
    (coupled : closed ++ openEvents = prior ++ past)
    (floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after (width+1))
    (next : L4YAML.Proofs.StreamAccum.NextIsSep after) :
    ∃ slot, GLit '?' question slot ∧
      L4YAML.Proofs.CouplingBridge.ScannerSurfCorr after slot ∧
      DocBridge.TSLYamlStream start after block closed openEvents [] ∧
      StreamBridge.TPendingNode start after false block slot closed openEvents [] := by
  apply StreamBridge.TPendingNode.question_step state corr peek step ?_ floor next
  intro e events entry
  rw [coupled]
  have complete := original e _ (history.complete entry (TCompactMapTail.nil _ _))
  simpa only [List.append_nil, List.append_assoc] using complete

end L4YAML.Proofs.Serialization.TraceOf
end
