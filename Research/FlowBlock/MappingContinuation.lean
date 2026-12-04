/- Before-proof target: preserve a pre-key mapping route across any nested flow
walk, then construct the key and consume the real colon. Predictions: the thaw
needs no TImplicitKey premise and no new nonstandard axiom; the saved-key/start
column equation and local no-break fact remain explicit block-producer debts.
Property heads are included, but their reachable producers are not claimed here. -/
module
public import Research.FlowBlock.Producer
public section
namespace FlowBlockResearch
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.FlowKeyLift
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TokenEvents

/-- The already scanned head before the opening bracket. The bracket content
is deliberately absent: the actual flow fold will produce it. -/
inductive KeyHead (keyStart base : SurfPos) : List Event → Prop where
  | bare (h : keyStart = base) : KeyHead keyStart base []
  | props (propsEnd : SurfPos) (events : List Event)
      (properties : TCNsProperties 0 .blockKey keyStart propsEnd events)
      (separate : SSeparate 0 .blockKey propsEnd base) : KeyHead keyStart base events

lemma KeyHead.complete {keyStart base finish : SurfPos} {headEvents events : List Event} {n : Nat}
    (head : KeyHead keyStart base headEvents)
    (content : TFlowContent n .flowOut base finish events)
    (noBreak : ¬ BreakBetween base finish) (live : ¬ atEnd finish) :
    TImplicitKey keyStart finish (headEvents ++ events) := by
  have converted : TFlowContent 0 .blockKey base finish events :=
    (TraceKeyLift.flowContent_toKey content (.inl ⟨rfl,rfl⟩)).resolve_right
      (fun residue => residue.elim noBreak live)
  cases head with
  | bare heq => subst keyStart; exact .jsonKey _ _ _ _ (.content _ _ _ _ _ converted) (.none _)
  | props propsEnd he hp hs =>
    exact .jsonKey _ _ _ _ (.propsContent _ _ _ _ _ _ _ _ hp hs converted) (.none _)

/-- The saved mapping continuation. Its width is the key-start column, a
surface coordinate; thaw must match it to the actual scanner's saved key.
This is one slice of B, not a proposed replacement for all block frames. -/
@[expose] def MappingOrigin (start keyStart base : SurfPos) (ev_pre : List Event) : Prop :=
  ∃ mapBegin block closed ev_prefix headEvents,
    TLYamlStream start block closed ∧ SIndent keyStart.col mapBegin keyStart ∧
    KeyHead keyStart base headEvents ∧ ev_pre = closed ++ ev_prefix ++ headEvents ∧
    (∀ finish events, TBlockMapEntries keyStart.col mapBegin finish events →
      TLYamlStream start finish (closed ++ ev_prefix ++ events))

/-- The flow invariant carries the same mapping origin across interiors. -/
@[expose] def MappingFlowInv (start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ keyStart base ev_pre, FlowInvAt start base ev_pre sc ∧ MappingOrigin start keyStart base ev_pre

lemma mapping_flow_step {start : SurfPos} {sc out : ScannerState}
    (h : MappingFlowInv start sc) (step : scanNextToken sc = .ok (some out))
    (inside : 1 ≤ sc.flowLevel) :
    (1 ≤ out.flowLevel → MappingFlowInv start out) ∧
    (out.flowLevel = 0 → TDepth0 start out ∧ ScanBundle out ∧
      ∃ keyStart base ev_pre, ClosedFlowAt start base ev_pre out ∧ MappingOrigin start keyStart base ev_pre) := by
  obtain ⟨keyStart,base,ev_pre,flow,origin⟩ := h
  obtain ⟨keep,close⟩ := flow_fold_step_pinned start base ev_pre sc out step inside flow
  exact ⟨fun hi => ⟨keyStart,base,ev_pre,keep hi,origin⟩,
    fun hz => let ⟨depth,bundle,closed⟩ := close hz
      ⟨depth,bundle,keyStart,base,ev_pre,closed,origin⟩⟩

/-- Thaw consumes the completed flow content, including an optional property
head, and then the actual colon dispatcher. Only the two named block-producer
debts remain: local line extent and ownership of the restored key column. -/
lemma MappingOrigin.thaw {start keyStart base : SurfPos} {ev_pre : List Event} {sc out : ScannerState}
    (origin : MappingOrigin start keyStart base ev_pre) (closed : ClosedFlowAt start base ev_pre sc)
    (bundle : ScanBundle sc)
    (column : sc.simpleKey.pos.col = keyStart.col)
    (singleLine : ∀ finish, ScannerSurfCorr sc finish → ¬ BreakBetween base finish)
    (peek : sc.peek? = some ':')
    (dispatch : scanNextToken_dispatchBlockIndicators sc ':' = .ok (some out)) :
    TDepth0 start out := by
  obtain ⟨finish,events,n,corr,content,hgo,_⟩ := closed
  obtain ⟨mapBegin,block,ec,ep,eh,stream,indent,head,hpre,route⟩ := origin
  have hmore : sc.offset < sc.inputEnd := by
    by_cases hm : sc.offset < sc.inputEnd
    · exact hm
    · have : sc.peek? = none := by simp [ScannerState.peek?,hm]
      rw [this] at peek; cases peek
  have live : ¬ atEnd finish := by
    intro he
    obtain ⟨c,rest,hchars,_⟩ := peek_corr sc finish corr hmore
    rw [he] at hchars; cases hchars
  have key := head.complete content (singleLine finish corr) live
  have handoff : ImplicitKeyHandoff start sc := by
    refine ⟨block,mapBegin,keyStart,finish,ec,ep,eh ++ events,?_,corr,?_,key,?_,?_⟩
    · exact ⟨stream,by simpa [hpre,List.append_assoc] using hgo⟩
    · rw [column]; exact indent
    · rw [column]; exact route
    · intro hp i t hi ht
      obtain ⟨h0,h1,hp0,hp1⟩ := bundle.akpi.1 hp
      have hi' := ht
      rcases hi with rfl | rfl
      · have he : sc.tokens[sc.simpleKey.tokenIndex]? = some t := by simpa using hi'
        rw [Array.getElem?_eq_getElem h0] at he
        cases he; exact hp0 h0
      · have he : sc.tokens[sc.simpleKey.tokenIndex+1]? = some t := by simpa using hi'
        rw [Array.getElem?_eq_getElem h1] at he
        cases he; exact hp1 h1
  exact handoff.step peek dispatch

#print axioms KeyHead.complete
#print axioms mapping_flow_step
#print axioms MappingOrigin.thaw
end FlowBlockResearch
