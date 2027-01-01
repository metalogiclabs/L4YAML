import qualification.WhiteBridge
open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.CharPredicates
open L4YAML.Scanner.Indexed.ScannerStateIx
namespace CursorBridge
variable {i : String} {s : ScannerState} {y : ScannerStateIx i} {x : IxCursor i}


def PushedReal (y v : ScannerStateIx i) : Prop :=
  ∃ tok : YamlToken, (tok == .placeholder) = false ∧
    v.tokens = (y.emit tok).tokens ∧ v.directivesPresent = y.directivesPresent

theorem indexedReal {v : ScannerStateIx i} {c : Char}
    (a : c ≠ ']') (b : c ≠ '}')
    (r : scanNextTokenIx_dispatchFlowIndicators y c = .ok (some v)) :
    PushedReal y v := by
  unfold scanNextTokenIx_dispatchFlowIndicators at r
  cases e : scanNextTokenIx_checkFlowAdjacency y c with
  | error => simp [e,bind,Except.bind] at r
  | ok u =>
    cases u
    simp [e,a,b,bind,Except.bind,pure,Except.pure] at r
    split at r
    next p =>
      cases r
      exact ⟨.flowSequenceStart,rfl,rfl,rfl⟩
    split at r
    next p =>
      cases r
      exact ⟨.flowMappingStart,rfl,rfl,rfl⟩
    split at r
    next p =>
      split at r
      · contradiction
      next =>
        cases ent : scanFlowEntryIx y with
        | error err => rw [ent] at r; cases r
        | ok w =>
          rw [ent] at r
          change (Except.ok (some w) : Except ScanError _) = Except.ok (some v) at r
          have eq : w = v := by simpa using r
          subst v
          unfold scanFlowEntryIx at ent
          cases t : lastRealTokenValIx? y.tokens <;> rw [t] at ent
          all_goals dsimp only at ent
          all_goals repeat' split at ent
          all_goals cases ent
          all_goals exact ⟨.flowEntry,rfl,rfl,rfl⟩
    · cases r


theorem hashAfterPush {t : ScannerState} {v : ScannerStateIx i} {c : Char}
    (dirs : y.directivesPresent = false)
    (space : FlowSpace y c) (a : c ≠ ']') (b : c ≠ '}')
    (r : scanNextTokenIx_dispatchFlowIndicators y c = .ok (some v))
    (post : Nested t v) : Guarded t := by
  obtain ⟨fl,room⟩ := indexedRoom space a b r
  obtain ⟨tok,real,eq,d⟩ := indexedReal a b r
  have h := post.live.ready.1
  have f : t.inFlow = true := by
    unfold ScannerState.inFlow
    rw [h.flow]
    exact fl
  have lt : t.currentIndent < (t.col : Int) := by
    rw [(indent_eq h.columns).1,h.pair.pos.col]
    exact room
  apply guardedAfterReal (h.dirs.trans (d.trans dirs)) f lt
    (y.tokens.tokens.map eraseToken)
    (⟨y.cursor.pos,tok,y.cursor.pos⟩ : Positioned YamlToken) real
  rw [h.pair.tokens,eq]
  change (y.tokens.tokens.push _).map eraseToken = _
  rw [Array.map_push]
  rfl
#print axioms hashAfterPush
theorem closeSequenceFacts {v : ScannerStateIx i}
    (l : scanNextTokenIx_dispatchFlowIndicators y ']' = .ok (some v)) :
    v.simpleKeyAllowed = false ∧ v.directivesPresent = y.directivesPresent ∧
      v.currentIndent = y.currentIndent ∧ v.cursor = y.cursor.advance := by
  unfold scanNextTokenIx_dispatchFlowIndicators at l
  cases e : scanNextTokenIx_checkFlowAdjacency y ']' <;>
    cases f : validateTrailingContentIx (scanFlowSequenceEndIx y) <;>
    simp [e,f,bind,Except.bind,pure,Except.pure] at l
  all_goals repeat' split at l
  all_goals first | contradiction | (cases l; exact ⟨rfl,rfl,rfl,rfl⟩)


theorem closeMappingFacts {v : ScannerStateIx i}
    (l : scanNextTokenIx_dispatchFlowIndicators y '}' = .ok (some v)) :
    v.simpleKeyAllowed = false ∧ v.directivesPresent = y.directivesPresent ∧
      v.currentIndent = y.currentIndent ∧ v.cursor = y.cursor.advance := by
  unfold scanNextTokenIx_dispatchFlowIndicators at l
  cases e : scanNextTokenIx_checkFlowAdjacency y '}' <;>
    cases f : validateTrailingContentIx (scanFlowMappingEndIx y) <;>
    simp [e,f,bind,Except.bind,pure,Except.pure] at l
  all_goals repeat' split at l
  all_goals first | contradiction | (cases l; exact ⟨rfl,rfl,rfl,rfl⟩)


theorem hashAfterFlow {t : ScannerState} {v : ScannerStateIx i} {c : Char}
    (dirs : y.directivesPresent = false)
    (room : y.currentIndent < (y.cursor.advance.pos.col : Int))
    (l : scanNextToken_dispatchFlowIndicators s c = .ok (some t))
    (r : scanNextTokenIx_dispatchFlowIndicators y c = .ok (some v))
    (post : Nested t v) : Guarded t := by
  by_cases close : c = ']' ∨ c = '}'
  · have info : t.needIndentCheck = false ∧ v.simpleKeyAllowed = false ∧
        v.directivesPresent = y.directivesPresent ∧ v.currentIndent = y.currentIndent ∧
        v.cursor = y.cursor.advance := by
      rcases close with eq|eq
      · subst c; exact ⟨leftSequenceReset l,closeSequenceFacts r⟩
      · subst c; exact ⟨leftMappingReset l,closeMappingFacts r⟩
    obtain ⟨n,k,d,f,p⟩ := info
    have h := post.live.ready.1
    have no := h.dirs.trans (d.trans dirs)
    have key := post.live.ready.2.trans k
    cases fl : t.inFlow with
    | false => exact guardedBlock no fl n key
    | true =>
      apply guardedFlow no fl _ (.inl key)
      rw [(indent_eq h.columns).1,h.pair.pos.col,f,p]
      exact room
  · exact hashAfterPush dirs (fun _ => room) (fun a => close (.inl a))
      (fun b => close (.inr b)) r post
#print axioms hashAfterFlow

end CursorBridge
