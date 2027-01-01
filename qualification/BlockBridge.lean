import qualification.CursorBridge
open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.CharPredicates
open L4YAML.Scanner.Indexed.ScannerStateIx
namespace CursorBridge
variable {i : String} {s : ScannerState} {y : ScannerStateIx i} {x : IxCursor i}


theorem tabsBack (input : String) (pos fuel : Nat) :
    ScannerState.hasTabInPrecedingWhitespaceLoop input pos fuel =
      ScannerStateIx.hasTabInPrecedingWhitespaceLoop input pos fuel := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ n ih =>
    rw [ScannerState.hasTabInPrecedingWhitespaceLoop,ScannerStateIx.hasTabInPrecedingWhitespaceLoop]
    simp only [ih]

theorem Boundary.tabs (h : Boundary s y) :
    s.hasTabInPrecedingWhitespace = y.hasTabInPrecedingWhitespace := by
  unfold ScannerState.hasTabInPrecedingWhitespace ScannerStateIx.hasTabInPrecedingWhitespace
  rw [h.pair.pos.src,h.pair.pos.off,tabsBack]
#print axioms Boundary.tabs

theorem propertyLine (ts : L4YAML.Indexed.TokenStream i) (line : Nat) :
    lastTokenIsNodePropertyOnLine (ts.tokens.map eraseToken) line =
      lastTokenIsNodePropertyOnLineIx ts line := by
  unfold lastTokenIsNodePropertyOnLine lastTokenIsNodePropertyOnLineIx lastRealToken? lastRealTokenIx?
  simp only [Array.size_map,elem,eraseToken]
  by_cases h : ts.tokens.size > 0
  · simp only [if_pos h]
    by_cases p : (ts.tokens[ts.tokens.size - 1]!.token == YamlToken.placeholder && decide (ts.tokens.size - 1 > 0)) = true
    · simp only [if_pos p]
      by_cases q : (ts.tokens[ts.tokens.size - 1 - 1]!.token == YamlToken.placeholder && decide (ts.tokens.size - 1 > 1)) = true
      · simp only [if_pos q]
      · simp only [if_neg q]
    · simp only [if_neg p]
  · simp only [if_neg h]
#print axioms propertyLine

structure BlockReads (s : ScannerState) (y : ScannerStateIx i) : Prop where
  implicitLine : s.implicitValueLine = y.implicitValueLine
  marker : s.docStartLine = y.docStartLine
  top : s.indents.back?.map (fun t => (t.column,t.isSequence)) =
    y.indents.back?.map (fun t => (t.column,t.isSequence))

theorem Boundary.keyGuard (h : Boundary s y) (r : BlockReads s y) :
    scanKeyValidate s = scanKeyValidateIx y := by
  have seq : atSequenceIndent s = atSequenceIndentIx y := by
    have top := r.top
    unfold atSequenceIndent atSequenceIndentIx
    cases a : s.indents.back? <;> cases b : y.indents.back? <;>
      simp [a,b,h.pair.pos.col] at top ⊢
    rw [top.1,top.2]
  unfold scanKeyValidate scanKeyValidateIx ScannerState.markerOnLine ScannerStateIx.markerOnLine
  simp only [h.tabs,r.implicitLine,r.marker,h.pair.pos.line,h.pair.pos.col,h.pair.tokens,propertyLine,seq]
  <;> rfl
#print axioms Boundary.keyGuard

theorem Nested.pushMapping (h : Nested s y) (col : Int) :
    Nested (pushMappingIndent s col) (pushMappingIndentIx y col) := by
  have l := h.live
  have b := l.ready.1
  unfold pushMappingIndent pushMappingIndentIx
  rw [(indent_eq b.columns).1]
  split
  · have m := emit b.pair .blockMappingStart
    refine ⟨⟨⟨⟨⟨⟨m.pos.src,m.pos.bound,m.pos.off,m.pos.line,m.pos.col⟩,m.legal,m.tokens⟩,
      ?_,b.flow,b.dirs⟩,l.ready.2⟩,congrArg (fun a => Array.push a none) l.pending,
      l.line,l.col,l.stack,l.poss,l.saved⟩,h.keys,h.explicit⟩
    have hc := b.columns
    simp only [ScannerState.indentColumns,ScannerStateIx.indentColumns,ScannerState.emit,
      ScannerStateIx.emit,Array.map_push] at hc ⊢
    rw [hc]
  · exact h
#print axioms Nested.pushMapping

theorem Nested.pushSequence (h : Nested s y) (col : Int) :
    Nested (pushSequenceIndent s col) (pushSequenceIndentIx y col) := by
  have l := h.live
  have b := l.ready.1
  unfold pushSequenceIndent pushSequenceIndentIx
  rw [(indent_eq b.columns).1]
  split
  · have m := emit b.pair .blockSequenceStart
    refine ⟨⟨⟨⟨⟨⟨m.pos.src,m.pos.bound,m.pos.off,m.pos.line,m.pos.col⟩,m.legal,m.tokens⟩,
      ?_,b.flow,b.dirs⟩,l.ready.2⟩,congrArg (fun a => Array.push a none) l.pending,
      l.line,l.col,l.stack,l.poss,l.saved⟩,h.keys,h.explicit⟩
    have hc := b.columns
    simp only [ScannerState.indentColumns,ScannerStateIx.indentColumns,ScannerState.emit,
      ScannerStateIx.emit,Array.map_push] at hc ⊢
    rw [hc]
  · exact h
#print axioms Nested.pushSequence

theorem keyAfter (h : Boundary s y) :
    (s.emit .key).advance.inFlow = (y.emit .key).advance.inFlow ∧
    (s.emit .key).advance.peek? = (y.emit .key).advance.peek? := by
  have a := motion h .key
  exact ⟨by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,a.flow],
    (observations a.pair.pos).2.1⟩
#print axioms keyAfter

theorem Nested.flowKey (h : Nested s y) (f : s.inFlow = true) :
    Outcome Nested (scanKey s) (scanKeyIx y) := by
  have b := h.live.ready.1
  have a := motion b .key
  have fy : y.inFlow = true := by
    simpa only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow] using f
  have fa : (s.emit .key).advance.inFlow = true := by
    rw [(keyAfter b).1]
    exact fy
  have fb : (y.emit .key).advance.inFlow = true := fy
  obtain ⟨p,g,k,e⟩ := fields (s.emit .key)
  have keys : (s.emit .key).advance.simpleKeyStack.map viewL = y.simpleKeyStack.map viewR := by
    rw [k]
    exact h.keys
  unfold scanKey scanKeyIx
  simp only [f,fy,fa,fb,Bool.not_true,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure,Outcome]
  exact ⟨⟨⟨⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
    a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩,rfl⟩,
    p.trans h.live.pending,congrArg some b.pair.pos.line,congrArg Int.ofNat b.pair.pos.col,
    g.trans h.live.stack,rfl,by intro hp; change false = true at hp; contradiction⟩,
    keys,e.trans h.explicit⟩
#print axioms Nested.flowKey


theorem slotAgreement (ts : L4YAML.Indexed.TokenStream i) :
    nodeSlotAwaited (ts.tokens.map eraseToken) = nodeSlotAwaitedIx ts := by
  unfold nodeSlotAwaited nodeSlotAwaitedIx slotHolderIdx? slotHolderIdxIx?
  simp only [Array.size_map,elemVal,eq_prevRealIdx] <;> rfl
#print axioms slotAgreement

theorem sequenceAgreement (ts : L4YAML.Indexed.TokenStream i) (c : Int) :
    sameIndentSequenceOpen (ts.tokens.map eraseToken) c = sameIndentSequenceOpenIx ts c := by
  unfold sameIndentSequenceOpen sameIndentSequenceOpenIx
  rw [Array.size_map]
  generalize ts.tokens.size = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sameIndentSequenceOpenLoop,sameIndentSequenceOpenLoopIx]
    simp only [elemVal,elemPos,ih] <;> rfl
#print axioms sequenceAgreement

theorem Boundary.entryGuard (h : Boundary s y) (r : BlockReads s y) :
    scanBlockEntryValidate s = scanBlockEntryValidateIx y := by
  have m : atMappingIndent s = atMappingIndentIx y := by
    have top := r.top
    unfold atMappingIndent atMappingIndentIx
    cases a : s.indents.back? <;> cases b : y.indents.back? <;>
      simp [a,b,h.pair.pos.col] at top ⊢
    rw [top.1,top.2]
  unfold scanBlockEntryValidate scanBlockEntryValidateIx
  simp only [m,h.pair.tokens,h.pair.pos.line,h.pair.pos.col,slotAgreement,sequenceAgreement]
#print axioms Boundary.entryGuard

theorem Nested.blockEntry (h : Nested s y) (r : BlockReads s y) (f : s.inFlow = false) :
    Outcome Boundary (scanBlockEntry s) (scanBlockEntryIx y) := by
  have b := h.live.ready.1
  have fy : y.inFlow = false := by
    simpa only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow] using f
  have a := motion (h.pushSequence y.cursor.pos.col).live.ready.1 .blockEntry
  unfold scanBlockEntry scanBlockEntryIx
  simp only [f,fy,Bool.not_false,↓reduceIte,b.tabs,r.implicitLine,ScannerState.markerOnLine,
    ScannerStateIx.markerOnLine,r.marker,b.pair.pos.line,b.pair.pos.col,b.pair.tokens,
    propertyLine,b.entryGuard r]
  split
  · rfl
  · split
    · rfl
    · cases scanBlockEntryValidateIx y with
      | error e => rfl
      | ok u =>
        cases u
        exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
          a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩
#print axioms Nested.blockEntry

theorem Nested.blockKey (h : Nested s y) (r : BlockReads s y) (f : s.inFlow = false) :
    Outcome Boundary (scanKey s) (scanKeyIx y) := by
  have b := h.live.ready.1
  have fy : y.inFlow = false := by
    simpa only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow] using f
  have p := (h.pushMapping y.cursor.pos.col).live.ready.1
  have a := motion p .key
  unfold scanKey scanKeyIx
  simp only [f,fy,Bool.not_false,↓reduceIte,b.keyGuard r,b.pair.pos.col]
  cases scanKeyValidateIx y with
  | error e => rfl
  | ok u =>
    cases u
    simp only [bind,Except.bind,pure,Except.pure,(keyAfter p).1,(keyAfter p).2,
      a.pair.pos.line,a.pair.pos.col]
    repeat' split
    all_goals first | rfl | contradiction | exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,rfl,rfl⟩,
      a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩
#print axioms Nested.blockKey


theorem lineTabs (input : String) (pos col : Nat) (seen : Bool) :
    ScannerState.tabInLineIndentLoop input pos col seen =
      ScannerStateIx.tabInLineIndentLoop input pos col seen := by
  induction col generalizing pos seen with
  | zero => rfl
  | succ n ih =>
    rw [ScannerState.tabInLineIndentLoop,ScannerStateIx.tabInLineIndentLoop]
    simp only [ih]

theorem Nested.valueIndent (h : Nested s y) :
    scanValueIndentTabCheck s = scanValueIndentTabCheckIx y := by
  have b := h.live.ready.1
  have t : s.tabInLineIndent = y.tabInLineIndent := by
    unfold ScannerState.tabInLineIndent ScannerStateIx.tabInLineIndent
    rw [b.pair.pos.src,b.pair.pos.off,b.pair.pos.col,lineTabs]
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  unfold scanValueIndentTabCheck scanValueIndentTabCheckIx
  by_cases p : s.simpleKey.possible = true
  · simp only [f,t,b.tabs,b.pair.pos.src,b.pair.pos.line,b.pair.pos.col,← h.live.poss,p,
      (h.live.saved p).1,tabsBack]
  · simp only [f,t,b.tabs,b.pair.pos.line,b.pair.pos.col,← h.live.poss,if_neg p]
#print axioms Nested.valueIndent

theorem Boundary.valueTab (b : Boundary s y) (col indent : Int) :
    scanValueTabCheck col indent s = scanValueTabCheckIx col indent y := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  unfold scanValueTabCheck scanValueTabCheckIx
  simp only [f,b.pair.pos.line,b.pair.pos.col,(observations b.pair.pos).2.1] <;> rfl
#print axioms Boundary.valueTab

theorem Nested.emptyKey (h : Nested s y) (p : s.simpleKey.possible = true) :
    emptyKeyNested s = emptyKeyNestedIx y := by
  have b := h.live.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  unfold emptyKeyNested emptyKeyNestedIx
  simp only [f,b.pair.pos.col,(indent_eq b.columns).1,(h.live.saved p).2,b.pair.tokens,Array.getElem?_map]
  cases y.tokens.tokens[y.simpleKey.tokenIndex - 1]? <;> rfl
#print axioms Nested.emptyKey

theorem Nested.clearValue (h : Nested s y) :
    Nested (scanValueClearKey s) (scanValueClearKeyIx y) := by
  have l := h.live
  have b := l.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  have reset : Nested {s with simpleKey := { possible := false }}
      {y with simpleKey := {cursor := IxCursor.start i}} := by
    have a := b.pair
    exact ⟨⟨⟨⟨⟨⟨a.pos.src,a.pos.bound,a.pos.off,a.pos.line,a.pos.col⟩,a.legal,a.tokens⟩,
      b.columns,b.flow,b.dirs⟩,l.ready.2⟩,l.pending,l.line,l.col,l.stack,rfl,
      by intro hp; change false = true at hp; contradiction⟩,h.keys,h.explicit⟩
  unfold scanValueClearKey scanValueClearKeyIx
  rw [l.line]
  cases el : y.explicitKeyLine with
  | none => exact h
  | some line =>
    cases p : s.simpleKey.possible with
    | false =>
      have q := l.poss.symm.trans p
      simpa only [q,Bool.false_and,Bool.false_eq_true,↓reduceIte] using h
    | true =>
      have q := l.poss.symm.trans p
      simp only [q,(l.saved p).1,b.pair.pos.off,b.pair.pos.line,h.emptyKey p,f]
      repeat' split
      all_goals first | exact h | exact reset | simpa only [l.line,el,b.pair.pos.off,b.pair.pos.line] using reset
#print axioms Nested.clearValue


theorem jsonFlag (t : YamlToken) : isJsonNodeToken t = isJsonNodeTokenIx t := by
  cases t <;> try rfl
  all_goals rename_i a st; cases st <;> rfl

theorem Nested.glued (h : Nested s y) : flowGluedCollectionValue s = flowGluedCollectionValueIx y := by
  have b := h.live.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  have peek : s.peekAt? 1 = y.peekAt? 1 := (observations b.pair.pos).2.2.2 1
  have atIdx (n : Nat) :
      (match s.tokens[n]? with | some t => isJsonNodeToken t.val | none => false) =
      (match y.tokens.tokens[n]? with | some t => isJsonNodeTokenIx t.token | none => false) := by
    rw [b.pair.tokens,Array.getElem?_map]
    cases y.tokens.tokens[n]? with
    | none => rfl
    | some t => exact jsonFlag t.token
  unfold flowGluedCollectionValue flowGluedCollectionValueIx
  have sz : s.tokens.size = y.tokens.tokens.size := by rw [b.pair.tokens,Array.size_map]
  cases p : s.simpleKey.possible with
  | false =>
    simp only [f,peek,h.live.poss.symm.trans p,Bool.false_and,Bool.false_eq_true,↓reduceIte,sz,atIdx]
    <;> rfl
  | true =>
    simp only [f,peek,h.live.poss.symm.trans p,(h.live.saved p).1,(h.live.saved p).2,b.pair.pos.off,sz]
    by_cases e : (y.simpleKey.cursor.pos.offset == y.cursor.pos.offset) = true <;>
      simp only [Bool.true_and,e,Bool.false_eq_true,↓reduceIte,atIdx] <;> rfl
#print axioms Nested.glued


set_option maxHeartbeats 2000000 in
theorem Nested.valueGuard (h : Nested s y) (r : BlockReads s y) :
    scanValueValidate s = scanValueValidateIx y := by
  have b := h.live.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  have fs : s.isInFlowSequence = y.isInFlowSequence := by
    simp only [ScannerState.isInFlowSequence,ScannerStateIx.isInFlowSequence,b.flow,h.live.stack]
  have seq : atSequenceIndent s = atSequenceIndentIx y := by
    have top := r.top
    unfold atSequenceIndent atSequenceIndentIx
    cases a : s.indents.back? <;> cases z : y.indents.back? <;>
      simp [a,z,b.pair.pos.col] at top ⊢
    rw [top.1,top.2]
  unfold scanValueValidate scanValueValidateIx
  simp only [f,fs,seq,h.glued,ScannerState.markerOnLine,ScannerStateIx.markerOnLine,
    r.implicitLine,r.marker,h.live.line,b.pair.pos.line,b.pair.pos.col,(indent_eq b.columns).1,
    SimpleKeyStateIx.pos]
  cases p : s.simpleKey.possible with
  | false =>
    simp only [h.live.poss.symm.trans p,Bool.false_and,Bool.false_eq_true,↓reduceIte] <;> rfl
  | true =>
    simp only [h.live.poss.symm.trans p,(h.live.saved p).1,(h.live.saved p).2,
      b.pair.tokens,Array.getElem?_map]
    have top := r.top
    cases a : s.indents.back? <;> cases z : y.indents.back? <;>
      simp only [a,z,Option.map_some,Option.map_none,Option.some.injEq,Prod.mk.injEq,
        reduceCtorEq] at top
    all_goals try contradiction
    all_goals try rw [top.1,top.2]
    all_goals cases y.tokens.tokens[y.simpleKey.tokenIndex - 1]? <;> rfl
#print axioms Nested.valueGuard

end CursorBridge
