import L4YAML.Scanner.Scanner
import L4YAML.Scanner.IndexedDispatch
import L4YAML.Indexed.CharStream
open L4YAML L4YAML.Scanner L4YAML.Indexed
/-! Raw scanner correspondence. The final reduction is conditional on live dispatch.
    The ordinary indexed scanner can discard comments, so its state relation only
    tracks observations shared by the raw and filtered APIs. -/
namespace CursorBridge
structure Same {i : String} (s : ScannerState) (x : IxCursor i) : Prop where
  src : s.input = i
  bound : s.inputEnd = i.utf8ByteSize
  off : s.offset = x.pos.offset
  line : s.line = x.pos.line
  col : s.col = x.pos.col

theorem start (i : String) : Same (ScannerState.mk' i) (IxCursor.start i) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem look (i : String) (p : String.Pos.Raw) (n : Nat) :
    ScannerState.peekAt?Loop i i.utf8ByteSize p n = IxCursor.peekAt?Loop i p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [ScannerState.peekAt?Loop, IxCursor.peekAt?Loop, ih]

variable {i : String} {s : ScannerState} {x : IxCursor i}

theorem observations (h : Same s x) :
    s.currentPos = x.pos ∧ s.peek? = x.peek? ∧ s.peekBack? = x.peekBack? ∧
    ∀ n, s.peekAt? n = x.peekAt? n := by
  simp only [ScannerState.currentPos, ScannerState.peek?, IxCursor.peek?,
    ScannerState.peekBack?, IxCursor.peekBack?, ScannerState.peekAt?, IxCursor.peekAt?,
    h.src, h.off, h.line, h.col, h.bound, look]
  simp

theorem advance (h : Same s x)
    (safe : x.pos.offset < i.utf8ByteSize →
      (String.Pos.Raw.next i ⟨x.pos.offset⟩).byteIdx ≤ i.utf8ByteSize) :
    Same s.advance x.advance := by
  unfold ScannerState.advance IxCursor.advance
  simp only [h.src, h.bound, h.off]
  by_cases lt : x.pos.offset < i.utf8ByteSize
  · simp only [lt, ↓reduceDIte, ↓reduceIte, IxCursor.nextOffsetClamped, Nat.min_eq_left (safe lt)]
    by_cases nl : (String.Pos.Raw.get i ⟨x.pos.offset⟩ == '\n') = true <;>
      by_cases cr : (String.Pos.Raw.get i ⟨x.pos.offset⟩ == '\r') = true <;>
      simp only [nl, cr, Bool.or_eq_true, ↓reduceIte, or_true, true_or, or_self] <;>
      constructor <;> simp [h.line,h.col]
  · simpa only [lt, ↓reduceDIte, ↓reduceIte] using h
#print axioms observations
#print axioms advance
def bytes (l : List Char) := (String.ofList l).utf8ByteSize
lemma consB (c : Char) (r : List Char) : bytes (c :: r) = c.utf8Size + bytes r := by
  change bytes ([c] ++ r) = _
  unfold bytes
  rw [String.ofList_append, String.utf8ByteSize_append]
  change (String.singleton c).utf8ByteSize + _ = _
  rw [String.utf8ByteSize_singleton]

lemma getAux (l : List Char) (c : Char) (r : List Char) (p q : String.Pos.Raw)
    (h : q.byteIdx = p.byteIdx + bytes l) :
    String.Pos.Raw.utf8GetAux (l ++ c :: r) p q = c := by
  induction l generalizing p with
  | nil =>
    have e : q = p := by
      cases q; cases p; simp [bytes] at h; simp [h]
    subst q
    simp [String.Pos.Raw.utf8GetAux]
  | cons a l ih =>
    rw [consB] at h
    have ne : p ≠ q := fun e => by have := a.utf8Size_pos; subst q; omega
    have hh : q.byteIdx = (p + a).byteIdx + bytes l := by
      rw [String.Pos.Raw.byteIdx_add_char]; omega
    simp [String.Pos.Raw.utf8GetAux, ne, ih _ hh]

def Legal (x : IxCursor i) : Prop :=
  ∃ l r, i.toList = l ++ r ∧ x.pos.offset = bytes l

theorem legal_step (hx : Legal x) :
    (x.pos.offset < i.utf8ByteSize →
      (String.Pos.Raw.next i ⟨x.pos.offset⟩).byteIdx ≤ i.utf8ByteSize) ∧
    Legal x.advance := by
  by_cases lt : x.pos.offset < i.utf8ByteSize
  · obtain ⟨l, r, eq, off⟩ := hx
    have size : i.utf8ByteSize = bytes l + bytes r := by
      have h := congrArg bytes eq
      simpa [bytes, String.ofList_append] using h
    cases r with
    | nil => have z : bytes [] = 0 := rfl; omega
    | cons c r =>
      rw [consB] at size
      have read : String.Pos.Raw.get i ⟨x.pos.offset⟩ = c := by
        unfold String.Pos.Raw.get
        rw [eq]
        exact getAux l c r _ _ (by simpa using off)
      have step : (String.Pos.Raw.next i ⟨x.pos.offset⟩).byteIdx = x.pos.offset + c.utf8Size := by
        unfold String.Pos.Raw.next
        simp only [String.Pos.Raw.byteIdx_add_char, read]
      have hb : (String.Pos.Raw.next i ⟨x.pos.offset⟩).byteIdx ≤ i.utf8ByteSize := by omega
      refine ⟨fun _ => hb, l ++ [c], r, by simp [eq], ?_⟩
      simp only [IxCursor.advance, lt, ↓reduceDIte, IxCursor.nextOffsetClamped, Nat.min_eq_left hb]
      rw [step,off]
      unfold bytes
      rw [String.ofList_append, String.utf8ByteSize_append]
      change _ = _ + (String.singleton c).utf8ByteSize
      rw [String.utf8ByteSize_singleton]
  · exact ⟨fun h => False.elim (lt h), by simpa [IxCursor.advance, lt] using hx⟩
theorem walk (h : Same s x) (hx : Legal x) (n : Nat) :
    Same (s.advanceN n) (x.advanceN n) ∧ Legal (x.advanceN n) := by
  induction n generalizing s x with
  | zero => exact ⟨h,hx⟩
  | succ n ih =>
    have r := legal_step hx
    exact ih (advance h r.1) r.2
#print axioms walk
theorem allInputs (i : String) (n : Nat) :
    Same ((ScannerState.mk' i).advanceN n) ((IxCursor.start i).advanceN n) :=
  (walk (start i) ⟨[],i.toList,rfl,rfl⟩ n).1
#print axioms allInputs

open L4YAML.Scanner.Indexed L4YAML.CharPredicates
theorem spaces (h : Same s x) (hx : Legal x) (n m : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) (hm : i.utf8ByteSize - x.pos.offset ≤ m) :
    Same (skipTrailingSpaces s n) (L4YAML.Scanner.Indexed.skipWhitespaceLoop x m) := by
  induction n generalizing s x m with
  | zero =>
    have hp : x.peek? = none := by simp [IxCursor.peek?, show ¬ x.pos.offset < i.utf8ByteSize by omega]
    cases m <;> simp [skipTrailingSpaces,L4YAML.Scanner.Indexed.skipWhitespaceLoop,peekIsWhiteSpace,hp,h]
  | succ n ih =>
    have eq := (observations h).2.1
    cases m with
    | zero =>
      have hp : x.peek? = none := by simp [IxCursor.peek?, show ¬ x.pos.offset < i.utf8ByteSize by omega]
      simpa [skipTrailingSpaces,L4YAML.Scanner.Indexed.skipWhitespaceLoop,eq,hp] using h
    | succ m =>
      rw [skipTrailingSpaces,L4YAML.Scanner.Indexed.skipWhitespaceLoop,eq]
      unfold peekIsWhiteSpace
      cases hp : x.peek? with
      | none => exact h
      | some ch =>
        by_cases hw : (ch == ' ' || ch == '\t') = true
        · have lt : x.pos.offset < i.utf8ByteSize := by
            apply Classical.byContradiction
            intro hn'
            simp [IxCursor.peek?, hn'] at hp
          have gt := IxCursor.advance_offset_lt_of_hasMore x lt
          have ha := legal_step hx
          simpa only [isWhiteSpaceBool,isSpaceBool,isTabBool,hw,Bool.false_eq_true,↓reduceIte] using
            ih (advance h ha.1) ha.2 m (by omega) (by omega)
        · simpa only [isWhiteSpaceBool,isSpaceBool,isTabBool,hw,Bool.false_eq_true,↓reduceIte] using h

theorem close {y : ScannerStateIx i} (h : Same s y.cursor) (hy : Legal y.cursor)
    (flow : s.flowLevel = y.flowLevel) :
    validateFlowClose s = ScannerStateIx.validateTrailingContentIx y := by
  have a : Same (skipTrailingSpaces s (s.inputEnd - s.offset + 1)) (skipWhitespace y.cursor) :=
    spaces h hy _ _ (by rw [h.bound,h.off]; omega) (by omega)
  unfold validateFlowClose ScannerStateIx.validateTrailingContentIx
  simp only [flow, (observations a).2.1, a.line, a.col]
  split <;> try rfl

#print axioms spaces
#print axioms close
def eraseToken (t : IxToken i) : Positioned YamlToken := ⟨t.start,t.token,t.stop⟩

structure Aligned (s : ScannerState) (y : ScannerStateIx i) : Prop where
  pos : Same s y.cursor
  legal : Legal y.cursor
  tokens : s.tokens = y.tokens.tokens.map eraseToken

variable {y : ScannerStateIx i}

theorem initial (i : String) : Aligned (ScannerState.mk' i) (ScannerStateIx.mk' i) :=
  ⟨start i, ⟨[],i.toList,rfl,rfl⟩,by
    change (#[] : Array (Positioned YamlToken)) = (#[] : Array (IxToken i)).map eraseToken
    simp⟩

theorem emit (h : Aligned s y) (t : YamlToken) : Aligned (s.emit t) (y.emit t) := by
  refine ⟨⟨h.pos.src,h.pos.bound,h.pos.off,h.pos.line,h.pos.col⟩,h.legal,?_⟩
  change s.tokens.push _ = (y.tokens.tokens.push _).map eraseToken
  rw [Array.map_push,h.tokens,(observations h.pos).1]
  rfl

theorem emitAt (h : Aligned s y) (p : YamlPos) (t : YamlToken)
    (ho : p.offset ≤ y.cursor.pos.offset) :
    Aligned (s.emitAt p t) (y.emitAt p t ho) := by
  refine ⟨⟨h.pos.src,h.pos.bound,h.pos.off,h.pos.line,h.pos.col⟩,h.legal,?_⟩
  change s.tokens.push _ = (y.tokens.tokens.push _).map eraseToken
  rw [Array.map_push,h.tokens,(observations h.pos).1]
  rfl

theorem move (h : Aligned s y) : Aligned s.advance y.advance := by
  have a := legal_step h.legal
  refine ⟨advance h.pos a.1,a.2,?_⟩
  · unfold ScannerState.advance
    dsimp only
    repeat' split
    all_goals exact h.tokens


theorem bom (h : Aligned s y) : Aligned s.consumeBOM y.consumeBOM := by
  have a := move h
  exact ⟨⟨a.pos.src,a.pos.bound,a.pos.off,a.pos.line,rfl⟩,a.legal,a.tokens⟩

def initL (i : String) : ScannerState :=
  let s := (ScannerState.mk' i).emit .streamStart
  match s.peek? with
  | some '\uFEFF' => s.consumeBOM
  | _ => s
def initR (i : String) : ScannerStateIx i :=
  let y := (ScannerStateIx.mk' i).emit .streamStart
  match y.peek? with
  | some '\uFEFF' => y.consumeBOM
  | _ => y

theorem allStarts (i : String) : Aligned (initL i) (initR i) := by
  have h := emit (initial i) .streamStart
  unfold initL initR
  dsimp only
  rw [(observations h.pos).2.1]
  change Aligned _ (match ((ScannerStateIx.mk' i).emit .streamStart).cursor.peek? with
                     | some '\uFEFF' => ((ScannerStateIx.mk' i).emit .streamStart).consumeBOM
                     | _ => (ScannerStateIx.mk' i).emit .streamStart)
  split <;> first | exact bom h | exact h
#print axioms allStarts
#print axioms emitAt
theorem trailing (h : Aligned s y) (hf : y.flowLevel = 0) :
    validateTrailingContent s s.inputEnd = ScannerStateIx.validateTrailingContentIx y := by
  have a : Same (skipTrailingSpaces s (s.inputEnd - s.offset + 1))
      (L4YAML.Scanner.Indexed.skipWhitespace y.cursor) :=
    spaces h.pos h.legal _ _ (by rw [h.pos.bound,h.pos.off]; omega) (by omega)
  unfold validateTrailingContent ScannerStateIx.validateTrailingContentIx
  simp only [hf, (observations a).2.1, a.line, a.col]
  cases (L4YAML.Scanner.Indexed.skipWhitespace y.cursor).peek? <;> rfl
#print axioms trailing
open L4YAML.Scanner.Indexed.ScannerStateIx

theorem indent_eq (h : s.indentColumns = y.indentColumns) :
    s.currentIndent = y.currentIndent ∧ s.indents.size = y.indents.size := by
  have hb := congrArg Array.back? h
  have hs := congrArg Array.size h
  simp only [ScannerState.indentColumns, ScannerStateIx.indentColumns, Array.size_map,
    Array.back?_map] at hs hb
  refine ⟨?_,hs⟩
  unfold ScannerState.currentIndent ScannerStateIx.currentIndent
  cases a : s.indents.back? <;> cases b : y.indents.back? <;> simp_all

theorem unwind (h : Aligned s y) (hc : s.indentColumns = y.indentColumns)
    (k : Int) (n : Nat) :
    Aligned (unwindIndentsLoop s k n) (unwindIndentsLoopIx y k n) := by
  induction n generalizing s y with
  | zero => simpa only [unwindIndentsLoop,unwindIndentsLoopIx] using h
  | succ n ih =>
    obtain ⟨hi,hs⟩ := indent_eq hc
    rw [unwindIndentsLoop,unwindIndentsLoopIx,hi,hs]
    split
    · apply ih
      · have he := CursorBridge.emit h .blockEnd
        exact ⟨⟨h.pos.src,h.pos.bound,h.pos.off,h.pos.line,h.pos.col⟩,h.legal,he.tokens⟩
      · change s.indents.pop.map (·.column) = y.indents.pop.map (·.column)
        simpa [ScannerState.indentColumns,ScannerStateIx.indentColumns,Array.map_pop] using congrArg Array.pop hc
    · exact h

theorem finish (h : Aligned s y) (hc : s.indentColumns = y.indentColumns) :
    ((unwindIndents s (-1)).emit .streamEnd).tokens =
    ((unwindIndentsIx y (-1)).emit .streamEnd).tokens.tokens.map eraseToken := by
  have a := unwind h hc (-1) s.indents.size
  rw [(indent_eq hc).2] at a
  unfold unwindIndents unwindIndentsIx
  rw [(indent_eq hc).2]
  exact (CursorBridge.emit a .streamEnd).tokens
#print axioms finish

variable (ts : L4YAML.Indexed.TokenStream i)

lemma elem (j : Nat) : (ts.tokens.map eraseToken)[j]! = eraseToken ts.tokens[j]! := by
  by_cases h : j < ts.tokens.size
  · rw [getElem!_pos _ _ (by simp [h]),getElem!_pos ts.tokens j h,Array.getElem_map]
  · rw [getElem!_neg _ _ (by simp [h]),getElem!_neg ts.tokens j h]
    rfl

lemma elemVal (j : Nat) : (ts.tokens.map eraseToken)[j]!.val = ts.tokens[j]!.token := by rw [elem]; rfl
lemma elemPos (j : Nat) : (ts.tokens.map eraseToken)[j]!.pos = ts.tokens[j]!.start := by rw [elem]; rfl

lemma eq_prevRealIdx (j : Nat) :
    prevRealIdx? (ts.tokens.map eraseToken) j = prevRealIdxIx? ts j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [prevRealIdx?,prevRealIdxIx?]
    simp only [ih, elemVal] <;> rfl

lemma eq_flowOpenIdxLoop (d j : Nat) :
    flowOpenIdxLoop (ts.tokens.map eraseToken) d j = flowOpenIdxLoopIx ts d j := by
  induction j generalizing d with
  | zero => rfl
  | succ j ih =>
    rw [flowOpenIdxLoop.eq_def,flowOpenIdxLoopIx.eq_def]
    simp only [ih, elemVal] <;> rfl

lemma eq_flowOpenIdx (j : Nat) :
    flowOpenIdx? (ts.tokens.map eraseToken) j = flowOpenIdxIx? ts j := by
  unfold flowOpenIdx? flowOpenIdxIx?
  simp only [eq_flowOpenIdxLoop] <;> rfl

lemma eq_propsRunStart (j : Nat) :
    propsRunStart (ts.tokens.map eraseToken) j = propsRunStartIx ts j := by
  unfold propsRunStart propsRunStartIx
  simp only [elemVal, eq_prevRealIdx] <;> rfl

lemma eq_trailingNodeRun :
    trailingNodeRun? (ts.tokens.map eraseToken) = trailingNodeRunIx? ts := by
  unfold trailingNodeRun? trailingNodeRunIx?
  simp only [Array.size_map, elemVal, eq_prevRealIdx, eq_flowOpenIdx, eq_propsRunStart] <;> rfl

lemma eq_propsBlockScanLoop (j : Nat) :
    propsBlockScanLoop (ts.tokens.map eraseToken) j = propsBlockScanLoopIx ts j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [propsBlockScanLoop,propsBlockScanLoopIx]
    simp only [ih, elemVal] <;> rfl

lemma eq_crossedPropsExcessIdx :
    crossedPropsExcessIdx? (ts.tokens.map eraseToken) = crossedPropsExcessIdxIx? ts := by
  unfold crossedPropsExcessIdx? crossedPropsExcessIdxIx?
  simp only [Array.size_map, elemVal, eq_prevRealIdx, eq_flowOpenIdx, eq_propsBlockScanLoop] <;> rfl

lemma eq_crossedPropsExcessPos :
    crossedPropsExcessPos? (ts.tokens.map eraseToken) = crossedPropsExcessPosIx? ts := by
  unfold crossedPropsExcessPos? crossedPropsExcessPosIx?
  simp only [elemPos, eq_crossedPropsExcessIdx] <;> rfl

lemma eq_propsBlockLineCrossLoop (j : Nat) :
    propsBlockLineCrossLoop (ts.tokens.map eraseToken) j = propsBlockLineCrossLoopIx ts j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [propsBlockLineCrossLoop,propsBlockLineCrossLoopIx]
    simp only [ih, elemVal, elemPos, eq_prevRealIdx] <;> rfl

lemma eq_runLineCrossPos :
    runLineCrossPos? (ts.tokens.map eraseToken) = runLineCrossPosIx? ts := by
  unfold runLineCrossPos? runLineCrossPosIx?
  simp only [Array.size_map, elemVal, elemPos, eq_prevRealIdx, eq_flowOpenIdx, eq_propsBlockLineCrossLoop] <;> rfl

lemma eq_bodyLineCrossPos :
    bodyLineCrossPos? (ts.tokens.map eraseToken) = bodyLineCrossPosIx? ts := by
  unfold bodyLineCrossPos? bodyLineCrossPosIx?
  simp only [Array.size_map, elemVal, elemPos, eq_prevRealIdx] <;> rfl

theorem anyColumn (hc : s.indentColumns = y.indentColumns) (k : Nat) :
    s.indents.any (fun e => e.column == (k : Int)) =
    y.indents.any (fun e => e.column == (k : Int)) := by
  have hh := congrArg (fun a : Array Int => a.any (fun col => col == (k : Int))) hc
  simpa [ScannerState.indentColumns,ScannerStateIx.indentColumns,Array.any_map,Function.comp_def] using hh

theorem diagnostics (h : Aligned s y) (hc : s.indentColumns = y.indentColumns)
    (hf : s.inFlow = y.inFlow) :
    scanLoop_checkDanglingNode s = scanLoopIx_checkDanglingNode y ∧
    scanLoop_checkFlowValueIndent s = scanLoopIx_checkFlowValueIndent y := by
  unfold scanLoop_checkDanglingNode scanLoopIx_checkDanglingNode scanLoop_checkFlowValueIndent
    scanLoopIx_checkFlowValueIndent danglingNodePos? danglingNodePosIx? underIndentedFlowValuePos?
    underIndentedFlowValuePosIx? runLineCrossDanglingPos? runLineCrossDanglingPosIx?
  simp only [hf,h.tokens,Array.size_map,eq_trailingNodeRun,eq_crossedPropsExcessPos,
    eq_prevRealIdx,eq_flowOpenIdx,eq_propsRunStart,eq_runLineCrossPos,eq_bodyLineCrossPos,
    elemVal,elemPos,anyColumn hc]
  exact ⟨rfl,rfl⟩
#print axioms diagnostics

def project {i : String} : Except ScanError (L4YAML.Indexed.TokenStream i) →
    Except ScanError (Array (Positioned YamlToken))
  | .error e => .error e
  | .ok ts => .ok (ts.tokens.map eraseToken)
lemma filtered (i : String) (h : scan i = project (scanIx i)) :
    scanFiltered i = project (scanFilteredIx i) := by
  unfold scanFiltered scanFilteredIx
  rw [h]
  cases scanIx i with
  | error => rfl
  | ok ts =>
    simp only [project, Except.ok.injEq, Array.filter_map]
    rfl
#print axioms filtered

def Step {i : String} (R : ScannerState → ScannerStateIx i → Prop)
    (s : ScannerState) (x : ScannerStateIx i) : Prop :=
  match scanNextToken s, scanNextTokenIx x with
  | .error a, .error b => a = b
  | .ok none, .ok none =>
    s.flowLevel = x.flowLevel ∧ s.directivesPresent = x.directivesPresent ∧
    scanLoop_checkDanglingNode s = scanLoopIx_checkDanglingNode x ∧
    scanLoop_checkFlowValueIndent s = scanLoopIx_checkFlowValueIndent x ∧
    ((unwindIndents s (-1)).emit .streamEnd).tokens =
      ((unwindIndentsIx x (-1)).emit .streamEnd).tokens.tokens.map eraseToken
  | .ok (some a), .ok (some b) => R a b
  | _, _ => False

lemma loop {i : String} (R : ScannerState → ScannerStateIx i → Prop)
    (step : ∀ s x, R s x → s.line = x.cursor.pos.line ∧ s.col = x.cursor.pos.col ∧ Step R s x)
    (n : Nat) (s : ScannerState) (x : ScannerStateIx i) (h : R s x) :
    scanLoop s n = project (scanLoopIx x n) := by
  induction n generalizing s x with
  | zero =>
    obtain ⟨hl,hc,_⟩ := step s x h
    rw [scanLoop,scanLoopIx,hl,hc]
    rfl
  | succ n ih =>
    obtain ⟨hl,_,hs⟩ := step s x h
    rw [scanLoop,scanLoopIx]
    unfold Step at hs
    cases a : scanNextToken s with
    | error e =>
      cases b : scanNextTokenIx x with
      | error f => simp [a,b] at hs; subst f; rfl
      | ok y => cases y <;> simp [a,b] at hs
    | ok t =>
      cases b : scanNextTokenIx x with
      | error => cases t <;> simp [a,b] at hs
      | ok y =>
        cases t <;> cases y <;> simp only [a,b] at hs
        · obtain ⟨hf,hd,hg,hv,ht⟩ := hs
          simp only [hf,hd,hg,hv,ht,hl]
          split
          · rfl
          split
          · rfl
          cases scanLoopIx_checkDanglingNode x <;> try rfl
          cases scanLoopIx_checkFlowValueIndent x <;> rfl
        · exact ih _ _ hs
#print axioms loop

structure Boundary (s : ScannerState) (y : ScannerStateIx i) : Prop where
  pair : Aligned s y
  columns : s.indentColumns = y.indentColumns
  flow : s.flowLevel = y.flowLevel
  dirs : s.directivesPresent = y.directivesPresent

theorem boundary_start (i : String) : Boundary (initL i) (initR i) := by
  refine ⟨allStarts i,?_,?_,?_⟩ <;>
    unfold initL initR <;> dsimp only <;> repeat' split
  all_goals
    simp [ScannerState.indentColumns, ScannerStateIx.indentColumns, ScannerState.consumeBOM,
      ScannerStateIx.consumeBOM, ScannerState.advance, ScannerStateIx.advance, ScannerState.emit,
      ScannerStateIx.emit, ScannerState.mk', ScannerStateIx.mk']
  all_goals repeat' split
  all_goals first | rfl | simp

inductive Reach (i : String) : ScannerState → ScannerStateIx i → Prop where
  | start : Reach i (initL i) (initR i)
  | next {s y t z} : Reach i s y → scanNextToken s = .ok (some t) →
      scanNextTokenIx y = .ok (some z) → Reach i t z

/-- The remaining one-step obligation on jointly reachable inputs. -/
def Dispatch (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  match scanNextToken s, scanNextTokenIx y with
  | .error e, .error f => e = f
  | .ok none, .ok none => True
  | .ok (some t), .ok (some z) => Boundary t z
  | _, _ => False

theorem from_dispatch (hd : ∀ (i : String) s (y : ScannerStateIx i),
    Reach i s y → Boundary s y → Dispatch s y) (input : String) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) := by
  let R := fun s (y : ScannerStateIx input) => Reach input s y ∧ Boundary s y
  have step : ∀ s y, R s y → s.line = y.cursor.pos.line ∧ s.col = y.cursor.pos.col ∧ Step R s y := by
    rintro s y ⟨hr,hb⟩
    refine ⟨hb.pair.pos.line,hb.pair.pos.col,?_⟩
    have a := hd input s y hr hb
    unfold Dispatch at a
    unfold Step
    cases l : scanNextToken s with
    | error e =>
      cases r : scanNextTokenIx y with
      | error f => simpa [l,r] using a
      | ok z => cases z <;> simp [l,r] at a
    | ok t =>
      cases r : scanNextTokenIx y with
      | error f => cases t <;> simp [l,r] at a
      | ok z =>
        cases t <;> cases z <;> simp only [l,r] at a
        · have dg := diagnostics hb.pair hb.columns (by
            simp only [ScannerState.inFlow, ScannerStateIx.inFlow,hb.flow])
          exact ⟨hb.flow,hb.dirs,dg.1,dg.2,finish hb.pair hb.columns⟩
        · exact ⟨Reach.next hr l r,a⟩
  have raw : scan input = project (scanIx input) :=
    loop R step ((input.utf8ByteSize + 1) * 4) _ _ ⟨.start,boundary_start input⟩
  exact ⟨raw,filtered input raw⟩
#print axioms from_dispatch
theorem lastVal (ts : L4YAML.Indexed.TokenStream i) :
    lastRealTokenVal? (ts.tokens.map eraseToken) = lastRealTokenValIx? ts := by
  unfold lastRealTokenVal? lastRealTokenValIx?
  simp only [Array.size_map,elemVal] <;> rfl

theorem guards (h : Boundary s y) (hk : s.simpleKeyAllowed = y.simpleKeyAllowed)
    (c : Char) :
    scanNextToken_checkNoPendingDirectives s = scanNextTokenIx_checkNoPendingDirectives y ∧
    scanNextToken_checkBareDocument s = scanNextTokenIx_checkBareDocument y ∧
    scanNextToken_checkAdjacentValue s c = scanNextTokenIx_checkAdjacentValue y c := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  unfold scanNextToken_checkNoPendingDirectives scanNextTokenIx_checkNoPendingDirectives
    scanNextToken_checkBareDocument scanNextTokenIx_checkBareDocument
    scanNextToken_checkAdjacentValue scanNextTokenIx_checkAdjacentValue
  simp only [h.dirs,h.pair.pos.line,h.pair.pos.col,hk,f,h.pair.tokens,lastVal,anyColumn h.columns]
  exact ⟨True.intro,rfl,rfl⟩

theorem landing (h : Boundary s y) (u : ScannerState) (v : ScannerStateIx i)
    (hk : u.simpleKeyAllowed = v.simpleKeyAllowed) :
    scanNextToken_checkDanglingNode s u = scanNextTokenIx_checkDanglingNode y v ∧
    scanNextToken_checkFlowValueIndent s u = scanNextTokenIx_checkFlowValueIndent y v := by
  have hd := diagnostics h.pair h.columns (by
    simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow])
  unfold scanNextToken_checkDanglingNode scanNextTokenIx_checkDanglingNode
    scanNextToken_checkFlowValueIndent scanNextTokenIx_checkFlowValueIndent
  rw [hk]
  cases v.simpleKeyAllowed
  · exact ⟨rfl,rfl⟩
  · exact hd
#print axioms guards
#print axioms landing
end CursorBridge
