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

def Outcome {A B : Type} (R : A → B → Prop) (a : Except ScanError A)
    (b : Except ScanError B) : Prop :=
  match a,b with
  | .error e,.error f => e = f
  | .ok u,.ok v => R u v
  | _,_ => False

def Opt {A B : Type} (R : A → B → Prop) : Option A → Option B → Prop
  | none, none => True
  | some u, some v => R u v
  | _,_ => False

def Ready (u : ScannerState) (v : ScannerStateIx i) : Prop :=
  Boundary u v ∧ u.simpleKeyAllowed = v.simpleKeyAllowed

def markL (u : ScannerState) : ScannerState :=
  if u.allowDirectives then {u with allowDirectives := false, documentEverStarted := true} else u
def markR (v : ScannerStateIx i) : ScannerStateIx i :=
  if v.allowDirectives then {v with allowDirectives := false, documentEverStarted := true} else v

theorem mark {u : ScannerState} {v : ScannerStateIx i} (h : Ready u v) :
    Ready (markL u) (markR v) := by
  unfold markL markR
  split <;> split <;> exact ⟨⟨⟨⟨h.1.pair.pos.src,h.1.pair.pos.bound,h.1.pair.pos.off,
    h.1.pair.pos.line,h.1.pair.pos.col⟩,h.1.pair.legal,h.1.pair.tokens⟩,h.1.columns,h.1.flow,h.1.dirs⟩,h.2⟩

theorem markers (h : Same s x) :
    atDocumentStart s = atDocumentStartIx x ∧ atDocumentEnd s = atDocumentEndIx x ∧
    atDocumentBoundary s = atDocumentBoundaryIx x := by
  have dash (a : Option Char) : (a == some '-') =
      (match a with | some d => isSequenceEntryBool d | none => false) := by cases a <;> rfl
  have dot (a : Option Char) : (a == some '.') =
      (match a with | some d => isDocEndDotBool d | none => false) := by cases a <;> rfl
  unfold atDocumentBoundary atDocumentBoundaryIx
  unfold atDocumentStart atDocumentStartIx atDocumentEnd atDocumentEndIx
  simp only [h.col,(observations h).2.2.2,dash,dot]
  exact ⟨rfl,rfl,rfl⟩

theorem ordinary (h : Boundary s y) (c : Char)
    (normal : atDocumentBoundary s = false) (plain : c ≠ '%' ∨ s.col ≠ 0) :
    Outcome (Opt Boundary) (scanNextToken_dispatchStructural s c)
      (scanNextTokenIx_dispatchStructural y c) := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  obtain ⟨hs,he,_⟩ := markers h.pair.pos
  simp [atDocumentBoundary] at normal
  have hn : (c == '%' && s.col == 0) = false := by
    rcases plain with hp | hp <;> simp [hp]
  unfold scanNextToken_dispatchStructural scanNextTokenIx_dispatchStructural
  simp only [← hs,← he,← h.pair.pos.col,← h.pair.pos.line,← f,← (indent_eq h.columns).1,
    normal.1,normal.2,hn,Bool.and_false,Bool.or_false,Bool.false_eq_true,ite_false]
  split <;> first | rfl | exact True.intro
#print axioms ordinary

theorem motion (h : Boundary s y) (t : YamlToken) :
    Boundary (s.emit t).advance (y.emit t).advance := by
  refine ⟨move (emit h.pair t),?_,?_,?_⟩
  all_goals
    unfold ScannerState.advance
    dsimp only
    repeat' split
    all_goals first | exact h.columns | exact h.flow | exact h.dirs

theorem suppressed (h : Boundary s y) :
    Boundary {s with simpleKey := {possible := false}} y :=
  ⟨⟨⟨h.pair.pos.src,h.pair.pos.bound,h.pair.pos.off,h.pair.pos.line,h.pair.pos.col⟩,
    h.pair.legal,h.pair.tokens⟩,h.columns,h.flow,h.dirs⟩

theorem decLevel (n m : Nat) (h : n = m) :
    (if n > 0 then n - 1 else 0) = m - 1 := by split <;> omega

theorem sameSequenceStart (h : Boundary s y) :
    Boundary (scanFlowSequenceStart s) (scanFlowSequenceStartIx y) := by
  have a := motion (suppressed h) .flowSequenceStart
  exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
    a.pair.legal,a.pair.tokens⟩,a.columns,congrArg Nat.succ a.flow,a.dirs⟩
#print axioms sameSequenceStart

theorem sameMappingStart (h : Boundary s y) :
    Boundary (scanFlowMappingStart s) (scanFlowMappingStartIx y) := by
  have a := motion (suppressed h) .flowMappingStart
  exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
    a.pair.legal,a.pair.tokens⟩,a.columns,congrArg Nat.succ a.flow,a.dirs⟩
#print axioms sameMappingStart

theorem sameSequenceEnd (h : Boundary s y) :
    Boundary (scanFlowSequenceEnd s) (scanFlowSequenceEndIx y) := by
  have a := motion h .flowSequenceEnd
  exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
    a.pair.legal,a.pair.tokens⟩,a.columns,decLevel _ _ a.flow,a.dirs⟩
#print axioms sameSequenceEnd

theorem sameMappingEnd (h : Boundary s y) :
    Boundary (scanFlowMappingEnd s) (scanFlowMappingEndIx y) := by
  have a := motion h .flowMappingEnd
  exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
    a.pair.legal,a.pair.tokens⟩,a.columns,decLevel _ _ a.flow,a.dirs⟩
#print axioms sameMappingEnd

theorem quietBlock (c : Char) (hd : c ≠ '-') (hq : c ≠ '?') (hc : c ≠ ':') :
    Outcome (Opt Boundary) (scanNextToken_dispatchBlockIndicators s c)
      (scanNextTokenIx_dispatchBlockIndicators y c) := by
  simp [scanNextToken_dispatchBlockIndicators,scanNextTokenIx_dispatchBlockIndicators,hd,hq,hc]
  exact True.intro

theorem adjacency (h : Boundary s y) (c : Char) (hc : c ≠ ':') :
    scanNextToken_checkFlowAdjacency s c = scanNextTokenIx_checkFlowAdjacency y c := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  unfold scanNextToken_checkFlowAdjacency scanNextTokenIx_checkFlowAdjacency
  simp [h.pair.tokens,lastVal,h.pair.pos.line,h.pair.pos.col,f,hc]
  cases y.inFlow <;> cases lastRealTokenValIx? y.tokens <;> rfl

theorem quietFlow (h : Boundary s y) (c : Char)
    (hl : c ≠ '[') (hr : c ≠ ']') (hm : c ≠ '{') (hn : c ≠ '}')
    (hk : c ≠ ',') (hc : c ≠ ':') :
    Outcome (Opt Boundary) (scanNextToken_dispatchFlowIndicators s c)
      (scanNextTokenIx_dispatchFlowIndicators y c) := by
  unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
  rw [← adjacency h c hc]
  cases scanNextToken_checkFlowAdjacency s c <;>
    simp [hl,hr,hm,hn,hk,bind,Except.bind,pure,Except.pure,Outcome,Opt]
#print axioms quietFlow

theorem flowCases (h : Boundary s y) (c : Char)
    (top : s.flowStack.back? = y.flowStack.back?) (hk : c ≠ ',') (hc : c ≠ ':') :
    Outcome (Opt Boundary) (scanNextToken_dispatchFlowIndicators s c)
      (scanNextTokenIx_dispatchFlowIndicators y c) := by
  have adj := adjacency h c hc
  by_cases hSequenceStart : c = '['
  · subst c
    have hb := sameSequenceStart h
    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s '[' with
    | error => rfl
    | ok a =>
      cases a
      exact hb
  by_cases hMappingStart : c = '{'
  · subst c
    have hb := sameMappingStart h
    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s '{' with
    | error => rfl
    | ok a =>
      cases a
      exact hb
  by_cases hSequenceEnd : c = ']'
  · subst c
    have hb := sameSequenceEnd h
    have check := close hb.pair.pos hb.pair.legal hb.flow
    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s ']' with
    | error => rfl
    | ok a =>
      cases a
      simp [h.flow,top,h.pair.pos.line,h.pair.pos.col,bind,Except.bind,pure,Except.pure,check]
      split
      · rfl
      · split
        · cases validateTrailingContentIx (scanFlowSequenceEndIx y) with
          | error => rfl
          | ok => exact hb
        · rfl
  by_cases hMappingEnd : c = '}'
  · subst c
    have hb := sameMappingEnd h
    have check := close hb.pair.pos hb.pair.legal hb.flow
    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s '}' with
    | error => rfl
    | ok a =>
      cases a
      simp [h.flow,top,h.pair.pos.line,h.pair.pos.col,bind,Except.bind,pure,Except.pure,check]
      split
      · rfl
      · split
        · cases validateTrailingContentIx (scanFlowMappingEndIx y) with
          | error => rfl
          | ok => exact hb
        · rfl
  exact quietFlow h c hSequenceStart hSequenceEnd hMappingStart hMappingEnd hk hc
#print axioms flowCases


theorem entry (h : Boundary s y) : Outcome Boundary (scanFlowEntry s) (scanFlowEntryIx y) := by
  have a := motion h .flowEntry
  unfold scanFlowEntry scanFlowEntryIx
  simp only [h.pair.tokens,lastVal,h.pair.pos.line,h.pair.pos.col]
  cases lastRealTokenValIx? y.tokens
  case some t =>
    dsimp only
    split
    · rfl
    · exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
        a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩
  case none =>
    exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
      a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩

theorem comma (h : Boundary s y) :
    Outcome (Opt Boundary) (scanNextToken_dispatchFlowIndicators s ',')
      (scanNextTokenIx_dispatchFlowIndicators y ',') := by
  unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
  rw [← adjacency h ',' (by decide)]
  cases scanNextToken_checkFlowAdjacency s ',' with
  | error => rfl
  | ok a =>
    cases a
    simp [h.flow,h.pair.pos.line,h.pair.pos.col,bind,Except.bind,pure,Except.pure]
    split
    · rfl
    · have he := entry h
      cases l : scanFlowEntry s <;> cases r : scanFlowEntryIx y <;>
        simp only [l,r,Outcome] at he <;> exact he
#print axioms comma

def KeyInfo (u : ScannerState) (v : ScannerStateIx i) : Prop :=
  u.explicitKeyLine.isSome = v.explicitKeyLine.isSome ∧
  u.simpleKey.possible = v.simpleKey.possible ∧
  (u.simpleKey.possible = true →
    u.simpleKey.pos.offset = v.simpleKey.cursor.pos.offset ∧
    u.simpleKey.tokenIndex = v.simpleKey.tokenIndex)

theorem candidate (h : Boundary s y) (key : KeyInfo s y) :
    isValueCandidate s = isValueCandidateIx y := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  have peek : s.peekAt? 1 = y.peekAt? 1 := (observations h.pair.pos).2.2.2 1
  unfold isValueCandidate isValueCandidateIx
  simp only [h.pair.tokens,Array.size_map,Array.getElem?_map,L4YAML.Indexed.TokenStream.size,peek,f,key.1,h.pair.pos.off]
  obtain ⟨a,ha⟩ : ∃ a, y.tokens.tokens[y.tokens.tokens.size - 1]? = a := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, y.tokens.tokens[y.simpleKey.tokenIndex - 1]? = b := ⟨_,rfl⟩
  cases hp : s.simpleKey.possible
  · rw [← key.2.1,hp]
    simp only [Bool.and_false,Bool.false_eq_true,ite_false]
    cases a <;> simp only [ha] <;> rfl
  · obtain ⟨ho,hi⟩ := key.2.2 hp
    rw [← key.2.1,hp,ho,hi]
    cases a <;> cases b <;> simp only [ha,hb] <;> rfl

theorem colon (h : Boundary s y) (key : KeyInfo s y) :
    Outcome (Opt Boundary) (scanNextToken_dispatchFlowIndicators s ':')
      (scanNextTokenIx_dispatchFlowIndicators y ':') := by
  have adj : scanNextToken_checkFlowAdjacency s ':' = scanNextTokenIx_checkFlowAdjacency y ':' := by
    have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
    unfold scanNextToken_checkFlowAdjacency scanNextTokenIx_checkFlowAdjacency
    simp only [h.pair.tokens,lastVal,h.pair.pos.line,h.pair.pos.col,f,candidate h key]
    rfl
  unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
  rw [← adj]
  cases scanNextToken_checkFlowAdjacency s ':' <;>
    simp [bind,Except.bind,pure,Except.pure,Outcome,Opt]
#print axioms colon


def BlockOps (s : ScannerState) (y : ScannerStateIx i) (c : Char) : Prop :=
  (c = '-' → (!s.inFlow && isBlockEntryCandidate s) = true →
    Outcome Boundary (scanBlockEntry s) (scanBlockEntryIx y)) ∧
  (c = '?' → (isKeyCandidate s && flowKeyPredecessorOk s && flowKeyFollowerOk s) = true →
    Outcome Boundary (scanKey s) (scanKeyIx y)) ∧
  (c = ':' → isValueCandidate s = true → Outcome Boundary (scanValue s) (scanValueIx y))

theorem blockCases (h : Boundary s y) (c : Char) (key : c = ':' → KeyInfo s y)
    (ops : BlockOps s y c) :
    Outcome (Opt Boundary) (scanNextToken_dispatchBlockIndicators s c)
      (scanNextTokenIx_dispatchBlockIndicators y c) := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  have peek : s.peekAt? 1 = y.peekAt? 1 := (observations h.pair.pos).2.2.2 1
  have hd : isBlockEntryCandidate s = isBlockEntryCandidateIx y := by
    unfold isBlockEntryCandidate isBlockEntryCandidateIx
    rw [peek] <;> rfl
  have hq : isKeyCandidate s = isKeyCandidateIx y := by
    unfold isKeyCandidate isKeyCandidateIx
    rw [peek,f] <;> rfl
  have hp : flowKeyPredecessorOk s = flowKeyPredecessorOkIx y := by
    unfold flowKeyPredecessorOk flowKeyPredecessorOkIx
    rw [h.pair.tokens,lastVal,f] <;> rfl
  have hf : flowKeyFollowerOk s = flowKeyFollowerOkIx y := by
    unfold flowKeyFollowerOk flowKeyFollowerOkIx
    rw [peek,f] <;> rfl
  by_cases dash : c = '-'
  · subst c
    unfold scanNextToken_dispatchBlockIndicators scanNextTokenIx_dispatchBlockIndicators
    simp [← hd,← f,bind,Except.bind,pure,Except.pure]
    split
    · have a := ops.1 rfl (by simp; assumption)
      cases l : scanBlockEntry s <;> cases r : scanBlockEntryIx y <;>
        simp only [l,r,Outcome] at a <;> exact a
    · exact True.intro
  by_cases question : c = '?'
  · subst c
    unfold scanNextToken_dispatchBlockIndicators scanNextTokenIx_dispatchBlockIndicators
    simp [← hq,← hp,← hf,bind,Except.bind,pure,Except.pure]
    split
    · have a := ops.2.1 rfl (by simp; assumption)
      cases l : scanKey s <;> cases r : scanKeyIx y <;>
        simp only [l,r,Outcome] at a <;> exact a
    · exact True.intro
  by_cases value : c = ':'
  · subst c
    unfold scanNextToken_dispatchBlockIndicators scanNextTokenIx_dispatchBlockIndicators
    simp [← candidate h (key rfl),bind,Except.bind,pure,Except.pure]
    split
    · have a := ops.2.2 rfl (by assumption)
      cases l : scanValue s <;> cases r : scanValueIx y <;>
        simp only [l,r,Outcome] at a <;> exact a
    · exact True.intro
  exact quietBlock c dash question value
#print axioms blockCases

def Indicators (u : ScannerState) (v : ScannerStateIx i) (c : Char) : Prop :=
  u.flowStack.back? = v.flowStack.back? ∧
  (c = ':' → KeyInfo u v) ∧
  (scanNextToken_dispatchFlowIndicators u c = .ok none →
    BlockOps u v c ∧
    (scanNextToken_dispatchBlockIndicators u c = .ok none →
      scanNextToken_checkAdjacentValue u c = .ok () →
      Outcome Boundary (scanNextToken_dispatchContent u c) (scanNextTokenIx_dispatchContent v c)))


theorem unwindFull (h : Boundary s y) (k : Int) (n : Nat) :
    Boundary (unwindIndentsLoop s k n) (unwindIndentsLoopIx y k n) := by
  induction n generalizing s y with
  | zero => simpa only [unwindIndentsLoop,unwindIndentsLoopIx] using h
  | succ n ih =>
    obtain ⟨hi,hs⟩ := indent_eq h.columns
    rw [unwindIndentsLoop,unwindIndentsLoopIx,hi,hs]
    split
    · apply ih
      have he := CursorBridge.emit h.pair .blockEnd
      refine ⟨⟨⟨h.pair.pos.src,h.pair.pos.bound,h.pair.pos.off,h.pair.pos.line,h.pair.pos.col⟩,
        h.pair.legal,he.tokens⟩,?_,h.flow,h.dirs⟩
      change s.indents.pop.map (·.column) = y.indents.pop.map (·.column)
      simpa [ScannerState.indentColumns,ScannerStateIx.indentColumns,Array.map_pop] using
        congrArg Array.pop h.columns
    · exact h

theorem roll (h : Boundary s y) (n : Nat) :
    Boundary (s.advanceN n) (y.advanceN n) := by
  induction n generalizing s y with
  | zero => exact ⟨h.pair,h.columns,h.flow,h.dirs⟩
  | succ n ih =>
    have ha : Boundary s.advance y.advance := by
      refine ⟨move h.pair,?_,?_,?_⟩
      all_goals
        unfold ScannerState.advance
        dsimp only
        repeat' split
        all_goals first | exact h.columns | exact h.flow | exact h.dirs
    exact ih ha

def docL (u : ScannerState) (tok : YamlToken) :=
  let w := unwindIndents u (-1)
  let v := { w with simpleKey := {possible := false} }
  (v.emit tok).advanceN 3

def docR (u : ScannerStateIx i) (tok : YamlToken) :=
  let w := unwindIndentsIx u (-1)
  let v := { w with simpleKey := {cursor := IxCursor.start i} }
  (v.emit tok).advanceN 3

theorem docStep (h : Boundary s y) (tok : YamlToken) :
    Boundary (docL s tok) (docR y tok) := by
  have hu : Boundary (unwindIndents s (-1)) (unwindIndentsIx y (-1)) := by
    unfold unwindIndents unwindIndentsIx
    rw [(indent_eq h.columns).2]
    exact unwindFull h _ _
  unfold docL docR
  dsimp only
  apply roll
  refine ⟨CursorBridge.emit ?_ tok,hu.columns,hu.flow,hu.dirs⟩
  exact ⟨⟨hu.pair.pos.src,hu.pair.pos.bound,hu.pair.pos.off,hu.pair.pos.line,hu.pair.pos.col⟩,
    hu.pair.legal,hu.pair.tokens⟩

theorem docStart (h : Boundary s y) :
    Boundary (scanDocumentStart s) (scanDocumentStartIx y) := by
  have a := docStep h .documentStart
  exact ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
    a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,rfl⟩
#print axioms docStart
theorem docSpaces (h : Same s x) (hx : Legal x) (n m : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) (hm : i.utf8ByteSize - x.pos.offset ≤ m) :
    Same (skipDocEndWhitespace s n) (skipDocEndWhitespaceIx x m) := by
  induction n generalizing s x m with
  | zero =>
    have hp : x.peek? = none := by simp [IxCursor.peek?, show ¬ x.pos.offset < i.utf8ByteSize by omega]
    cases m <;> simp [skipDocEndWhitespace,skipDocEndWhitespaceIx,hp,h]
  | succ n ih =>
    have eq := (observations h).2.1
    cases m with
    | zero =>
      have hp : x.peek? = none := by simp [IxCursor.peek?, show ¬ x.pos.offset < i.utf8ByteSize by omega]
      simpa [skipDocEndWhitespace,skipDocEndWhitespaceIx,eq,hp] using h
    | succ m =>
      rw [skipDocEndWhitespace,skipDocEndWhitespaceIx,eq]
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
          simpa only [hw,Bool.false_eq_true,↓reduceIte] using
            ih (advance h ha.1) ha.2 m (by omega) (by omega)
        · simpa only [hw,Bool.false_eq_true,↓reduceIte] using h


def endL (u : ScannerState) : ScannerState :=
  {docL u .documentEnd with simpleKeyAllowed := true, allowDirectives := true, directivesPresent := false, definedAnchors := #[], explicitKeyLine := none, explicitKeyCol := -1}

def endR (u : ScannerStateIx i) : ScannerStateIx i :=
  {docR u .documentEnd with simpleKeyAllowed := true, allowDirectives := true, directivesPresent := false, definedAnchors := #[], explicitKeyLine := none, explicitKeyCol := -1}

theorem docEnd (h : Boundary s y) :
    Outcome Boundary (scanDocumentEnd s) (scanDocumentEndIx y) := by
  have a := docStep h .documentEnd
  have hb : Boundary (endL s) (endR y) :=
    ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
      a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,rfl⟩
  have eq := docSpaces hb.pair.pos hb.pair.legal (s.inputEnd - (endL s).offset + 1)
    (i.utf8ByteSize + 1) (by rw [h.pair.pos.bound,hb.pair.pos.off]; omega) (by omega)
  unfold scanDocumentEnd scanDocumentEndIx
  rw [h.dirs,h.pair.pos.line]
  split
  · rfl
  · dsimp only
    unfold endL endR docL docR at eq
    simp only [(observations eq).2.1,eq.line,eq.col]
    repeat' first | exact hb | rfl | split
    all_goals grind only
#print axioms docEnd

set_option maxHeartbeats 600000 in
theorem structureCases (h : Boundary s y) (c : Char)
    (directive : c = '%' → s.col = 0 → atDocumentBoundary s = false →
       Outcome Boundary (scanDirective s) (scanDirectiveIx y)) :
    Outcome (Opt Boundary) (scanNextToken_dispatchStructural s c)
      (scanNextTokenIx_dispatchStructural y c) := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  obtain ⟨hs,he,_⟩ := markers h.pair.pos
  unfold scanNextToken_dispatchStructural scanNextTokenIx_dispatchStructural
  simp only [← hs,← he,← h.pair.pos.col,← h.pair.pos.line,← f,← (indent_eq h.columns).1]
  split
  · rfl
  split
  · rfl
  split
  · exact docStart h
  next noStart =>
    split
    · have d := docEnd h
      cases l : scanDocumentEnd s <;> cases r : scanDocumentEndIx y <;>
        simp only [l,r,Outcome] at d <;> exact d
    next noEnd =>
      split
      next yes =>
        simp at yes
        have d := directive yes.1 yes.2 (by
          simp [yes.2] at noStart noEnd
          simp [atDocumentBoundary,noStart,noEnd])
        cases l : scanDirective s <;> cases r : scanDirectiveIx y <;>
          simp only [l,r,Outcome] at d <;> exact d
      · exact True.intro
#print axioms structureCases

def Land (s : ScannerState) (_y : ScannerStateIx i) (a : ScannerState × Char)
    (b : ScannerStateIx i × Char) : Prop :=
  a.2 = b.2 ∧ Ready a.1 b.1 ∧
  (scanNextToken_checkDanglingNode s a.1 = .ok () →
   scanNextToken_checkFlowValueIndent s a.1 = .ok () →
   ((a.2 = '%' → a.1.col = 0 → atDocumentBoundary a.1 = false →
     Outcome Boundary (scanDirective a.1) (scanDirectiveIx b.1))) ∧
   (scanNextToken_dispatchStructural a.1 a.2 = .ok none →
    scanNextToken_checkNoPendingDirectives a.1 = .ok () →
    scanNextToken_checkBareDocument a.1 = .ok () →
    Indicators (markL a.1) (markR b.1) a.2))

def Stages (s : ScannerState) (y : ScannerStateIx i) :=
  Outcome (Opt (Land s y)) (scanNextToken_preprocess s) (scanNextTokenIx_preprocess y)

set_option maxHeartbeats 1000000 in
theorem assemble (hb : Boundary s y) (hs : Stages s y) : Dispatch s y := by
  unfold Dispatch scanNextToken scanNextTokenIx
  unfold Stages at hs
  cases l : scanNextToken_preprocess s <;> cases r : scanNextTokenIx_preprocess y <;>
    simp only [l,r,Outcome] at hs
  case error.error => exact hs
  case ok.ok a b =>
    cases a <;> cases b <;> simp only [Opt] at hs
    case none.none => exact True.intro
    case some.some a b =>
      obtain ⟨u,c⟩ := a
      obtain ⟨v,d⟩ := b
      change c = d ∧ Ready u v ∧ _ at hs
      obtain ⟨rfl,h,hs⟩ := hs
      obtain ⟨hd,hf⟩ := landing hb u v h.2
      simp only [bind,Except.bind,pure,Except.pure,← hd,← hf]
      cases ld : scanNextToken_checkDanglingNode s u with
      | error => rfl
      | ok a =>
        cases a
        cases lf : scanNextToken_checkFlowValueIndent s u with
        | error => rfl
        | ok a =>
          cases a
          obtain ⟨special,h2⟩ := hs ld lf
          dsimp only at special h2
          have h1 := structureCases h.1 c special
          cases ls : scanNextToken_dispatchStructural u c <;>
            cases rs : scanNextTokenIx_dispatchStructural v c <;>
            simp only [ls,rs,Outcome] at h1
          case error.error => exact h1
          case ok.ok a b =>
            cases a <;> cases b <;> simp only [Opt] at h1
            case some.some => exact h1
            case none.none =>
              obtain ⟨hn,hd',_⟩ := guards h.1 h.2 c
              simp only [← hn,← hd']
              cases ln : scanNextToken_checkNoPendingDirectives u with
              | error => rfl
              | ok a =>
                cases a
                cases lb : scanNextToken_checkBareDocument u with
                | error => rfl
                | ok a =>
                  cases a
                  have h3 := h2 ls ln lb
                  generalize hu : markL u = w at h3
                  generalize hv : markR v = z at h3
                  have hw := mark h
                  rw [hu,hv] at hw
                  unfold markL at hu
                  unfold markR at hv
                  rw [hu,hv]
                  obtain ⟨ht,hflow,h5⟩ := h3
                  have h4 : Outcome (Opt Boundary) (scanNextToken_dispatchFlowIndicators w c)
                      (scanNextTokenIx_dispatchFlowIndicators z c) := by
                    by_cases hk : c = ','
                    · subst c; exact comma hw.1
                    by_cases hc : c = ':'
                    · subst c; exact colon hw.1 (hflow rfl)
                    exact flowCases hw.1 c ht hk hc
                  cases ll : scanNextToken_dispatchFlowIndicators w c <;>
                    cases rr : scanNextTokenIx_dispatchFlowIndicators z c <;>
                    simp only [ll,rr,Outcome] at h4
                  case error.error => exact h4
                  case ok.ok a b =>
                    cases a <;> cases b <;> simp only [Opt] at h4
                    case some.some => exact h4
                    case none.none =>
                      obtain ⟨block,h7⟩ := h5 ll
                      have h6 := blockCases hw.1 c hflow block
                      cases la : scanNextToken_dispatchBlockIndicators w c <;>
                        cases ra : scanNextTokenIx_dispatchBlockIndicators z c <;>
                        simp only [la,ra,Outcome] at h6
                      case error.error => exact h6
                      case ok.ok a b =>
                        cases a <;> cases b <;> simp only [Opt] at h6
                        case some.some => exact h6
                        case none.none =>
                          rw [← (guards hw.1 hw.2 c).2.2]
                          cases lc : scanNextToken_checkAdjacentValue w c with
                          | error => rfl
                          | ok a =>
                            cases a
                            have hc := h7 la lc
                            cases x : scanNextToken_dispatchContent w c <;>
                              cases z' : scanNextTokenIx_dispatchContent z c <;>
                              simp only [x,z',Outcome] at hc <;> first | exact hc | contradiction

theorem from_stages (hs : ∀ (j : String) t (z : ScannerStateIx j),
    Reach j t z → Boundary t z → Stages t z) (input : String) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) :=
  from_dispatch (fun j t z hr hb => assemble hb (hs j t z hr hb)) input
#print axioms from_stages


/-- The seventh P871.bad input must report the missing alias before handling the colon. -/
theorem aliasDiagnostic :
    (match scanFiltered "[?\n*a: b]", scanFilteredIx "[?\n*a: b]" with
     | .error (.undefinedAlias n l c), .error (.undefinedAlias n' l' c') =>
        (n == n' && l == l' && c == c' && (ScanError.undefinedAlias n l c).ctorIdx == 41)
     | _,_ => false) = true := by decide +kernel
#print axioms aliasDiagnostic

def Collected (a : String × ScannerState) (b : String × IxCursor i) : Prop :=
  a.1 = b.1 ∧ Same a.2 b.2 ∧ Legal b.2

theorem sameDirectiveName (h : Same s x) (hx : Legal x) (acc : String) (fuel : Nat) :
    Collected (collectDirectiveNameLoop s acc fuel) (collectDirectiveNameLoopIx x acc fuel) := by
  induction fuel generalizing s x acc with
  | zero => exact ⟨rfl,h,hx⟩
  | succ fuel ih =>
    have ha := legal_step hx
    rw [collectDirectiveNameLoop,collectDirectiveNameLoopIx,(observations h).2.1]
    cases hp : x.peek? with
    | none => exact ⟨rfl,h,hx⟩
    | some ch =>
      dsimp only
      split
      · exact ih (advance h ha.1) ha.2 _
      · exact ⟨rfl,h,hx⟩
#print axioms sameDirectiveName

theorem sameVersionMajor (h : Same s x) (hx : Legal x) (acc : String) (fuel : Nat) :
    Collected (collectVersionMajorLoop s acc fuel) (collectVersionMajorLoopIx x acc fuel) := by
  induction fuel generalizing s x acc with
  | zero => exact ⟨rfl,h,hx⟩
  | succ fuel ih =>
    have ha := legal_step hx
    rw [collectVersionMajorLoop,collectVersionMajorLoopIx,(observations h).2.1]
    cases hp : x.peek? with
    | none => exact ⟨rfl,h,hx⟩
    | some ch =>
      by_cases dot : ch = '.'
      · subst ch; exact ⟨rfl,advance h ha.1,ha.2⟩
      simp only <;> try split
      all_goals first | exact ih (advance h ha.1) ha.2 _ | exact ⟨rfl,h,hx⟩ | contradiction
#print axioms sameVersionMajor

theorem sameVersionMinor (h : Same s x) (hx : Legal x) (acc : String) (fuel : Nat) :
    Collected (collectVersionMinorLoop s acc fuel) (collectVersionMinorLoopIx x acc fuel) := by
  induction fuel generalizing s x acc with
  | zero => exact ⟨rfl,h,hx⟩
  | succ fuel ih =>
    have ha := legal_step hx
    rw [collectVersionMinorLoop,collectVersionMinorLoopIx,(observations h).2.1]
    cases hp : x.peek? with
    | none => exact ⟨rfl,h,hx⟩
    | some ch =>
      dsimp only
      split
      · exact ih (advance h ha.1) ha.2 _
      · exact ⟨rfl,h,hx⟩
#print axioms sameVersionMinor

theorem sameTagHandleDirective (h : Same s x) (hx : Legal x) (acc : String) (fuel : Nat) :
    Collected (collectTagHandleDirectiveLoop s acc fuel) (collectTagHandleDirectiveLoopIx x acc fuel) := by
  induction fuel generalizing s x acc with
  | zero => exact ⟨rfl,h,hx⟩
  | succ fuel ih =>
    have ha := legal_step hx
    rw [collectTagHandleDirectiveLoop,collectTagHandleDirectiveLoopIx,(observations h).2.1]
    cases hp : x.peek? with
    | none => exact ⟨rfl,h,hx⟩
    | some ch =>
      dsimp only
      split
      · exact ih (advance h ha.1) ha.2 _
      · exact ⟨rfl,h,hx⟩
#print axioms sameTagHandleDirective

theorem sameTagPrefix (h : Same s x) (hx : Legal x) (acc : String) (fuel : Nat) :
    Collected (collectTagPrefixLoop s acc fuel) (collectTagPrefixLoopIx x acc fuel) := by
  induction fuel generalizing s x acc with
  | zero => exact ⟨rfl,h,hx⟩
  | succ fuel ih =>
    have ha := legal_step hx
    rw [collectTagPrefixLoop,collectTagPrefixLoopIx,(observations h).2.1]
    cases hp : x.peek? with
    | none => exact ⟨rfl,h,hx⟩
    | some ch =>
      dsimp only
      split
      · exact ih (advance h ha.1) ha.2 _
      · exact ⟨rfl,h,hx⟩
#print axioms sameTagPrefix

namespace ReplayCheck
def steps (input : String) : List (ScannerState × ScannerState) × ScannerState := Id.run do
  let s₀ := (ScannerState.mk' input).emit .streamStart
  let mut s := if s₀.peek? == some '\uFEFF' then s₀.consumeBOM else s₀
  let mut out := #[]
  let mut go := true
  for _ in [0:(input.utf8ByteSize + 1) * 4] do
    if go then
      match scanNextToken s with
      | .ok (some s') => out := out.push (s, s'); s := s'
      | _ => go := false
  return (out.toList, s)

abbrev KeyAcc := Option YamlPos × List (Option YamlPos)

/-- One token: a placeholder saves a key at its position; `?`, `:`, `,`, a document marker and a block scalar leave
none; a flow open sets the saved key aside and a flow close takes it back. -/
def keyStep (a : KeyAcc) (t : Positioned YamlToken) : KeyAcc :=
  match t.val with
  | .placeholder => (some t.pos, a.2)
  | .key | .value | .flowEntry | .documentStart | .documentEnd => (none, a.2)
  | .scalar _ .literal | .scalar _ .folded => (none, a.2)
  | .flowSequenceStart | .flowMappingStart => (none, a.1 :: a.2)
  | .flowSequenceEnd | .flowMappingEnd => (a.2.head?.join, a.2.tail)
  | _ => a

/-- The saved key of a token array. -/
def keyOf (ts : Array (Positioned YamlToken)) : Option YamlPos := (ts.foldl keyStep (none, [])).1

/-- The candidate's conclusion: `simpleKey.possible` and `simpleKey.pos` are `keyOf` of the tokens. -/
def KeyReplay (s : ScannerState) : Prop :=
  s.simpleKey.possible = (keyOf s.tokens).isSome ∧ s.simpleKey.pos = (keyOf s.tokens).getD default

instance (s : ScannerState) : Decidable (KeyReplay s) := by unfold KeyReplay; infer_instance

def reached (i : String) : List ScannerState := let (ps, last) := steps i; ps.map (·.1) ++ [last]

/-- the preprocessed states behind the reached ones -/
def landings (i : String) : List ScannerState := (reached i).filterMap fun s =>
  match scanNextToken_preprocess s with | .ok (some (p, _)) => some p | _ => none

def pair (i j : String) : List Nat :=
  let same := ((reached i).flatMap fun a => (reached j).map fun b => (a, b)).filter fun (a, b) => a.tokens == b.tokens
  let ok (s : ScannerState) : Bool := s.simpleKey.possible && s.simpleKey.pos.line == s.line
  let bad (xs : List ScannerState) : Nat := (xs.filter fun s => !decide (KeyReplay s)).length
  [same.length,
    (same.filter fun (a, b) => a.simpleKey.possible != b.simpleKey.possible || a.simpleKey.pos != b.simpleKey.pos).length,
    (same.filter fun (a, b) => a.line != b.line).length,
    (same.filter fun (a, b) => ok a != ok b).length,
    bad (reached i) + bad (reached j), bad (landings i) + bad (landings j),
    if (steps i).2.tokens == (steps j).2.tokens then 1 else 0]


def sameKeyDifferentStop (i j : String) : Bool :=
  let a := (steps i).2
  let b := (steps j).2
  a.simpleKey.possible == b.simpleKey.possible && a.simpleKey.pos == b.simpleKey.pos &&
    a.tokens.map (fun t => (t.pos, t.val)) == b.tokens.map (fun t => (t.pos, t.val)) &&
    a.tokens != b.tokens

theorem keyEndpointEvidence :
    (sameKeyDifferentStop "a\na" "a a" && sameKeyDifferentStop "a" "a ") = true := by
  decide +kernel
#print axioms keyEndpointEvidence
#guard [pair "a\na" "a a", pair "a" "a "] == [[1,0,0,0,0,0,0], [1,0,0,0,0,0,0]]
end ReplayCheck

structure History (u : ScannerState) (v : ScannerStateIx i) : Prop where
  ready : Ready u v
  pending : u.pendingKeys = v.pendingKeys
  line : u.explicitKeyLine = v.explicitKeyLine
  col : u.explicitKeyCol = v.explicitKeyCol
  stack : u.flowStack = v.flowStack
  poss : u.simpleKey.possible = v.simpleKey.possible
  saved : u.simpleKey.possible = true →
    u.simpleKey.pos = v.simpleKey.cursor.pos ∧
    u.simpleKey.tokenIndex = v.simpleKey.tokenIndex ∧
    u.simpleKey.endLine = v.simpleKey.endLine

theorem History.key (h : History s y) : KeyInfo s y := by
  refine ⟨congrArg Option.isSome h.line,h.poss,fun hp => ?_⟩
  exact ⟨congrArg YamlPos.offset (h.saved hp).1,(h.saved hp).2.1⟩

theorem History.save (h : History s y) :
    History (saveSimpleKey s) (saveSimpleKeyIx y) := by
  have b := h.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  unfold saveSimpleKey saveSimpleKeyIx
  simp only [f,congrArg Option.isSome h.line,h.ready.2]
  split
  · exact h
  split
  · have a := emit (emit b.pair .placeholder) .placeholder
    refine ⟨⟨⟨⟨⟨b.pair.pos.src,b.pair.pos.bound,b.pair.pos.off,b.pair.pos.line,b.pair.pos.col⟩,
      b.pair.legal,a.tokens⟩,b.columns,b.flow,b.dirs⟩,rfl⟩,
      h.pending,h.line,h.col,h.stack,rfl,fun _ => ⟨(observations b.pair.pos).1,?_,b.pair.pos.line⟩⟩
    change s.tokens.size = y.tokens.size
    rw [b.pair.tokens,Array.size_map]; rfl
  · exact h
#print axioms History.save

theorem History.restore (h : History s y) (c : Char) :
    History (s.closeStaleAt c).readPendingKey (y.closeStaleAt c).readPendingKey := by
  have b := h.ready.1
  have peek : s.peekAt? 1 = y.peekAt? 1 := (observations b.pair.pos).2.2.2 1
  have p : (s.closeStaleAt c).pendingKeys = (y.closeStaleAt c).pendingKeys := by
    simp only [ScannerState.closeStaleAt,ScannerStateIx.closeStaleAt,b.columns,h.pending,
      b.pair.pos.col,peek]
  have a : (s.closeStaleAt c).innermostPendingKey = (y.closeStaleAt c).innermostPendingKey := by
    unfold ScannerState.innermostPendingKey ScannerStateIx.innermostPendingKey
    rw [p,show (s.closeStaleAt c).indentColumns = (y.closeStaleAt c).indentColumns from b.columns]
  exact ⟨⟨⟨⟨⟨b.pair.pos.src,b.pair.pos.bound,b.pair.pos.off,b.pair.pos.line,b.pair.pos.col⟩,
    b.pair.legal,b.pair.tokens⟩,b.columns,b.flow,b.dirs⟩,h.ready.2⟩,p,
    congrArg Prod.fst a,congrArg Prod.snd a,h.stack,h.poss,h.saved⟩

theorem History.stale (h : History s y) :
    History (closeStaleExplicitKey s) (closeStaleExplicitKeyIx y) := by
  have b := h.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  have peek : s.peekAt? 1 = y.peekAt? 1 := (observations b.pair.pos).2.2.2 1
  have now : s.peek? = y.peek? := (observations b.pair.pos).2.1
  unfold closeStaleExplicitKey closeStaleExplicitKeyIx
  simp only [f,h.line,now,peek,h.col,b.pair.pos.col]
  split
  · exact h
  cases y.explicitKeyLine <;> cases y.peek? <;> try exact h
  dsimp only
  split
  · exact h.restore _
  · exact h
#print axioms History.stale

theorem History.beginScan (j : String) : History (initL j) (initR j) := by
  refine ⟨⟨boundary_start j,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold initL initR <;> dsimp only <;> repeat' split
  all_goals
    simp [ScannerState.consumeBOM,ScannerStateIx.consumeBOM, ScannerState.advance,
      ScannerStateIx.advance,ScannerState.emit,ScannerStateIx.emit,ScannerState.mk',ScannerStateIx.mk']
  all_goals repeat' split
  all_goals first | rfl | simp
#print axioms History.beginScan

theorem History.unwindLoop (h : History s y) (k : Int) (n : Nat) :
    History (unwindIndentsLoop s k n) (unwindIndentsLoopIx y k n) := by
  induction n generalizing s y with
  | zero => simpa only [unwindIndentsLoop,unwindIndentsLoopIx] using h
  | succ n ih =>
    have b := h.ready.1
    obtain ⟨hi,hs⟩ := indent_eq b.columns
    rw [unwindIndentsLoop,unwindIndentsLoopIx,hi,hs]
    split
    · apply ih
      have he := CursorBridge.emit b.pair .blockEnd
      refine ⟨⟨⟨⟨⟨b.pair.pos.src,b.pair.pos.bound,b.pair.pos.off,b.pair.pos.line,b.pair.pos.col⟩,
        b.pair.legal,he.tokens⟩,?_,b.flow,b.dirs⟩,h.ready.2⟩,congrArg Array.pop h.pending,
        h.line,h.col,h.stack,h.poss,h.saved⟩
      change s.indents.pop.map (·.column) = y.indents.pop.map (·.column)
      simpa [ScannerState.indentColumns,ScannerStateIx.indentColumns,Array.map_pop] using
        congrArg Array.pop b.columns
    · exact h

theorem History.prepare (h : History s y) (k : Int) :
    History (closeStaleExplicitKey (saveSimpleKey (unwindIndents s k)))
      (closeStaleExplicitKeyIx (saveSimpleKeyIx (unwindIndentsIx y k))) := by
  apply History.stale
  apply History.save
  unfold unwindIndents unwindIndentsIx
  rw [(indent_eq h.ready.1.columns).2]
  exact h.unwindLoop k _
#print axioms History.prepare

def adjustL (u : ScannerState) : ScannerState :=
  if !u.inFlow && u.needIndentCheck then
    {unwindIndents u u.col with needIndentCheck := false}
  else u
def adjustR (v : ScannerStateIx i) : ScannerStateIx i :=
  if !v.inFlow && v.needIndentCheck then
    {unwindIndentsIx v v.cursor.pos.col with needIndentCheck := false}
  else v

theorem History.adjust (h : History s y) (check : s.needIndentCheck = y.needIndentCheck) :
    History (adjustL s) (adjustR y) := by
  have b := h.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  have u : History (unwindIndents s s.col) (unwindIndentsIx y y.cursor.pos.col) := by
    unfold unwindIndents unwindIndentsIx
    rw [(indent_eq b.columns).2,b.pair.pos.col]
    exact h.unwindLoop _ _
  unfold adjustL adjustR
  rw [show (!s.inFlow && s.needIndentCheck) = (!y.inFlow && y.needIndentCheck) by rw [f,check]]
  split
  · have a := u.ready.1
    exact ⟨⟨⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
      a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩,u.ready.2⟩,
      u.pending,u.line,u.col,u.stack,u.poss,u.saved⟩
  · exact h

def NextPair (a : ScannerState × Char) (b : ScannerStateIx i × Char) :=
  a.2 = b.2 ∧ History a.1 b.1

def afterL (s : ScannerState) (n : Nat) : Except ScanError (Option (ScannerState × Char)) :=
  if s.indents.size < n && (s.col : Int) > s.currentIndent && !atDocumentBoundary s then
    .error (.trailingContent s.line s.col)
  else
    let u := closeStaleExplicitKey (saveSimpleKey s)
    match u.peek? with
    | none => .ok none
    | some c => .ok (some (u,c))

def afterR (y : ScannerStateIx i) (n : Nat) : Except ScanError (Option (ScannerStateIx i × Char)) :=
  if y.indents.size < n && (y.cursor.pos.col : Int) > y.currentIndent &&
      !(y.cursor.pos.col == 0 && atDocumentBoundaryIx y.cursor) then
    .error (.trailingContent y.cursor.pos.line y.cursor.pos.col)
  else
    let v := closeStaleExplicitKeyIx (saveSimpleKeyIx y)
    match v.peek? with
    | none => .ok none
    | some c => .ok (some (v,c))

theorem History.after (h : History s y) (n : Nat) :
    Outcome (Opt NextPair) (afterL s n) (afterR y n) := by
  have b := h.ready.1
  obtain ⟨hi,hs⟩ := indent_eq b.columns
  have mark : atDocumentBoundary s = (y.cursor.pos.col == 0 && atDocumentBoundaryIx y.cursor) := by
    rw [(markers b.pair.pos).2.2]
    by_cases z : y.cursor.pos.col = 0
    · simp [z]
    · simp [atDocumentBoundaryIx,atDocumentStartIx,atDocumentEndIx,z]
  have ht := h.save.stale
  have pe : (closeStaleExplicitKey (saveSimpleKey s)).peek? =
      (closeStaleExplicitKeyIx (saveSimpleKeyIx y)).peek? :=
    (observations ht.ready.1.pair.pos).2.1
  unfold afterL afterR
  rw [hs,hi,mark,b.pair.pos.col,b.pair.pos.line]
  split
  · rfl
  · dsimp only
    rw [pe]
    cases (closeStaleExplicitKeyIx (saveSimpleKeyIx y)).peek?
    · exact True.intro
    · exact ⟨rfl,ht⟩

def skipR (y : ScannerStateIx i) : Except ScanError (ScannerStateIx i) :=
  match skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck with
  | some e => .error (skipErrorIx y e)
  | none => .ok y.skipToContentS

def SkipAgreement (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  Outcome (fun u v => History u v ∧ u.needIndentCheck = v.needIndentCheck)
    (skipToContent s) (skipR y)

theorem preprocess (h : SkipAgreement s y) :
    Outcome (Opt NextPair) (scanNextToken_preprocess s) (scanNextTokenIx_preprocess y) := by
  unfold SkipAgreement skipR at h
  unfold scanNextToken_preprocess scanNextTokenIx_preprocess
  cases l : skipToContent s <;>
    cases r : skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck <;>
    simp only [l,r,Outcome] at h
  case error.some => exact h
  case ok.none u =>
    have b := h.1.ready.1
    have more : u.hasMore = y.skipToContentS.hasMore := by
      simp only [ScannerState.hasMore,ScannerStateIx.hasMore,IxCursor.hasMore,
        b.pair.pos.off,b.pair.pos.bound]
    simp only [bind,Except.bind,pure,Except.pure,more]
    split
    · exact True.intro
    · have a := (h.1.adjust h.2).after u.indents.size
      rw [← (indent_eq b.columns).2]
      exact a
#print axioms preprocess

theorem History.marked (h : History s y) : History (markL s) (markR y) := by
  refine ⟨mark h.ready,?_,?_,?_,?_,?_,?_⟩
  all_goals
    unfold markL markR
    split <;> split <;> first | exact h.pending | exact h.line | exact h.col | exact h.stack | exact h.poss | exact h.saved

def Actions (s : ScannerState) (y : ScannerStateIx i) (c : Char) : Prop :=
  (scanNextToken_dispatchFlowIndicators s c = .ok none →
    BlockOps s y c ∧
    (scanNextToken_dispatchBlockIndicators s c = .ok none →
      scanNextToken_checkAdjacentValue s c = .ok () →
      Outcome Boundary (scanNextToken_dispatchContent s c) (scanNextTokenIx_dispatchContent y c)))

def Active (s u : ScannerState) (v : ScannerStateIx i) (c : Char) : Prop :=
  scanNextToken_checkDanglingNode s u = .ok () →
  scanNextToken_checkFlowValueIndent s u = .ok () →
  (c = '%' → u.col = 0 → atDocumentBoundary u = false →
    Outcome Boundary (scanDirective u) (scanDirectiveIx v)) ∧
  (scanNextToken_dispatchStructural u c = .ok none →
    scanNextToken_checkNoPendingDirectives u = .ok () →
    scanNextToken_checkBareDocument u = .ok () →
    Actions (markL u) (markR v) c)

theorem stages_of_history (skip : SkipAgreement s y)
    (op : ∀ u v c, scanNextToken_preprocess s = .ok (some (u,c)) →
      scanNextTokenIx_preprocess y = .ok (some (v,c)) → History u v → Active s u v c) :
    Stages s y := by
  have hp := preprocess skip
  unfold Stages
  cases l : scanNextToken_preprocess s <;> cases r : scanNextTokenIx_preprocess y <;>
    simp only [l,r,Outcome] at hp
  case error.error => exact hp
  case ok.ok a b =>
    cases a <;> cases b <;> simp only [Opt] at hp
    case none.none => exact True.intro
    case some.some a b =>
      obtain ⟨u,c⟩ := a
      obtain ⟨v,d⟩ := b
      change c = d ∧ History u v at hp
      obtain ⟨rfl,h⟩ := hp
      refine ⟨rfl,h.ready,?_⟩
      intro hd hf
      obtain ⟨direct,rest⟩ := op u v c l r h hd hf
      refine ⟨direct,?_⟩
      intro hs hn hb
      exact ⟨congrArg Array.back? h.marked.stack,fun _ => h.marked.key,rest hs hn hb⟩

-- Matching the skip results alone would rule out the hash witness below.

abbrev KeyView := Option (YamlPos × Nat × Nat)
def viewL (k : SimpleKeyState) : KeyView :=
  if k.possible then some (k.pos,k.tokenIndex,k.endLine) else none
def viewR (k : SimpleKeyStateIx i) : KeyView :=
  if k.possible then some (k.cursor.pos,k.tokenIndex,k.endLine) else none

theorem History.view (h : History s y) : viewL s.simpleKey = viewR y.simpleKey := by
  unfold viewL viewR
  rw [← h.poss]
  split
  · rename_i hp
    obtain ⟨a,b,c⟩ := h.saved hp
    rw [a,b,c]
  · rfl

structure Nested (s : ScannerState) (y : ScannerStateIx i) : Prop where
  live : History s y
  keys : s.simpleKeyStack.map viewL = y.simpleKeyStack.map viewR
  explicit : s.explicitKeyStack = y.explicitKeyStack

theorem Nested.top (h : Nested s y) :
    viewL (s.simpleKeyStack.back?.getD {}) =
      viewR (y.simpleKeyStack.back?.getD {cursor := IxCursor.start i}) := by
  have t := congrArg Array.back? h.keys
  simp only [Array.back?_map] at t
  cases a : s.simpleKeyStack.back? <;> cases b : y.simpleKeyStack.back? <;>
    simp only [a,b,Option.map_none,Option.map_some,Option.some.injEq] at t
  · rfl
  · contradiction
  · contradiction
  · exact t

theorem projectKeys (u : SimpleKeyState) (v : SimpleKeyStateIx i)
    (e : viewL u = viewR v) :
    u.possible = v.possible ∧
    (u.possible = true → u.pos = v.cursor.pos ∧ u.tokenIndex = v.tokenIndex ∧ u.endLine = v.endLine) := by
  cases a : u.possible <;> cases b : v.possible <;> simp [viewL,viewR,a,b] at e ⊢
  exact e

theorem fields (u : ScannerState) :
    u.advance.pendingKeys = u.pendingKeys ∧ u.advance.flowStack = u.flowStack ∧
    u.advance.simpleKeyStack = u.simpleKeyStack ∧ u.advance.explicitKeyStack = u.explicitKeyStack := by
  unfold ScannerState.advance
  dsimp only
  repeat' split
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem Nested.start (j : String) : Nested (initL j) (initR j) := by
  refine ⟨History.beginScan j,?_,?_⟩ <;>
    unfold initL initR <;> dsimp only <;> repeat' split
  all_goals
    simp [ScannerState.consumeBOM,ScannerStateIx.consumeBOM, ScannerState.advance,
      ScannerStateIx.advance,ScannerState.emit,ScannerStateIx.emit,ScannerState.mk',ScannerStateIx.mk']
  all_goals repeat' split
  all_goals first | rfl | simp

theorem Nested.openSequence (h : Nested s y) :
    Nested (scanFlowSequenceStart s) (scanFlowSequenceStartIx y) := by
  let u := (show ScannerState from {s with simpleKey := {possible := false}}).emit .flowSequenceStart
  have off : u.advance.simpleKey.possible = false := by
    unfold ScannerState.advance
    dsimp only
    repeat' split
    all_goals rfl
  obtain ⟨p,f,k,e⟩ := fields u
  refine ⟨⟨⟨sameSequenceStart h.live.ready.1,rfl⟩,p.trans h.live.pending,rfl,rfl,
    congrArg (fun st : Array Bool => st.push true) (f.trans h.live.stack),off,by intro hp; exact False.elim (Bool.false_ne_true (off.symm.trans hp))⟩,?_,?_⟩
  · change (u.advance.simpleKeyStack.push s.simpleKey).map viewL =
      (y.simpleKeyStack.push y.simpleKey).map viewR
    rw [k, Array.map_push,Array.map_push,h.live.view]
    change (s.simpleKeyStack.map viewL).push _ = _
    rw [h.keys]
  · change u.advance.explicitKeyStack.push (s.explicitKeyLine,s.explicitKeyCol) =
      y.explicitKeyStack.push (y.explicitKeyLine,y.explicitKeyCol)
    rw [e,h.live.line,h.live.col]
    exact congrArg (fun st : Array (Option Nat × Int) => st.push (y.explicitKeyLine,y.explicitKeyCol)) h.explicit
#print axioms Nested.openSequence

theorem Nested.closeSequence (h : Nested s y) :
    Nested (scanFlowSequenceEnd s) (scanFlowSequenceEndIx y) := by
  let u := s.emit .flowSequenceEnd
  obtain ⟨p,f,k,e⟩ := fields u
  obtain ⟨hp,hs⟩ := projectKeys _ _ h.top
  have ex := congrArg (fun st : Array (Option Nat × Int) => st.back?.getD (none, -1)) h.explicit
  refine ⟨⟨⟨sameSequenceEnd h.live.ready.1,rfl⟩,p.trans h.live.pending,
    congrArg Prod.fst ex,congrArg Prod.snd ex,congrArg Array.pop (f.trans h.live.stack),hp,hs⟩,
    ?_,congrArg Array.pop (e.trans h.explicit)⟩
  change u.advance.simpleKeyStack.pop.map viewL = y.simpleKeyStack.pop.map viewR
  rw [k]
  change s.simpleKeyStack.pop.map viewL = _
  simpa only [Array.map_pop] using congrArg Array.pop h.keys
#print axioms Nested.closeSequence

theorem Nested.openMapping (h : Nested s y) :
    Nested (scanFlowMappingStart s) (scanFlowMappingStartIx y) := by
  let u := (show ScannerState from {s with simpleKey := {possible := false}}).emit .flowMappingStart
  have off : u.advance.simpleKey.possible = false := by
    unfold ScannerState.advance
    dsimp only
    repeat' split
    all_goals rfl
  obtain ⟨p,f,k,e⟩ := fields u
  refine ⟨⟨⟨sameMappingStart h.live.ready.1,rfl⟩,p.trans h.live.pending,rfl,rfl,
    congrArg (fun st : Array Bool => st.push false) (f.trans h.live.stack),off,by intro hp; exact False.elim (Bool.false_ne_true (off.symm.trans hp))⟩,?_,?_⟩
  · change (u.advance.simpleKeyStack.push s.simpleKey).map viewL =
      (y.simpleKeyStack.push y.simpleKey).map viewR
    rw [k, Array.map_push,Array.map_push,h.live.view]
    change (s.simpleKeyStack.map viewL).push _ = _
    rw [h.keys]
  · change u.advance.explicitKeyStack.push (s.explicitKeyLine,s.explicitKeyCol) =
      y.explicitKeyStack.push (y.explicitKeyLine,y.explicitKeyCol)
    rw [e,h.live.line,h.live.col]
    exact congrArg (fun st : Array (Option Nat × Int) => st.push (y.explicitKeyLine,y.explicitKeyCol)) h.explicit
#print axioms Nested.openMapping

theorem Nested.closeMapping (h : Nested s y) :
    Nested (scanFlowMappingEnd s) (scanFlowMappingEndIx y) := by
  let u := s.emit .flowMappingEnd
  obtain ⟨p,f,k,e⟩ := fields u
  obtain ⟨hp,hs⟩ := projectKeys _ _ h.top
  have ex := congrArg (fun st : Array (Option Nat × Int) => st.back?.getD (none, -1)) h.explicit
  refine ⟨⟨⟨sameMappingEnd h.live.ready.1,rfl⟩,p.trans h.live.pending,
    congrArg Prod.fst ex,congrArg Prod.snd ex,congrArg Array.pop (f.trans h.live.stack),hp,hs⟩,
    ?_,congrArg Array.pop (e.trans h.explicit)⟩
  change u.advance.simpleKeyStack.pop.map viewL = y.simpleKeyStack.pop.map viewR
  rw [k]
  change s.simpleKeyStack.pop.map viewL = _
  simpa only [Array.map_pop] using congrArg Array.pop h.keys
#print axioms Nested.closeMapping

theorem Nested.save (h : Nested s y) :
    Nested (saveSimpleKey s) (saveSimpleKeyIx y) := by
  have b := h.live.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  refine ⟨h.live.save,?_,?_⟩
  all_goals
    unfold saveSimpleKey saveSimpleKeyIx
    simp only [f,congrArg Option.isSome h.live.line,h.live.ready.2]
    repeat' split
  all_goals first | exact h.keys | exact h.explicit
#print axioms Nested.save

theorem Nested.restore (h : Nested s y) (c : Char) :
    Nested (s.closeStaleAt c).readPendingKey (y.closeStaleAt c).readPendingKey :=
  ⟨h.live.restore c,h.keys,h.explicit⟩

theorem Nested.stale (h : Nested s y) :
    Nested (closeStaleExplicitKey s) (closeStaleExplicitKeyIx y) := by
  have b := h.live.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  have peek : s.peekAt? 1 = y.peekAt? 1 := (observations b.pair.pos).2.2.2 1
  have now : s.peek? = y.peek? := (observations b.pair.pos).2.1
  unfold closeStaleExplicitKey closeStaleExplicitKeyIx
  simp only [f,h.live.line,now,peek,h.live.col,b.pair.pos.col]
  split
  · exact h
  cases y.explicitKeyLine <;> cases y.peek? <;> try exact h
  dsimp only
  split
  · exact h.restore _
  · exact h
#print axioms Nested.stale

theorem Nested.unwindLoop (h : Nested s y) (k : Int) (n : Nat) :
    Nested (unwindIndentsLoop s k n) (unwindIndentsLoopIx y k n) := by
  induction n generalizing s y with
  | zero => simpa only [unwindIndentsLoop,unwindIndentsLoopIx] using h
  | succ n ih =>
    have b := h.live.ready.1
    obtain ⟨hi,hs⟩ := indent_eq b.columns
    rw [unwindIndentsLoop,unwindIndentsLoopIx,hi,hs]
    split
    · apply ih
      have he := CursorBridge.emit b.pair .blockEnd
      refine ⟨⟨⟨⟨⟨⟨b.pair.pos.src,b.pair.pos.bound,b.pair.pos.off,b.pair.pos.line,b.pair.pos.col⟩,
        b.pair.legal,he.tokens⟩,?_,b.flow,b.dirs⟩,h.live.ready.2⟩,congrArg Array.pop h.live.pending,
        h.live.line,h.live.col,h.live.stack,h.live.poss,h.live.saved⟩,h.keys,h.explicit⟩
      change s.indents.pop.map (·.column) = y.indents.pop.map (·.column)
      simpa [ScannerState.indentColumns,ScannerStateIx.indentColumns,Array.map_pop] using
        congrArg Array.pop b.columns
    · exact h

theorem Nested.prepare (h : Nested s y) (k : Int) :
    Nested (closeStaleExplicitKey (saveSimpleKey (unwindIndents s k)))
      (closeStaleExplicitKeyIx (saveSimpleKeyIx (unwindIndentsIx y k))) := by
  apply Nested.stale
  apply Nested.save
  unfold unwindIndents unwindIndentsIx
  rw [(indent_eq h.live.ready.1.columns).2]
  exact h.unwindLoop k _
#print axioms Nested.prepare



inductive KeyMove : Type where
  | save
  | stale
  | openSequence
  | closeSequence
  | openMapping
  | closeMapping
  | prepare (k : Int)

def leftMove (s : ScannerState) : KeyMove → ScannerState
  | .save => saveSimpleKey s
  | .stale => closeStaleExplicitKey s
  | .openSequence => scanFlowSequenceStart s
  | .closeSequence => scanFlowSequenceEnd s
  | .openMapping => scanFlowMappingStart s
  | .closeMapping => scanFlowMappingEnd s
  | .prepare k => closeStaleExplicitKey (saveSimpleKey (unwindIndents s k))

def rightMove (y : ScannerStateIx i) : KeyMove → ScannerStateIx i
  | .save => saveSimpleKeyIx y
  | .stale => closeStaleExplicitKeyIx y
  | .openSequence => scanFlowSequenceStartIx y
  | .closeSequence => scanFlowSequenceEndIx y
  | .openMapping => scanFlowMappingStartIx y
  | .closeMapping => scanFlowMappingEndIx y
  | .prepare k => closeStaleExplicitKeyIx (saveSimpleKeyIx (unwindIndentsIx y k))

theorem Nested.step (h : Nested s y) (m : KeyMove) :
    Nested (leftMove s m) (rightMove y m) := by
  cases m with
  | save => exact h.save
  | stale => exact h.stale
  | openSequence => exact h.openSequence
  | closeSequence => exact h.closeSequence
  | openMapping => exact h.openMapping
  | closeMapping => exact h.closeMapping
  | prepare k => exact h.prepare k

theorem Nested.run (h : Nested s y) (ms : List KeyMove) :
    Nested (ms.foldl leftMove s) (ms.foldl rightMove y) := by
  induction ms generalizing s y with
  | nil => exact h
  | cons m ms ih => exact ih (h.step m)

theorem keyHistory (j : String) (ms : List KeyMove) :
    Nested (ms.foldl leftMove (initL j)) (ms.foldl rightMove (initR j)) :=
  (Nested.start j).run ms
#print axioms keyHistory

theorem Nested.adjust (h : Nested s y) (check : s.needIndentCheck = y.needIndentCheck) :
    Nested (adjustL s) (adjustR y) := by
  have b := h.live.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow]
  have u : Nested (unwindIndents s s.col) (unwindIndentsIx y y.cursor.pos.col) := by
    unfold unwindIndents unwindIndentsIx
    rw [(indent_eq b.columns).2,b.pair.pos.col]
    exact h.unwindLoop _ _
  unfold adjustL adjustR
  rw [show (!s.inFlow && s.needIndentCheck) = (!y.inFlow && y.needIndentCheck) by rw [f,check]]
  split
  · have a := u.live.ready.1
    exact ⟨⟨⟨⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
      a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩,u.live.ready.2⟩,
      u.live.pending,u.live.line,u.live.col,u.live.stack,u.live.poss,u.live.saved⟩,u.keys,u.explicit⟩
  · exact h

def NextNested (a : ScannerState × Char) (b : ScannerStateIx i × Char) :=
  a.2 = b.2 ∧ Nested a.1 b.1

theorem Nested.after (h : Nested s y) (n : Nat) :
    Outcome (Opt NextNested) (afterL s n) (afterR y n) := by
  have b := h.live.ready.1
  obtain ⟨hi,hs⟩ := indent_eq b.columns
  have mark : atDocumentBoundary s = (y.cursor.pos.col == 0 && atDocumentBoundaryIx y.cursor) := by
    rw [(markers b.pair.pos).2.2]
    by_cases z : y.cursor.pos.col = 0
    · simp [z]
    · simp [atDocumentBoundaryIx,atDocumentStartIx,atDocumentEndIx,z]
  have ht := h.save.stale
  have pe : (closeStaleExplicitKey (saveSimpleKey s)).peek? =
      (closeStaleExplicitKeyIx (saveSimpleKeyIx y)).peek? :=
    (observations ht.live.ready.1.pair.pos).2.1
  unfold afterL afterR
  rw [hs,hi,mark,b.pair.pos.col,b.pair.pos.line]
  split
  · rfl
  · dsimp only
    rw [pe]
    cases (closeStaleExplicitKeyIx (saveSimpleKeyIx y)).peek?
    · exact True.intro
    · exact ⟨rfl,ht⟩

def SkipNested (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  Outcome (fun u v => Nested u v ∧ u.needIndentCheck = v.needIndentCheck)
    (skipToContent s) (skipR y)

theorem preprocessNested (h : SkipNested s y) :
    Outcome (Opt NextNested) (scanNextToken_preprocess s) (scanNextTokenIx_preprocess y) := by
  unfold SkipNested skipR at h
  unfold scanNextToken_preprocess scanNextTokenIx_preprocess
  cases l : skipToContent s <;>
    cases r : skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck <;>
    simp only [l,r,Outcome] at h
  case error.some => exact h
  case ok.none u =>
    have b := h.1.live.ready.1
    have more : u.hasMore = y.skipToContentS.hasMore := by
      simp only [ScannerState.hasMore,ScannerStateIx.hasMore,IxCursor.hasMore,
        b.pair.pos.off,b.pair.pos.bound]
    simp only [bind,Except.bind,pure,Except.pure,more]
    split
    · exact True.intro
    · have a := (h.1.adjust h.2).after u.indents.size
      rw [← (indent_eq b.columns).2]
      exact a
#print axioms preprocessNested


def skippedHash (s : ScannerState) (y : ScannerStateIx i) : Bool :=
  match skipToContent s, skipR y, scanNextToken s, scanNextTokenIx y with
  | .ok _, .error (.unexpectedChar '#' l c), .error (.unexpectedChar '#' l' c'),
    .error (.unexpectedChar '#' l'' c'') => l == l' && l == l'' && c == c' && c == c''
  | _,_,_,_ => false

theorem hashWitness :
    (match scanNextToken (initL "[#"), scanNextTokenIx (initR "[#") with
     | .ok (some t), .ok (some z) => skippedHash t z
     | _,_ => false) = true := by decide +kernel


theorem skipTooStrong
    (first : Dispatch (initL "[#") (initR "[#")) :
    ¬ (∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z → SkipAgreement t z) := by
  intro all
  have hw := hashWitness
  unfold Dispatch at first
  cases l : scanNextToken (initL "[#") <;> cases r : scanNextTokenIx (initR "[#") <;>
    simp only [l,r] at hw first <;> try contradiction
  case ok.ok a b =>
    cases a <;> cases b <;> try contradiction
    case some.some t z =>
      have bad := all "[#" t z (.next .start l r) first
      change skippedHash t z = true at hw
      unfold skippedHash at hw
      unfold SkipAgreement at bad
      cases x : skipToContent t <;> cases w : skipR z <;>
        simp only [x,w,Outcome] at hw bad <;> try contradiction
      all_goals revert hw; split <;> simp_all
#print axioms skipTooStrong

def EarlyError (s : ScannerState) (y : ScannerStateIx i) :=
  ∃ e, scanNextToken s = .error e ∧ scanNextTokenIx y = .error e

theorem from_live_history
    (skip : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      EarlyError t z ∨ SkipAgreement t z)
    (op : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      ∀ u v c, scanNextToken_preprocess t = .ok (some (u,c)) →
      scanNextTokenIx_preprocess z = .ok (some (v,c)) → History u v → Active t u v c)
    (input : String) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) := by
  apply from_dispatch
  intro j t z hr hb
  rcases skip j t z hr hb with ⟨e,l,r⟩ | h
  · unfold Dispatch
    rw [l,r]
  · exact assemble hb (stages_of_history h (op j t z hr hb))
#print axioms from_live_history


theorem hashDiagnostic (h : Boundary s y) :
    (do
      match ← scanNextToken_dispatchFlowIndicators s '#' with
      | some t => return some t
      | none =>
        match ← scanNextToken_dispatchBlockIndicators s '#' with
        | some t => return some t
        | none =>
          scanNextToken_checkAdjacentValue s '#'
          let t ← scanNextToken_dispatchContent s '#'
          return some t : Except ScanError (Option ScannerState)) =
      .error (skipErrorIx y (.unexpectedChar '#' y.cursor.pos.line y.cursor.pos.col)) := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  have block : scanNextToken_dispatchBlockIndicators s '#' = .ok none := by rfl
  have check : scanNextToken_checkAdjacentValue s '#' = .ok () := by
    simp [scanNextToken_checkAdjacentValue]
  have content : scanNextToken_dispatchContent s '#' = .error (.unexpectedChar '#' s.line s.col) := by
    rfl
  simp only [block,check,content,scanNextToken_dispatchFlowIndicators,
    scanNextToken_checkFlowAdjacency,skipErrorIx,h.pair.tokens,lastVal,h.pair.pos.line,h.pair.pos.col,f]
  cases y.inFlow <;> cases lastRealTokenValIx? y.tokens <;>
    simp [bind,Except.bind,pure,Except.pure,Option.any]
  rename_i tok
  cases tok.completesFlowValue <;> rfl
#print axioms hashDiagnostic

theorem Nested.quietFlow (hnest : Nested s y) (c : Char)
    (hl : c ≠ '[') (hr : c ≠ ']') (hm : c ≠ '{') (hn : c ≠ '}')
    (hk : c ≠ ',') (hc : c ≠ ':') :
    Outcome (Opt Nested) (scanNextToken_dispatchFlowIndicators s c)
      (scanNextTokenIx_dispatchFlowIndicators y c) := by
  have h := hnest.live.ready.1
  unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
  rw [← adjacency h c hc]
  cases scanNextToken_checkFlowAdjacency s c <;>
    simp [hl,hr,hm,hn,hk,bind,Except.bind,pure,Except.pure,Outcome,Opt]
#print axioms Nested.quietFlow

theorem Nested.flowCases (hnest : Nested s y) (c : Char)
    (top : s.flowStack.back? = y.flowStack.back?) (hk : c ≠ ',') (hc : c ≠ ':') :
    Outcome (Opt Nested) (scanNextToken_dispatchFlowIndicators s c)
      (scanNextTokenIx_dispatchFlowIndicators y c) := by
  have h := hnest.live.ready.1
  have adj := adjacency h c hc
  by_cases hSequenceStart : c = '['
  · subst c

    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s '[' with
    | error => rfl
    | ok a =>
      cases a
      exact hnest.openSequence
  by_cases hMappingStart : c = '{'
  · subst c

    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s '{' with
    | error => rfl
    | ok a =>
      cases a
      exact hnest.openMapping
  by_cases hSequenceEnd : c = ']'
  · subst c
    have hb := sameSequenceEnd h
    have check := close hb.pair.pos hb.pair.legal hb.flow
    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s ']' with
    | error => rfl
    | ok a =>
      cases a
      simp [h.flow,top,h.pair.pos.line,h.pair.pos.col,bind,Except.bind,pure,Except.pure,check]
      split
      · rfl
      · split
        · cases validateTrailingContentIx (scanFlowSequenceEndIx y) with
          | error => rfl
          | ok => exact hnest.closeSequence
        · rfl
  by_cases hMappingEnd : c = '}'
  · subst c
    have hb := sameMappingEnd h
    have check := close hb.pair.pos hb.pair.legal hb.flow
    unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
    rw [← adj]
    cases scanNextToken_checkFlowAdjacency s '}' with
    | error => rfl
    | ok a =>
      cases a
      simp [h.flow,top,h.pair.pos.line,h.pair.pos.col,bind,Except.bind,pure,Except.pure,check]
      split
      · rfl
      · split
        · cases validateTrailingContentIx (scanFlowMappingEndIx y) with
          | error => rfl
          | ok => exact hnest.closeMapping
        · rfl
  exact hnest.quietFlow c hSequenceStart hSequenceEnd hMappingStart hMappingEnd hk hc
#print axioms Nested.flowCases


theorem Nested.entry (hnest : Nested s y) : Outcome Nested (scanFlowEntry s) (scanFlowEntryIx y) := by
  have h := hnest.live.ready.1
  have a := motion h .flowEntry
  let u := s.emit .flowEntry
  obtain ⟨p,f,k,e⟩ := fields u
  have col : u.advance.explicitKeyCol = y.explicitKeyCol := by
    unfold ScannerState.advance
    dsimp only
    repeat' split
    all_goals exact hnest.live.col
  have keys : u.advance.simpleKeyStack.map viewL = y.simpleKeyStack.map viewR := by
    rw [k]
    exact hnest.keys
  unfold scanFlowEntry scanFlowEntryIx
  simp only [h.pair.tokens,lastVal,h.pair.pos.line,h.pair.pos.col]
  cases lastRealTokenValIx? y.tokens
  case some t =>
    dsimp only
    split
    · rfl
    · exact ⟨⟨⟨⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
        a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩,rfl⟩,
        p.trans hnest.live.pending,rfl,col,f.trans hnest.live.stack,rfl,by intro hp; change false = true at hp; contradiction⟩,
        keys,e.trans hnest.explicit⟩
  case none =>
    exact ⟨⟨⟨⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
      a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,a.dirs⟩,rfl⟩,
        p.trans hnest.live.pending,rfl,col,f.trans hnest.live.stack,rfl,by intro hp; change false = true at hp; contradiction⟩,
        keys,e.trans hnest.explicit⟩

theorem Nested.comma (hnest : Nested s y) :
    Outcome (Opt Nested) (scanNextToken_dispatchFlowIndicators s ',')
      (scanNextTokenIx_dispatchFlowIndicators y ',') := by
  have h := hnest.live.ready.1
  unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
  rw [← adjacency h ',' (by decide)]
  cases scanNextToken_checkFlowAdjacency s ',' with
  | error => rfl
  | ok a =>
    cases a
    simp [h.flow,h.pair.pos.line,h.pair.pos.col,bind,Except.bind,pure,Except.pure]
    split
    · rfl
    · have he := hnest.entry
      cases l : scanFlowEntry s <;> cases r : scanFlowEntryIx y <;>
        simp only [l,r,Outcome] at he <;> exact he
#print axioms Nested.comma

theorem Nested.colon (hnest : Nested s y) :
    Outcome (Opt Nested) (scanNextToken_dispatchFlowIndicators s ':')
      (scanNextTokenIx_dispatchFlowIndicators y ':') := by
  have h := hnest.live.ready.1
  have key := hnest.live.key
  have adj : scanNextToken_checkFlowAdjacency s ':' = scanNextTokenIx_checkFlowAdjacency y ':' := by
    have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
    unfold scanNextToken_checkFlowAdjacency scanNextTokenIx_checkFlowAdjacency
    simp only [h.pair.tokens,lastVal,h.pair.pos.line,h.pair.pos.col,f,candidate h key]
    rfl
  unfold scanNextToken_dispatchFlowIndicators scanNextTokenIx_dispatchFlowIndicators
  rw [← adj]
  cases scanNextToken_checkFlowAdjacency s ':' <;>
    simp [bind,Except.bind,pure,Except.pure,Outcome,Opt]

theorem Nested.flowDispatch (h : Nested s y) (c : Char) :
    Outcome (Opt Nested) (scanNextToken_dispatchFlowIndicators s c)
      (scanNextTokenIx_dispatchFlowIndicators y c) := by
  by_cases a : c = ','
  · subst c; exact h.comma
  by_cases b : c = ':'
  · subst c; exact h.colon
  exact h.flowCases c (congrArg Array.back? h.live.stack) a b
#print axioms Nested.flowDispatch

theorem rejectLockstep
    (skip : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      SkipAgreement t z)
    (op : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      ∀ u v c, scanNextToken_preprocess t = .ok (some (u,c)) →
      scanNextTokenIx_preprocess z = .ok (some (v,c)) → History u v → Active t u v c)
    : False := by
  have b := boundary_start "[#"
  have hr : Reach "[#" (initL "[#") (initR "[#") := .start
  exact skipTooStrong (assemble b (stages_of_history (skip _ _ _ hr b) (op _ _ _ hr b))) skip
#print axioms rejectLockstep

theorem stages_of_nested (skip : SkipNested s y)
    (op : ∀ u v c, scanNextToken_preprocess s = .ok (some (u,c)) →
      scanNextTokenIx_preprocess y = .ok (some (v,c)) → Nested u v → Active s u v c) :
    Stages s y := by
  have hp := preprocessNested skip
  unfold Stages
  cases l : scanNextToken_preprocess s <;> cases r : scanNextTokenIx_preprocess y <;>
    simp only [l,r,Outcome] at hp
  case error.error => exact hp
  case ok.ok a b =>
    cases a <;> cases b <;> simp only [Opt] at hp
    case none.none => exact True.intro
    case some.some a b =>
      obtain ⟨u,c⟩ := a
      obtain ⟨v,d⟩ := b
      change c = d ∧ Nested u v at hp
      obtain ⟨rfl,h⟩ := hp
      refine ⟨rfl,h.live.ready,?_⟩
      intro hd hf
      obtain ⟨direct,rest⟩ := op u v c l r h hd hf
      refine ⟨direct,?_⟩
      intro hs hn hb
      exact ⟨congrArg Array.back? h.live.marked.stack,fun _ => h.live.marked.key,rest hs hn hb⟩

theorem from_nested
    (skip : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      EarlyError t z ∨ SkipNested t z)
    (op : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      ∀ u v c, scanNextToken_preprocess t = .ok (some (u,c)) →
      scanNextTokenIx_preprocess z = .ok (some (v,c)) → Nested u v → Active t u v c)
    (input : String) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) := by
  apply from_dispatch
  intro j t z hr hb
  rcases skip j t z hr hb with ⟨e,l,r⟩ | h
  · unfold Dispatch
    rw [l,r]
  · exact assemble hb (stages_of_nested h (op j t z hr hb))
#print axioms from_nested




def HashLanding (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  ∃ (u : ScannerState) (v : ScannerStateIx i),
    scanNextToken_preprocess s = .ok (some (u,'#')) ∧
    scanNextTokenIx_preprocess y =
      .error (skipErrorIx v (.unexpectedChar '#' v.cursor.pos.line v.cursor.pos.col)) ∧
    Boundary (markL u) v ∧
    scanNextToken_checkDanglingNode s u = .ok () ∧
    scanNextToken_checkFlowValueIndent s u = .ok () ∧
    scanNextToken_dispatchStructural u '#' = .ok none ∧
    scanNextToken_checkNoPendingDirectives u = .ok () ∧
    scanNextToken_checkBareDocument u = .ok ()

theorem hashStep (h : HashLanding s y) : EarlyError s y := by
  obtain ⟨u,v,l,r,b,d,f,a,n,g⟩ := h
  refine ⟨skipErrorIx v (.unexpectedChar '#' v.cursor.pos.line v.cursor.pos.col),?_,?_⟩
  · unfold scanNextToken
    simp only [l,d,f,a,n,g,bind,Except.bind,pure,Except.pure]
    exact hashDiagnostic b
  · unfold scanNextTokenIx
    rw [r]
    rfl
#print axioms hashStep

theorem from_hash_or_skip
    (skip : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      HashLanding t z ∨ SkipNested t z)
    (op : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z →
      ∀ u v c, scanNextToken_preprocess t = .ok (some (u,c)) →
      scanNextTokenIx_preprocess z = .ok (some (v,c)) → Nested u v → Active t u v c)
    (input : String) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) :=
  from_nested (fun j t z hr hb => (skip j t z hr hb).imp_left hashStep) op input
#print axioms from_hash_or_skip

theorem lineTailLoop (h : Same s x) (hx : Legal x) (n : Nat) :
    Same (skipToEndOfLineLoop s n) (skipToEndOfLineLoopIx x n) ∧
    Legal (skipToEndOfLineLoopIx x n) := by
  induction n generalizing s x with
  | zero => simp only [skipToEndOfLineLoop, skipToEndOfLineLoopIx]; exact ⟨h,hx⟩
  | succ n ih =>
    rw [skipToEndOfLineLoop, skipToEndOfLineLoopIx, (observations h).2.1]
    cases x.peek? with
    | none => exact ⟨h,hx⟩
    | some ch =>
      dsimp only
      split
      · exact ⟨h,hx⟩
      · exact ih (advance h (legal_step hx).1) (legal_step hx).2
#print axioms lineTailLoop

theorem lineTail (h : Same s x) (hx : Legal x) :
    Same (skipToEndOfLine s) (skipToEndOfLineIx x) ∧ Legal (skipToEndOfLineIx x) := by
  unfold skipToEndOfLine skipToEndOfLineIx
  rw [h.bound,h.off]
  exact lineTailLoop h hx _
#print axioms lineTail

theorem whiteLoop (h : Same s x) (hx : Legal x) (n m : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) (hm : i.utf8ByteSize - x.pos.offset ≤ m) :
    Same (L4YAML.Scanner.skipWhitespaceLoop s n) (L4YAML.Scanner.Indexed.skipWhitespaceLoop x m) ∧
    Legal (L4YAML.Scanner.Indexed.skipWhitespaceLoop x m) := by
  induction n generalizing s x m with
  | zero =>
    have hp : x.peek? = none := by simp [IxCursor.peek?, show ¬ x.pos.offset < i.utf8ByteSize by omega]
    cases m <;> simp [L4YAML.Scanner.skipWhitespaceLoop,L4YAML.Scanner.Indexed.skipWhitespaceLoop,peekIsWhiteSpace,hp,h,hx]
  | succ n ih =>
    have eq := (observations h).2.1
    cases m with
    | zero =>
      have hp : x.peek? = none := by simp [IxCursor.peek?, show ¬ x.pos.offset < i.utf8ByteSize by omega]
      simp [L4YAML.Scanner.skipWhitespaceLoop,L4YAML.Scanner.Indexed.skipWhitespaceLoop,eq,hp,h,hx]
    | succ m =>
      rw [L4YAML.Scanner.skipWhitespaceLoop,L4YAML.Scanner.Indexed.skipWhitespaceLoop,eq]
      unfold peekIsWhiteSpace
      cases hp : x.peek? with
      | none => exact ⟨h,hx⟩
      | some ch =>
        by_cases hw : (ch == ' ' || ch == '\t') = true
        · have lt : x.pos.offset < i.utf8ByteSize := by
            apply Classical.byContradiction
            intro hn'
            simp [IxCursor.peek?, hn'] at hp
          have gt := IxCursor.advance_offset_lt_of_hasMore x lt
          have ha := legal_step hx
          have a := advance h ha.1
          simpa only [isWhiteSpaceBool,isSpaceBool,isTabBool,hw,Bool.false_eq_true,↓reduceIte] using
            ih a ha.2 m (by omega) (by omega)
        · simp only [isWhiteSpaceBool,isSpaceBool,isTabBool,hw,Bool.false_eq_true,↓reduceIte]
          exact ⟨h,hx⟩
#print axioms whiteLoop

theorem white (h : Same s x) (hx : Legal x) :
    Same (L4YAML.Scanner.skipWhitespace s) (L4YAML.Scanner.Indexed.skipWhitespace x) ∧
    Legal (L4YAML.Scanner.Indexed.skipWhitespace x) := by
  unfold L4YAML.Scanner.skipWhitespace L4YAML.Scanner.Indexed.skipWhitespace
  rw [h.bound,h.off]
  exact whiteLoop h hx _ _ (by omega) (by omega)
#print axioms white

theorem directiveHead (h : Same s x) (hx : Legal x) :
    let a := collectDirectiveNameLoop s.advance "" (s.inputEnd - s.advance.offset)
    let b := collectDirectiveNameLoopIx x.advance "" (i.utf8ByteSize - x.advance.pos.offset)
    a.1 = b.1 ∧ Same (L4YAML.Scanner.skipWhitespace a.2) (L4YAML.Scanner.Indexed.skipWhitespace b.2) ∧
      Legal (L4YAML.Scanner.Indexed.skipWhitespace b.2) := by
  have ha := advance h (legal_step hx).1
  rw [h.bound,ha.off]
  have c := sameDirectiveName ha (legal_step hx).2 "" (i.utf8ByteSize - x.advance.pos.offset)
  exact ⟨c.1,white c.2.1 c.2.2⟩
#print axioms directiveHead

theorem versionFields (h : Same s x) (hx : Legal x) (limit : Nat) (hl : limit = i.utf8ByteSize) :
    let a := collectVersionMajorLoop s "" (limit - s.offset)
    let b := collectVersionMajorLoopIx x "" (i.utf8ByteSize - x.pos.offset)
    let u := a.2
    let v := b.2
    let p := collectVersionMinorLoop u "" (limit - u.offset)
    let q := collectVersionMinorLoopIx v "" (i.utf8ByteSize - v.pos.offset)
    a.1 = b.1 ∧ Same u v ∧ p.1 = q.1 ∧ p.2.col = q.2.pos.col ∧
      Same (L4YAML.Scanner.skipWhitespace p.2) (L4YAML.Scanner.Indexed.skipWhitespace q.2) ∧
      Legal (L4YAML.Scanner.Indexed.skipWhitespace q.2) := by
  subst limit
  rw [h.off]
  have first := sameVersionMajor h hx "" (i.utf8ByteSize - x.pos.offset)
  have middle := first.2
  refine ⟨first.1,middle.1,?_⟩
  try dsimp only
  rw [middle.1.off]
  have last := sameVersionMinor middle.1 middle.2 "" (i.utf8ByteSize - (collectVersionMajorLoopIx x "" (i.utf8ByteSize - x.pos.offset)).2.pos.offset)
  exact ⟨last.1,last.2.1.col,white last.2.1 last.2.2⟩
#print axioms versionFields

theorem tagFields (h : Same s x) (hx : Legal x) (limit : Nat) (hl : limit = i.utf8ByteSize) :
    let a := collectTagHandleDirectiveLoop s "" (limit - s.offset)
    let b := collectTagHandleDirectiveLoopIx x "" (i.utf8ByteSize - x.pos.offset)
    let u := L4YAML.Scanner.skipWhitespace a.2
    let v := L4YAML.Scanner.Indexed.skipWhitespace b.2
    let p := collectTagPrefixLoop u "" (limit - u.offset)
    let q := collectTagPrefixLoopIx v "" (i.utf8ByteSize - v.pos.offset)
    a.1 = b.1 ∧ Same u v ∧ p.1 = q.1 ∧ p.2.col = q.2.pos.col ∧
      Same (L4YAML.Scanner.skipWhitespace p.2) (L4YAML.Scanner.Indexed.skipWhitespace q.2) ∧
      Legal (L4YAML.Scanner.Indexed.skipWhitespace q.2) := by
  subst limit
  rw [h.off]
  have first := sameTagHandleDirective h hx "" (i.utf8ByteSize - x.pos.offset)
  have middle := white first.2.1 first.2.2
  refine ⟨first.1,middle.1,?_⟩
  try dsimp only
  rw [middle.1.off]
  have last := sameTagPrefix middle.1 middle.2 "" (i.utf8ByteSize - (L4YAML.Scanner.Indexed.skipWhitespace (collectTagHandleDirectiveLoopIx x "" (i.utf8ByteSize - x.pos.offset)).2).pos.offset)
  exact ⟨last.1,last.2.1.col,white last.2.1 last.2.2⟩
#print axioms tagFields

end CursorBridge
