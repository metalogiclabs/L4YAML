import qualification.BlockBridge
open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.CharPredicates
open L4YAML.Scanner.Indexed.ScannerStateIx
namespace CursorBridge
variable {i : String} {s : ScannerState} {y : ScannerStateIx i} {x : IxCursor i}

structure Frame (s : ScannerState) (y : ScannerStateIx i) : Prop where
  nest : Nested s y
  check : s.needIndentCheck = y.needIndentCheck

theorem Frame.move (h : Frame s y) : Frame s.advance y.advance := by
  have a := CursorBridge.move h.nest.live.ready.1.pair
  have l := h.nest.live
  have b := l.ready.1
  refine ⟨⟨⟨⟨⟨a,?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals
    unfold ScannerState.advance
    dsimp only
    repeat' split
  all_goals first | exact b.columns | exact b.flow | exact b.dirs | exact l.ready.2 | exact l.pending | exact l.line | exact l.col | exact l.stack | exact l.poss | exact l.saved | exact h.nest.keys | exact h.nest.explicit | exact h.check

def AtCursor (s : ScannerState) (y : ScannerStateIx i) (x : IxCursor i) :=
  Frame s {y with cursor := x}

theorem AtCursor.step (h : AtCursor s y x) : AtCursor s.advance y x.advance :=
  Frame.move h

theorem AtCursor.pos (h : AtCursor s y x) : Same s x :=
  (show Frame s {y with cursor := x} from h).nest.live.ready.1.pair.pos

theorem AtCursor.white (h : AtCursor s y x) (n m : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) (hm : i.utf8ByteSize - x.pos.offset ≤ m) :
    AtCursor (L4YAML.Scanner.skipWhitespaceLoop s n) y
      (L4YAML.Scanner.Indexed.skipWhitespaceLoop x m) := by
  induction n generalizing s x m with
  | zero =>
    have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
    cases m <;> simp [L4YAML.Scanner.skipWhitespaceLoop,L4YAML.Scanner.Indexed.skipWhitespaceLoop,peekIsWhiteSpace,e,h]
  | succ n ih =>
    have he := (observations h.pos).2.1
    cases m with
    | zero =>
      have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
      simpa [L4YAML.Scanner.skipWhitespaceLoop,L4YAML.Scanner.Indexed.skipWhitespaceLoop,he,e] using h
    | succ m =>
      rw [L4YAML.Scanner.skipWhitespaceLoop,L4YAML.Scanner.Indexed.skipWhitespaceLoop,he]
      unfold peekIsWhiteSpace
      have gt : i.utf8ByteSize - x.advance.pos.offset ≤ n ∧
          i.utf8ByteSize - x.advance.pos.offset ≤ m := by
        by_cases lt : x.pos.offset < i.utf8ByteSize
        · have := IxCursor.advance_offset_lt_of_hasMore x lt
          omega
        · simp [IxCursor.advance,lt]; omega
      cases e : x.peek? with
      | none => exact h
      | some c =>
        dsimp only
        split
        · exact ih h.step m (by omega) (by omega)
        · exact h
#print axioms AtCursor.white

theorem AtCursor.comment (h : AtCursor s y x) (n m : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) (hm : i.utf8ByteSize - x.pos.offset ≤ m) (acc : String) :
    AtCursor (L4YAML.Scanner.collectCommentTextLoop s acc n).2 y
      (L4YAML.Scanner.Indexed.skipCommentTextLoop x m) := by
  induction n generalizing s x m acc with
  | zero =>
    have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
    cases m <;> simp [L4YAML.Scanner.collectCommentTextLoop,L4YAML.Scanner.Indexed.skipCommentTextLoop,peekIsLineBreak,e,h]
  | succ n ih =>
    have he := (observations h.pos).2.1
    cases m with
    | zero =>
      have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
      simpa [L4YAML.Scanner.collectCommentTextLoop,L4YAML.Scanner.Indexed.skipCommentTextLoop,he,e] using h
    | succ m =>
      rw [L4YAML.Scanner.collectCommentTextLoop,L4YAML.Scanner.Indexed.skipCommentTextLoop,he]
      unfold peekIsLineBreak
      have gt : i.utf8ByteSize - x.advance.pos.offset ≤ n ∧
          i.utf8ByteSize - x.advance.pos.offset ≤ m := by
        by_cases lt : x.pos.offset < i.utf8ByteSize
        · have := IxCursor.advance_offset_lt_of_hasMore x lt
          omega
        · simp [IxCursor.advance,lt]; omega
      cases e : x.peek? with
      | none => exact h
      | some c =>
        dsimp only
        split
        · exact h
        · exact ih h.step m (by omega) (by omega) _
#print axioms AtCursor.comment

theorem AtCursor.indent (h : AtCursor s y x) (n m : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) (hm : i.utf8ByteSize - x.pos.offset ≤ m) :
    AtCursor (L4YAML.Scanner.skipSpacesLoop s n) y
      (L4YAML.Scanner.Indexed.skipSpacesLoop x m).1 := by
  induction n generalizing s x m with
  | zero =>
    have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
    cases m <;> simp [L4YAML.Scanner.skipSpacesLoop,L4YAML.Scanner.Indexed.skipSpacesLoop,peekIsIndentChar,e,h]
  | succ n ih =>
    have he := (observations h.pos).2.1
    cases m with
    | zero =>
      have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
      simpa [L4YAML.Scanner.skipSpacesLoop,L4YAML.Scanner.Indexed.skipSpacesLoop,he,e] using h
    | succ m =>
      rw [L4YAML.Scanner.skipSpacesLoop,L4YAML.Scanner.Indexed.skipSpacesLoop,he]
      unfold peekIsIndentChar
      have gt : i.utf8ByteSize - x.advance.pos.offset ≤ n ∧
          i.utf8ByteSize - x.advance.pos.offset ≤ m := by
        by_cases lt : x.pos.offset < i.utf8ByteSize
        · have := IxCursor.advance_offset_lt_of_hasMore x lt
          omega
        · simp [IxCursor.advance,lt]; omega
      cases e : x.peek? with
      | none => exact h
      | some c =>
        by_cases q : c = ' '
        · subst c
          exact ih h.step m (by omega) (by omega)
        · simp [isIndentCharBool,q]
          exact h
#print axioms AtCursor.indent


theorem AtCursor.whitespace (h : AtCursor s y x) :
    AtCursor (L4YAML.Scanner.skipWhitespace s) y (L4YAML.Scanner.Indexed.skipWhitespace x) := by
  unfold L4YAML.Scanner.skipWhitespace L4YAML.Scanner.Indexed.skipWhitespace
  rw [h.pos.bound,h.pos.off]
  exact h.white _ _ (by omega) (by omega)

theorem AtCursor.indentation (h : AtCursor s y x) :
    AtCursor (L4YAML.Scanner.skipSpaces s) y (L4YAML.Scanner.Indexed.skipSpaces x).1 := by
  unfold L4YAML.Scanner.skipSpaces L4YAML.Scanner.Indexed.skipSpaces
  rw [h.pos.bound,h.pos.off]
  exact h.indent _ _ (by omega) (by omega)

theorem AtCursor.body (h : AtCursor s y x) (acc : String) :
    AtCursor (L4YAML.Scanner.collectCommentTextLoop s acc (s.inputEnd - s.offset)).2 y
      (skipCommentText x) := by
  unfold skipCommentText
  rw [h.pos.bound,h.pos.off]
  exact h.comment _ _ (by omega) (by omega) acc
#print axioms AtCursor.body

theorem whiteFuel (x : IxCursor i) (n m : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) (hm : i.utf8ByteSize - x.pos.offset ≤ m) :
    L4YAML.Scanner.Indexed.skipWhitespaceLoop x n =
      L4YAML.Scanner.Indexed.skipWhitespaceLoop x m := by
  induction n generalizing x m with
  | zero =>
    have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
    cases m <;> simp [L4YAML.Scanner.Indexed.skipWhitespaceLoop,peekIsWhiteSpace,e]
  | succ n ih =>
    cases m with
    | zero =>
      have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
      simp [L4YAML.Scanner.Indexed.skipWhitespaceLoop,peekIsWhiteSpace,e]
    | succ m =>
      rw [L4YAML.Scanner.Indexed.skipWhitespaceLoop,L4YAML.Scanner.Indexed.skipWhitespaceLoop]
      split
      · by_cases lt : x.pos.offset < i.utf8ByteSize
        · have := IxCursor.advance_offset_lt_of_hasMore x lt
          exact ih _ _ (by omega) (by omega)
        · rename_i h
          simp [peekIsWhiteSpace,IxCursor.peek?,lt] at h
      · rfl

theorem whitePrefix (x : IxCursor i) (n : Nat) :
    L4YAML.Scanner.Indexed.skipWhitespace (L4YAML.Scanner.Indexed.skipSpacesLoop x n).1 =
      L4YAML.Scanner.Indexed.skipWhitespace x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [L4YAML.Scanner.Indexed.skipSpacesLoop]
    split
    · rename_i p
      have e : x.peek? = some ' ' := by
        unfold peekIsIndentChar at p
        cases q : x.peek? <;> simp [q,isIndentCharBool] at p ⊢
        exact p
      have w : peekIsWhiteSpace x = true := by simp [peekIsWhiteSpace,e,isWhiteSpaceBool,isSpaceBool]
      have lt : x.pos.offset < i.utf8ByteSize := by
        apply Classical.byContradiction
        intro a
        simp [IxCursor.peek?,a] at e
      have gt := IxCursor.advance_offset_lt_of_hasMore x lt
      dsimp only
      rw [ih]
      unfold L4YAML.Scanner.Indexed.skipWhitespace
      generalize eq : i.utf8ByteSize = k
      cases k with
      | zero => omega
      | succ k =>
        conv => rhs; rw [L4YAML.Scanner.Indexed.skipWhitespaceLoop,ite_eq_left w]
        exact whiteFuel _ _ _ (by omega) (by omega)
    · rfl
#print axioms whitePrefix

theorem AtCursor.ws (h : AtCursor s y x) :
    Outcome (fun u z => AtCursor u y z) (skipToContentWs s)
      (skipToContentErrWsIx x y.inFlow y.currentIndent y.needIndentCheck) := by
  have a := h.indentation
  have b := a.whitespace
  have c := (show Frame s {y with cursor := x} from h).check
  have d := (show Frame (L4YAML.Scanner.skipSpaces s)
    {y with cursor := (L4YAML.Scanner.Indexed.skipSpaces x).1} from a).nest.live.ready.1
  have fl : (L4YAML.Scanner.skipSpaces s).inFlow = y.inFlow := by
    unfold ScannerState.inFlow ScannerStateIx.inFlow
    rw [d.flow]
  have ci : (L4YAML.Scanner.skipSpaces s).currentIndent = y.currentIndent :=
    (indent_eq d.columns).1
  unfold skipToContentWs skipToContentErrWsIx
  simp only [c,fl,ci,a.pos.col,a.pos.line,(observations a.pos).2.1,
    (observations b.pos).2.1]
  split
  · split
    · cases p : (L4YAML.Scanner.Indexed.skipSpaces x).1.peek? with
      | none => exact a
      | some v =>
        by_cases eq : v = '\t'
        · subst v
          cases (L4YAML.Scanner.Indexed.skipWhitespace (L4YAML.Scanner.Indexed.skipSpaces x).1).peek? with
          | none => exact b
          | some ch =>
            by_cases hc : ch = '#'
            · subst ch; exact b
            · simp [isCommentBool,hc]
              repeat' split
              all_goals first | exact b | rfl
        · simp [eq]; exact a
    · unfold L4YAML.Scanner.Indexed.skipSpaces at b
      rw [whitePrefix] at b
      exact b
  · exact h.whitespace
#print axioms AtCursor.ws


def beforeHash (s : ScannerState) : Bool :=
  s.col == 0 || match s.peekBack? with
    | some c => isWhiteSpaceBool c || isLineBreakBool c || c == '\uFEFF'
    | none => true

theorem beforeHash_eq (h : Same s x) : beforeHash s = commentStartOkIx x := by
  unfold beforeHash ScannerState.peekBack? commentStartOkIx prevCharIsWhiteOrBomIx
  rw [h.src,h.off,h.col]
  cases x.pos.offset <;> rfl

theorem AtCursor.discard (h : AtCursor s y x) (p : YamlPos) (t : String) :
    AtCursor {s with comments := s.comments.push (p,t)} y x := by
  have a : Frame s {y with cursor := x} := h
  have l := a.nest.live
  have b := l.ready.1
  have q := b.pair
  exact ⟨⟨⟨⟨⟨⟨⟨q.pos.src,q.pos.bound,q.pos.off,q.pos.line,q.pos.col⟩,
      q.legal,q.tokens⟩,b.columns,b.flow,b.dirs⟩,l.ready.2⟩,l.pending,l.line,l.col,l.stack,
      l.poss,l.saved⟩,a.nest.keys,a.nest.explicit⟩,a.check⟩

theorem AtCursor.hash (h : AtCursor s y x) (e : x.peek? = some '#') :
    AtCursor (skipToContentComment s) y
      (if commentStartOkIx x then skipCommentText x.advance else x) := by
  unfold skipToContentComment
  rw [(observations h.pos).2.1,e]
  change AtCursor (if beforeHash s then _ else _) y _
  rw [beforeHash_eq h.pos]
  split
  · exact (h.step.body "").discard _ _
  · exact h
#print axioms AtCursor.hash

theorem AtCursor.flag (h : AtCursor s y x) :
    AtCursor {s with needIndentCheck := true} {y with needIndentCheck := true} x := by
  have a : Frame s {y with cursor := x} := h
  have l := a.nest.live
  have b := l.ready.1
  have q := b.pair
  exact ⟨⟨⟨⟨⟨⟨⟨q.pos.src,q.pos.bound,q.pos.off,q.pos.line,q.pos.col⟩,
      q.legal,q.tokens⟩,b.columns,b.flow,b.dirs⟩,l.ready.2⟩,l.pending,l.line,l.col,l.stack,
      l.poss,l.saved⟩,a.nest.keys,a.nest.explicit⟩,rfl⟩

theorem AtCursor.crlf (h : AtCursor s y x) (cr : x.peek? = some '\r')
    (lf : x.advance.peek? = some '\n') :
    AtCursor {s.advance with
      offset := (String.Pos.Raw.next s.advance.input ⟨s.advance.offset⟩).byteIdx
      needIndentCheck := true} {y with needIndentCheck := true}
      (consumeLineBreak x) := by
  have pos := h.step.pos
  have zero : x.advance.pos.col = 0 := by
    unfold IxCursor.peek? at cr
    split at cr
    · rename_i lt
      have eq := Option.some.inj cr
      simp [IxCursor.advance,lt,eq]
    · contradiction
  have off : (String.Pos.Raw.next s.advance.input ⟨s.advance.offset⟩).byteIdx =
      x.advance.advance.pos.offset := by
    have a := h.step.step.pos.off
    have e := (observations pos).2.1.trans lf
    unfold ScannerState.peek? at e
    split at e
    · rename_i lt
      have jump (u : ScannerState) (hu : u.offset < u.inputEnd) :
          (String.Pos.Raw.next u.input ⟨u.offset⟩).byteIdx = u.advance.offset := by
        unfold ScannerState.advance
        simp only [hu,↓reduceIte]
        repeat' split
        all_goals rfl
      exact (jump s.advance lt).trans a
    · contradiction
  have fr : Frame s.advance {y with cursor := x.advance} := h.step
  have l := fr.nest.live
  have b := l.ready.1
  have legal := (legal_step b.pair.legal).2
  simp only [consumeLineBreak,cr,← IxCursor.advance_peek_eq_peekAt_one x cr,lf]
  exact ⟨⟨⟨⟨⟨⟨⟨pos.src,pos.bound,off,pos.line,pos.col.trans zero⟩,legal,b.pair.tokens⟩,
    b.columns,b.flow,b.dirs⟩,l.ready.2⟩,l.pending,l.line,l.col,l.stack,l.poss,l.saved⟩,
    fr.nest.keys,fr.nest.explicit⟩,rfl⟩
#print axioms AtCursor.crlf

theorem AtCursor.newline (h : AtCursor s y x)
    (e : x.peek? = some '\n' ∨ x.peek? = some '\r') :
    AtCursor (consumeNewline s) {y with needIndentCheck := true} (consumeLineBreak x) := by
  have ep := (observations h.pos).2.1
  rcases e with en|er
  · simp only [consumeNewline,ep,en]
    simpa only [consumeLineBreak,en,isLineFeedBool,BEq.rfl,↓reduceIte] using h.step.flag
  · have eq := (observations h.step.pos).2.1
    by_cases q : x.advance.peek? = some '\n'
    · simp only [consumeNewline,ep,er,eq,q]
      exact h.crlf er q
    · cases a : x.advance.peek? with
      | none =>
        simp only [consumeNewline,ep,er,eq,a,consumeLineBreak,← IxCursor.advance_peek_eq_peekAt_one x er]
        exact h.step.flag
      | some c =>
        have ne : c ≠ '\n' := by intro r; subst c; exact q a
        simp [consumeNewline,ep,er,eq,a,consumeLineBreak,← IxCursor.advance_peek_eq_peekAt_one x er,
          isLineFeedBool,isCarriageReturnBool,ne]
        exact h.step.flag
#print axioms AtCursor.newline


theorem noSpaces (x : IxCursor i) (n : Nat)
    (hn : i.utf8ByteSize - x.pos.offset ≤ n) :
    (L4YAML.Scanner.Indexed.skipSpacesLoop x n).1.peek? ≠ some ' ' := by
  induction n generalizing x with
  | zero =>
    have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
    simp [L4YAML.Scanner.Indexed.skipSpacesLoop,e]
  | succ n ih =>
    rw [L4YAML.Scanner.Indexed.skipSpacesLoop]
    split
    · rename_i p
      have lt : x.pos.offset < i.utf8ByteSize := by
        apply Classical.byContradiction
        intro a
        simp [peekIsIndentChar,IxCursor.peek?,a] at p
      have := IxCursor.advance_offset_lt_of_hasMore x lt
      exact ih _ (by omega)
    · intro bad
      change x.peek? = some ' ' at bad
      rename_i p
      simp [peekIsIndentChar,bad,isIndentCharBool] at p

theorem indentStop (x : IxCursor i)
    (p : (L4YAML.Scanner.Indexed.skipSpaces x).1.peek? ≠ some '\t') :
    (L4YAML.Scanner.Indexed.skipSpaces x).1 = L4YAML.Scanner.Indexed.skipWhitespace x := by
  let z := (L4YAML.Scanner.Indexed.skipSpaces x).1
  have e : z.peek? ≠ some ' ' := noSpaces _ _ (by omega)
  have h : peekIsWhiteSpace z = false := by
    unfold peekIsWhiteSpace
    change z.peek? ≠ some '\t' at p
    cases a : z.peek? with
    | none => rfl
    | some c =>
      have ns : c ≠ ' ' := by intro d; subst c; exact e a
      have nt : c ≠ '\t' := by intro d; subst c; exact p a
      simp [isWhiteSpaceBool,isSpaceBool,isTabBool,ns,nt]
  have q : L4YAML.Scanner.Indexed.skipWhitespace z = z := by
    unfold L4YAML.Scanner.Indexed.skipWhitespace
    cases i.utf8ByteSize <;> simp [L4YAML.Scanner.Indexed.skipWhitespaceLoop,h]
  exact q.symm.trans (whitePrefix x _)

theorem checkedCursor (x : IxCursor i) (f : Bool) (ci : Int) (need : Bool) (z : IxCursor i)
    (h : skipToContentErrWsIx x f ci need = .ok z) :
    z = L4YAML.Scanner.Indexed.skipWhitespace x := by
  have w : L4YAML.Scanner.Indexed.skipWhitespace (L4YAML.Scanner.Indexed.skipSpaces x).1 =
      L4YAML.Scanner.Indexed.skipWhitespace x := whitePrefix _ _
  unfold skipToContentErrWsIx at h
  by_cases t : (L4YAML.Scanner.Indexed.skipSpaces x).1.peek? = some '\t'
  · simp only [t,w] at h
    repeat' split at h
    all_goals first | contradiction | exact (Except.ok.inj h).symm
  · split at h
    · split at h
      · split at h
        · contradiction
        · exact (Except.ok.inj h).symm.trans (indentStop x t)
      · exact (Except.ok.inj h).symm
    · exact (Except.ok.inj h).symm
#print axioms checkedCursor

theorem advanceSameLine (x : IxCursor i) {c : Char} (h : x.peek? = some c)
    (n : c ≠ '\n') (r : c ≠ '\r') : x.advance.pos.line = x.pos.line := by
  unfold IxCursor.peek? at h
  split at h
  · rename_i lt
    have e := Option.some.inj h
    simp [IxCursor.advance,lt,e,n,r]
  · contradiction

theorem whiteLine (x : IxCursor i) (n : Nat) :
    (L4YAML.Scanner.Indexed.skipWhitespaceLoop x n).pos.line = x.pos.line := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [L4YAML.Scanner.Indexed.skipWhitespaceLoop]
    split
    · rename_i h
      rw [ih]
      unfold peekIsWhiteSpace at h
      cases e : x.peek? with
      | none => simp [e] at h
      | some c =>
        apply advanceSameLine x e
        · intro p; subst c; simp [e,isWhiteSpaceBool,isSpaceBool,isTabBool] at h
        · intro p; subst c; simp [e,isWhiteSpaceBool,isSpaceBool,isTabBool] at h
    · rfl

theorem Frame.sameLine (h : Frame s y)
    (ordinary : ∀ c, (L4YAML.Scanner.Indexed.skipWhitespace y.cursor).peek? = some c →
      c ≠ '#' ∧ isLineBreakBool c = false) : SkipNested s y := by
  have p : AtCursor s y y.cursor := h
  have ws := p.ws
  have eq : y.skipToContentS =
      {y with cursor := L4YAML.Scanner.Indexed.skipWhitespace y.cursor} := by
    have clean : L4YAML.Scanner.Indexed.skipToContent y.cursor =
        L4YAML.Scanner.Indexed.skipWhitespace y.cursor := by
      unfold L4YAML.Scanner.Indexed.skipToContent
      rw [L4YAML.Scanner.Indexed.skipToContentLoop]
      cases e : (L4YAML.Scanner.Indexed.skipWhitespace y.cursor).peek? with
      | none => rfl
      | some c => simp [isCommentBool,(ordinary c e).1,(ordinary c e).2]
    have l : (L4YAML.Scanner.Indexed.skipWhitespace y.cursor).pos.line = y.cursor.pos.line :=
      whiteLine _ _
    simp [ScannerStateIx.skipToContentS,clean,l]
  unfold SkipNested skipR L4YAML.Scanner.skipToContent skipToContentErrIx
  rw [L4YAML.Scanner.skipToContentLoop,skipToContentErrLoopIx]
  cases l : skipToContentWs s <;> cases r :
    skipToContentErrWsIx y.cursor y.inFlow y.currentIndent y.needIndentCheck <;>
    simp only [l,r,Outcome] at ws
  case error.error e f =>
    subst f
    unfold skipErrorIx
    unfold skipToContentErrWsIx at r
    repeat' split at r
    all_goals first | contradiction | (cases r; rfl)
  case ok.ok u z =>
    have a := checkedCursor _ _ _ _ _ r
    subst z
    have pe := (observations ws.pos).2.1
    have fr : Frame u y.skipToContentS := by rw [eq]; exact ws
    cases e : (L4YAML.Scanner.Indexed.skipWhitespace y.cursor).peek? with
    | none =>
      simp only [skipToContentComment,pe,e]
      exact ⟨fr.nest,fr.check⟩
    | some c =>
      obtain ⟨ne,br⟩ := ordinary c e
      simp [skipToContentComment,pe,e,isCommentBool,ne,br]
      exact ⟨fr.nest,fr.check⟩
#print axioms Frame.sameLine


theorem Frame.beginScan (j : String) : Frame (initL j) (initR j) := by
  refine ⟨Nested.start j,?_⟩
  unfold initL initR
  dsimp only
  repeat' split
  all_goals
    simp [ScannerState.consumeBOM,ScannerStateIx.consumeBOM, ScannerState.advance,
      ScannerStateIx.advance,ScannerState.emit,ScannerStateIx.emit,ScannerState.mk',ScannerStateIx.mk']
  all_goals repeat' split
  all_goals first | rfl | simp

def Special (x : IxCursor i) : Prop :=
  ∃ c, (L4YAML.Scanner.Indexed.skipWhitespace x).peek? = some c ∧
    (c = '#' ∨ isLineBreakBool c = true)

theorem from_frame
    (keep : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Frame t z →
      ∀ u v, scanNextToken t = .ok (some u) → scanNextTokenIx z = .ok (some v) → Frame u v)
    (skip : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Frame t z →
      Special z.cursor → HashLanding t z ∨ SkipNested t z)
    (op : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Frame t z →
      ∀ u v c, scanNextToken_preprocess t = .ok (some (u,c)) →
      scanNextTokenIx_preprocess z = .ok (some (v,c)) → Nested u v → Active t u v c)
    (input : String) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) := by
  have inv : ∀ {j : String} {t} {z : ScannerStateIx j}, Reach j t z → Frame t z := by
    intro j t z hr
    induction hr with
    | start => exact Frame.beginScan _
    | next h l r ih => exact keep _ _ _ h ih _ _ l r
  apply from_hash_or_skip _ (fun j t z hr _ => op j t z hr (inv hr))
  intro j t z hr _
  by_cases a : Special z.cursor
  · exact skip j t z hr (inv hr) a
  right
  apply (inv hr).sameLine
  intro c e
  refine ⟨fun p => a ⟨c,e,.inl p⟩,?_⟩
  cases q : isLineBreakBool c
  · rfl
  · exact False.elim (a ⟨c,e,.inr q⟩)
#print axioms from_frame


abbrev blank (x : IxCursor i) := L4YAML.Scanner.Indexed.skipWhitespace x
abbrev rest (x : IxCursor i) := skipCommentText x.advance
def tip (x : IxCursor i) := if (blank x).peek? = some '#' then rest (blank x) else blank x

theorem blank_mono (x : IxCursor i) (n : Nat) :
    x.pos.offset ≤ (L4YAML.Scanner.Indexed.skipWhitespaceLoop x n).pos.offset := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [L4YAML.Scanner.Indexed.skipWhitespaceLoop]
    split
    · exact Nat.le_trans (IxCursor.advance_offset_monotonic x) (ih _)
    · exact Nat.le_refl _

theorem bodyFacts (x : IxCursor i) (n : Nat) (hn : i.utf8ByteSize - x.pos.offset ≤ n) :
    let z := skipCommentTextLoop x n
    x.pos.offset ≤ z.pos.offset ∧ z.pos.line = x.pos.line ∧
    (z.peek? = none ∨ peekIsLineBreak z = true) := by
  induction n generalizing x with
  | zero =>
    have e : x.peek? = none := by simp [IxCursor.peek?,show ¬ x.pos.offset < i.utf8ByteSize by omega]
    exact ⟨Nat.le_refl _,rfl,.inl e⟩
  | succ n ih =>
    rw [skipCommentTextLoop]
    split
    · rename_i a
      exact ⟨Nat.le_refl _,rfl,.inr a⟩
    · rename_i a
      cases e : x.peek? with
      | none => exact ⟨Nat.le_refl _,rfl,.inl e⟩
      | some c =>
        have lt : x.pos.offset < i.utf8ByteSize := by
          apply Classical.byContradiction
          intro p
          simp [IxCursor.peek?,p] at e
        have gt := IxCursor.advance_offset_lt_of_hasMore x lt
        have f := ih x.advance (by omega)
        have l : x.advance.pos.line = x.pos.line := by
          apply advanceSameLine x e
          · intro h; subst c; exact a (by simp only [peekIsLineBreak,e]; rfl)
          · intro h; subst c; exact a (by simp only [peekIsLineBreak,e]; rfl)
        exact ⟨Nat.le_trans (Nat.le_of_lt gt) f.1,f.2.1.trans l,f.2.2⟩

theorem tipFacts (x : IxCursor i) : x.pos.offset ≤ (tip x).pos.offset ∧
    (tip x).pos.line = x.pos.line := by
  have a : x.pos.offset ≤ (blank x).pos.offset := blank_mono _ _
  have b : (blank x).pos.line = x.pos.line := whiteLine _ _
  unfold tip
  split
  · rename_i e
    have c := advanceSameLine (blank x) e (by decide) (by decide)
    have f := bodyFacts (blank x).advance i.utf8ByteSize (by omega)
    exact ⟨Nat.le_trans a (Nat.le_trans (IxCursor.advance_offset_monotonic _) f.1),
      f.2.1.trans (c.trans b)⟩
  · exact ⟨a,b⟩
#print axioms tipFacts

theorem atEof (x : IxCursor i) (e : x.peek? = none) (n : Nat) :
    L4YAML.Scanner.Indexed.skipToContentLoop x n = x := by
  have w : blank x = x := by
    unfold blank L4YAML.Scanner.Indexed.skipWhitespace
    cases i.utf8ByteSize <;> simp [L4YAML.Scanner.Indexed.skipWhitespaceLoop,peekIsWhiteSpace,e]
  unfold blank at w
  cases n <;> simp [L4YAML.Scanner.Indexed.skipToContentLoop,w,e]

theorem lineStep (x : IxCursor i) (n : Nat) :
    L4YAML.Scanner.Indexed.skipToContentLoop x (n+1) =
      if peekIsLineBreak (tip x) then
        L4YAML.Scanner.Indexed.skipToContentLoop (consumeLineBreak (tip x)) n
      else tip x := by
  rw [L4YAML.Scanner.Indexed.skipToContentLoop]
  unfold tip blank
  cases e : (L4YAML.Scanner.Indexed.skipWhitespace x).peek? with
  | none => simp [peekIsLineBreak,e]
  | some c =>
    by_cases h : c = '#'
    · subst c
      have p : (rest (blank x)).peek? = none ∨ peekIsLineBreak (rest (blank x)) = true :=
        (bodyFacts (blank x).advance i.utf8ByteSize (by omega)).2.2
      unfold blank rest at p
      rcases p with p|p
      · simp [isCommentBool,peekIsLineBreak,p,consumeLineBreak,atEof _ p,rest]
      · simp [isCommentBool,p,rest]
    · simp [isCommentBool,peekIsLineBreak,e,h]
#print axioms lineStep

def badHash (x : IxCursor i) : Prop :=
  (blank x).peek? = some '#' ∧ commentStartOkIx (blank x) = false

theorem errStep (x : IxCursor i) (f : Bool) (d : Int) (b : Bool) (m : Nat)
    (ws : skipToContentErrWsIx x f d b = .ok (blank x)) (ok : ¬badHash x) :
    skipToContentErrLoopIx x f d b (m+1) =
      if peekIsLineBreak (tip x) then
        skipToContentErrLoopIx (consumeLineBreak (tip x)) f d true m
      else none := by
  rw [skipToContentErrLoopIx,ws]
  unfold tip
  cases e : (blank x).peek? with
  | none => simp [peekIsLineBreak,e]
  | some c =>
    by_cases h : c = '#'
    · subst c
      have a : commentStartOkIx (blank x) = true := by
        cases p : commentStartOkIx (blank x)
        · exact False.elim (ok ⟨e,p⟩)
        · rfl
      unfold rest
      cases q : (skipCommentText (blank x).advance).peek? <;>
        simp [isCommentBool,e,a,peekIsLineBreak,q]
    · simp [isCommentBool,peekIsLineBreak,e,h]

theorem AtCursor.tipState (h : AtCursor s y (blank x)) (ok : ¬badHash x) :
    AtCursor (skipToContentComment s) y (tip x) := by
  unfold tip
  split
  · rename_i e
    have a : commentStartOkIx (blank x) = true := by
      cases p : commentStartOkIx (blank x)
      · exact False.elim (ok ⟨e,p⟩)
      · rfl
    simpa only [a,↓reduceIte] using h.hash e
  · rename_i e
    unfold skipToContentComment
    rw [(observations h.pos).2.1]
    split
    · contradiction
    · exact h
#print axioms AtCursor.tipState

def nextY (y : ScannerStateIx i) (x : IxCursor i) : ScannerStateIx i :=
  {y with cursor := x, needIndentCheck := true, simpleKeyAllowed := if y.inFlow then y.simpleKeyAllowed else true}

def nextS (s : ScannerState) : ScannerState :=
  if !s.inFlow then {s with simpleKeyAllowed := true} else s

theorem AtCursor.resume (h : AtCursor s {y with needIndentCheck := true} x) :
    Frame (nextS s) (nextY y x) := by
  have fr : Frame s {y with needIndentCheck := true, cursor := x} := h
  have l := fr.nest.live
  have b := l.ready.1
  have q := b.pair
  have f : s.inFlow = y.inFlow := by
    unfold ScannerState.inFlow ScannerStateIx.inFlow
    rw [b.flow]
  unfold nextS nextY
  rw [f]
  cases y.inFlow
  · exact ⟨⟨⟨⟨⟨⟨⟨q.pos.src,q.pos.bound,q.pos.off,q.pos.line,q.pos.col⟩,q.legal,q.tokens⟩,
      b.columns,b.flow,b.dirs⟩,rfl⟩,l.pending,l.line,l.col,l.stack,l.poss,l.saved⟩,
      fr.nest.keys,fr.nest.explicit⟩,fr.check⟩
  · exact fr
#print axioms AtCursor.resume

theorem breakInfo (x : IxCursor i) (h : peekIsLineBreak x = true) :
    (x.peek? = some '\n' ∨ x.peek? = some '\r') ∧
    x.pos.offset < (consumeLineBreak x).pos.offset ∧
    (consumeLineBreak x).pos.line = x.pos.line + 1 := by
  have e : x.peek? = some '\n' ∨ x.peek? = some '\r' := by
    cases p : x.peek? <;>
      simp [peekIsLineBreak,p,isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at h ⊢
    exact h
  refine ⟨e,?_⟩
  have lt : x.pos.offset < i.utf8ByteSize := by
    apply Classical.byContradiction
    intro q
    simp [IxCursor.peek?,q] at e
  have gt := IxCursor.advance_offset_lt_of_hasMore x lt
  have l : x.advance.pos.line = x.pos.line + 1 := by
    rcases e with e|e <;> simp [IxCursor.peek?,lt] at e <;> simp [IxCursor.advance,lt,e]
  have g := Nat.lt_of_lt_of_le gt (IxCursor.advance_offset_monotonic x.advance)
  rcases e with e|e
  · exact (show (x.pos.offset < (consumeLineBreak x).pos.offset ∧
        (consumeLineBreak x).pos.line = x.pos.line + 1) from by
      simp [consumeLineBreak,e,isLineFeedBool,gt,l])
  · cases p : x.peekAt? 1 <;> simp [consumeLineBreak,p,e,isLineFeedBool,isCarriageReturnBool,gt,l]
    all_goals split <;> exact ⟨by first | exact gt | exact g,by first | rfl | exact l⟩
#print axioms breakInfo


def doneY (y : ScannerStateIx i) (x : IxCursor i) : ScannerStateIx i :=
  if x.pos.line != y.cursor.pos.line then nextY y x else {y with cursor := x}

theorem carry (y : ScannerStateIx i) (x z : IxCursor i)
    (lt : y.cursor.pos.line < x.pos.line) (le : x.pos.line ≤ z.pos.line) :
    doneY (nextY y x) z = doneY y z := by
  have q : z.pos.line ≠ y.cursor.pos.line := by omega
  unfold doneY
  simp only [bne_iff_ne]
  split
  · unfold nextY
    simp [ScannerStateIx.inFlow]
  · rfl

def IsHash : ScanError → Prop
  | .unexpectedChar '#' _ _ => True
  | _ => False



theorem prevAux (l : List Char) (c : Char) (r : List Char) (p q : String.Pos.Raw)
    (h : q.byteIdx = p.byteIdx + bytes l + c.utf8Size) :
    (String.Pos.Raw.utf8PrevAux (l ++ c :: r) p q).byteIdx = p.byteIdx + bytes l := by
  induction l generalizing p with
  | nil =>
    have z : bytes [] = 0 := rfl
    have le : q ≤ p + c := by
      change q.byteIdx ≤ (p + c).byteIdx
      rw [String.Pos.Raw.byteIdx_add_char]
      omega
    simp [String.Pos.Raw.utf8PrevAux,le,z]
  | cons a l ih =>
    rw [consB] at h
    have lt : ¬ q ≤ p + a := by
      change ¬ q.byteIdx ≤ (p + a).byteIdx
      rw [String.Pos.Raw.byteIdx_add_char]
      have := c.utf8Size_pos
      omega
    have hh : q.byteIdx = (p + a).byteIdx + bytes l + c.utf8Size := by
      rw [String.Pos.Raw.byteIdx_add_char]; omega
    simp only [List.cons_append,String.Pos.Raw.utf8PrevAux,lt,↓reduceIte,ih _ hh,consB,
      String.Pos.Raw.byteIdx_add_char]
    omega

theorem prevWhite (hx : Legal x) (hw : peekIsWhiteSpace x = true) :
    commentStartOkIx x.advance = true := by
  have lt : x.pos.offset < i.utf8ByteSize := by
    apply Classical.byContradiction
    intro n
    simp [peekIsWhiteSpace,IxCursor.peek?,n] at hw
  have hb := (legal_step hx).1 lt
  obtain ⟨l,r,eq,off⟩ := hx
  have size : i.utf8ByteSize = bytes l + bytes r := by
    have h := congrArg bytes eq
    simpa [bytes,String.ofList_append] using h
  cases r with
  | nil => have z : bytes [] = 0 := rfl; omega
  | cons c r =>
    have read : String.Pos.Raw.get i ⟨x.pos.offset⟩ = c := by
      unfold String.Pos.Raw.get
      rw [eq]
      exact getAux l c r _ _ (by simpa using off)
    have step : x.advance.pos.offset = x.pos.offset + c.utf8Size := by
      simp only [IxCursor.advance,lt,↓reduceDIte,IxCursor.nextOffsetClamped,Nat.min_eq_left hb]
      unfold String.Pos.Raw.next
      simp only [String.Pos.Raw.byteIdx_add_char,read]
    have prev : String.Pos.Raw.prev i ⟨x.advance.pos.offset⟩ = ⟨x.pos.offset⟩ := by
      change String.Pos.Raw.utf8PrevAux i.toList 0 ⟨x.advance.pos.offset⟩ = _
      rw [eq]
      have a := prevAux l c r 0 ⟨x.advance.pos.offset⟩ (by simpa [off] using step)
      cases e : String.Pos.Raw.utf8PrevAux (l ++ c :: r) 0 ⟨x.advance.pos.offset⟩
      rw [e] at a
      simp at a
      simp [off,a]
    have w : isWhiteSpaceBool c = true := by
      simpa [peekIsWhiteSpace,IxCursor.peek?,lt,read] using hw
    have nz : x.advance.pos.offset ≠ 0 := by have := c.utf8Size_pos; omega
    unfold commentStartOkIx prevCharIsWhiteOrBomIx
    generalize e : x.advance.pos.offset = n at *
    cases n
    · contradiction
    · simp [prev,read,w]

theorem whiteOrigin (hx : Legal x) (n : Nat)
    (bad : commentStartOkIx (L4YAML.Scanner.Indexed.skipWhitespaceLoop x n) = false) :
    L4YAML.Scanner.Indexed.skipWhitespaceLoop x n = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [L4YAML.Scanner.Indexed.skipWhitespaceLoop] at bad ⊢
    split
    next h =>
      rw [ite_eq_left h] at bad
      rw [ih (legal_step hx).2 bad,prevWhite hx h] at bad
      contradiction
    · rfl
#print axioms whiteOrigin

theorem breakZero (x : IxCursor i) (h : peekIsLineBreak x = true) :
    (consumeLineBreak x).pos.col = 0 := by
  have a := (breakInfo x h).1
  have lt : x.pos.offset < i.utf8ByteSize := by
    apply Classical.byContradiction
    intro q
    simp [IxCursor.peek?,q] at a
  have z : x.advance.pos.col = 0 := by
    rcases a with e|e <;> simp [IxCursor.peek?,lt] at e <;> simp [IxCursor.advance,lt,e]
  rcases a with e|e
  · simp [consumeLineBreak,e,isLineFeedBool,z]
  · cases p : x.peekAt? 1 <;> simp [consumeLineBreak,p,e,isLineFeedBool,isCarriageReturnBool,z]
    all_goals split <;> first | rfl | exact z

structure HashSeen (y : ScannerStateIx i) (a : Except ScanError ScannerState)
    (d : ScanError) : Prop where
  initial : y.cursor.peek? = some '#' ∧ commentStartOkIx y.cursor = false
  seen : ∃ (u : ScannerState) (x : IxCursor i), a = .ok u ∧ Frame u (doneY y x) ∧
    y.cursor.pos.line ≤ x.pos.line ∧ x.peek? = some '#' ∧
    commentStartOkIx x = false ∧ d = .unexpectedChar '#' x.pos.line x.pos.col

theorem HashSeen.carryBack {a : Except ScanError ScannerState} {d : ScanError}
    (zero : x.pos.col = 0) (h : HashSeen (nextY y x) a d) :
    HashSeen y a d := by
  have no := h.initial.2
  change commentStartOkIx x = false at no
  simp [commentStartOkIx,zero] at no

theorem unchangedHash (h : AtCursor s y x) (e : x.peek? = some '#')
    (q : commentStartOkIx x = false) : skipToContentComment s = s := by
  unfold skipToContentComment
  rw [(observations h.pos).2.1,e]
  change (if beforeHash s then _ else _) = _
  rw [beforeHash_eq h.pos,q]
  rfl

theorem tabOnly {f : Bool} {d : Int} {b : Bool} {e : ScanError}
    (h : skipToContentErrWsIx x f d b = .error e) : ¬IsHash e := by
  unfold skipToContentErrWsIx at h
  repeat' split at h
  all_goals first | contradiction | (cases h; exact id)

def Verdict (y : ScannerStateIx i) (a : Except ScanError ScannerState)
    (e : Option ScanError) (z : IxCursor i) : Prop :=
  match e with
  | some d => HashSeen y a d ∨ (a = .error d ∧ ¬ IsHash d)
  | none => ∃ u, a = .ok u ∧ Frame u (doneY y z) ∧ y.cursor.pos.line ≤ z.pos.line

theorem Verdict.lift {a : Except ScanError ScannerState} {e : Option ScanError}
    {z : IxCursor i} (lt : y.cursor.pos.line < x.pos.line)
    (zero : x.pos.col = 0) (h : Verdict (nextY y x) a e z) : Verdict y a e z := by
  cases e with
  | some d => exact Or.imp_left (HashSeen.carryBack zero) h
  | none =>
    obtain ⟨u,l,r,le⟩ := h
    change x.pos.line ≤ z.pos.line at le
    rw [carry y x z lt le] at r
    exact ⟨u,l,r,by omega⟩


theorem Frame.rows (h : Frame s y) (n m : Nat)
    (hn : i.utf8ByteSize - y.cursor.pos.offset < n)
    (hm : i.utf8ByteSize - y.cursor.pos.offset < m) :
    Verdict y (L4YAML.Scanner.skipToContentLoop s n)
      (skipToContentErrLoopIx y.cursor y.inFlow y.currentIndent y.needIndentCheck m)
      (L4YAML.Scanner.Indexed.skipToContentLoop y.cursor m) := by
  induction n generalizing s y m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have p : AtCursor s y y.cursor := h
      have ws := p.ws
      rw [L4YAML.Scanner.skipToContentLoop,lineStep]
      cases l : skipToContentWs s <;>
        cases r : skipToContentErrWsIx y.cursor y.inFlow y.currentIndent y.needIndentCheck <;>
        simp only [l,r,Outcome] at ws
      case error.error e f =>
        subst f
        rw [skipToContentErrLoopIx,r]
        exact Or.inr ⟨rfl,tabOnly r⟩
      case ok.ok u z =>
        have a := checkedCursor _ _ _ _ _ r
        subst z
        by_cases bad : badHash y.cursor
        · obtain ⟨e,q⟩ := bad
          rw [skipToContentErrLoopIx,r]
          unfold blank at e q
          simp only [e,isCommentBool,BEq.rfl,↓reduceIte,q,Bool.false_eq_true]
          left
          have ll : (blank y.cursor).pos.line = y.cursor.pos.line := whiteLine _ _
          have p : Frame u (doneY y (blank y.cursor)) := by
            unfold doneY
            simp only [ll,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
            exact ws
          have origin : blank y.cursor = y.cursor :=
            whiteOrigin h.nest.live.ready.1.pair.legal _ q
          have initial : y.cursor.peek? = some '#' ∧ commentStartOkIx y.cursor = false := by
            change (blank y.cursor).peek? = some '#' at e
            change commentStartOkIx (blank y.cursor) = false at q
            rw [origin] at e q
            exact ⟨e,q⟩
          refine ⟨initial,⟨u,blank y.cursor,?_,p,Nat.le_of_eq ll.symm,e,q,rfl⟩⟩
          simp only [unchangedHash ws e q,(observations ws.pos).2.1,e]
          rfl
        have st := AtCursor.tipState (x := y.cursor) ws bad
        have pe := (observations st.pos).2.1
        rw [errStep _ _ _ _ _ r bad]
        have facts := tipFacts y.cursor
        have endRow : Verdict y (.ok (skipToContentComment u)) none (tip y.cursor) := by
          refine ⟨_,rfl,?_,Nat.le_of_eq facts.2.symm⟩
          unfold doneY
          simp only [facts.2,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
          exact st
        dsimp only
        rw [pe]
        cases t : (tip y.cursor).peek? with
        | none =>
          have no : peekIsLineBreak (tip y.cursor) = false := by simp [peekIsLineBreak,t]
          simp only [no,Bool.false_eq_true,↓reduceIte]
          exact endRow
        | some c =>
          have same : peekIsLineBreak (tip y.cursor) = isLineBreakBool c := by
            simp [peekIsLineBreak,t]
          rw [same]
          cases q : isLineBreakBool c with
          | false =>
            simp only [q,Bool.false_eq_true,↓reduceIte]
            exact endRow
          | true =>
            have br := breakInfo _ (same.trans q)
            have ns := AtCursor.resume (y := y) (st.newline br.1)
            have bound := (consumeLineBreak (tip y.cursor)).posBound
            have recCase := ih ns m (by change i.utf8ByteSize - (consumeLineBreak (tip y.cursor)).pos.offset < n; omega)
              (by change i.utf8ByteSize - (consumeLineBreak (tip y.cursor)).pos.offset < m; omega)
            have lift := Verdict.lift (y := y) (x := consumeLineBreak (tip y.cursor)) (by omega) (breakZero _ (same.trans q)) recCase
            unfold nextS at lift
            simp only [q,↓reduceIte]
            split at lift <;> rename_i cnd <;> simp only [cnd,↓reduceIte] <;> exact lift
#print axioms Frame.rows

def HashReported (s : ScannerState) (y : ScannerStateIx i) :=
  ∃ e, skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck = some e ∧ HashSeen y (L4YAML.Scanner.skipToContent s) e

theorem Frame.skip (h : Frame s y) : HashReported s y ∨ SkipNested s y := by
  have b := h.nest.live.ready.1.pair.pos
  have v : Verdict y (L4YAML.Scanner.skipToContent s)
      (skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck)
      (L4YAML.Scanner.Indexed.skipToContent y.cursor) :=
    h.rows _ _ (by rw [b.off,b.bound]; omega) (by omega)
  unfold SkipNested skipR
  cases r : skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck with
  | none =>
    rw [r] at v
    obtain ⟨u,l,a,_⟩ := v
    rw [l]
    right
    exact ⟨a.nest,a.check⟩
  | some e =>
    rw [r] at v
    rcases v with a|a
    · exact Or.inl ⟨e,r,a⟩
    · obtain ⟨a,q⟩ := a
      rw [a]
      right
      change e = skipErrorIx y e
      unfold skipErrorIx
      split
      · exact False.elim (q True.intro)
      · rfl
#print axioms Frame.skip
theorem from_rows
    (keep : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Frame t z →
      ∀ u v, scanNextToken t = .ok (some u) → scanNextTokenIx z = .ok (some v) → Frame u v)
    (skip : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Frame t z →
      HashReported t z → EarlyError t z)
    (op : ∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Frame t z →
      ∀ u v c, scanNextToken_preprocess t = .ok (some (u,c)) →
      scanNextTokenIx_preprocess z = .ok (some (v,c)) → Nested u v → Active t u v c)
    (input : String) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) := by
  have inv : ∀ {j : String} {t} {z : ScannerStateIx j}, Reach j t z → Frame t z := by
    intro j t z hr
    induction hr with
    | start => exact Frame.beginScan _
    | next h l r ih => exact keep _ _ _ h ih _ _ l r
  apply from_nested _ (fun j t z hr _ => op j t z hr (inv hr))
  intro j t z hr _
  exact (inv hr).skip.imp_left (skip j t z hr (inv hr))
#print axioms from_rows


def prefixPair (j : String) : Nat → Option (ScannerState × ScannerStateIx j)
  | 0 => some (initL j,initR j)
  | n+1 => do
    let (s,y) ← prefixPair j n
    match scanNextToken s,scanNextTokenIx y with
    | .ok (some t),.ok (some z) => some (t,z)
    | _,_ => none

theorem prefixReach (j : String) (n : Nat) :
    ∀ t z, prefixPair j n = some (t,z) → Reach j t z := by
  induction n with
  | zero =>
    intro t z h
    simp [prefixPair] at h
    obtain ⟨rfl,rfl⟩ := h
    exact .start
  | succ n ih =>
    intro t z h
    rw [prefixPair] at h
    cases e : prefixPair j n with
    | none => simp [e] at h
    | some p =>
      obtain ⟨s,y⟩ := p
      simp only [e,bind,Option.bind] at h
      split at h
      · rename_i u v l r
        have eq := Option.some.inj h
        cases eq
        exact .next (ih _ _ e) l r
      · contradiction

def flagGap (j : String) (n : Nat) : Bool :=
  match prefixPair j n with
  | none => false
  | some (t,z) => t.needIndentCheck != z.needIndentCheck

def positionGap (j : String) (n : Nat) : Bool :=
  match prefixPair j n with
  | none => false
  | some (t,z) => t.offset != z.cursor.pos.offset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem flagWitness : flagGap "\t[\n  a: 1" 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem positionWitness : positionGap "|\n   \uFEFF#" 1 = true := by decide +kernel

theorem frameImpossible :
    ¬ (∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Frame t z) := by
  intro h
  have v := flagWitness
  unfold flagGap at v
  cases e : prefixPair "\t[\n  a: 1" 2 with
  | none => simp [e] at v
  | some p =>
    obtain ⟨t,z⟩ := p
    have a := h _ _ _ (prefixReach _ _ _ _ e)
    simp [e,a.check] at v

theorem boundaryImpossible :
    ¬ (∀ (j : String) t (z : ScannerStateIx j), Reach j t z → Boundary t z) := by
  intro h
  have v := positionWitness
  unfold positionGap at v
  cases e : prefixPair "|\n   \uFEFF#" 1 with
  | none => simp [e] at v
  | some p =>
    obtain ⟨t,z⟩ := p
    have a := h _ _ _ (prefixReach _ _ _ _ e)
    simp [e,a.pair.pos.off] at v

#print axioms frameImpossible
#print axioms boundaryImpossible

/-- Observe the scanner at termination. A state which can still emit must step first. -/
def StopsL (s : ScannerState) := ∀ t, scanNextToken s ≠ .ok (some t)
def StopsR (y : ScannerStateIx i) := ∀ z, scanNextTokenIx y ≠ .ok (some z)

def Related (s : ScannerState) (y : ScannerStateIx i) (n m : Nat) :=
  scanLoop s n = project (scanLoopIx y m)

theorem stopL (h : StopsL s) (n : Nat) : scanLoop s (n+1) = scanLoop s 1 := by
  conv => lhs; rw [scanLoop]
  conv => rhs; rw [scanLoop]
  cases e : scanNextToken s with
  | error => rfl
  | ok v =>
    cases v with
    | none => rfl
    | some t => exact False.elim (h t e)

theorem stopR (h : StopsR y) (n : Nat) : scanLoopIx y (n+1) = scanLoopIx y 1 := by
  conv => lhs; rw [scanLoopIx]
  conv => rhs; rw [scanLoopIx]
  cases e : scanNextTokenIx y with
  | error => rfl
  | ok v =>
    cases v with
    | none => rfl
    | some t => exact False.elim (h t e)

abbrev Rel (i : String) := ScannerState → ScannerStateIx i → Nat → Nat → Prop

inductive Progress (R : Rel i) (s : ScannerState) (y : ScannerStateIx i) : Nat → Nat → Prop where
  | stop {n m : Nat} (l : n = 0 ∨ StopsL s) (r : m = 0 ∨ StopsR y)
      (out : Related s y (min n 1) (min m 1)) : Progress R s y n m
  | left {n m : Nat} {t : ScannerState}
      (l : scanNextToken s = .ok (some t)) (h : R t y n m) : Progress R s y (n+1) m
  | right {n m : Nat} {z : ScannerStateIx i}
      (r : scanNextTokenIx y = .ok (some z)) (h : R s z n m) : Progress R s y n (m+1)
  | both {n m : Nat} {t : ScannerState} {z : ScannerStateIx i}
      (l : scanNextToken s = .ok (some t)) (r : scanNextTokenIx y = .ok (some z))
      (h : R t z n m) : Progress R s y (n+1) (m+1)

theorem progress_sound (R : Rel i)
    (step : ∀ u v n m, R u v n m → Progress R u v n m)
    (n m : Nat) (h : R s y n m) : Related s y n m := by
  induction n generalizing s y m with
  | zero =>
    induction m generalizing y with
    | zero => cases step _ _ _ _ h with | stop _ _ eq => exact eq
    | succ m ih =>
      cases step _ _ _ _ h with
      | stop _ r eq =>
        unfold Related
        rw [stopR (r.resolve_left (by omega))]
        simpa [Related] using eq
      | right r h =>
        unfold Related
        rw [scanLoopIx,r]
        exact ih h
  | succ n ih =>
    induction m generalizing y with
    | zero =>
      cases step _ _ _ _ h with
      | stop l _ eq =>
        unfold Related
        rw [stopL (l.resolve_left (by omega))]
        simpa [Related] using eq
      | left l h =>
        unfold Related
        rw [scanLoop,l]
        exact ih _ h
    | succ m jh =>
      cases step _ _ _ _ h with
      | stop l r eq =>
        unfold Related
        rw [stopL (l.resolve_left (by omega)),stopR (r.resolve_left (by omega))]
        simpa [Related] using eq
      | left l h =>
        unfold Related
        rw [scanLoop,l]
        exact ih _ h
      | right r h =>
        unfold Related
        rw [scanLoopIx,r]
        exact jh h
      | both l r h =>
        unfold Related
        rw [scanLoop,scanLoopIx,l,r]
        exact ih _ h
#print axioms progress_sound

theorem progress_complete (n m : Nat) (h : Related s y n m) :
    Progress Related s y n m := by
  by_cases a : n = 0 ∨ StopsL s
  · by_cases b : m = 0 ∨ StopsR y
    · apply Progress.stop a b
      unfold Related at h ⊢
      have l : scanLoop s n = scanLoop s (min n 1) := by
        cases n with
        | zero => rfl
        | succ n => rw [Nat.min_eq_right (by omega)]; exact stopL (a.resolve_left (by omega)) n
      have r : scanLoopIx y m = scanLoopIx y (min m 1) := by
        cases m with
        | zero => rfl
        | succ m => rw [Nat.min_eq_right (by omega)]; exact stopR (b.resolve_left (by omega)) m
      rw [← l,← r]
      exact h
    · cases m with
      | zero => exact False.elim (b (.inl rfl))
      | succ m =>
        have g : ∃ z, scanNextTokenIx y = .ok (some z) := by
          apply Classical.byContradiction
          intro bad
          exact b (.inr fun z r => bad ⟨z,r⟩)
        obtain ⟨z,r⟩ := g
        unfold Related at h
        rw [scanLoopIx,r] at h
        exact .right r h
  · cases n with
    | zero => exact False.elim (a (.inl rfl))
    | succ n =>
      have g : ∃ t, scanNextToken s = .ok (some t) := by
        apply Classical.byContradiction
        intro bad
        exact a (.inr fun t r => bad ⟨t,r⟩)
      obtain ⟨t,l⟩ := g
      unfold Related at h
      rw [scanLoop,l] at h
      exact .left l h

theorem progress_iff (n m : Nat) :
    Related s y n m ↔ ∃ R : Rel i, R s y n m ∧
      ∀ a b k j, R a b k j → Progress R a b k j := by
  constructor
  · exact fun h => ⟨Related,h,fun _ _ _ _ => progress_complete _ _⟩
  · rintro ⟨R,h,k⟩
    exact progress_sound R k n m h
#print axioms progress_iff

theorem from_progress (input : String) (R : Rel input)
    (start : R (initL input) (initR input) ((input.utf8ByteSize+1)*4) ((input.utf8ByteSize+1)*4))
    (step : ∀ a b k j, R a b k j → Progress R a b k j) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) := by
  have raw : scan input = project (scanIx input) := progress_sound R step _ _ start
  exact ⟨raw,filtered input raw⟩
#print axioms from_progress


def withFlag (y : ScannerStateIx i) (b : Bool) := { y with needIndentCheck := b }

theorem Nested.withFlagR (h : Nested s y) (b : Bool) : Nested s (withFlag y b) := by
  have l := h.live
  have a := l.ready.1
  have q := a.pair
  exact ⟨⟨⟨⟨⟨⟨q.pos.src,q.pos.bound,q.pos.off,q.pos.line,q.pos.col⟩,
      q.legal,q.tokens⟩,a.columns,a.flow,a.dirs⟩,l.ready.2⟩,l.pending,l.line,l.col,l.stack,
      l.poss,l.saved⟩,h.keys,h.explicit⟩

def Checked (y : ScannerStateIx i) (b : Bool) :=
  skipToContentErrWsIx y.cursor y.inFlow y.currentIndent b

def Loose (s : ScannerState) (y : ScannerStateIx i) :=
  Nested s y ∧ (s.needIndentCheck = y.needIndentCheck ∨
    (y.inFlow = true ∧ Checked y s.needIndentCheck = Checked y y.needIndentCheck))

theorem flagIrrelevant (y : ScannerStateIx i) (f : y.inFlow = true)
    (room : y.currentIndent < ((L4YAML.Scanner.Indexed.skipSpaces y.cursor).1.pos.col : Int))
    (a b : Bool) : Checked y a = Checked y b := by
  have n : ¬ ((L4YAML.Scanner.Indexed.skipSpaces y.cursor).1.pos.col : Int) ≤ y.currentIndent := by omega
  cases a <;> cases b <;> simp [Checked,skipToContentErrWsIx,f,n]
#print axioms flagIrrelevant

theorem sameError (y : ScannerStateIx i) (a b : Bool) (h : Checked y a = Checked y b) :
    skipToContentErrIx y.cursor y.inFlow y.currentIndent a =
    skipToContentErrIx y.cursor y.inFlow y.currentIndent b := by
  unfold Checked at h
  unfold skipToContentErrIx
  rw [skipToContentErrLoopIx,skipToContentErrLoopIx,h]

theorem samePost (b : Bool) (u : ScannerState)
    (h : Nested u (withFlag y b).skipToContentS) :
    Nested u y.skipToContentS := by
  unfold withFlag ScannerStateIx.skipToContentS at h
  unfold ScannerStateIx.skipToContentS
  dsimp only at h ⊢
  split
  · rename_i a
    simp only [a,↓reduceIte] at h
    exact h
  · rename_i a
    simp only [a] at h
    exact h.withFlagR y.needIndentCheck

theorem Loose.pre (h : Loose s y) :
    HashReported s (withFlag y s.needIndentCheck) ∨
    Outcome (Opt NextNested) (scanNextToken_preprocess s) (scanNextTokenIx_preprocess y) := by
  have frame : Frame s (withFlag y s.needIndentCheck) := ⟨h.1.withFlagR _,rfl⟩
  rcases frame.skip with bad|good
  · exact Or.inl bad
  right
  rcases h.2 with eq|⟨fl,obs⟩
  · rw [eq] at good
    exact preprocessNested good
  have p := sameError y _ _ obs
  unfold SkipNested skipR at good
  change Outcome _ _ (match skipToContentErrIx y.cursor y.inFlow y.currentIndent s.needIndentCheck with
    | some e => .error (skipErrorIx (withFlag y s.needIndentCheck) e)
    | none => .ok (withFlag y s.needIndentCheck).skipToContentS) at good
  rw [p] at good
  unfold scanNextToken_preprocess scanNextTokenIx_preprocess
  cases l : skipToContent s <;>
    cases r : skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck <;>
    simp only [l,r,Outcome] at good
  case error.some => exact good
  case ok.none u =>
    have a := samePost _ _ good.1
    have b := a.live.ready.1
    have more : u.hasMore = y.skipToContentS.hasMore := by
      simp only [ScannerState.hasMore,ScannerStateIx.hasMore,IxCursor.hasMore,
        b.pair.pos.off,b.pair.pos.bound]
    simp only [bind,Except.bind,pure,Except.pure,more]
    split
    · exact True.intro
    · have yf : y.skipToContentS.inFlow = true := by
        unfold ScannerStateIx.skipToContentS
        dsimp only
        split <;> exact fl
      have uf : u.inFlow = true := by
        unfold ScannerState.inFlow
        rw [b.flow]
        exact yf
      have adj : Nested (adjustL u) (adjustR y.skipToContentS) := by
        simpa [adjustL,adjustR,uf,yf] using a
      rw [← (indent_eq b.columns).2]
      exact adj.after _
#print axioms Loose.pre


theorem matchedFailure {n m : Nat} (h : EarlyError s y) :
    Related s y (n+1) (m+1) := by
  obtain ⟨e,l,r⟩ := h
  unfold Related
  rw [scanLoop,scanLoopIx,l,r]
  rfl

def Ahead (s : ScannerState) (y : ScannerStateIx i) :=
  ∃ t e, scanNextToken s = .ok (some t) ∧ scanNextToken t = .error e ∧
    scanNextTokenIx y = .error e

theorem matchedDelay {n m : Nat} (h : Ahead s y) :
    Related s y (n+2) (m+1) := by
  obtain ⟨t,e,l,a,r⟩ := h
  unfold Related
  rw [scanLoop,scanLoopIx,l,r]
  change scanLoop t (n+1) = .error e
  rw [scanLoop,a]
#print axioms matchedDelay

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem witnessDelay :
    (match prefixPair "[a# \n---" 1 with
    | some (t,z) =>
      match scanNextToken t, scanNextTokenIx z with
      | .ok (some u), .error (.documentMarkerInFlow 1) =>
        match scanNextToken u with
        | .error (.documentMarkerInFlow 1) => true
        | _ => false
      | _,_ => false
    | _ => false) = true := by decide +kernel


def FinalPair (s : ScannerState) (y : ScannerStateIx i) :=
  Boundary s y ∧ scanNextToken s = .ok none ∧ scanNextTokenIx y = .ok none

theorem FinalPair.agree (a : FinalPair s y) (n : Nat) : Related s y n n := by
  obtain ⟨b,l,r⟩ := a
  unfold Related
  cases n with
  | zero =>
    rw [scanLoop, scanLoopIx, b.pair.pos.line,b.pair.pos.col]
    rfl
  | succ n =>
    have dg := diagnostics b.pair b.columns (by
      simp only [ScannerState.inFlow,ScannerStateIx.inFlow,b.flow])
    rw [scanLoop,scanLoopIx,l,r]
    simp only [b.flow,b.dirs,dg.1,dg.2,finish b.pair b.columns,b.pair.pos.line]
    split
    · rfl
    split
    · rfl
    cases scanLoopIx_checkDanglingNode y <;> try rfl
    cases scanLoopIx_checkFlowValueIndent y <;> rfl

def LiveOrDone (n : Nat) (s : ScannerState) (y : ScannerStateIx i) :=
  Loose s y ∨ FinalPair s y ∨ (0 < n ∧ EarlyError s y)

def ObservedStep (n : Nat) (s : ScannerState) (y : ScannerStateIx i) :=
  EarlyError s y ∨ FinalPair s y ∨ (0 < n ∧ Ahead s y) ∨
  ∃ (t : ScannerState) (z : ScannerStateIx i), scanNextToken s = .ok (some t) ∧
    scanNextTokenIx y = .ok (some z) ∧ LiveOrDone n t z

inductive AtFuel (i : String) : Nat → ScannerState → ScannerStateIx i → Prop where
  | start : AtFuel i ((i.utf8ByteSize+1)*4) (initL i) (initR i)
  | next {n s y t z} : AtFuel i (n+1) s y → scanNextToken s = .ok (some t) →
      scanNextTokenIx y = .ok (some z) → AtFuel i n t z

theorem observed (step : ∀ n t (z : ScannerStateIx i), AtFuel i (n+1) t z →
    Loose t z → ObservedStep n t z)
    (n : Nat) (hr : AtFuel i n s y) (h : LiveOrDone n s y) :
    Related s y n n := by
  induction n generalizing s y with
  | zero =>
    rcases h with h|a|⟨a,_⟩
    · have p := h.1.live.ready.1.pair.pos
      unfold Related
      rw [scanLoop,scanLoopIx,p.line,p.col]
      rfl
    · exact a.agree _
    · omega
  | succ n ih =>
    rcases h with h|a|⟨_,a⟩
    · rcases step n s y hr h with a|a|⟨p,a⟩|⟨t,z,l,r,b⟩
      · exact matchedFailure a
      · exact a.agree _
      · cases n with
        | zero => omega
        | succ n => exact matchedDelay a
      · unfold Related
        rw [scanLoop,scanLoopIx,l,r]
        exact ih (.next hr l r) b
    · exact a.agree _
    · exact matchedFailure a
#print axioms observed

theorem from_observed (i : String)
    (step : ∀ n t (z : ScannerStateIx i), AtFuel i (n+1) t z →
      Loose t z → ObservedStep n t z) :
    scan i = project (scanIx i) ∧ scanFiltered i = project (scanFilteredIx i) := by
  have a := Frame.beginScan i
  have h : LiveOrDone ((i.utf8ByteSize+1)*4) (initL i) (initR i) :=
    .inl ⟨a.nest,.inl a.check⟩
  have raw : scan i = project (scanIx i) := observed step _ .start h
  exact ⟨raw,filtered i raw⟩
#print axioms from_observed


def retimeL (s : ScannerState) (a : Nat) : ScannerState :=
  {s with simpleKey := {s.simpleKey with endLine := a}}
def retimeR (y : ScannerStateIx i) (b : Nat) : ScannerStateIx i :=
  {y with simpleKey := {y.simpleKey with endLine := b}}

theorem Nested.retime (h : Nested s y) (a b : Nat) :
    Nested (retimeL s a) (retimeR y b) := by
  have l := h.live
  have r := l.ready.1
  have p := r.pair
  exact ⟨⟨⟨⟨⟨⟨p.pos.src,p.pos.bound,p.pos.off,p.pos.line,p.pos.col⟩,p.legal,p.tokens⟩,
    r.columns,r.flow,r.dirs⟩,l.ready.2⟩,l.pending,l.line,l.col,l.stack,l.poss,l.saved⟩,
    h.keys,h.explicit⟩

theorem arbitraryEndLines (h : Nested s y) (a b : Nat) (moves : List KeyMove) (c : Char) :
    Outcome (Opt Nested)
      (scanNextToken_dispatchFlowIndicators (moves.foldl leftMove (retimeL s a)) c)
      (scanNextTokenIx_dispatchFlowIndicators (moves.foldl rightMove (retimeR y b)) c) :=
  ((h.retime a b).run moves).flowDispatch c
#print axioms arbitraryEndLines


def Landed (n : Nat) (s : ScannerState) (y : ScannerStateIx i) :=
  ∀ (u : ScannerState) (v : ScannerStateIx i) (c : Char),
    scanNextToken_preprocess s = .ok (some (u,c)) →
    scanNextTokenIx_preprocess y = .ok (some (v,c)) →
    Nested u v →
    scanNextToken_checkDanglingNode s u = .ok () →
    scanNextToken_checkFlowValueIndent s u = .ok () → ObservedStep n s y

theorem Loose.reduce (n : Nat) (h : Loose s y)
    (hash : HashReported s (withFlag y s.needIndentCheck) → EarlyError s y)
    (land : Landed n s y) : ObservedStep n s y := by
  rcases h.pre with bad|pre
  · exact .inl (hash bad)
  have b := h.1.live.ready.1
  cases l : scanNextToken_preprocess s <;> cases r : scanNextTokenIx_preprocess y <;>
    simp only [l,r,Outcome] at pre
  case error.error e f =>
    subst f
    left
    exact ⟨e,by unfold scanNextToken; rw [l]; rfl,
      by unfold scanNextTokenIx; rw [r]; rfl⟩
  case ok.ok a d =>
    cases a <;> cases d <;> simp only [Opt] at pre
    case none.none =>
      exact .inr (.inl ⟨b,by unfold scanNextToken; rw [l]; rfl,
        by unfold scanNextTokenIx; rw [r]; rfl⟩)
    case some.some a d =>
      obtain ⟨u,c⟩ := a
      obtain ⟨v,k⟩ := d
      change c = k ∧ Nested u v at pre
      obtain ⟨rfl,hp⟩ := pre
      obtain ⟨hd,hf⟩ := landing b u v hp.live.ready.2
      cases e : scanNextToken_checkDanglingNode s u with
      | error err =>
        left
        refine ⟨err,?_,?_⟩
        · simp only [scanNextToken,l,e,bind,Except.bind]
        · simp only [scanNextTokenIx,r,← hd,e,bind,Except.bind]
      | ok a =>
        cases a
        cases f : scanNextToken_checkFlowValueIndent s u with
        | error err =>
          left
          refine ⟨err,?_,?_⟩
          · simp only [scanNextToken,l,e,f,bind,Except.bind]
          · simp only [scanNextTokenIx,r,← hd,← hf,e,f,bind,Except.bind]
        | ok a =>
          cases a
          exact land u v c l r hp e f
#print axioms Loose.reduce

theorem from_landed (i : String)
    (hash : ∀ n t (z : ScannerStateIx i), AtFuel i (n+1) t z → Loose t z →
      HashReported t (withFlag z t.needIndentCheck) → EarlyError t z)
    (land : ∀ n t (z : ScannerStateIx i), AtFuel i (n+1) t z → Loose t z → Landed n t z) :
    scan i = project (scanIx i) ∧ scanFiltered i = project (scanFilteredIx i) :=
  from_observed i fun n t z hr h => h.reduce n (hash n t z hr h) (land n t z hr h)
#print axioms from_landed


def reserve (s : ScannerState) := closeStaleExplicitKey (saveSimpleKey s)

structure HashFields (s t : ScannerState) : Prop where
  peek : t.peek? = s.peek?
  col : t.col = s.col
  line : t.line = s.line
  flow : t.inFlow = s.inFlow
  floor : t.currentIndent = s.currentIndent
  dirs : t.directivesPresent = s.directivesPresent
  keys : t.simpleKeyAllowed = s.simpleKeyAllowed
  val : lastRealTokenVal? t.tokens = lastRealTokenVal? (saveSimpleKey s).tokens

theorem hashFields (s : ScannerState) : HashFields s (reserve s) := by
  have stale (a : ScannerState) :
      HashFields s a → HashFields s (closeStaleExplicitKey a) := by
    intro h
    unfold closeStaleExplicitKey
    split
    · exact h
    split
    · split
      · exact ⟨h.peek,h.col,h.line,h.flow,h.floor,h.dirs,h.keys,h.val⟩
      · exact h
    · exact h
  apply stale
  constructor
  all_goals try rfl
  all_goals unfold saveSimpleKey <;> repeat' split
  all_goals rfl

theorem hashPre {u : ScannerState} (h : L4YAML.Scanner.skipToContent s = .ok u) (p : u.peek? = some '#')
    (a : u.inFlow = true ∨ u.needIndentCheck = false) :
    scanNextToken_preprocess s = .ok (some (reserve u,'#')) := by
  have more : u.hasMore = true := by
    unfold ScannerState.peek? at p
    split at p
    · simp [ScannerState.hasMore, *]
    · contradiction
  have adj : adjustL u = u := by
    rcases a with f|f <;> simp [adjustL,f]
  unfold scanNextToken_preprocess
  simp only [h,bind,Except.bind,more,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  change afterL (adjustL u) u.indents.size = _
  rw [adj]
  have k := (hashFields u).peek.trans p
  unfold reserve at k
  simp [afterL,k,reserve]

theorem Nested.marked (h : Nested s y) : Nested (markL s) (markR y) := by
  refine ⟨h.live.marked,?_,?_⟩
  all_goals
    unfold markL markR
    split <;> split <;> first | exact h.keys | exact h.explicit

def HashContext (u : ScannerState) :=
  u.directivesPresent = false ∧
  (if u.inFlow then
    u.currentIndent < (u.col : Int) ∧
    lastRealTokenVal? (saveSimpleKey u).tokens = lastRealTokenVal? u.tokens
  else u.needIndentCheck = false ∧ u.simpleKeyAllowed = false)

theorem hashClose (h : Loose s y)
    (safe : ∀ u, L4YAML.Scanner.skipToContent s = .ok u → u.peek? = some '#' →
      beforeHash u = false → HashContext u)
    (bad : HashReported s (withFlag y s.needIndentCheck)) : EarlyError s y := by
  obtain ⟨e,err,hh⟩ := bad
  obtain ⟨u,x,ok,frame,_,peek,q,rfl⟩ := hh.seen
  have b := frame.nest.live.ready.1
  have pos : Same u x := by
    unfold doneY at b
    split at b <;> exact ⟨b.pair.pos.src,b.pair.pos.bound,b.pair.pos.off,b.pair.pos.line,b.pair.pos.col⟩
  have p := (observations pos).2.1.trans peek
  have neg := (beforeHash_eq pos).trans q
  have nz : u.col ≠ 0 := by
    intro z
    simp [beforeHash,z] at neg
  obtain ⟨dirs,ctx⟩ := safe u ok p neg
  have fl : u.inFlow = y.inFlow := by
    unfold doneY at b
    split at b <;> exact congrArg (fun n : Nat => decide (n > 0)) b.flow
  have f : s.inFlow = u.inFlow := by
    rw [fl]
    exact congrArg (fun n : Nat => decide (n > 0)) h.1.live.ready.1.flow
  have ts : u.tokens = y.tokens.tokens.map eraseToken := by
    unfold doneY at b
    split at b <;> exact b.pair.tokens
  have r := hashFields u
  have err' : skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck =
      some (.unexpectedChar '#' x.pos.line x.pos.col) := by
    rcases h.2 with eq|⟨_,obs⟩
    · rw [eq] at err
      exact err
    · rw [← sameError y _ _ obs]
      exact err

  have z := frame.nest.save.stale.marked.live.ready.1
  let v := markR (closeStaleExplicitKeyIx (saveSimpleKeyIx (doneY (withFlag y s.needIndentCheck) x)))
  change Boundary (markL (reserve u)) v at z
  have line : v.cursor.pos.line = x.pos.line := by
    rw [← z.pair.pos.line,← pos.line]
    unfold markL
    split <;> exact r.line
  have col : v.cursor.pos.col = x.pos.col := by
    rw [← z.pair.pos.col,← pos.col]
    unfold markL
    split <;> exact r.col
  have flow : v.inFlow = y.inFlow := by
    rw [← fl]
    unfold ScannerStateIx.inFlow
    rw [← z.flow]
    change (markL (reserve u)).inFlow = u.inFlow
    unfold markL
    split <;> exact r.flow
  have tokens : lastRealTokenValIx? v.tokens = lastRealTokenVal? (saveSimpleKey u).tokens := by
    rw [← lastVal,← z.pair.tokens]
    unfold markL
    split <;> exact r.val
  apply hashStep
  refine ⟨reserve u,v,hashPre ok p ?_,?_,z,?_,?_,?_,?_,?_⟩
  · cases a : u.inFlow <;> simp [a] at ctx ⊢
    exact ctx.1
  · unfold scanNextTokenIx_preprocess
    rw [err']
    simp only [skipErrorIx,flow,line,col,tokens]
    cases a : u.inFlow <;> simp [a] at ctx
    · simp [← fl,a]
    · rw [ctx.2,ts,lastVal]
  · cases a : u.inFlow <;> simp [a] at ctx
    · simp [scanNextToken_checkDanglingNode,r.keys,ctx.2]
    · simp [scanNextToken_checkDanglingNode,danglingNodePos?,f,a]
  · cases a : u.inFlow <;> simp [a] at ctx
    · simp [scanNextToken_checkFlowValueIndent,r.keys,ctx.2]
    · simp [scanNextToken_checkFlowValueIndent,underIndentedFlowValuePos?,f,a]
  · cases a : u.inFlow <;> simp [a] at ctx
    · simp [scanNextToken_dispatchStructural,r.flow,a,r.col,nz,pure,Except.pure]
    · have lt : ¬ (u.col : Int) ≤ u.currentIndent := by omega
      simp [scanNextToken_dispatchStructural,r.flow,a,r.floor,r.col,lt,nz,pure,Except.pure]
  · simp [scanNextToken_checkNoPendingDirectives,r.dirs,dirs]
  · cases a : u.inFlow <;> simp [a] at ctx
    · simp [scanNextToken_checkBareDocument,r.keys,ctx.2]
    · simp [scanNextToken_checkBareDocument,r.flow,a]
#print axioms hashClose

theorem spacesColumns (x : IxCursor i) (n : Nat) :
    x.pos.col ≤ (L4YAML.Scanner.Indexed.skipSpacesLoop x n).1.pos.col := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [L4YAML.Scanner.Indexed.skipSpacesLoop]
    split
    next p =>
      have lt : x.pos.offset < i.utf8ByteSize := by
        apply Classical.byContradiction
        intro a
        simp [peekIsIndentChar,IxCursor.peek?,a] at p
      have e : String.Pos.Raw.get i ⟨x.pos.offset⟩ = ' ' := by
        simpa [peekIsIndentChar,IxCursor.peek?,lt,isIndentCharBool,isSpaceBool] using p
      apply Nat.le_trans _ (ih x.advance)
      simp [IxCursor.advance,lt,e]
    · exact Nat.le_refl _

theorem withRoom (h : Nested s y) (fl : y.inFlow = true)
    (room : y.currentIndent < (y.cursor.pos.col : Int)) : Loose s y := by
  have a : y.cursor.pos.col ≤ (L4YAML.Scanner.Indexed.skipSpaces y.cursor).1.pos.col :=
    spacesColumns _ _
  exact ⟨h,.inr ⟨fl,flagIrrelevant y fl (by omega) _ _⟩⟩

def FlowSpace (y : ScannerStateIx i) (c : Char) :=
  c = '[' ∨ c = '{' ∨ c = ',' → y.currentIndent < (y.cursor.advance.pos.col : Int)

theorem indexedRoom {v : ScannerStateIx i} {c : Char}
    (space : FlowSpace y c) (a : c ≠ ']') (b : c ≠ '}')
    (r : scanNextTokenIx_dispatchFlowIndicators y c = .ok (some v)) :
    v.inFlow = true ∧ v.currentIndent < (v.cursor.pos.col : Int) := by
  unfold scanNextTokenIx_dispatchFlowIndicators at r
  cases e : scanNextTokenIx_checkFlowAdjacency y c with
  | error => simp [e,bind,Except.bind] at r
  | ok u =>
    cases u
    simp [e,a,b,bind,Except.bind,pure,Except.pure] at r
    split at r
    next p =>
      cases r
      exact ⟨by change decide (y.flowLevel + 1 > 0) = true; simp,space (.inl p)⟩
    split at r
    next p =>
      cases r
      exact ⟨by change decide (y.flowLevel + 1 > 0) = true; simp,space (.inr (.inl p))⟩
    split at r
    next p =>
      split at r
      · contradiction
      next pos =>
        have fl : y.inFlow = true := by simp [ScannerStateIx.inFlow]; omega
        have room := space (.inr (.inr p))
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
          all_goals exact ⟨fl,room⟩
    · cases r

theorem leftSequenceReset {t : ScannerState}
    (l : scanNextToken_dispatchFlowIndicators s ']' = .ok (some t)) :
    t.needIndentCheck = false := by
  unfold scanNextToken_dispatchFlowIndicators at l
  cases e : scanNextToken_checkFlowAdjacency s ']' <;>
    cases f : validateFlowClose (scanFlowSequenceEnd s) <;>
    simp [e,f,bind,Except.bind,pure,Except.pure] at l
  all_goals repeat' split at l
  all_goals first | contradiction | (cases l; rfl)

theorem leftMappingReset {t : ScannerState}
    (l : scanNextToken_dispatchFlowIndicators s '}' = .ok (some t)) :
    t.needIndentCheck = false := by
  unfold scanNextToken_dispatchFlowIndicators at l
  cases e : scanNextToken_checkFlowAdjacency s '}' <;>
    cases f : validateFlowClose (scanFlowMappingEnd s) <;>
    simp [e,f,bind,Except.bind,pure,Except.pure] at l
  all_goals repeat' split at l
  all_goals first | contradiction | (cases l; rfl)

theorem rightSequenceReset {v : ScannerStateIx i}
    (l : scanNextTokenIx_dispatchFlowIndicators y ']' = .ok (some v)) :
    v.needIndentCheck = false := by
  unfold scanNextTokenIx_dispatchFlowIndicators at l
  cases e : scanNextTokenIx_checkFlowAdjacency y ']' <;>
    cases f : validateTrailingContentIx (scanFlowSequenceEndIx y) <;>
    simp [e,f,bind,Except.bind,pure,Except.pure] at l
  all_goals repeat' split at l
  all_goals first | contradiction | (cases l; rfl)

theorem rightMappingReset {v : ScannerStateIx i}
    (l : scanNextTokenIx_dispatchFlowIndicators y '}' = .ok (some v)) :
    v.needIndentCheck = false := by
  unfold scanNextTokenIx_dispatchFlowIndicators at l
  cases e : scanNextTokenIx_checkFlowAdjacency y '}' <;>
    cases f : validateTrailingContentIx (scanFlowMappingEndIx y) <;>
    simp [e,f,bind,Except.bind,pure,Except.pure] at l
  all_goals repeat' split at l
  all_goals first | contradiction | (cases l; rfl)

theorem flowFollows {t : ScannerState} {v : ScannerStateIx i} {c : Char}
    (space : FlowSpace y c)
    (l : scanNextToken_dispatchFlowIndicators s c = .ok (some t))
    (r : scanNextTokenIx_dispatchFlowIndicators y c = .ok (some v))
    (post : Nested t v) : Loose t v := by
  by_cases a : c = ']'
  · subst c
    exact ⟨post,.inl ((leftSequenceReset l).trans (rightSequenceReset r).symm)⟩
  by_cases b : c = '}'
  · subst c
    exact ⟨post,.inl ((leftMappingReset l).trans (rightMappingReset r).symm)⟩
  obtain ⟨fl,room⟩ := indexedRoom space a b r
  exact withRoom post fl room
#print axioms flowFollows

theorem Nested.blocks (h : Nested s y) (c : Char)
    (reads : c = '-' ∨ c = '?' → BlockReads s y)
    (value : c = ':' → isValueCandidate s = true →
      Outcome Boundary (scanValue s) (scanValueIx y)) : BlockOps s y c := by
  refine ⟨?_,?_,value⟩
  · intro a b
    exact h.blockEntry (reads (.inl a)) (by simpa using (Bool.and_eq_true_iff.mp b).1)
  · intro a _
    cases f : s.inFlow with
    | false => exact h.blockKey (reads (.inr a)) f
    | true =>
      have k := h.flowKey f
      cases l : scanKey s <;> cases r : scanKeyIx y <;>
        simp only [l,r,Outcome] at k
      case error.error => exact k
      case ok.ok => exact k.live.ready.1
#print axioms Nested.blocks

inductive Answers (i : String) (n : Nat) : Except ScanError (Option ScannerState) →
    Except ScanError (Option (ScannerStateIx i)) → Prop where
  | fail (e : ScanError) : Answers i n (.error e) (.error e)
  | emit {t v} : LiveOrDone n t v → Answers i n (.ok (some t)) (.ok (some v))
  | delayed {t e} : 0 < n → scanNextToken t = .error e →
      Answers i n (.ok (some t)) (.error e)

theorem Answers.step {n : Nat} (p : Answers i n (scanNextToken s) (scanNextTokenIx y)) :
    ObservedStep n s y := by
  generalize a : scanNextToken s = l at p
  generalize b : scanNextTokenIx y = r at p
  cases p with
  | fail e => exact .inl ⟨e,a,b⟩
  | emit v => exact .inr (.inr (.inr ⟨_,_,a,b,v⟩))
  | delayed m d => exact .inr (.inr (.inl ⟨m,_,_,a,d,b⟩))

def OnEmit (n : Nat) (l : Except ScanError (Option ScannerState))
    (r : Except ScanError (Option (ScannerStateIx i))) :=
  ∀ t v, l = .ok (some t) → r = .ok (some v) → Boundary t v → LiveOrDone n t v

def Lexeme (n : Nat) (s : ScannerState) (y : ScannerStateIx i) (c : Char) :=
  FlowSpace y c ∧
  (scanNextToken_dispatchFlowIndicators s c = .ok none →
    (c = '-' ∨ c = '?' → BlockReads s y) ∧
    (c = ':' → isValueCandidate s = true → Outcome Boundary (scanValue s) (scanValueIx y)) ∧
    OnEmit n (scanNextToken_dispatchBlockIndicators s c) (scanNextTokenIx_dispatchBlockIndicators y c) ∧
    (scanNextToken_dispatchBlockIndicators s c = .ok none →
      scanNextToken_checkAdjacentValue s c = .ok () →
      Answers i n (do let t ← scanNextToken_dispatchContent s c; return some t)
        (do let v ← scanNextTokenIx_dispatchContent y c; return some v)))

def TokenProof (n : Nat) (s : ScannerState) (y : ScannerStateIx i) (c : Char) :=
  (c = '%' → s.col = 0 → atDocumentBoundary s = false →
       Outcome Boundary (scanDirective s) (scanDirectiveIx y)) ∧
  OnEmit n (scanNextToken_dispatchStructural s c) (scanNextTokenIx_dispatchStructural y c) ∧
  (scanNextToken_dispatchStructural s c = .ok none →
    scanNextToken_checkNoPendingDirectives s = .ok () →
    scanNextToken_checkBareDocument s = .ok () → Lexeme n (markL s) (markR y) c)

theorem dispatchToken {n : Nat} (hb : Boundary s y)
    (u : ScannerState) (v : ScannerStateIx i) (c : Char)
    (l : scanNextToken_preprocess s = .ok (some (u,c)))
    (r : scanNextTokenIx_preprocess y = .ok (some (v,c)))
    (hp : Nested u v)
    (d : scanNextToken_checkDanglingNode s u = .ok ())
    (f : scanNextToken_checkFlowValueIndent s u = .ok ())
    (tok : TokenProof n u v c) : ObservedStep n s y := by
  have h := hp.live.ready
  obtain ⟨hd,hf⟩ := landing hb u v h.2
  apply Answers.step
  unfold scanNextToken scanNextTokenIx
  simp only [l,r,bind,Except.bind,pure,Except.pure,← hd,← hf,d,f]
  obtain ⟨special,str,h2⟩ := tok
  have h1 := structureCases h.1 c special
  cases ls : scanNextToken_dispatchStructural u c <;>
    cases rs : scanNextTokenIx_dispatchStructural v c <;>
    simp only [ls,rs,Outcome] at h1
  case error.error => cases h1; exact .fail _
  case ok.ok a b =>
    cases a <;> cases b <;> simp only [Opt] at h1
    case some.some => exact .emit (str _ _ ls rs h1)
    case none.none =>
      obtain ⟨hn,hd',_⟩ := guards h.1 h.2 c
      simp only [← hn,← hd']
      cases ln : scanNextToken_checkNoPendingDirectives u with
      | error => exact .fail _
      | ok a =>
        cases a
        cases lb : scanNextToken_checkBareDocument u with
        | error => exact .fail _
        | ok a =>
          cases a
          have h3 := h2 ls ln lb
          generalize hu : markL u = w at h3
          generalize hv : markR v = z at h3
          have full := hp.marked
          have hw := mark h
          rw [hu,hv] at hw full
          unfold markL at hu
          unfold markR at hv
          rw [hu,hv]
          obtain ⟨flow,h5⟩ := h3
          have h4 := full.flowDispatch c
          cases ll : scanNextToken_dispatchFlowIndicators w c <;>
            cases rr : scanNextTokenIx_dispatchFlowIndicators z c <;>
            simp only [ll,rr,Outcome] at h4
          case error.error => cases h4; exact .fail _
          case ok.ok a b =>
            cases a <;> cases b <;> simp only [Opt] at h4
            case some.some => exact .emit (.inl (flowFollows flow ll rr h4))
            case none.none =>
              obtain ⟨reads,value,blk,h7⟩ := h5 ll
              have h6 := blockCases hw.1 c (fun _ => full.live.key) (full.blocks c reads value)
              cases la : scanNextToken_dispatchBlockIndicators w c <;>
                cases ra : scanNextTokenIx_dispatchBlockIndicators z c <;>
                simp only [la,ra,Outcome] at h6
              case error.error => cases h6; exact .fail _
              case ok.ok a b =>
                cases a <;> cases b <;> simp only [Opt] at h6
                case some.some => exact .emit (blk _ _ la ra h6)
                case none.none =>
                  rw [← (guards hw.1 hw.2 c).2.2]
                  cases lc : scanNextToken_checkAdjacentValue w c with
                  | error => exact .fail _
                  | ok a =>
                    cases a
                    exact h7 la lc
#print axioms dispatchToken

def Guarded (s : ScannerState) :=
  s.peek? = some '#' → beforeHash s = false → HashContext s

theorem unmoved (p : s.peek? = some '#') (q : beforeHash s = false) :
    L4YAML.Scanner.skipToContent s = .ok s := by
  have sp : L4YAML.Scanner.skipSpaces s = s := by
    unfold L4YAML.Scanner.skipSpaces
    cases s.inputEnd - s.offset <;> simp [L4YAML.Scanner.skipSpacesLoop,p]
  have wh : L4YAML.Scanner.skipWhitespace s = s := by
    unfold L4YAML.Scanner.skipWhitespace
    cases s.inputEnd - s.offset <;>
      simp [L4YAML.Scanner.skipWhitespaceLoop,p,isWhiteSpaceBool,isSpaceBool,isTabBool]
  have ws : skipToContentWs s = .ok s := by
    unfold skipToContentWs
    simp only [sp,wh,p]
    split <;> first | rfl | (split <;> rfl)
  have no : skipToContentComment s = s := by
    unfold skipToContentComment
    rw [p]
    change (if beforeHash s then _ else _) = _
    rw [q]
    rfl
  unfold L4YAML.Scanner.skipToContent
  rw [L4YAML.Scanner.skipToContentLoop,ws]
  simp only [no,p]
  rfl
#print axioms unmoved

theorem hashGuard (h : Loose s y) (safe : Guarded s)
    (bad : HashReported s (withFlag y s.needIndentCheck)) : EarlyError s y := by
  apply hashClose h _ bad
  intro u l _ _
  obtain ⟨e,_,seen⟩ := bad
  have b := h.1.live.ready.1.pair.pos
  have p := (observations b).2.1.trans seen.initial.1
  have q := (beforeHash_eq b).trans seen.initial.2
  rw [unmoved p q] at l
  cases l
  exact safe p q
#print axioms hashGuard

theorem guardedStart (i : String) : Guarded (initL i) := by
  intro _ q
  have zero : (initL i).col = 0 := by
    unfold initL
    dsimp only
    split <;> rfl
  simp [beforeHash,zero] at q

theorem guardedBlock (d : s.directivesPresent = false) (f : s.inFlow = false)
    (n : s.needIndentCheck = false) (k : s.simpleKeyAllowed = false) : Guarded s := by
  intro _ _
  exact ⟨d,by simp [f,n,k]⟩

theorem guardedFlow (d : s.directivesPresent = false) (f : s.inFlow = true)
    (room : s.currentIndent < (s.col : Int))
    (key : s.simpleKeyAllowed = false ∨ s.explicitKeyLine.isSome = true ∨
      lastRealTokenVal? (saveSimpleKey s).tokens = lastRealTokenVal? s.tokens) :
    Guarded s := by
  intro _ _
  refine ⟨d,?_⟩
  simp only [f,↓reduceIte]
  refine ⟨room,?_⟩
  rcases key with k|k|k
  · simp [saveSimpleKey,k]
  · simp [saveSimpleKey,f,k]
  · exact k

theorem reserveReal (ts : Array (Positioned YamlToken)) (t ph : Positioned YamlToken)
    (real : (t.val == YamlToken.placeholder) = false) (p : ph.val = .placeholder) :
    lastRealTokenVal? (((ts.push t).push ph).push ph) = lastRealTokenVal? (ts.push t) := by
  unfold lastRealTokenVal?
  simp only [Array.size_push,Nat.add_sub_cancel]
  have one : (ts.push t)[ts.size]! = t := by
    rw [getElem!_pos _ _ (by simp <;> omega),Array.getElem_push_eq]
  have two : ((ts.push t).push ph)[ts.size + 1]! = ph := by
    rw [getElem!_pos _ _ (by simp <;> omega)]
    simp [Array.getElem_push]
  have three : (((ts.push t).push ph).push ph)[ts.size + 1 + 1]! = ph := by
    rw [getElem!_pos _ _ (by simp <;> omega)]
    simp [Array.getElem_push]
  have mid : (((ts.push t).push ph).push ph)[ts.size + 1]! = ph := by
    rw [getElem!_pos _ _ (by simp <;> omega),Array.getElem_push_lt (by simp <;> omega)]
    rw [getElem!_pos _ _ (by simp <;> omega)] at two
    exact two
  have first : (((ts.push t).push ph).push ph)[ts.size]! = t := by
    rw [getElem!_pos _ _ (by simp <;> omega),Array.getElem_push_lt (by simp <;> omega),
      Array.getElem_push_lt (by simp <;> omega),Array.getElem_push_eq]
  simp only [one,three,mid,real,p]
  simp
  rw [first]
#print axioms reserveReal

theorem guardedAfterReal (d : s.directivesPresent = false) (f : s.inFlow = true)
    (room : s.currentIndent < (s.col : Int))
    (ts : Array (Positioned YamlToken)) (t : Positioned YamlToken)
    (real : (t.val == YamlToken.placeholder) = false)
    (out : s.tokens = ts.push t) : Guarded s := by
  apply guardedFlow d f room
  right; right
  unfold saveSimpleKey
  split
  · rfl
  split
  · dsimp only
    rw [out]
    exact reserveReal ts t _ real rfl
  · rfl
#print axioms guardedAfterReal

theorem guardedReach
    (step : ∀ n t (z : ScannerStateIx i) u v, AtFuel i (n+1) t z →
      scanNextToken t = .ok (some u) → scanNextTokenIx z = .ok (some v) →
      u.peek? = some '#' → beforeHash u = false → HashContext u)
    {n : Nat} (h : AtFuel i n s y) : Guarded s := by
  cases h with
  | start => exact guardedStart i
  | next a l r => exact step _ _ _ _ _ a l r
#print axioms guardedReach
theorem from_tokens (i : String)
    (safe : ∀ n t (z : ScannerStateIx i), AtFuel i (n+1) t z → Loose t z → Guarded t)
    (lex : ∀ n t (z : ScannerStateIx i), AtFuel i (n+1) t z → Loose t z →
      ∀ u v c, scanNextToken_preprocess t = .ok (some (u,c)) →
      scanNextTokenIx_preprocess z = .ok (some (v,c)) → Nested u v →
      scanNextToken_checkDanglingNode t u = .ok () →
      scanNextToken_checkFlowValueIndent t u = .ok () → TokenProof n u v c) :
    scan i = project (scanIx i) ∧ scanFiltered i = project (scanFilteredIx i) :=
  from_landed i (fun n t z a b => hashGuard b (safe n t z a b))
    fun n t z a b u v c l r h d f => dispatchToken b.1.live.ready.1 u v c l r h d f
      (lex n t z a b u v c l r h d f)
#print axioms from_tokens

end CursorBridge
