import qualification.ProtectedScan
open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.Scanner.Indexed.ScannerStateIx
namespace CursorBridge
variable {i : String} {s t : ScannerState} {y z : ScannerStateIx i}

def stampQuote (s : ScannerState) : ScannerState :=
  if s.simpleKey.possible then retimeL s s.line else s

theorem Nested.stampQuote (h : Nested s y) : Nested (CursorBridge.stampQuote s) y := by
  unfold CursorBridge.stampQuote
  split
  · exact h.retime s.line y.simpleKey.endLine
  · exact h

def Quoted (s : ScannerState) (c : Char) :=
  if c = '"' then scanDoubleQuoted s else scanSingleQuoted s

theorem quoteDispatch {c : Char} (q : c = '"' ∨ c = '\'') :
    scanNextToken_dispatchContent s c = (Quoted s c).map stampQuote := by
  rcases q with rfl|rfl
  · cases e : scanDoubleQuoted s <;>
      simp [scanNextToken_dispatchContent,Quoted,e,bind,Except.bind,pure,Except.pure,
        Except.map,stampQuote,retimeL]
  · cases e : scanSingleQuoted s <;>
      simp [scanNextToken_dispatchContent,Quoted,e,bind,Except.bind,pure,Except.pure,
        Except.map,stampQuote,retimeL]

def Cleared (t : ScannerState) := t.simpleKeyAllowed = false ∧ t.needIndentCheck = false

theorem clearedDouble (h : scanDoubleQuoted s = .ok t) : Cleared t := by
  unfold scanDoubleQuoted at h
  cases e : collectDoubleQuotedLoop s.advance "" (s.inputEnd - s.advance.offset + 1)
      s.currentPos s.inFlow s.currentIndent s.inputEnd with
  | error => simp [e,bind,Except.bind] at h
  | ok pair =>
    obtain ⟨content,w⟩ := pair
    simp only [e,bind,Except.bind] at h
    cases v : validateTrailingContent w s.inputEnd <;>
      cases f : s.inFlow <;>
      simp [e,v,f,bind,Except.bind,pure,Except.pure] at h
    all_goals subst t; exact ⟨rfl,rfl⟩

theorem clearedSingle (h : scanSingleQuoted s = .ok t) : Cleared t := by
  unfold scanSingleQuoted at h
  cases e : collectSingleQuotedLoop s.advance "" (s.inputEnd - s.advance.offset + 1)
      s.currentPos s.inFlow s.currentIndent s.inputEnd with
  | error => simp [e,bind,Except.bind] at h
  | ok pair =>
    obtain ⟨content,w⟩ := pair
    simp only [e,bind,Except.bind] at h
    cases v : validateTrailingContent w s.inputEnd <;>
      cases f : s.inFlow <;>
      simp [e,v,f,bind,Except.bind,pure,Except.pure] at h
    all_goals subst t; exact ⟨rfl,rfl⟩

def QuoteExit (t : ScannerState) :=
  ∃ a c, (c = '"' ∨ c = '\'') ∧ scanNextToken_dispatchContent a c = .ok t

theorem QuoteExit.cleared (h : QuoteExit t) : Cleared t := by
  obtain ⟨a,c,q,e⟩ := h
  rw [quoteDispatch q] at e
  cases r : Quoted a c with
  | error => rw [r] at e; contradiction
  | ok u =>
    rw [r] at e
    have eq : stampQuote u = t := Except.ok.inj e
    have reset : Cleared u := by
      unfold Quoted at r
      split at r
      · exact clearedDouble r
      · exact clearedSingle r
    rw [← eq]
    unfold stampQuote
    split <;> exact reset

theorem QuoteExit.safe (h : QuoteExit t) (post : Nested t z)
    (dirs : z.directivesPresent = false)
    (room : z.inFlow = true → z.currentIndent < (z.cursor.pos.col : Int)) : Guarded t := by
  have b := post.live.ready.1
  have no := b.dirs.trans dirs
  obtain ⟨key,flag⟩ := h.cleared
  cases f : t.inFlow with
  | false => exact guardedBlock no f flag key
  | true =>
    apply guardedFlow no f _ (.inl key)
    rw [(indent_eq b.columns).1,b.pair.pos.col]
    apply room
    unfold ScannerState.inFlow at f
    rw [b.flow] at f
    exact f
#print axioms QuoteExit.safe

theorem quoteFutures {c : Char} (q : c = '"' ∨ c = '\'')
    (r : Quoted s c = .ok t) (post : Nested t z) (ms : List Future.Op) :
    ∃ u, scanNextToken_dispatchContent s c = .ok u ∧
      Future.readout (i := i) (ms.foldl Future.step (.old u)) =
      Future.readout (ms.foldl Future.step (.new z)) := by
  exact ⟨stampQuote t,by rw [quoteDispatch q,r]; rfl,Future.erased post.stampQuote ms⟩
#print axioms quoteFutures

open Classical in
def NonFlowChecks (n : Nat) (s : ScannerState) (y : ScannerStateIx i) :=
  ∀ t z, scanNextToken s = .ok (some t) → scanNextTokenIx y = .ok (some z) →
    Loose t z → 0 < n → ¬ FlowLanding s y t z →
    t.peek? = some '#' → beforeHash t = false →
    (if QuoteExit t then z.directivesPresent = false ∧
      (z.inFlow = true → z.currentIndent < (z.cursor.pos.col : Int)) else HashContext t)

theorem from_nonFlowChecks (input : String)
    (rest : ∀ n s (y : ScannerStateIx input), AtFuel input (n+1) s y → Loose s y →
      Guarded s → OpenCases n s y ∧ NonFlowChecks n s y) :
    scan input = project (scanIx input) ∧ scanFiltered input = project (scanFilteredIx input) := by
  classical
  apply from_residual
  intro n s y reach live safe
  obtain ⟨ops,other⟩ := rest n s y reach live safe
  refine ⟨ops,?_⟩
  intro t z l r post fuel no p q
  have checks := other t z l r post fuel no p q
  split at checks
  next e => exact e.safe post.1 checks.1 checks.2 p q
  · exact checks
#print axioms from_nonFlowChecks
end CursorBridge
