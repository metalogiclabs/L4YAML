import TracePrefixFixture
import RunReceipt
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScanStrictCoupling
open TracePrefixFixture
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TracePrefixRuntimeFixture
deriving instance DecidableEq for IndentEntry
deriving instance DecidableEq for SimpleKeyState
deriving instance DecidableEq for Positioned
deriving instance DecidableEq for ScannerState
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)

lemma option_get_eq {A : Type} (o : Option A) (h : o.isSome) : o = some (o.get h) := by
  cases o <;> simp_all
lemma result_get_eq {E A : Type} (r : Except E (Option A)) (h : r.toOption.join.isSome) :
    r = .ok (some (r.toOption.join.get h)) := by
  cases r with
  | error e => cases h
  | ok o => cases o with | none => cases h | some a => rfl
lemma result_eq_of_join {E A : Type} (r : Except E (Option A)) (a : A)
    (h : r.toOption.join = some a) : r = .ok (some a) := by
  cases r with
  | error e => simp [Except.toOption] at h
  | ok o => cases o with
    | none => simp [Except.toOption] at h
    | some b =>
      have eq : b = a := by simpa [Except.toOption] using h
      exact eq ▸ rfl

def stateAt : Nat → Option ScannerState
  | 0 => some (StreamBridge.scanSeed input)
  | n+1 => do let s ← stateAt n; (scanNextToken s).toOption.join
lemma stateAt_succ {n : Nat} {after : ScannerState} (h : stateAt (n+1) = some after) :
    ∃ before, stateAt n = some before ∧ scanNextToken before = .ok (some after) := by
  rw [stateAt] at h
  cases old : stateAt n with
  | none => simp [old] at h
  | some before =>
    rw [old] at h
    exact ⟨before,rfl,result_eq_of_join _ _ h⟩
lemma stateAt_corr {n : Nat} {state : ScannerState} (h : stateAt n = some state) :
    ∃ p, ScannerSurfCorr state p := by
  induction n generalizing state with
  | zero =>
    simp only [stateAt,Option.some.injEq] at h
    subst state
    obtain ⟨_,_,p,_,_,_,_,_,corr,_⟩ := (StreamBridge.scanSeed_depth0 input).2.1
    exact ⟨p,corr⟩
  | succ n ih =>
    obtain ⟨before,old,step⟩ := stateAt_succ h
    obtain ⟨p,corr⟩ := ih old
    exact scanNextToken_corr before p corr state step

def afterBytes : List Char → Nat → List Char
  | [],_ => []
  | ch::cs,n => if n = 0 then ch::cs else afterBytes cs (n-ch.utf8Size)
lemma afterPrefix (pre rest : List Char) : afterBytes (pre++rest) (listByteSize pre) = rest := by
  induction pre with
  | nil => cases rest <;> rfl
  | cons ch cs ih =>
    have positive := Char.utf8Size_pos ch
    simp [listByteSize,afterBytes,Nat.ne_of_gt positive,ih]
def cursor (s : ScannerState) : SurfPos := ⟨afterBytes s.input.toList s.offset,s.col⟩
lemma cursor_eq {s p} (h : ScannerSurfCorr s p) : cursor s = p := by
  obtain ⟨pre,chars,bytes⟩ := h.input_prefix
  cases p with
  | mk cs col => simp [cursor,chars,←bytes,afterPrefix]; exact h.col_eq.symm

lemma reached : (stateAt 5).isSome := by native_decide
def before : ScannerState := (stateAt 5).get reached
lemma before_at : stateAt 5 = some before := option_get_eq _ _
lemma prepFound : (scanNextToken_preprocess before).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess before).toOption.join.get prepFound
def prepared : ScannerState := prepPair.1
lemma prepChar : prepPair.2 = '?' := by native_decide
lemma prepEq : scanNextToken_preprocess before = .ok (some (prepared,'?')) := by
  have actual := result_get_eq (scanNextToken_preprocess before) prepFound
  change scanNextToken_preprocess before = .ok (some (prepared,prepPair.2)) at actual
  rw [prepChar] at actual
  exact actual
lemma prepCursor : cursor prepared = secondQ := by native_decide
lemma prepared_corr : ScannerSurfCorr prepared secondQ := by
  obtain ⟨p,corr⟩ := stateAt_corr before_at
  obtain ⟨q,atQuestion⟩ := scanNextToken_preprocess_corr before p corr prepared '?' prepEq
  exact ((cursor_eq atQuestion).symm.trans prepCursor) ▸ atQuestion
lemma peek : prepared.peek? = some '?' := by native_decide
lemma noflow : prepared.inFlow = false := by native_decide
lemma blockFound : (scanNextToken_dispatchBlockIndicators prepared '?').toOption.join.isSome := by native_decide
def after : ScannerState := (scanNextToken_dispatchBlockIndicators prepared '?').toOption.join.get blockFound
lemma dispatch : scanNextToken_dispatchBlockIndicators prepared '?' = .ok (some after) :=
  result_get_eq _ _
lemma fullStepSome : (scanNextToken before).toOption.join = some after := by native_decide
lemma fullStep : scanNextToken before = .ok (some after) := result_eq_of_join _ _ fullStepSome
lemma after_at : stateAt 6 = some after := by
  change (stateAt 5 >>= fun s => (scanNextToken s).toOption.join) = some after
  rw [before_at]
  exact fullStepSome
lemma floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after 1 := by
  unfold L4YAML.Proofs.PreprocessIndentStable.IndentFloor
  native_decide
lemma next : L4YAML.Proofs.StreamAccum.NextIsSep after :=
  L4YAML.Proofs.StreamAccum.dispatchBlock_question_next noflow peek dispatch
lemma emptyStream : TLYamlStream start start [] := by
  simpa using TLYamlStream.single start start start start [] [] (.nil _) (.none _) (.nil _)
lemma events : L4YAML.Proofs.Serialization.TokenEvents.goOut prepared.tokens.toList [] =
    ([.defineAnchor "a"],[]) := by native_decide
lemma actualState : DocBridge.TSLYamlStream start prepared start [] [.defineAnchor "a"] [] :=
  ⟨emptyStream,events⟩

lemma producer : ∃ slot, GLit '?' secondQ slot ∧ ScannerSurfCorr after slot ∧
    DocBridge.TSLYamlStream start after start [] [.defineAnchor "a"] [] ∧
    StreamBridge.TPendingNode start after false start slot [] [.defineAnchor "a"] [] :=
  question_step_from_history actualState prepared_corr peek dispatch
    (prior := []) (fun e ev body => originalMap e ev body) history rfl floor next

lemma reached_depth0 : stateAt 6 = some after ∧ StreamBridge.TDepth0 start after := by
  obtain ⟨slot,_,corr,state,pending⟩ := producer
  exact ⟨after_at, false,start,slot,[],[.defineAnchor "a"],[],state,pending,corr,nofun⟩

lemma stateAt_receipt {tokens : Array (Positioned YamlToken)}
    (accepted : scan input = .ok tokens) {n : Nat} {state : ScannerState}
    (atState : stateAt n = some state) : RunReceipt tokens state := by
  induction n generalizing state with
  | zero =>
    simp only [stateAt,Option.some.injEq] at atState
    exact atState ▸ RunReceipt.seed accepted
  | succ n ih =>
    obtain ⟨before,atBefore,step⟩ := stateAt_succ atState
    exact (ih atBefore).step step

lemma reached_depth0_receipt (tokens : Array (Positioned YamlToken))
    (accepted : scan input = .ok tokens) :
    StreamBridge.TDepth0 start after ∧ RunReceipt tokens after :=
  ⟨reached_depth0.2,stateAt_receipt accepted after_at⟩

#print axioms producer
#print axioms reached_depth0
#print axioms stateAt_receipt
#print axioms reached_depth0_receipt
end TracePrefixRuntimeFixture
