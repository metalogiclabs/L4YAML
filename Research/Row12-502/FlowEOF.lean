import Tests.AdversarialInstantiation

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
open Tests.AdversarialInstantiation
namespace FlowEOF
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def clear {α : Type} : Except ScanError (Option α) → Bool
  | .ok none => true
  | _ => false

def passes : Except ScanError Unit → Bool
  | .ok _ => true
  | _ => false

def post (s : ScannerState) := P222.indS (P205.prepS s) ':'

def endChecks (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, ':')) =>
    passes (scanNextToken_checkDanglingNode s p) &&
    passes (scanNextToken_checkFlowValueIndent s p) &&
    clear (scanNextToken_dispatchStructural p ':') &&
    passes (scanNextToken_checkNoPendingDirectives p) &&
    passes (scanNextToken_checkBareDocument p) &&
    clear (scanNextToken_dispatchFlowIndicators (P146.ad p) ':') &&
    (scanNextToken_dispatchBlockIndicators (P146.ad p) ':').toOption.join.isSome &&
    clear (scanNextToken (post s))
  | _ => false

-- Check the actual scanner before invoking any grammar proof.
def checks (input : String) (n : Nat) : Prop :=
  P239.rootChecks input n ∧ endChecks (P239.walk input (n+2)) = true ∧
    (scan input).toOption.isSome = true

example : checks "[]:" 0 := by unfold checks P239.rootChecks; native_decide
example : checks "[é]: # tail" 1 := by unfold checks P239.rootChecks; native_decide
example : checks "[[]]:" 2 := by unfold checks P239.rootChecks; native_decide
example : checks "{a: b}:" 3 := by unfold checks P239.rootChecks; native_decide
example : checks "[&a x, *a]:" 4 := by unfold checks P239.rootChecks; native_decide
example : ¬ checks "[a\n ]:" 1 := by unfold checks P239.rootChecks; native_decide
example : ¬ checks "[a]: b" 1 := by unfold checks P239.rootChecks; native_decide

lemma clear_eq {α : Type} {v : Except ScanError (Option α)} (h : clear v = true) :
    v = .ok none := by
  cases v with
  | error => contradiction
  | ok a => cases a <;> first | rfl | contradiction

lemma pass_eq {v : Except ScanError Unit} (h : passes v = true) : v = .ok () := by
  cases v with
  | error => contradiction
  | ok u => cases u; rfl

lemma colon {s : ScannerState} (h : endChecks s = true) :
    scanNextToken s = .ok (some (post s)) ∧ scanNextToken (post s) = .ok none := by
  unfold endChecks at h
  generalize hp : scanNextToken_preprocess s = v at h
  match v with
  | .error _ | .ok none => contradiction
  | .ok (some (p, c)) =>
    by_cases e : c = ':'
    · subst c
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨d,f⟩,a⟩,b⟩,r⟩,g⟩,v⟩,z⟩ := h
      refine ⟨?_, clear_eq z⟩
      have he : scanNextToken_dispatchBlockIndicators (P146.ad p) ':' =
          .ok (some (P222.indS p ':')) := by
        unfold P222.indS
        cases hv : scanNextToken_dispatchBlockIndicators (P146.ad p) ':' with
        | error => rw [hv] at v; contradiction
        | ok o => rw [hv] at v; cases o <;> first | rfl | contradiction
      have hg := clear_eq g
      unfold P146.ad at he hg
      unfold post
      rw [← P205.prepS_eq hp]
      simp only [scanNextToken, hp, bind, Except.bind, pass_eq d, pass_eq f, clear_eq a,
        pass_eq b, pass_eq r, hg, he, pure, Except.pure]
    · simp [e] at h

lemma advance {s t : ScannerState} {ts : Array (Positioned YamlToken)}
    (step : scanNextToken s = .ok (some t)) (ok : ∃ fuel, scanLoop s fuel = .ok ts) :
    ∃ fuel, scanLoop t fuel = .ok ts := by
  obtain ⟨fuel,h⟩ := ok
  cases fuel with
  | zero => simp [scanLoop] at h
  | succ fuel => exact ⟨fuel, by simpa only [scanLoop, step] using h⟩

-- A whole-input trace, without a ScanTraceGap premise or an event equality hypothesis.
lemma trace {input : String} {n : Nat} (hc : P239.rootChecks input n)
    (he : endChecks (P239.walk input (n+2)) = true)
    {ts : Array (Positioned YamlToken)} (ok : scan input = .ok ts) :
    TraceOf input (tokenEvents ts) := by
  have hf := P239.root_colon input n hc
  obtain ⟨-, -, -, -, -, -, steps, -⟩ := hc
  have walk : ∀ i, i ≤ n+2 → ∃ fuel, scanLoop (P239.walk input i) fuel = .ok ts := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨(input.utf8ByteSize + 1) * 4, ok⟩
    | succ i ih =>
      intro hi
      exact advance (P239.walk_step (input := input) (i := i) (steps ⟨i,hi⟩)) (ih (by omega))
  obtain ⟨step, hNone⟩ := colon he
  obtain ⟨fuel, run⟩ := advance step (walk _ (Nat.le_refl _))
  cases fuel with
  | zero => simp [scanLoop] at run
  | succ fuel =>
    simp only [scanLoop, hNone] at run
    split at run
    · simp at run
    split at run
    · simp at run
    rename_i hdir
    split at run
    · simp at run
    split at run
    · simp at run
    have ht := finish_of_tdepth0 hf.depth0 (by simpa [post] using hdir) hNone
    simp only [Except.ok.injEq] at run
    rw [← run]
    exact ht

lemma accepted {input : String} {n : Nat} (h : checks input n) :
    ∃ ts, scan input = .ok ts ∧ TraceOf input (tokenEvents ts) := by
  obtain ⟨hc,he,ok⟩ := h
  cases eq : scan input with
  | error => rw [eq] at ok; contradiction
  | ok ts => exact ⟨ts, rfl, trace hc he eq⟩

example : ∃ ts, scan "[&a x, *a]:" = .ok ts ∧ TraceOf "[&a x, *a]:" (tokenEvents ts) :=
  accepted (n := 4) (by unfold checks P239.rootChecks; native_decide)
#print axioms trace
#print axioms accepted
end FlowEOF
