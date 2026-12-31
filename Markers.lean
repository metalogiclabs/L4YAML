import L4YAML.Proofs.Output.EventPipelineAgreement
import L4YAML.Output.JsonIx

open L4YAML L4YAML.TokenParser L4YAML.TokenParser.Indexed L4YAML.Events L4YAML.Json

theorem marked_suffices (s : String)
    (h : parseYamlRawMarkedIx s = parseYamlRawMarked s) :
    parseYamlRawIx s = parseYamlRaw s ∧
    parseYamlIx s = parseYaml s ∧
    streamToEventsIx s = streamToEvents s ∧
    streamToJsonIx s = streamToJson s := by
  obtain ⟨hl,hi⟩ := EventPipelineAgreement.marked_raw_agreement s
  have hr : parseYamlRawIx s = parseYamlRaw s := by rw [← hi, ← hl, h]
  have hc : parseYamlIx s = parseYaml s := by
    unfold parseYamlIx parseYaml
    rw [hr] <;> cases parseYamlRaw s <;> rfl
  refine ⟨hr,hc,?_,?_⟩
  · unfold streamToEventsIx streamToEvents
    rw [h] <;> cases parseYamlRawMarked s <;> rfl
  · unfold streamToJsonIx streamToJson
    rw [hc] <;> cases parseYaml s <;> rfl

#print axioms marked_suffices
#print axioms EventPipelineAgreement.marked_raw_agreement

def eventsFor (s : String) : String :=
  match streamToEvents s with
  | .ok v => v
  | .error _ => ""
def jsonFor (s : String) : String :=
  match streamToJson s with
  | .ok v => v
  | .error _ => ""

def codeOf {α : Type} (r : Except ScanError α) : Option Nat :=
  match r with
  | .ok _ => none
  | .error e => some e.ctorIdx

theorem unequalReaders : ¬ ∀ s, parseYamlRawMarkedIx s = parseYamlRawMarked s := by
  intro h
  have ne : codeOf (parseYamlRawMarkedIx "*") ≠ codeOf (parseYamlRawMarked "*") := by native_decide
  exact ne (congrArg codeOf (h "*"))

def src (a b : Bool) := (if a then "--- " else "") ++ "a\n" ++ (if b then "...\n" else "")

theorem sameJson (a b : Bool) : jsonFor (src a b) = jsonFor "a\n" ∧ jsonFor (src a b) ≠ "" := by
  cases a <;> cases b <;> native_decide

def readFlags (s : String) : Bool × Bool := (s.contains "+DOC ---", s.contains "-DOC ...")

theorem recover (a b : Bool) : readFlags (eventsFor (src a b)) = (a,b) := by
  cases a <;> cases b <;> native_decide

theorem necessary {α : Type} (enc : String → α) (emit : α → String)
    (h : ∀ a b, emit (enc (src a b)) = eventsFor (src a b))
    (a b c d : Bool) (eq : enc (src a b) = enc (src c d)) : (a,b) = (c,d) := by
  have e := congrArg emit eq
  rw [h,h] at e
  exact (recover a b).symm.trans ((congrArg readFlags e).trans (recover c d))

theorem noJsonRenderer : ¬ ∃ f : String → String, ∀ s, f (jsonFor s) = eventsFor s := by
  rintro ⟨f,h⟩
  have absurdEq := necessary jsonFor f (fun a b => h _) false false true false
    ((sameJson false false).1.trans (sameJson true false).1.symm)
  cases absurdEq

#print axioms unequalReaders
#print axioms necessary
#print axioms noJsonRenderer
