import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML L4YAML.Events
namespace MathGraphAudit
def project (r : Except ScanError (Array MarkedDoc)) : Except ScanError (Array YamlDocument) :=
  match r with
  | .ok ds => .ok (ds.map MarkedDoc.doc)
  | .error e => .error e

section Legacy
open L4YAML.TokenParser
set_option maxHeartbeats 4000000 in
lemma loop (ps : ParseState) (acc : Array MarkedDoc) (ss : StreamState) (fuel : Nat) :
    project (parseStreamMarkedLoop ps acc ss fuel) =
      parseStreamLoop ps (acc.map MarkedDoc.doc) ss fuel := by
  induction fuel generalizing ps acc ss with
  | zero => rfl
  | succ n ih =>
    rw [parseStreamMarkedLoop, parseStreamLoop]
    cases h : ps.peek? with
    | none => rfl
    | some tok =>
      cases tok <;> first | rfl | exact ih _ _ _ | skip
      all_goals
        simp only
        split <;> try rfl
        all_goals
          cases hd : parseDocument ps with
          | error => rfl
          | ok pair =>
            rcases pair with ⟨doc,t⟩
            simp only
            split <;> first | rfl | (rw [ih, Array.map_push]; try rfl)

lemma documents (input : String) :
    project (parseYamlRawMarked input) = parseYamlRaw input := by
  unfold parseYamlRawMarked parseYamlRaw
  cases Scanner.scanFiltered input with
  | error => rfl
  | ok ts =>
    let ps : ParseState := { tokens := ts }
    change project (ps.expect .streamStart "STREAM-START" >>= fun p =>
      parseStreamMarkedLoop p #[] .initial ts.size) =
      (ps.expect .streamStart "STREAM-START" >>= fun p => parseStreamLoop p #[] .initial ts.size)
    cases ps.expect .streamStart "STREAM-START" with
    | error => rfl
    | ok p =>
      change project (parseStreamMarkedLoop p #[] .initial ts.size) =
        parseStreamLoop p #[] .initial ts.size
      simpa using loop p #[] .initial ts.size

lemma event_acceptance (i : String) :
    (streamToEvents i).isOk = (parseYamlRaw i).isOk := by
  rw [← documents]
  unfold streamToEvents
  cases parseYamlRawMarked i <;> rfl

#print axioms event_acceptance

#print axioms documents
end Legacy

section Indexed
open L4YAML.TokenParser.Indexed L4YAML.Scanner.Indexed.ScannerStateIx
set_option maxHeartbeats 4000000 in
lemma loopIx {input : String} (ps : ParseStateIx input) (acc : Array MarkedDoc) (ss : StreamState) (fuel : Nat) :
    project (parseStreamMarkedLoopIx ps acc ss fuel) =
      parseStreamLoop ps (acc.map MarkedDoc.doc) ss fuel := by
  induction fuel generalizing ps acc ss with
  | zero => rfl
  | succ n ih =>
    rw [parseStreamMarkedLoopIx, parseStreamLoop]
    cases h : ps.peek? with
    | none => rfl
    | some tok =>
      cases tok <;> first | rfl | exact ih _ _ _ | skip
      all_goals
        simp only
        split <;> try rfl
        all_goals
          cases hd : parseDocument ps with
          | error => rfl
          | ok pair =>
            rcases pair with ⟨doc,t⟩
            simp only
            split <;> first | rfl | (rw [ih, Array.map_push]; try rfl)

lemma documentsIx (input : String) :
    project (parseYamlRawMarkedIx input) = parseYamlRawIx input := by
  unfold parseYamlRawMarkedIx parseYamlRawIx scanAndParseIx
  cases scanFilteredIx input with
  | error => rfl
  | ok ts =>
    let ps : ParseStateIx input := { tokens := ts }
    change project (ps.expect .streamStart "STREAM-START" >>= fun p =>
      parseStreamMarkedLoopIx p #[] .initial ts.size) =
      (ps.expect .streamStart "STREAM-START" >>= fun p => parseStreamLoop p #[] .initial ts.size)
    cases ps.expect .streamStart "STREAM-START" with
    | error => rfl
    | ok p =>
      change project (parseStreamMarkedLoopIx p #[] .initial ts.size) =
        parseStreamLoop p #[] .initial ts.size
      simpa using loopIx p #[] .initial ts.size

lemma event_acceptanceIx (i : String) :
    (streamToEventsIx i).isOk = (parseYamlRawIx i).isOk := by
  rw [← documentsIx]
  unfold streamToEventsIx
  cases parseYamlRawMarkedIx i <;> rfl

#print axioms event_acceptanceIx

#print axioms documentsIx
end Indexed
end MathGraphAudit
