import L4YAML.Output.Events
open L4YAML L4YAML.TokenParser L4YAML.Events
namespace MathGraphAudit
def project (r : Except ScanError (Array MarkedDoc)) : Except ScanError (Array YamlDocument) :=
  match r with
  | .ok ds => .ok (ds.map MarkedDoc.doc)
  | .error e => .error e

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
end MathGraphAudit
