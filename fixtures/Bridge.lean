import L4YAML.Output.Events
open L4YAML L4YAML.TokenParser L4YAML.Events
namespace MathGraphAudit
def project (r : Except ScanError (Array MarkedDoc)) : Except ScanError (Array YamlDocument) :=
  match r with
  | .ok ds => .ok (ds.map MarkedDoc.doc)
  | .error e => .error e

lemma loop (ps : ParseState) (acc : Array MarkedDoc) (ss : StreamState) (fuel : Nat) :
    project (parseStreamMarkedLoop ps acc ss fuel) =
      parseStreamLoop ps (acc.map MarkedDoc.doc) ss fuel := by
  induction fuel generalizing ps acc ss with
  | zero => rfl
  | succ n ih =>
    rw [parseStreamMarkedLoop, parseStreamLoop]
    split
    · rfl
    · rfl
    · exact ih _ _ _
    · split
      · rfl
      · split
        · rfl
        · dsimp only
          split
          · rfl
          · rw [ih, Array.map_push]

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
    | ok p => exact loop p #[] .initial ts.size

#print axioms documents
end MathGraphAudit
