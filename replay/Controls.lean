import L4YAML.Parser.IndexedComposition
import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.TokenParser.Indexed
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.Serialization.SerializationWellFormed
def outcomes (s : String) : Bool × Bool × Bool :=
  (match parseYaml s with | .ok _ => true | _ => false,
   match parseYamlIx s with | .ok _ => true | _ => false,
   match scan s with | .ok ts => checkFrom {} (tokenEvents ts) | _ => false)
def samples : List String :=
  (["\n", "\r", "\r\n"]).flatMap fun br =>
  (["?", "? a", "? b", "? []"]).flatMap fun question =>
  (["x","xy","k","é","λ","test"]).flatMap fun name =>
  (List.range 8).flatMap fun n =>
  ([":",": value",": []",": {}"]).flatMap fun tail =>
  let key := String.ofList (List.replicate (n+1) '[') ++ "*" ++ name ++ String.ofList (List.replicate (n+1) ']')
  [question ++ br ++ ":" ++ key ++ tail]
#eval ["?\n:[*x]:","?\n: [*x]:","?\n:*x :","?\n: *x :","?\n: [a]","?\n:","?\n:\ta"].map fun s => (s, outcomes s)
#eval show IO Unit from do
  let rows := samples.map outcomes
  let good := rows.count (true,true,true)
  let diff := rows.filter fun (a,b,_) => a != b
  IO.println s!"generated={rows.length} bothAcceptedAndChecked={good} parserDisagreements={diff.length}"
#eval match scan "?\n:[*x]:" with
  | .ok ts => repr (ts.map Positioned.val)
  | _ => repr "refused"
