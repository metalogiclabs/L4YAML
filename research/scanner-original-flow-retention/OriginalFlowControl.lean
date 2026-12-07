import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
private def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def input (depth : Nat) (landed crlf : Bool) (body : String) : String := Id.run do
  let mut text := if landed then String.join ((List.range depth).map fun d => spaces (2*d) ++ "?\n")
    else String.join (List.replicate depth "? ")
  if landed then text := text ++ spaces (2*depth)
  text := text ++ body ++ "\n"
  for d in (List.range depth).reverse do text := text ++ spaces (2*d) ++ ": value\n"
  return if crlf then text.replace "\n" "\r\n" else text

def main : IO Unit := do
  let mut inputs : Nat := 0
  let mut steps : Nat := 0
  let mut closes : Nat := 0
  let mut ancestral : Nat := 0
  for depth in [1,2,3,4,5] do
    for landed in [false,true] do
      for crlf in [false,true] do
        for body in ["[]","{}","[a]","[a,[b,c]]","{a: [b,c]}","[&a b,*a]"] do
          let text := input depth landed crlf body
          unless (scan text).isOk && (parseYaml text).isOk do
            throw (IO.userError s!"flow-source control unexpectedly refused: {repr text}")
          inputs := inputs+1
          let mut current := scanSeed text
          for _ in List.range ((text.utf8ByteSize+1)*4) do
            match scanNextToken current with
            | .error _ => throw (IO.userError "accepted input has next-token refusal")
            | .ok none => break
            | .ok (some after) =>
              if current.inFlow then
                steps := steps+1
                unless after.indents.toList.map (fun row => (row.column,row.isSequence)) ==
                    current.indents.toList.map (fun row => (row.column,row.isSequence)) &&
                    after.pendingKeys == current.pendingKeys do
                  throw (IO.userError "inside-flow step changed original rows/marks")
                if after.flowLevel == 0 then
                  closes := closes+1
                  unless (markedCols after).length == depth do
                    throw (IO.userError s!"flow close lost original question domain: depth={depth}; marks={markedCols after}")
                  if depth > 1 then ancestral := ancestral+1
              current := after
  IO.println s!"Original flow control:inputs={inputs};accepted={inputs};frozen_inside_steps={steps};outer_closes={closes};nonempty_proper_ancestor_domains={ancestral};refutations=0"
