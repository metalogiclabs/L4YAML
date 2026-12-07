import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
private def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def input (nested landed crlf : Bool) (depth : Nat) (leaf : String) : String := Id.run do
  let width := if nested then if landed then 2 else 4 else if landed then 0 else 2
  let leading := if nested then if landed then "?\n  ?\n  " else "? ? " else if landed then "?\n" else "? "
  let mut text := leading ++ String.join (List.replicate depth "- ") ++ leaf ++ "\n"
  for level in (List.range depth).reverse do text := text ++ spaces (width+2*level) ++ "- " ++ leaf ++ "\n"
  text := text ++ (if nested then "  : d\n: e\n" else ": d\n")
  return if crlf then text.replace "\n" "\r\n" else text

def main : IO Unit := do
  let mut inputs : Nat := 0
  let mut pushes : Nat := 0
  let mut same : Nat := 0
  let mut returns : Nat := 0
  let mut mappingRole : Nat := 0
  let mut proper : Nat := 0
  let mut refutations : Nat := 0
  for nested in [false,true] do
    for landed in [false,true] do
      for crlf in [false,true] do
        for depth in [2,3,4,5] do
          for leaf in ["a","'a'","\"a\""] do
            let text := input nested landed crlf depth leaf
            unless (scan text).isOk && (parseYaml text).isOk do throw (IO.userError s!"nested sequence refused:{repr text}")
            inputs := inputs+1
            let mut current := scanSeed text
            for _ in List.range ((text.utf8ByteSize+1)*4) do
              let walking := scanNextToken_preprocess current
              match scanNextToken current with
              | .error _ => throw (IO.userError "accepted nested sequence next step refused")
              | .ok none => break
              | .ok (some after) =>
                match walking with
                | .ok (some (prep,'-')) =>
                  if (prep.col:Int) < current.currentIndent then
                    returns := returns+1
                    if after.currentIndent != (prep.col:Int) || markedCols after != markedCols current ||
                        !(after.indents.size < current.indents.size) then refutations := refutations+1
                    if after.indents.back?.map IndentEntry.isSequence == some false then mappingRole := mappingRole+1
                    if nested && (markedCols after).contains 0 && (markedCols after).contains 2 then proper := proper+1
                  else if (prep.col:Int) = current.currentIndent then same := same+1
                  else pushes := pushes+1
                | _ => pure ()
                current := after
  IO.println s!"Nested sequence control:inputs={inputs};accepts={inputs};dash_pushes={pushes};same_column_dashes={same};dedented_sequence_returns={returns};mapping_kind_returns={mappingRole};proper_ancestor_returns={proper};row_or_mark_refutations={refutations}"
