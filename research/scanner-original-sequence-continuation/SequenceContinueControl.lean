import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
private def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def input (nested landed crlf : Bool) (items : Nat) (leaf : String) : String := Id.run do
  let width := if nested then if landed then 2 else 4 else if landed then 0 else 2
  let mut text := (if nested then if landed then "?\n  ?\n  " else "? ? " else if landed then "?\n" else "? ") ++ "- " ++ leaf ++ "\n"
  for _ in List.range (items-1) do text := text ++ spaces width ++ "- " ++ leaf ++ "\n"
  text := text ++ (if nested then "  : b\n: c\n" else ": b\n")
  return if crlf then text.replace "\n" "\r\n" else text

def main : IO Unit := do
  let mut inputs : Nat := 0
  let mut continues : Nat := 0
  let mut mappingRole : Nat := 0
  let mut proper : Nat := 0
  let mut refutations : Nat := 0
  for nested in [false,true] do
    for landed in [false,true] do
      for crlf in [false,true] do
        for items in [2,3,4,5,6] do
          for leaf in ["a","'a'","\"a\""] do
            let text := input nested landed crlf items leaf
            unless (scan text).isOk && (parseYaml text).isOk do throw (IO.userError s!"sequence continuation refused:{repr text}")
            inputs := inputs+1
            let mut current := scanSeed text
            let mut dashes : Nat := 0
            for _ in List.range ((text.utf8ByteSize+1)*4) do
              let walking := scanNextToken_preprocess current
              match scanNextToken current with
              | .error _ => throw (IO.userError "accepted sequence next step refused")
              | .ok none => break
              | .ok (some after) =>
                match walking with
                | .ok (some (prep,'-')) =>
                  if dashes > 0 then
                    continues := continues+1
                    if after.indents.toList.map (fun r => (r.column,r.isSequence)) !=
                        current.indents.toList.map (fun r => (r.column,r.isSequence)) ||
                        markedCols after != markedCols current || prep.col != current.currentIndent.toNat then
                      refutations := refutations+1
                    if current.indents.back?.map IndentEntry.isSequence == some false then mappingRole := mappingRole+1
                    if (markedCols after).contains 0 && nested then proper := proper+1
                  dashes := dashes+1
                | _ => pure ()
                current := after
  IO.println s!"Sequence continuation control:inputs={inputs};accepts={inputs};actual_repeated_dashes={continues};mapping_kind_sequence_roles={mappingRole};proper_ancestor_domains={proper};row_or_mark_refutations={refutations}"
