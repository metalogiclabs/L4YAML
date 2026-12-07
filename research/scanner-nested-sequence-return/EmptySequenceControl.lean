import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
private def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def emptyInput (nested landed crlf : Bool) (depth : Nat) : String := Id.run do
  let width := if nested then if landed then 2 else 4 else if landed then 0 else 2
  let leading := if nested then if landed then "?\n  ?\n  " else "? ? " else if landed then "?\n" else "? "
  let mut text := leading ++ String.join (List.replicate depth "- ") ++ "\n"
  for level in (List.range depth).reverse do text := text ++ spaces (width+2*level) ++ "- \n"
  text := text ++ (if nested then "  : d\n: e\n" else ": d\n")
  return if crlf then text.replace "\n" "\r\n" else text

def main : IO Unit := do
  let mut count : Nat := 0
  let mut refused : Nat := 0
  let mut emptyDash : Nat := 0
  let mut same : Nat := 0
  let mut enclosing : Nat := 0
  let mut emptyColon : Nat := 0
  let mut refutations : Nat := 0
  for nested in [false,true] do
    for landed in [false,true] do
      for crlf in [false,true] do
        for depth in [1,2,3] do
          let text := emptyInput nested landed crlf depth
          count := count+1
          unless (scan text).isOk && (parseYaml text).isOk do
            refused := refused+1
            IO.println s!"Empty sequence refused:{repr text}"
            continue
          let mut before := scanSeed text
          for _ in List.range ((text.utf8ByteSize+1)*4) do
            let pending := match before.tokens.back? with
              | some token => match token.val with | .blockEntry => true | _ => false
              | none => false
            let walking := scanNextToken_preprocess before
            match scanNextToken before with
            | .error _ => throw (IO.userError "accepted empty sequence next step refused")
            | .ok none => break
            | .ok (some after) =>
              match walking with
              | .ok (some (prep,ch)) =>
                if pending && ch == '-' && (prep.col:Int) ≤ before.currentIndent then
                  emptyDash := emptyDash+1
                  if (prep.col:Int) = before.currentIndent then same := same+1 else enclosing := enclosing+1
                  if markedCols before != markedCols after || after.currentIndent != (prep.col:Int) then refutations := refutations+1
                if pending && ch == ':' then emptyColon := emptyColon+1
              | _ => pure ()
              before := after
  IO.println s!"Empty sequence control:inputs={count};accepts={count-refused};refused={refused};empty_dashes={emptyDash};same_column={same};enclosing_returns={enclosing};empty_key_colons={emptyColon};row_or_mark_refutations={refutations}"
  unless refused == 0 && refutations == 0 do throw (IO.userError "empty sequence control failed")
