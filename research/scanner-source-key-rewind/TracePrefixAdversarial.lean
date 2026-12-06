import Lean
import L4YAML.Proofs.Serialization.TokenEvents
import L4YAML.Scanner.Scanner
import L4YAML.Parser.Composition
open Lean L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed

def source : String := "? ? ? &a g\n    : w\n    ? !u h\n    : z\n    ? !t k\n    : *a\n  : y\n: z\n"
def erased : String := "? ? ? &a g\n    : w\n    ? !t k\n    : *a\n  : y\n: z\n"
def reversed : String := "? ? ? &a g\n    : w\n    ? !t k\n    : *a\n    ? !u h\n    : z\n  : y\n: z\n"
def events (s : String) : Option (List Event) := (scan s).toOption.map tokenEvents
def expected : List Event := [.defineAnchor "a",.useTag "!",.useTag "!",.useAlias "a"]

def main : IO Unit := do
  let accepted := (scan source).isOk && (TokenParser.parseYaml source).isOk
  let kept := events source == some expected
  let eraseChanges := events erased == some [.defineAnchor "a",.useTag "!",.useAlias "a"]
  let reverseChanges := events reversed == some [.defineAnchor "a",.useTag "!",.useAlias "a",.useTag "!"]
  IO.println (Json.mkObj [("scanner-and-parser-accept",toJson accepted),
    ("full-original-trace",toJson kept), ("removing-prior-entry-has-exact-successful-trace",toJson eraseChanges),
    ("reversing-siblings-has-exact-successful-trace",toJson reverseChanges),
    ("actual-events",toJson (reprStr (events source)))]).compress
  if !accepted || !kept || !eraseChanges || !reverseChanges then
    throw (IO.userError "trace-prefix control failed")
