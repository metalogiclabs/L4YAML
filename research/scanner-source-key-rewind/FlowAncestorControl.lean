import FlowKeyFromCloseFixture
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
namespace FlowAncestorControl
abbrev input := "? ? [a]\n  : b\n: c\n"
#guard (scan input).isOk
#guard (L4YAML.TokenParser.parseYaml input).isOk
#guard ((prefixAt input 5).map (fun sc => (sc.flowLevel,sc.currentIndent,L4YAML.Proofs.RegisterWitness.markedCols sc))) == some (0,2,[0,2])
#guard ((prefixAt input 7).map L4YAML.Proofs.RegisterWitness.markedCols) == some [0]
#guard ((prefixAt input 8).map L4YAML.Proofs.RegisterWitness.markedCols) == some []
def run : IO Unit := do
  for i in [:10] do
    match prefixAt input i with
    | none => IO.println s!"{i}: stopped"
    | some sc =>
      let kinds := sc.indents.toList.map fun row => (row.column,row.isSequence)
      IO.println s!"{i}: col={sc.col}, flow={sc.flowLevel}, rows={kinds}, marks={L4YAML.Proofs.RegisterWitness.markedCols sc}, remaining={String.ofList (TracePrefixRuntimeFixture.cursor sc).chars}"
end FlowAncestorControl

#eval FlowAncestorControl.run
