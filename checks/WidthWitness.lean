import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML
def main : IO Unit := do
  let mut count := 0
  for i in [1021,1022,1023,1024] do
    for blank in [' ', '\t'] do
      for bom in ["","\uFEFF"] do
        for (pre, post, implicitKey) in [("[","]",true), ("[[","]]",true),
            ("[? ","]",false), ("{","}",false)] do
          let input := bom ++ pre ++ "[]" ++ String.ofList (List.replicate i blank) ++ ": v" ++ post
          let expect := !implicitKey || i + 2 ≤ 1024
          let a := (TokenParser.parseYaml input).isOk
          let b := (TokenParser.Indexed.parseYamlIx input).isOk
          let e := (Events.streamToEvents input).toOption
          let f := (Events.streamToEventsIx input).toOption
          if a != expect || b != expect || a != e.isSome || e != f then
            throw (IO.userError s!"at {repr pre} gap={i} blank={repr blank} BOM={repr bom}: expected={expect} got={a},{b}")
          count := count + 1
  IO.println s!"nested gap cases={count}"
