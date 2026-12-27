import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML

def main : IO Unit := do
  let mut total := 0
  let mut bad := 0
  let mut mismatches := 0
  let mut differs := 0
  for (op,cl) in [("[","]"),("[[","]]"),("{x: ","}"),("[{x: ","}]")] do
    for mark in ["---","..."] do
      for br in ["\n","\r","\r\n"] do
        for before in [""," ","  "] do
          for after in [""," ","\t","x","-","."] do
            for pre in ["a","λ","🚀"] do
              for extra in ["",br] do
                let y := op ++ pre ++ br ++ extra ++ before ++ mark ++ after ++ br ++ cl
                let forbidden := before.isEmpty && [""," ","\t"].contains after
                if forbidden then bad := bad + 1
                let a := (TokenParser.parseYaml y).isOk
                let b := (TokenParser.Indexed.parseYamlIx y).isOk
                let e := (Events.streamToEvents y).toOption
                let f := (Events.streamToEventsIx y).toOption
                if a != b || e != f then differs := differs + 1
                if a == forbidden || b == forbidden || a != e.isSome || b != f.isSome then
                  if mismatches < 4 then IO.println s!"{repr y} {forbidden} {a} {b}"
                  mismatches := mismatches + 1
                total := total + 1
  IO.println s!"rows={total} forbidden={bad} wrong={mismatches} differences={differs}"
