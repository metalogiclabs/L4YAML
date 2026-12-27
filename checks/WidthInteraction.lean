import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML

/-- Hold the total source width fixed while varying cursor representation,
    key style, surrounding frames, trailing whitespace and character size. -/
def main : IO Unit := do
  let mut n := 0
  let mut bad := 0
  let mut reject := 0
  for bom in ["","\uFEFF"] do
    for (pre,post) in [("",": v"),("[",": v]"),("[[",": v]]"),("{a: [",": v]}")] do
      for (left,right) in [("",""),("'","'"),("[","]"),("&x ","")] do
        for space in [""," ","\t"] do
          for ch in ['a','λ','🚀'] do
            for width in [1023,1024,1025] do
              let len := width - left.length - right.length - space.length
              let key := left ++ String.ofList (List.replicate len ch) ++ right ++ space
              let y := bom ++ pre ++ key ++ post
              let a := (TokenParser.parseYaml y).isOk
              let b := (TokenParser.Indexed.parseYamlIx y).isOk
              let e := (Events.streamToEvents y).toOption
              let f := (Events.streamToEventsIx y).toOption
              let expect := decide (width ≤ 1024)
              if !expect then reject := reject + 1
              if a != expect || b != expect || e != f || a != e.isSome || key.length != width then
                if bad < 10 then IO.println s!"mismatch {repr bom} {repr pre} {repr left} {repr space} {ch} {width} got {a} {b} {e.isSome} {f.isSome}"
                bad := bad+1
              n := n+1
  IO.println s!"width interactions={n} expectedReject={reject} wrong={bad}"
  if bad != 0 || n != 864 || reject != 288 then throw (IO.userError "width interaction failed")
