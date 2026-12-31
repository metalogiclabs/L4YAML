import L4YAML.Output.EventsIx
import L4YAML.Output.JsonIx
open L4YAML L4YAML.TokenParser L4YAML.TokenParser.Indexed L4YAML.Events L4YAML.Json
def eventResult {ε : Type} : Except ε String → Option String
  | .ok v => some v
  | .error _ => none

def main : IO Unit := do
  for s in ["{&a\nK: }", "{!a\nK: }", "{!!str\nK: }", "{!\nK: }", "{a: {!\nK: }}", "[{},{!\nK: }]",
            "{! K: }", "{!\nK}", "{!\n}", "[!\nK]", "{{},{!\nK:}}\n...", "%TAG !\n---", "[&a [&a []], *a]", "[&b [&a []], *a]", "a: 1\na: 2\n", "0x", "1.", "--1", "0X1", "\"true\""] do
    IO.println s!"AUDIT {repr s} raw={(parseYamlRaw s).isOk} ix={(parseYamlRawIx s).isOk} json={repr (eventResult (streamToJson s))} ixjson={repr (eventResult (streamToJsonIx s))}"
  let mut n := 0
  let mut diffs := 0
  for prop in ["&a", "!a", "!!str", "!", "&a !!str", "!!str &a"] do
    for sep in [" ", "\n", "\n ", "\r\n", " # test\n ", "\n\n"] do
      for key in ["K", "'K'", "\"K\"", "[K]", "{K: v}", ""] do
        for suffix in [": ", ": v", "", " : []"] do
          for (a,b) in [("{","}"), ("[{","}]"), ("{a: {","}}"), ("[","]")] do
            let s := a ++ prop ++ sep ++ key ++ suffix ++ b
            n := n + 1
            if eventResult (streamToEvents s) != eventResult (streamToEventsIx s) then
              if diffs < 8 then IO.println s!"AUDIT divergence {repr s}"
              diffs := diffs + 1
  IO.println s!"AUDIT probes {n} diffs {diffs}"
