import L4YAML.Parser.Composition
import L4YAML.Output.Dump
open L4YAML L4YAML.TokenParser L4YAML.Dump
-- Default config: under a redeclared `!!`, `!!int 5` is a local tag and is kept
private def docDefaultTagRoundTrips (input : String) : Bool :=
  match parseYamlSingleRaw input with
  | .ok d =>
    (match parseYamlSingleRaw (dumpDocument d {}) with
     | .ok d' => d.value == d'.value
     | .error _ => false)
  | .error _ => false

#guard docDefaultTagRoundTrips "%TAG !! !!\n---\n!!int 5"
#guard docDefaultTagRoundTrips "%TAG !! !!\n---\n[!!int 5, !!float 1.5]"
#guard docDefaultTagRoundTrips "%TAG !! tag:example.com,2000:\n---\n!!int 5"
#guard (parseYamlSingleRaw "%TAG !! !!\n---\n!!int 5").toOption.map (dumpDocument · {}) ==
  some "%TAG !! !!\n---\n!<!!int> 5"
-- Positive control: without a directive the redundant core shorthand is left out
#guard (parseYamlSingleRaw "!!int 5").toOption.map (dumpDocument · {}) == some "5"

