import L4YAML.Output.Dump
import L4YAML.Output.Emitter
import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition

open L4YAML L4YAML.Dump L4YAML.TokenParser

def main : IO Unit := do
  let mut total := 0
  for c in ['x', 'λ', '🚀'] do
    for n in [1023, 1024, 1025, 1026] do
      let text := fun m => String.ofList (List.replicate m c)
      for (kind, k) in [("plain", YamlValue.plainScalar (text n)),
          ("quoted", .quotedScalar ("#" ++ text (n-3))),
          ("sequence", .sequence .block #[.plainScalar (text (n-2))])] do
        let doc := YamlValue.mapping .block #[(k, .plainScalar "v")]
        for (whereKey, v) in [("top", doc), ("nested", .mapping .block #[(.plainScalar "a", doc)])] do
          let y := dump v
          unless y.contains "? " == decide (n > 1024) do
            throw (IO.userError s!"wrong key syntax {whereKey} {kind} {c} {n}: {y.take 25}")
          for got in [parseYamlSingle y, Indexed.parseYamlSingleIx y] do
            match got with
            | .error e => throw (IO.userError s!"{kind} {n} {whereKey} {e}")
            | .ok w => unless Emit.contentEq v w do throw (IO.userError s!"content {kind} {n}")
          total := total + 1
  unless total == 72 do throw (IO.userError "lost cases")
  for y in ["first: &k a\n*k : v", "{first: &k a, *k : v}"] do
    let .ok d := parseYamlSingleRaw y | throw (IO.userError "alias control")
    let out := dump d.value
    for r in [parseYamlSingleRaw out, Indexed.parseYamlSingleRawIx out] do
      let .ok w := r | throw (IO.userError s!"alias {out}")
      unless w.value == d.value do throw (IO.userError "alias identity")
  IO.println "72 key round trips and two raw alias round trips on both pipelines"
