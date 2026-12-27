import Tests.TraceEnum
import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML TokenParser Tests.TraceEnum

def main : IO Unit := do
  for (label, y) in [
    ("top tab","\ta"), ("top space"," a"), ("top flow","\t[a]"),
    ("question tab","?\ta"), ("question space","? a"),
    ("explicit tab","? a\n:\tb"), ("explicit space","? a\n: b"), ("ordinary tab","a:\tb"),
    ("later tab","a: b\n:\tc"), ("later space","a: b\n: c"), ("first tab",":\tc"),
    ("scalar tab","|\n a\n\t"), ("scalar space","|\n a\n "), ("scalar text","|\n a\n \tb"),
    ("second BOM", "a\n...\n\uFEFFb"), ("no BOM", "a\n...\nb"), ("first BOM","\uFEFFa"),
    ("comment before BOM","# c\n\uFEFFa"), ("BOM before comment","\uFEFF# c\na"),
    ("version 2","%YAML 2.0\n--- a"), ("version 1.3","%YAML 1.3\n--- a"),
    ("version 1.1","%YAML 1.1\n--- a"), ("duplicate","a: 1\na: 2"),
    ("surrogate","\"\\uD800\""), ("max before surrogate","\"\\uD7FF\""),
    ("two tags","!x !y a"), ("two lines","!x\n!y a"), ("two block tags","!x\n!y\n- a")] do
    let a := (parseYaml y).isOk
    let b := (Indexed.parseYamlIx y).isOk
    let g := (traces y).any wf
    IO.println s!"{label} {a} {b} {g}"
