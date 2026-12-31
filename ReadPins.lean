import L4YAML.Output.EventsIx
namespace P884
open L4YAML L4YAML.Scanner L4YAML.Scanner.Indexed L4YAML.Scanner.Indexed.ScannerStateIx L4YAML.TokenParser
def verdict (i : String) : String := match scanFiltered i with
  | .error e => s!"s{e.ctorIdx}"
  | .ok pts => match parseStream pts with | .ok _ => "ok" | .error e => s!"p{e.ctorIdx}"
def verdictIx (i : String) : String := match scanFilteredIx i with
  | .error e => s!"s{e.ctorIdx}"
  | .ok ts => match L4YAML.TokenParser.Indexed.parseStreamIx ts with | .ok _ => "ok" | .error e => s!"p{e.ctorIdx}"
def secondValue : List String := ["[a: b: c]", "{a: b: c}", "[a: \"b\": c]", "{a: \"b\":c}", "{a: : b}", "[: :]", "[a: &x : b]", "{a: b\n: c}", "[a:\n: b]", "[? a: b: c]", "{? a: b: c}", "[? \"a\":b: c]", "[? \"a\": \"b\":c]", "[? \"a\"::]", "{a: [b]: c}", "[a: [b]:c]", "[\"a\":b]", "{\"a\":b}", "[a #c\n :b]", "{a #c\n :b}"]
def differ : List String := ["[[]#", "{: a\n:}", "{: []\n:?", "{: a\n:}]", "{: a\n:]", "{: a\n:[", "{: b\n:", "{: a\n:,,}", "{: \"a\"\n:a[}", "{: a\n:}:"]
#eval secondValue.map fun i => (verdict i,verdictIx i)
#eval differ.map fun i => (verdict i,verdictIx i)
end P884
