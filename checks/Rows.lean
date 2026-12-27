import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML
-- Input definitions from nasa-jpl/L4YAML #831 30211b032c7b12d9c1c249725d29d1567246588d.
def nest (br : String) : Nat → String
  | 0 => "a"
  | d + 1 => "[" ++ br ++ nest br d ++ br ++ "]"

/-- Flow keys closed on their open's line and on a later one, by break and by depth. -/
def flows : List String :=
  (["", " ", "\n ", "\r ", "\r\n ", "\n\n ", " # c\n ", "\n\t"].flatMap fun br =>
    [1, 2, 3, 4].map (nest br)) ++
  ["[a,\n b]", "{a: b,\n c: d}", "[[a],\n [b]]", "[{a: [b,\n c]}]", "[a\r\n ,b]", "{a:\r b}",
   "[\"a\n b\"]", "['a\r\n b']", "[[a]\n ]", "{a: [b\n ]\n }", "[[[a]\n ]\n ]", "[]", "{}", "[\n]"]

/-- Where a flow key lands. -/
def heads : List String :=
  ["", "- ", "a: ", "? ", "--- ", "&x ", "a: &x ", "- &x !t ", "a:\n  ", "-\n", "- - ", "\t", "a: b\n",
   "- &x b: &y\n  !u ", "a:\r\n  ", "- a\r- "]

def tails : List String := [": b", "", ":\n  b", "\n: b", " : b", ":\r\n  b"]

def pop : List String :=
  heads.flatMap fun h => flows.flatMap fun f => tails.map fun t => h ++ f ++ t

/-- Flow keys behind an open that saved no key off a value's line (`UnsavedOff`'s rows). -/
def unsaved : List String :=
  ["a:\n  - &x !t b: &y\n  !u ", "a:\n  - &x\n    !t b: &y\n  !u ", "--- &x ", "--- &x !t ",
   "a:\r\n  - &x !t b: &y\r\n  !u ", "- - &x b: &y\n  !u "].flatMap fun h =>
    flows.flatMap fun f => tails.map fun t => h ++ f ++ t

/-- Flow keys with a document marker's text inside: in a scalar, alone on a line at column 0, behind
a break of either kind, in quotes. -/
def markers : List String :=
  ["", "--- ", "a: b\n--- ", "\t", "- ", "--- &x "].flatMap fun h =>
    ["[---]", "[a\n---\n]", "[\n--- a\n]", "[a\r\n---\r\n]", "[a\r---\r]", "{a: b\n...\n}", "[---\n]", "[a,\n ---]",
     "[a\n --- \n]", "['a\n---\nb']", "[\"\n--- \"]", "[a, --- ]", "{---: a}", "[[a\n---\n]]", "[a\n...\n--- \n]",
     "[a] # ---", "[a\n# ---\n]", "[- --]", "[a\n--- [b]\n]"].flatMap fun f => tails.map fun t => h ++ f ++ t


-- #830 b7cf7d48d8b4e6957a528d07ec43d16c020d4f15.
def ahead := ["a: &x\n  !t\n&y !u b: c","a: &x !t\n!u &y b: c"]

def main : IO Unit := do
  for (label, rows) in [("ahead",ahead),("pop",pop),("unsaved",unsaved),("markers",markers)] do
    let mut n := 0
    let mut diff := 0
    for x in rows do
      let a := (Events.streamToEvents x).toOption
      let b := (Events.streamToEventsIx x).toOption
      let p := (TokenParser.parseYaml x).isOk
      let q := (TokenParser.Indexed.parseYamlIx x).isOk
      if p then n := n+1
      if a != b || p != q || p != a.isSome then
        unless label == "markers" && !p && q && a.isNone && b.isSome do
          throw (IO.userError s!"unexpected divergence {repr x}")
        diff := diff+1
      IO.println s!"{label} {repr x} {p} {repr a}"
    IO.eprintln s!"{label} rows={rows.length} accepted={n} differences={diff}"
