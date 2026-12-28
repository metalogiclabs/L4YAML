import L4YAML.Parser.Composition
open L4YAML L4YAML.TokenParser



def shape : Nat → YamlValue → String
  | 0, _ => "!"
  | n+1, .sequence _ items _ a =>
      (a.getD "") ++ "[" ++ String.intercalate "," (items.toList.map (shape n)) ++ "]"
  | _+1, .alias a => "*" ++ a
  | n+1, .mapping _ pairs _ _ =>
      String.intercalate ";" (pairs.toList.map fun kv => shape n kv.1)
  | _+1, _ => "s"

def probe (s : String) : IO Unit := do
  let raw := match parseYamlSingleRaw s with
    | .ok d => shape 40 d.value
    | .error _ => "error"
  let resolved := match parseYamlSingle s with
    | .ok d => shape 40 d
    | .error _ => "error"
  IO.println (s.replace "\n" "/" ++ "|" ++ raw ++ "|" ++ resolved)


def main : IO Unit := do
  for a in ["a","b"] do
    for b in ["a","b"] do
      for i in ["[]","[0]","[[0]]"] do
        probe ("[&" ++ a ++ " [&" ++ b ++ " " ++ i ++ "], *" ++ b ++ "]")
        probe ("[&" ++ a ++ " " ++ i ++ ", &" ++ b ++ " [*" ++ b ++ "]]")
        probe ("[&" ++ a ++ " " ++ i ++ ", &" ++ b ++ " [0], *" ++ b ++ "]")

def seq (a : Option String) (xs : Array YamlValue) : YamlValue := .sequence .flow xs none a
def emptySeq := seq none #[]
def nest (a : String) : YamlDocument :=
  { value := seq none #[seq (some a) #[seq (some "a") #[]], .alias "a"] }

theorem shadowed :
    (nest "a").compose.value = seq none #[seq none #[emptySeq],seq none #[emptySeq]] := by
  rfl
theorem fresh :
    (nest "b").compose.value = seq none #[seq none #[emptySeq],emptySeq] := by
  rfl
theorem changed : (nest "a").compose.value ≠ (nest "b").compose.value := by
  rw [shadowed,fresh]
  intro h
  have e := congrArg (shape 5) h
  exact (by decide : shape 5 (seq none #[seq none #[emptySeq],seq none #[emptySeq]]) ≠
    shape 5 (seq none #[seq none #[emptySeq],emptySeq])) e
#print axioms changed
