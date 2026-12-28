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
  for n in [1:11] do
    for i in [:n] do
      for a in ["a","b"] do
        let opens := String.ofList (List.replicate i '[')
        let rest := String.ofList (List.replicate (n-i) '[')
        let ends := String.ofList (List.replicate n ']')
        probe (opens ++ "&" ++ a ++ " " ++ rest ++ "*" ++ a ++ ends)
  probe "? &a [*a]\n: 0\n? &b [[*b]]\n: 1"
  probe "[&a [], *a]"
  probe "[[], []]"
  probe "[&a [], *a, &a [0], *a]"
