import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition

open L4YAML L4YAML.TokenParser

-- YAML 1.2.2 [1], [27], [33], [34] and [84], independently by code point.
def nameChar (n : Nat) : Bool :=
  (33 ≤ n && n ≤ 126) || n == 133 || (160 ≤ n && n ≤ 55295) ||
    (57344 ≤ n && n ≤ 65533 && n != 65279) || (65536 ≤ n && n ≤ 1114111)

def main : IO Unit := do
  let mut total := 0
  let mut bad := 0
  for n in List.range 257 ++ [0x3bb, 0x2028, 0x2029, 0xd7ff, 0xe000, 0xfefe, 0xfeff, 0xff00, 0xfffd, 0xfffe, 0xffff, 0x10000, 0x10ffff] do
    for nl in ["\n", "\r", "\r\n"] do
      let s := "%" ++ String.singleton (Char.ofNat n) ++ nl ++ "---"
      let a := (parseYaml s).isOk
      let b := (TokenParser.Indexed.parseYamlIx s).isOk
      if a != nameChar n || b != nameChar n then
        IO.println s!"U+ decimal {n}, legacy {a}, indexed {b}, expected {nameChar n}"
        bad := bad + 1
      total := total + 1
  IO.println s!"single-character directive names {total}, discrepancies {bad}"
  unless bad == 0 do throw (IO.userError "oracle disagreement")
