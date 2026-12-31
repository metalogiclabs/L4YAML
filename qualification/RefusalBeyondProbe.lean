import Tests.TraceEnum
open L4YAML L4YAML.Scanner Tests.TraceEnum

def numbers := ["0", "1", "2", "3", "9"]
def ws := ["", " ", "  ", "\t", " \t", "\t ", "\n", "\r", "\r\n", " \r\n", " #x\n"]
def quoteParts := ["", "a", "a b", "#x", "[", "]", "}", "\\n", "\\r", "\\x00", "\\x1F", "\\uD800", "\\uDC00", "\\uFFFF", "\\U0010FFFF", "\\U00110000", "\\N", "\\L", "\\P", "\\/", "é", "\uFEFF", "\u0085", "\u2028", "\u2029", "\x00", "\x1F", "\x7F", "\uFFFE", "a\r\nb", "a\n b", "a\n\tb", "a\\\n b", "a\\\r\n b", "a''b"]
def propParts := ["&a", "!t", "!<foo>", "!<a%20b>", "!<%FF>", "!!str", "!<x#y>", "!foo%20", "!é", "&é", "!t &a", "&a !t", "&a\n!t"]
def flowParts := ["", "a", "a: b", "? a", "? : b", "a #x", "a #x\n", "a\n", "!t", "&a", "!t &a", "*a", "[]", "{}", "[a]", "{a: b}", "{? a: b}", "\"x\": y", "'x': y", "? [a]: {b}", "[!t]", "[a #\n]", "[:]", "{:}", "[,]", "{,}", "a\t", "a\r\n b"]
def blockHeads := ["|",">","|+",">+","|-",">-","|1","|2","|9","|-2","|2-",">2+",">+2"]
def blockBodies := ["", "\n", "\n ", "\n  ", "\n a", "\n  a", "\n\ta", "\n \ta", "\n  \ta", "\n #x", "\n  #x", "\n  a\n b", "\r\n a\r\n b", "\n a\n\t", "\n a\n  ", "\n  a\n b", "\n  \n a", "\n a\n   \n b", "\n a\n---", "\n a\n...", "\n   []", "\n  \uFEFF", "\n a\n\n  a"]
def wrappers : List (String × String) := [("",""),("[","]"),("{a: ","}"),("[? ",": b]"),("k: ",""),("- ",""),("k:\n ",""),("k:\n  ","\nz: b"),("a\n...\n",""),("--- ",""),("%TAG !e! tag:example.com,2000:\n---\n",""),("a: &a x\nb: ",""),("a: !t\n ",""),("? k\n: ",""),("a:\n - ","\n - b")]
def quoted := wrappers.flatMap fun (a,b) => quoteParts.flatMap fun p => ws.flatMap fun w => [a++"\""++p++"\""++w++b,a++"'"++p++"'"++w++b]
def props := wrappers.flatMap fun (a,b) => propParts.flatMap fun p => ws.flatMap fun w => ["", "x", "[]", "{}", "\"x\"", "*a", "|\n a", "\n a", "? x", "- x"].map fun x => a++p++w++x++b
def flows := wrappers.filter (fun (a,_) => !a.startsWith "%") |>.flatMap fun (a,b) => flowParts.flatMap fun p => ws.flatMap fun w => ["[", "{"].map fun o => a++o++w++p++w++(if o == "[" then "]" else "}")++b
def block := wrappers.flatMap fun (a,b) => blockHeads.flatMap fun h => blockBodies.flatMap fun x => ["", "\n", "\n x", "\ny: z", "\n- x", "\n#x", "\n...\n"].map fun z => a++h++x++z++b
def main : IO Unit := do
  let mut n := 0; let mut refs := 0; let mut candidates := 0
  for input in quoted ++ props ++ flows ++ block do
    n := n+1
    if let .error e := scan input then
      refs := refs+1
      let tr := traces input
      if !tr.isEmpty && tr.all wf then
        candidates := candidates+1
        if candidates ≤ 100 then IO.println s!"CANDIDATE {repr input} error={e.ctorIdx} traces={tr.length}"
  IO.println s!"inputs={n} refusals={refs} candidate_members={candidates}"
