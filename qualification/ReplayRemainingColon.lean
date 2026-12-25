import L4YAML
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.KeySlot
import L4YAML.Proofs.Scanner.PropsAdjacent
import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
import Tests.TraceEnum
open L4YAML L4YAML.Scanner L4YAML.Emit L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs L4YAML.Proofs.ParserGrammable L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureProduction
open L4YAML.Proofs.Serialization.TokenEvents
open Tests
namespace Tests.AdversarialInstantiation
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace P91
def rows : List String :=
  [ "", "a", "a: b", "---", "...", "--- a", "--- a\n...", "- - a", "- - - a", "-\n- a", "- \n  - a",
    ": a", "? a", "? a\n: b", "]", "}", ",", "*x", "&x", "&x a", "!!str", "!t a", "%YAML 1.2\n---",
    "...\n: a", "...\n? a", "...\n]", "...\n}", "...\n,", "...\n*x", "...\n&x a", "...\n!!str a",
    "...\n%YAML 1.2\n---", "...\n---", "...\n...", "...\n- a", "...\n- - a", "...\n:", "...\n-",
    "a\n...\n: b\n...\nc", "---\n: a", "--- : a", "---\n? a", "--- ]", "--- ,", "--- }", "---\n- - a",
    "--- - - a", "--- -\n- a", "a\n: b", "[a]\n]", "[a]\n,", "a: b\nc", "a: b\n: c", "{a: b}\n}",
    "[a]\n: b", "a\n...\n]", "a\n...\n:", "--- a\n--- : b", "--- a\n---\n: b", "- a\n...\n- - b", ": ",
    ":", "?", "? ", "-", "- ", "--- -", "--- ?", "--- :", "...\n?", "a:\n- b", "a:\n- - b",
    "- ? a\n  : b", "- : a", "[: a]", "{: a}", "[? a]", "&a\n...\n*a", "*a\n...", "!t\n...\n!t",
    "--- &a\n--- *a", "\uFEFF: a", "# c\n: a", "\n\n: a", "   : a", "  - - a" ]
end P91

namespace P92
def extraRows : List String :=
  [ "\uFEFF...\n: a", "# c\n...\n: a", "...\n\n\n: a", "...\n...\n: a", "... # c\n: a", "--- ...",
    "--- ...\n? a", "?\n: ", "-\n...\n-", "[a]\n...\n]", "[a]\n...\n[b]", "{a: b}\n...\n{c: d}",
    "...\n|\n a", "...\n>\n a", "...\n\"a\"", "...\n'a'", "a\n...\n...\nb", "...\n%TAG !e! tag:x\n---",
    "...\n# only comment", "... ", "...\t", "...a", "....", "...\n: ", "...\n? ", "...\n- ",
    "...\n[a, b]", "...\n{a: b}", "...\n[]", "...\n{}", "...\n- - a", "...\n--- a\n...", "...\n---\n...",
    "a: b\n...\nc: d", "a: b\n...\n: d", "- a\n...\n- b", "? a\n...\n? b", "&x a\n...\n&x b",
    "!t a\n...\n!t b", "a\n...\n...\n...\nb",
    -- document markers inside flow / quoted scalars: the scanner refuses (`documentMarkerInFlow`,
    -- `documentMarkerInScalar`) — the only way a dead token could follow `...`
    "[a\n...\n]", "[\n...\n]", "{\n...\n}", "[a,\n...\nb]", "[a\n---\n]", "- [a\n...\n]",
    "\"a\n...\nb\"", "'a\n...\nb'", "|\n...\n", "a:\n...\n b", "? a\n...\n: b", "- a\n...\n  - b",
    "[a\n...", "{a\n...", "[a,\n...", "a: [\n...\n]", "a: b\n...\n c" ]
end P92

namespace P93
def rows : List String :=
  [ "", "a", "[a]", "[a, b]", "[[a]]", "[[[a]]]", "{a: b}", "{a: [b, {c: d}]}", "[a: b]", "[? a : b]",
    "[a: b, c: d]", "- [a]", "- {a: b}", "a: [b]", "a:\n  - [b, c]\n  - {d: e}", "[a]: b", "{a: b}: c",
    "[\n  a,\n  b\n]", "{\n  a: b\n}", "[a\n, b]", "- a\n- [b]\n- c", "? [a]\n: b",
    "[a, [b, c], {d: [e]}]", "[&x a, *x]", "[!t a]", "[a]\n...\n[b]", "--- [a]\n--- {b: c}",
    "[a: b: c]", "[-a]", "[- a]", "[a\n  : b]", "a: b\n[c]", "\"[\"", "'['", "[']']", "[a #c\n]",
    "[a,]", "{a,}", "[,]", "]", "[", "{a: }", "[a]]", "- - [a]", "a:\n  b: [c]\n  d: {e: f}",
    "[a]\n- b", "[a]\n: b", "[\"a\": b]", "[a, b]: c", "{[a]: b}" ]
end P93

namespace P94
def rows : List String :=
  P91.rows ++ P92.extraRows ++ P93.rows ++
  [ "- a", "- :b", "- - a", "-\n- a", "- a: b", "- [a]: b", "[a]: b", "{a: b}: c", "? a\n: b",
    "? - a\n: b", "a:\n  - b\n  c: d", "a:\n- b", "- a\n  b: c", "[a, b]: c\nd: e", "&x a: b",
    "!t a: b", "\"a\": b", "'a': b", "a: b\n...\n- c", "...\n- a", "---\n- a", "--- - a",
    "--- a: b", "...\na: b", "[\n  a: b\n]", "{a: [b: c]}", "[a]\n: b", "a\n: b" ]
end P94

namespace P95
def rows : List String :=
  [ "", " ", "\n", "#c", "!t a", "! a", "!", "!!str a", "!!", "!e!x a", "!e! a", "!e-1!x a", "!1!x a", "!-!x a", "!--!x a",
    "!abcdefghijklmnopqrstuvwxyz0123456789-!x a", "!e_1!x a", "!é!x a", "!a!b!c", "!a!!b", "!!!a",
    "!<tag:x> a", "!<tag:x>!y a", "!<> a", "!<tag:x a", "!a!\tb", "!a!", "! !", "!! !!",
    "[!e!x a, !!int 1, !<tag:u> b]", "{!t a: !t b}", "? !t a\n: !t b", "- !t a\n- !!str b",
    "!t\n- a", "--- !t\na", "!t a: b", "a: !t b", "&x !t a", "!t &x a", "*x !t", "!t *x",
    "!t \"a\"", "!t 'a'", "!t |\n a", "!t >\n a", "!!binary |\n AAAA", "[!a!]", "!a!]", "!a!}",
    "[!a!,b]", "\uFEFF!t a", "--- !!map\na: b", "...\n!t a", "%YAML 1.2\n--- !t a", "#c\n!t a",
    "%TAG !e! tag:x\n--- !e!y a", "%TAG ! tag:x\n--- !y a", "%TAG !! tag:x\n--- !!y a",
    "%TAG !e! tag:x\n---\n!e!y a\n...\n%TAG !f! tag:y\n--- !f!z b", "!e!y a\n...\n%TAG !e! tag:x\n--- !e!z b",
    "%TAG !e tag:x\n--- a", "%TAG e! tag:x\n--- a", "%TAG !e_1! tag:x\n--- a", "%TAG !é! tag:x\n--- a",
    "%TAG !! tag:x\n%TAG !! tag:y\n--- a", "%TAG !e! tag:x\n--- !e!y a\n--- !e!z b",
    "a: [b, !t c]\nd: !!str e", "- - !t a\n  - !!int 1\n- !e!x b" ]
end P95

namespace P96
def rows : List String :=
  [ "#c", "# c", "#", "#c\n#d", "a # c", "a #c", "- a # c", "- # c\n  a", "a: b # c", "a: # c\n  b",
    "? a # c\n: b # d", "[a, # c\n b] # d", "{a: b, # c\n c: d}", "[ # c\n]", "\"a\" # c", "'a' # c",
    "|\n a\n# c", "| # c\n a", "> # c\n a\n# d", "&x # c\na", "!t # c\na", "*x # c", "&x a # c\n*x # d",
    "%YAML 1.2 # c\n---", "%TAG !e! tag:x # c\n--- !e!y a", "--- # c", "... # c", "--- # c\na\n... # d",
    "# c\n---\n# d\na\n# e\n...\n# f", "a#b", "a #b#c", "\"a # b\"", "'a # b'", "a: \"#b\"", "- -#", "#\ta",
    "\uFEFF# c\na", "a\n  # c\n  b", "a:\n  # c\n  b: c", "- a\n# c\n- b", "{a: b} # c", "[a] # c" ]
end P96

namespace P97
def rows : List String :=
  [ "a", "a: b", ": b", ":", "? a", "? a\n: b", "? \n: ", "? a\n: b\n: c", "- a", "- - a", "- :", "- ? a",
    "- a\n- : b", "a:\n  b: c\n: d", "a:\n  ? b\n: c", "a:\n  b\n: c", "a: b\n: c", "[a]: b\n: c",
    "a:\n  - b\n: c", "a:\n  b:\n    c\nd: e", "a:\n  b:\n    c: d\n  e: f\ng: h", "[a]", "[a, b]", "[a: b]",
    "[: b]", "[a, : b]", "[a: b, c: d]", "{a}", "{a: b}", "{a: b, c}", "{a: b, c: d}", "[[a]]", "[[[a]]]",
    "[{a: [b, {c: d}]}]", "a: [b, {c: d}]", "- [a, b]\n- {c: d}", "[a]: b", "? [a]\n: b", "{a: b}: c",
    "? a\n...\n: b", "a: b\n...\n", "---\na: b\n---\n- c\n...", "--- a\n--- b", "...\n", "---\n...\n---",
    "|\n a\nb: c", ">\n a\n- b", "a: |\n  x\nb: c", "- |\n  x\n- y", "&x a: b", "!t a: b", "a: &x b\nc: *x",
    "\uFEFFa: b", "# c\na: b # d\n# e", "a:\n  # c\n  b: c\n# d\nd: e", "a:\n\n  b\n\nc: d",
    ", a", "]", "}", "a, b", "[a]b", "a: - b", "  ? a\n: b", "- ? a\n: b", "- a\n: b", "  a: b\n: c",
    "[a", "{a", "[a}", "{a]", "a: b: c", "[a, b,]", "{a: b,}", "[,]", "[a,,b]", "a:\n- b\n- c", "a:\nb: c",
    "- a:\n    b: c\n  d: e", "-\n  - a\n  - b", "? - a\n  - b\n: c", "? a: b\n: c", "[? a : b]", "{? a : b}",
    "a: \"b\": c", "\"a\": \"b\"", "'a': ['b']", "a: !!map {b: c}", "- !!seq [a]", "a:\n  -\n  - b" ]
end P97

namespace P99
def own : List String :=
  [ -- leaf: a property or alias alone, and as a node's whole content
    "&x", "&x a", "*x", "!t a", "!!str a", "!<tag:x> a", "!e!a", "!t &x a", "&x !t a", "&x\n&y a",
    "&x *x", "!t *x", "&x a &y b",
    -- opacity: quoted scalars, comments, block scalars hold no event
    "a: \"&x\"", "a: '*x'", "'...'", "\"---\"", "# &x", "a # &x", "a: b # *x", "&x a # c",
    "a: |\n  &x\n", "a: >\n  *x\n  !t\n", "--- |\n &x", "&x |\n a", "? |\n  *x\n: b",
    -- flow: properties and aliases at every flow position
    "[&x a, *x]", "{&x a: *x}", "[a, &x b]", "[&x a]", "{a: &x b}", "&x [a]", "&x {a: b}",
    "[a # c\n, &x b]", "[*x]", "[&x a: *x]", "{&x a}", "[!t a, !!str b]", "[&x [*x]]", "{a: [&x b, *x]}",
    "[&x a,\n *x]", "[ &x a ]", "{ &x a : *x }",
    -- block: properties on keys, values, entries, explicit keys
    "- &x a\n- *x", "a: &x b\nc: *x", "? &x a\n: *x", "&x\n- a", "&x a: b", "&x a:\n  b", "- !t\n  &x a",
    "key: !t &x\n  - a", "a:\n  &x b: *x", "- &x\n  - a", "&x a\n&y b", "a: &x\nb: *x",
    -- document markers and directives: the `beginDocument`/`declareTag`/`endDocument` order
    "---", "...", "--- a", "a\n...", "---\n...\n---", "--- a\n...\n...", "...\n...", "\uFEFF--- a", "---a",
    "--- \n a", "a\n---\nb", "- ---", "a: ---", "--- &x a\n--- *x", "&x a\n...\n--- *x", "&x a\n--- *x",
    "%YAML 1.2\n--- a", "%TAG !e! tag:x\n--- !e!a", "%TAG !e! tag:x\n---\n!e!a",
    "%TAG !e! tag:x\n%TAG !f! tag:y\n--- !f!a", "%TAG !e! tag:x\n--- a\n--- !e!b",
    "%TAG !e! tag:x\n--- a\n...\n%TAG !f! tag:y\n--- !f!b", "%TAG ! !x\n--- !a", "%TAG !! tag:y\n--- !!str a",
    "%TAG !e! tag:x\n---\n...", "%TAG !e! tag:x", "--- !e!a\n%TAG !e! tag:x\n--- b",
    "[---]", "{...}", "a\n--- &x b\n--- *x", "---\n&x a\n---\n*x" ]
end P99

namespace P99
def allRows : List String :=
  (P91.rows ++ P93.rows ++ P94.rows ++ P95.rows ++ P96.rows ++ P97.rows ++ own).eraseDups
end P99

namespace P100
def own : List String :=
  [ "!", "!!", "!!x", "!e!", "!e!x", "!-!x", "!a-b!x", "!a%b!c", "!%!x", "!a!b!c", "!<tag:x>", "!<>", "!<tag:x>y",
    "!<tag:x> a", "!!str a", "!t a", "!t", "!a!", "!A1-!x",
    "&", "*", "& a", "&a", "*a", "&a,b", "[&a,b]", "[&a]", "{&a: b}", "&a#c", "&a: b", "*a: b", "&a\tb", "&a b",
    "&aé b", "&a\u0007", "&a\uFEFFb", "\uFEFF&a b", "&a *a", "&a\n*a", "- &a\n- *a", "&a\n!t b", "!t &a b", "&a !t b",
    "!t\n&a b", "&a\n!t\nb", "[!t &a b, *a]", "{!t &a b: *a}", "&a: !t b", "? &a\n: *a", "&a]", "&a}", "*a]", "&a\n",
    "&x [*x]", "&x {a: *x}", "&x\n- *x", "!<tag:x,y!h!> a", "!<!> a", "!<tag:x>!y", "!!x!y", "!e!x!y", "!e! x", "!e!\nx" ]
end P100

namespace P100
def allRows : List String := (P99.allRows ++ own).eraseDups
end P100

namespace P101
def own : List String :=
  ["---\na", "--- a", "---", "---\n", "...", "...\n", "a\n...", "a\n...\nb", "---\na\n...",
   "---\na\n...\n---\nb", "---\n...\n", "--- ...", "---\n...", "---a", "...a", "... a",
   "%YAML 1.2\n---\na", "%TAG !e! tag:x,2000:\n---\n!e!a b", "%TAG ! tag:x,2000:\n---\n!a b",
   "%TAG !! tag:x,2000:\n---\n!!str b", "%TAG !e! tag:x:\n%YAML 1.2\n---\na",
   "%YAML 1.2\n%TAG !e! tag:x:\n---\na", "%TAG !a! tag:a:\n%TAG !b! tag:b:\n%TAG !c! tag:c:\n---\n!a!x !b!y",
   "%FOO bar\n---\na", "%TAG !e! tag:x:\n%FOO\n---\na", "%TAG !e! tag:x:\n---\na\n...\n%TAG !f! tag:y:\n---\nb",
   "%TAG !e! tag:x:\n---\na\n---\nb", "%TAG !e! tag:x:\n---\n...\n---\nb", "%TAG !e! tag:x: # c\n---\na",
   "%TAG !e-1! tag:x:\n---\na", "%TAG !e! tag:x:\n---\n%TAG !f! tag:y:\n---\nb",
   "\uFEFF---\na", "\uFEFFa\n...", "\uFEFF%TAG !e! tag:x:\n---\na", "\uFEFF%YAML 1.2\n---\na",
   "---\n- a\n- b\n...", "---\na: b\n---\nc: d", "--- |\n  x\n...", "--- !!str a", "--- &x a\n--- *x",
   "a\n---\nb", "a\n---\n...\n---\nb", "- a\n---\n- b", "a: b\n...\n---\nc: d",
   "%TAG !bad tag:x:\n---\na", "%TAG !e! tag:x: junk\n---\na", "a\n%TAG !e! tag:x:\n---\nb",
   "%TAG !e! tag:x:\n...", "%TAG !e! tag:x:\na", "%", "%TAG", "%TAG !e!", "%TAG !e! tag:x:",
   "%YAML 1.2\n%YAML 1.2\n---\na", "---\n%TAG !e! tag:x:\n---\na",
   -- separation after `%TAG`: none / tab / two spaces / none before the prefix
   "%TAG!e! tag:x:\n---\n!e!a b", "%TAGX !e! tag:x:\n---\na", "%TAG\t!e! tag:x:\n---\na",
   "%TAG  !e!  tag:x:\n---\na", "%TAG !e!tag:x:\n---\na", "%YAML 1.2 !e!\n---\na",
   -- handle shapes the lexer's `! word+ !` prefix read and the scanner's whole-run read could split on
   "%TAG !e!x! tag:x:\n---\na", "%TAG !e!! tag:x:\n---\na", "%TAG !!e! tag:x:\n---\na",
   "%TAG !e tag:x:\n---\na", "%TAG !-e! tag:x:\n---\n!-e!a b", "%TAG !e-1! tag:x:\n---\na",
   "%TAG !e!\n---\na", "%TAG\n---\na", "%TAG !e! tag:x: #c\n---\na", "%TAG !e! tag:x:\r\n---\na"]
end P101

namespace P101
def allRows : List String := (P100.allRows ++ own).eraseDups
end P101

namespace P102
def own : List String :=
  [-- nesting 0–3, empty / singleton, trailing commas, `,` after each kind
   "[]", "{}", "[a]", "{a: b}", "[a, b]", "{a: b, c: d}", "[a,]", "{a: b,}", "[,]", "[a,,b]",
   "[[]]", "[[[]]]", "[[[[]]]]", "{a: {b: {c: {}}}}", "[{}]", "{a: []}", "[[a], {b: c}]",
   "[a, [b, c], {d: e}, *x, &y z, !t w, \"q\", 'r', , ]", "[&a x, *a]", "[!!str a, !e!t b]",
   "{a, b: c, ? d : e, \"f\": 'g'}", "[a, b]: c", "? [a]\n: {b: c}", "- [a]\n- {b: c}",
   "{[a]: b}", "[{a: b}: c]", "[a\n, b\n]", "[\n  a,\n  b\n]", "{\n  a: b,\n  c: d\n}",
   "[a #c\n, b]", "[a, b] # tail", "---\n[a]\n...", "%TAG !e! tag:x:\n---\n[!e!a, b]",
   "[a, b, c, d]", "{a: 1, b: 2, c: 3}", "[[a, b], [c, d]]", "[a, b, c, d, e, f]",
   "{a: [b, c], d: {e: f, g: h}}", "[\"a\", \"b\", \"c\", 'd', 'e']", "[a, {b: c, d: e}, [f, g]]",
   "{? a : b, ? c : d}", "[*x, *y, *z]", "[&a 1, &b 2, &c 3]", "[a,b,c]", "{a: b,c: d}",
   -- closers / separators outside or against the wrong opener (refused)
   "]", "}", ",", "a]", "a}", "a,", "{a]", "[a}", "[a", "{a: b", "[a]]", "{a: b}}",
   -- quoted scalars: empty, escapes, folds, doubled quote, keys, flow / block context, BOM
   "\"\"", "''", "\"a\"", "'a'", "\"a b\"", "'a b'", "\"\\n\\t\\\\\\\"\"", "\"\\u0041\\x41\\U00000041\"",
   "'it''s'", "'''", "\"a\n  b\"", "'a\n b'", "\"a\\\n  b\"", "\"a\n\n  b\"", "\"a   \n   b\"",
   "k: \"v\"", "k: 'v'", "\"k\": v", "'k': v", "- \"a\"\n- 'b'", "[\"a\", 'b']", "{\"a\": 'b'}",
   "[\"a\", \"b\"]", "{'a': 'b', \"c\": \"d\"}", "\"a\": \"b\"", "? \"a\"\n: 'b'", "\"a\" # c",
   "\"a\"\n\"b\"", "--- \"a\"", "\"a\"\n---\n'b'", "\uFEFF\"a\"", "\uFEFF[a]", "&x \"a\"", "!!str 'a'",
   "\"\\q\"", "\"abc", "'abc", "\"a\nb", "k: \"a\n\nb\"", "\"a\\\"b\"", "'a\"b'", "\"a'b\"",
   -- quoted IMPLICIT KEYS spanning a line (review findings, slice (3) PR 1): the key twins'
   -- one-line premise is NOT always available — the scanner accepts these, and so do the encoded
   -- grammar (`TFlowMapEntry.implicitValue` / `TFlowSeqEntry.pairValue` read the key at `.flowIn`),
   -- `refLex` and `checkTokenGrammar`; the spec's `[154]` one-line rule for flow pairs is not encoded.
   "{\"a\n b\": c}", "[\"a\n b\": c]", "{'a\n b': c}", "\"a\n b\": c", "{\"a b\": c}", "{'a': b, \"c\n d\": e}"]
end P102

namespace P102
def allRows : List String := (P101.allRows ++ own).eraseDups
end P102

namespace P104
def own : List String :=
  ["[? a:]", "[:]", "[? ]", "[? :]", "{:}", "{? }", "{? :}", "{? a}", "{? a:}", "[a:]", "{a}",
   "[? a: b]", "{? a: b}", "[? a:, b]", "[:, a]", "[? , a]", "[? :, a]", "{:, a: b}", "{? , a: b}",
   "{? :, a: b}", "{? a, b: c}", "{? a:, b: c}", "[a:, b]", "{a, b}", "{a:, b}", "[? a, b]",
   "[a, b]", "{a: b, c: d}", "[[a], b]", "{a: {b: c}, d: e}", "[? a: b, c: d]", "{? a: b, c: d}",
   "[&x a, *x]", "{!t a: &y b, *y: c}", "[\"a\": b]", "{\"a\": b, 'c': d}"]
end P104

namespace P104
def allRows : List String := (P102.allRows ++ own).eraseDups
end P104

namespace P105
def own : List String :=
  ["[&a]", "[&a, b]", "{&a: v}", "[&a b]", "[&a [b]]", "[&a : b]", "[a, &x : b]", "{&a : b}",
   "[&a !t : b]", "[? &a : b]", "{? &a : b}", "[a, &x b : c]", "[!t a]", "[&a !t b]", "[? a : b]",
   "{? a : b}", "[\"a\":b]", "{\"a\":b}", "[&a b, c]", "{&a b: c}"]
end P105

namespace P105
def allRows : List String := (P104.allRows ++ own).eraseDups
end P105

namespace P106
def own : List String :=
  ["{&a}", "{&a, b: c}", "[!t]", "[&a !t, b]", "[[&a]]", "{a: &b}", "[&a, &b]", "{&a: &b}"]
end P106

namespace P106
def allRows : List String := (P105.allRows ++ own).eraseDups
end P106

namespace P107
def stepsOf (s : String) : Option (List (ScannerState × ScannerState)) := Id.run do
  let s0 := (ScannerState.mk' s).emit .streamStart
  let s0 := match s0.peek? with
    | some '\uFEFF' => s0.consumeBOM
    | _ => s0
  let mut sc := s0
  let mut acc : List (ScannerState × ScannerState) := []
  for _ in [0:(s.utf8ByteSize + 1) * 4] do
    match scanNextToken sc with
    | .error _ => return none
    | .ok none => return some acc.reverse
    | .ok (some s') => acc := (sc, s') :: acc; sc := s'
  return none
end P107

namespace P109
def own : List String :=
  ["{a: &x {b: c}}", "[&a {b: c}]", "[!t [a]]", "[&a !t [b]]", "[!t &a {}]", "[&a\n [b]]", "[&a[b]]",
   "{&a [b]: c}", "[&a {}]", "[[&a [b]]]", "{a: !t [b, c], d: e}", "[&a [b], &c {d: e}]"]
end P109

namespace P109
def allRows : List String := (P106.allRows ++ own).eraseDups
end P109

namespace P110
def own : List String :=
  ["&x a\n&y b", "&x a\n &y b", "a\n&x", "&x a\nb: c", "a\n b\n c", "k:\n- a", "k:\n  - a", "- a\n  b",
   "a: b\n c", "a:\n  b\n  c", "- a\n- b\n  c", "? a\n b\n: c", "k: a\n\n b", "k: a # c\n b", "- &x a\n  b",
   "&x\na", "k:\n  &x\n  a", "a\n---\nb"]
end P110

namespace P110
def allRows : List String := (P109.allRows ++ own).eraseDups
end P110

namespace P112
def own : List String :=
  ["[a\n b]", "[a\n  b, c\n d]", "{a: b\n c}", "{k: a\n  b}", "[a\n\n b]", "[a\n \n  b c\n  d]",
   "k: [a\n b]", "k: [a\n  b,\n  c]", "k: {x: a\n  b}", "k:\n  [a\n   b]", "k:\n  v: [a\n   b\n    c]",
   "k:\n  v: [a\n  b]", "k:\n  v:\n    [a\n     b]", "k:\n  v:\n    [a\n    b]",
   "- [a\n  b]", "- - [a\n    b]", "- k: [a\n   b]", "[[a\n  b], {c: d\n  e}]", "[a\n\tb]", "- {a: b\n   c: d\n   e}",
   "k: [a b\n c d\n e]", "k:\n  - [a\n    b\n    c]"]
end P112

namespace P112
def allRows : List String := (P110.allRows ++ own).eraseDups
end P112

namespace P113
def own : List String :=
  ["[&a b]", "[!!str b]", "[&a !!str b]", "{&a k: v}", "{k: &a v}", "[&a\n b]", "[&a # c\n b]", "[&a, b]", "[&a]",
   "[&b x, &a *b]", "[&b x, &a\n*b]", "[&b x, *b]", "{&b k: v, *b : w}", "[&b x, a *b]", "[a, &b c, *b]", "[\"a\" b]", "[a \"b\"]", "[a\n b]", "[a,\n b]",
   "k: &a\n  v", "k: !!str\n  v", "- &a\n  v", "&a\nv", "!!str\nv", "k: |\n  a", "- >\n  a", "--- |\n  a", "k: &a |\n  a",
   "[a]: b", "? a\n: b", "k:\n  - a\n  - b", "k: a # c", "[a # c\n]"]
end P113

namespace P113
def allRows : List String := (P112.allRows ++ own).eraseDups
end P113

namespace P118
def extraRows : List String :=
  ["a:\n  [&x\n    b]",
   "a:\n  {&x\n   !!str b: c}",
   "- [!!str\n   &y\n   v]"]
end P118

namespace P135
def extraRows : List String :=
  ["%TAG !a! x\n...", "%TAG !a! x", "%TAG !a! x\n# c\n---\na", "%TAG !a! x\n---\n...\n%TAG !b! y\n---\n",
   "---\n%TAG !a! x\n", "%YAML 1.2\n---\n", "a\n...\n%TAG !a! x\n---\nb", "%TAG ! x\n---\n", "%TAG !! x\n---\n",
   "%TAG !a! x\n%TAG !b! y\n---\n!a!t 1", "...\n%TAG !a! x\n---\n"]
end P135

namespace P269
def nodeLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with
  | some t => (match t.val with
    | .flowSequenceEnd | .flowMappingEnd => true
    | v => v.isNodeBody)
  | none => false
end P269

namespace P269
def finLastB (sc : ScannerState) : Bool :=
  nodeLastB sc || ((match sc.tokens.back? with | some t => t.val.isNodeProperty | none => false) &&
    (L4YAML.Scanner.danglingNodePos? sc).isSome)
end P269

namespace P269
def dashLeftB (sc : ScannerState) (n : Nat) : Bool :=
  match sc.tokens.back? with
  | some t => (match t.val with | .blockEntry => decide (t.pos.col < n) | _ => false)
  | none => false
end P269

namespace P146
def ad (s : ScannerState) : ScannerState :=
  if s.allowDirectives then { s with allowDirectives := false, documentEverStarted := true } else s
end P146

namespace P165
def entryLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with
  | some t => (match t.val with
    | .blockEntry | .key => true
    | .value => s.implicitValueLine != some s.line
    | _ => false)
  | none => false
end P165

namespace P166
def residueB (sc : ScannerState) : Bool := sc.directivesPresent || !(goOut sc.tokens.toList []).2.isEmpty
end P166

namespace P180
def nameOf (tk : YamlToken) : String := (((reprStr tk).splitOn " ").headD "").replace "L4YAML.YamlToken." ""
end P180

namespace P180
def armOf (pre post : ScannerState) : String :=
  if (post.tokens.toList.drop pre.tokens.size).all (fun x => x.val == YamlToken.placeholder) then "directive" else
  match post.tokens.toList.getLast?.map (·.val) with
  | none => "none"
  | some tk =>
    let n := nameOf tk
    if n == "documentStart" then "docStart" else if n == "documentEnd" then "docEnd"
    else if n == "blockEntry" then "dash" else if n == "key" then "question" else if n == "value" then "colon"
    else if n == "versionDirective" || n == "tagDirective" then "directive"
    else if ["anchor", "tag", "scalar", "alias"].contains n then "content" else "other:" ++ n
end P180

namespace P191
def lv (s : ScannerState) : List (Nat × Bool) :=
  ((s.indents.toList.drop 1).reverse.map FrameLevel.ofEntry).map fun e => (e.width, e.isSeq)
end P191

namespace P205
def prepS (sc : ScannerState) : ScannerState :=
  match scanNextToken_preprocess sc with
  | .ok (some (p, _)) => p
  | _ => sc
end P205

namespace P214
def contS (p : ScannerState) (c : Char) : ScannerState :=
  match scanNextToken_dispatchContent (P146.ad p) c with
  | .ok s => s
  | _ => p
end P214

namespace P222
def indS (p : ScannerState) (c : Char) : ScannerState :=
  match scanNextToken_dispatchBlockIndicators (P146.ad p) c with
  | .ok (some s) => s
  | _ => p
end P222

namespace P272
def before (cs : List Char) (off : Nat) : List Char := Id.run do
  let mut acc : List Char := []
  let mut n := 0
  for c in cs do
    if n < off then
      acc := acc ++ [c]
      n := n + c.utf8Size
  return acc
end P272

namespace P272
def tabB (prep : ScannerState) : Bool :=
  let pre := before prep.input.toList prep.offset
  (pre.drop (pre.length - prep.col)).contains '\t'
end P272

namespace P274
def bump (m : List (String × Nat)) (k : String) : List (String × Nat) :=
  match m.find? (·.1 == k) with
  | some _ => m.map fun (a, n) => if a == k then (a, n+1) else (a, n)
  | none => m ++ [(k, 1)]
end P274

namespace P278
def owed (rows : List String) : List (String × Nat) := Id.run do
  let mut m : List (String × Nat) := []
  for s in rows do
    match (if (scan s).toOption.isSome then P107.stepsOf s else none) with
    | some sts =>
      let mut prev : Option (ScannerState × ScannerState) := none
      for (pre, post) in sts do
        if pre.flowLevel == 0 && post.flowLevel == 0 && P180.armOf pre post == "colon" then
          match scanNextToken_preprocess pre, prev with
          | .ok (some (prep, _)), some (p, q) =>
            let inh := prep.simpleKey.pos.offset != prep.offset && prep.simpleKey.possible &&
              !(match prep.explicitKeyLine with | some l => l != prep.line | none => false)
            if inh && p.flowLevel == 0 && q.flowLevel == 0 && P180.armOf p q == "content" then
              match scanNextToken_preprocess p with
              | .ok (some (pp, c)) =>
                let same := p.col != 0 && pp.col + p.offset == p.col + pp.offset
                let white := same || (decide (p.offset + pp.col ≤ pp.offset) && P272.tabB pp)
                let atLeft := decide ((pp.col : Int) ≤ pp.currentIndent)
                let top := match P191.lv pp with | (w, sq) :: _ => !sq && w == pp.col | [] => false
                let k := (if c == '*' || c == '|' || c == '>' then "node " else "") ++
                  (if q.line != pp.line then "line " else "") ++
                  (if decide (0 < p.offset) && P269.nodeLastB p then "fin " else "") ++
                  (if decide (0 ≤ p.currentIndent) && (atLeft || P272.tabB pp) then "under " else "") ++
                  (if c == '&' || c == '!' then "prop " else "") ++
                  (if p.col == 0 && !p.allowDirectives then "ls " else "") ++
                  (if white then "white " else "") ++
                  (if atLeft && top then "stay " else "") ++
                  (if atLeft && !top then "left " else "")
                m := P274.bump m (if k == "" then "none" else k)
              | _ => pure ()
          | _, _ => pure ()
        prev := some (pre, post)
    | none => pure ()
  return m
end P278

namespace P278
def noTabB (s : ScannerState) : Bool :=
  (List.range (s.input.toList.length + 1)).all fun k =>
    L4YAML.Proofs.CouplingBridge.listByteSize (s.input.toList.take k) != s.offset ||
      !((s.input.toList.take k).drop (k - s.col)).contains '\t'
end P278

namespace P278
def topB (s : ScannerState) : Bool :=
  match levelsOf s with
  | l :: _ => !l.isSeq && l.width == s.col
  | [] => false
end P278

namespace P278
def seqTopB (s : ScannerState) : Bool :=
  match levelsOf s with
  | a :: b :: _ => a == FrameLevel.seq s.col && b == FrameLevel.map s.col
  | _ => false
end P278

namespace P278
def propB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with | some t => t.val.isNodeProperty | none => false
end P278

namespace P278
def clearB (sc s_prep s' : ScannerState) (c : Char) : Bool :=
  -- item 911: a property behind a property owes nothing (item 838 owed it at an open level's column)
  c != '|' && c != '>' &&
    s'.line == s_prep.line &&
    (sc.col == 0 || s_prep.col + sc.offset != sc.col + s_prep.offset) && noTabB s_prep &&
    ((topB s_prep || seqTopB s_prep) ||
      ((sc.offset == 0 || !P269.finLastB sc) && (sc.col != 0 || sc.allowDirectives) &&
        decide (s_prep.currentIndent < (s_prep.col : Int)))) &&
    !(s_prep.col == 0 && atDocumentBoundary s_prep)
end P278

namespace P281
def propClearB (sc s_prep s' : ScannerState) (c : Char) : Bool :=
  c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && s'.line == s_prep.line &&
    decide (s_prep.line ≤ sc.line) && sc.col != 0 && s_prep.offset != sc.offset
end P281

namespace P281
def propLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with
  | some t => (match t.val with | .anchor _ | .tag _ _ => true | _ => false)
  | none => false
end P281

namespace P285
def noRunTabB (sc s_prep : ScannerState) : Bool :=
  (List.range (sc.input.toList.length + 1)).all fun j =>
    (List.range (sc.input.toList.length + 1)).all fun k =>
      L4YAML.Proofs.CouplingBridge.listByteSize (sc.input.toList.take j) != sc.offset ||
        L4YAML.Proofs.CouplingBridge.listByteSize (sc.input.toList.take k) != s_prep.offset ||
        !((sc.input.toList.take k).drop j).contains '\t'
end P285

namespace P285
def compactClearB (sc s_prep s' : ScannerState) (c : Char) : Bool :=
  c != '|' && c != '>' && s'.line == s_prep.line &&
    !sc.allowDirectives && P165.entryLastB sc && decide (s_prep.line ≤ sc.line) && noRunTabB sc s_prep &&
    !P278.topB s_prep && P278.noTabB s_prep &&
    (sc.offset == 0 || !P269.finLastB sc) && (sc.col != 0 || sc.allowDirectives) &&
    decide (s_prep.currentIndent < (s_prep.col : Int)) && !P278.seqTopB s_prep &&
    !(s_prep.col == 0 && atDocumentBoundary s_prep)
end P285

namespace P287
def okU (x : Except ScanError Unit) : Bool := match x with | .ok _ => true | _ => false
end P287

namespace P287
def okN {α : Type} (x : Except ScanError (Option α)) : Bool := match x with | .ok none => true | _ => false
end P287

namespace P287
def preB (sc : ScannerState) (c : Char) : Bool :=
  match scanNextToken_preprocess sc with
  | .ok (some (_, c')) => c' == c
  | _ => false
end P287

namespace P287
def gatesB (sc p : ScannerState) (c : Char) : Bool :=
  okU (scanNextToken_checkDanglingNode sc p) && okU (scanNextToken_checkFlowValueIndent sc p) &&
    okN (scanNextToken_dispatchStructural p c) && okU (scanNextToken_checkNoPendingDirectives p) &&
    okU (scanNextToken_checkBareDocument p) && okN (scanNextToken_dispatchFlowIndicators (P146.ad p) c)
end P287

namespace P287
def contentArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && gatesB sc p c && okN (scanNextToken_dispatchBlockIndicators (P146.ad p) c) &&
    okU (scanNextToken_checkAdjacentValue (P146.ad p) c) && !p.directivesPresent &&
    ((P146.ad p).col != 0 || !atDocumentBoundary (P146.ad p))
end P287

namespace P287
def indicatorArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && gatesB sc p c && !okN (scanNextToken_dispatchBlockIndicators (P146.ad p) c) &&
    !p.directivesPresent
end P287

namespace P287
def isPh (t : Positioned YamlToken) : Bool := match t.val with | .placeholder => true | _ => false
end P287

namespace P287
def fullB (sc : ScannerState) : Bool :=
  match sc.tokens.toList.reverse with
  | _ :: rest => (match rest.dropWhile isPh with | t₁ :: _ => t₁.val.isNodeProperty | [] => false)
  | [] => false
end P287

namespace P287
def anchorLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with | some t => t.val.isAnchorProperty | none => false
end P287

namespace P287
def tagLastB (sc : ScannerState) : Bool :=
  match sc.tokens.back? with | some t => t.val.isTagProperty | none => false
end P287

namespace P287
def propMoreB (sc : ScannerState) (c : Char) : Bool :=
  c != '*' && !fullB sc && !(c == '&' && anchorLastB sc) && !(c == '!' && tagLastB sc)
end P287

namespace P287
def crossedPropB (p : ScannerState) : Bool :=
  (match prevRealIdx? p.tokens p.tokens.size with
    | some i => p.tokens[i]!.val.isNodeProperty && decide (p.tokens[i]!.pos.line < p.line)
    | none => false) && (runLineCrossPos? p.tokens).isNone
end P287

namespace P287
def stayRunB (p : ScannerState) : Bool :=
  match prevRealIdx? p.tokens p.tokens.size, trailingNodeRun? p.tokens with
  | some i, some (st, _) => p.tokens[i]!.val.isNodeProperty &&
      p.indents.any fun e => e.column == (p.tokens[st]!.pos.col : Int)
  | _, _ => false
end P287

namespace P287
def propDupB (sc p : ScannerState) (c : Char) : Bool :=
  !sc.allowDirectives && match prevRealIdx? p.tokens p.tokens.size with
    | some k => (c == '&' && p.tokens[k]!.val.isAnchorProperty) || (c == '!' && p.tokens[k]!.val.isTagProperty)
    | none => false
end P287

namespace P287
def realPrevB (p : ScannerState) : Bool :=
  match prevRealIdx? p.tokens p.tokens.size with
  | some i => !p.tokens[i]!.val.isNodeProperty
  | none => false
end P287

namespace P287
def openPropB (p : ScannerState) : Bool :=
  (match prevRealIdx? p.tokens p.tokens.size with
    | some k => p.tokens[k]!.val.isNodeProperty
    | none => false) && !p.simpleKeyAllowed && (danglingNodePos? p).isSome
end P287

namespace P287
def contentClearB (sc p : ScannerState) (c : Char) : Bool :=
  if decide (p.currentIndent < (p.col : Int)) then
    -- item 769: a body behind a property run that starts at an open level's column
    -- item 837: a property behind a property of its own kind
    !(p.col == 0 && atDocumentBoundary p) &&
    -- item 917: a node behind a property the scanner reads as dangling
    ((stayRunB p && c != '&' && c != '!' && !sc.allowDirectives) || propDupB sc p c ||
    (openPropB p && !sc.allowDirectives) ||
    ((sc.offset == 0 || !P269.finLastB sc) &&
      ((c != '&' && c != '!' && c != '*') || !P281.propLastB sc || propMoreB sc c) &&
      -- item 857: off the park's line start an under-run's tab is §6.1's
      (((sc.col != 0 || decide (sc.currentIndent < 0)) && p.peek? != some '#') || P278.noTabB p)))
  else
    -- item 769: a property behind a real token parks as the scanner's dangling node
    -- item 911: so a property behind a property of an earlier line
    -- item 912: the real token read behind the preprocess, so behind a dedent's `blockEnd`
    !sc.allowDirectives && (realPrevB p || crossedPropB p) &&
      p.indents.any fun e => e.column == (p.col : Int)
end P287

namespace P287
def keyColonB (sc : ScannerState) : Bool :=
  preB sc ':' && (let p := P205.prepS sc
    p.simpleKey.pos.offset != p.offset && p.simpleKey.possible &&
      (match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) &&
      (match scanNextToken_dispatchBlockIndicators (P146.ad p) ':' with | .ok (some _) => true | _ => false))
end P287

namespace P287
def markS (p : ScannerState) : ScannerState :=
  if atDocumentStart p then scanDocumentStart p else
    match scanDocumentEnd p with
    | .ok t => t
    | _ => p
end P287

namespace P287
def markerArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && okU (scanNextToken_checkDanglingNode sc p) && okU (scanNextToken_checkFlowValueIndent sc p) &&
    !p.inFlow && p.col == 0 &&
    (atDocumentStart p || (atDocumentEnd p && (match scanDocumentEnd p with | .ok _ => true | _ => false)))
end P287

namespace P287
def nextIsSepB (s : ScannerState) : Bool :=
  match s.peek? with
  | none => true
  | some ch => L4YAML.CharPredicates.isBlankBool ch || ch == ',' || ch == ']' || ch == '}' ||
      (ch == ':' && (match s.peekAt? 1 with
        | none => true
        | some n => L4YAML.CharPredicates.isBlankBool n || (s.inFlow && (n == ',' || n == ']' || n == '}'))))
end P287

namespace P287
def baseB (sc : ScannerState) : Bool := decide (sc.currentIndent < 0) && !P281.propLastB sc
end P287

namespace P287
def keyAtLevelB (sc : ScannerState) : Bool :=
  match levelsOf sc with | l :: _ => decide (sc.simpleKey.pos.col ≤ l.width) | [] => false
end P287

namespace P287
def colonClearB (sc p : ScannerState) : Bool :=
  if decide (p.currentIndent < (p.col : Int)) then
    ((p.simpleKey.pos.offset != p.offset && p.simpleKey.possible) ||
        ((sc.offset == 0 || !P269.finLastB sc) &&
          (P165.entryLastB sc || sc.col == 0 || p.col + sc.offset != sc.col + p.offset))) &&
      (match p.explicitKeyLine with
        | some l => l == p.line || ((p.simpleKey.pos.offset != p.offset || emptyKeyNested p) &&
            p.simpleKey.possible && p.simpleKey.pos.line != l)
        | none => true) &&
      (decide (p.currentIndent < (p.simpleKey.pos.col : Int)) || keyAtLevelB sc ||
        p.simpleKey.pos.offset == p.offset) &&
      ((match levelsOf sc with
          | l :: ks => l != FrameLevel.map sc.simpleKey.pos.col &&
            !(l == FrameLevel.seq sc.simpleKey.pos.col &&
              (match ks with | m :: _ => m == FrameLevel.map sc.simpleKey.pos.col | [] => false))
          | [] => true) ||
        decide ((p.simpleKey.pos.col : Int) = p.currentIndent) || !sc.simpleKey.possible ||
        p.simpleKey.pos.offset == p.offset) &&
      (p.simpleKey.pos.offset == p.offset || decide (p.offset < sc.offset + p.col)) else
    (match levelsOf p with
      | l :: ks => l == FrameLevel.map p.col ||
        (l == FrameLevel.seq p.col && (match ks with | m :: _ => m == FrameLevel.map p.col | [] => false))
      | [] => false) &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset)
end P287

namespace P287
def owedClearB (sc p : ScannerState) (c : Char) : Bool :=
  if decide (p.currentIndent < (p.col : Int)) then
    (sc.offset == 0 || !P269.finLastB sc) &&
      (sc.needIndentCheck || !nextIsSepB sc || P269.nodeLastB sc || P165.entryLastB sc || baseB sc ||
        sc.col == 0 || p.col + sc.offset != sc.col + p.offset) else
    ((match levelsOf p with
        | l :: ks => l == ({ width := p.col, isSeq := c == '-' } : FrameLevel) ||
          (c == '?' && l == FrameLevel.seq p.col &&
            (match ks with | m :: _ => m == FrameLevel.map p.col | [] => false))
        | [] => false) &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset)) ||
    -- item 729: the sequence at its key's column, `SeqAtResidue` refuted
    (c == '-' && decide (sc.currentIndent ≤ p.currentIndent) &&
      (match levelsOf p with | l :: _ => l == FrameLevel.map p.col | [] => false) &&
      !P269.nodeLastB sc && !P278.propB sc && !P269.dashLeftB sc p.col &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset))
end P287

namespace P287
def directiveArmB (sc : ScannerState) (c : Char) : Bool :=
  let p := P205.prepS sc
  preB sc c && c == '%' && okU (scanNextToken_checkDanglingNode sc p) &&
    okU (scanNextToken_checkFlowValueIndent sc p) && !p.inFlow && p.col == 0 &&
    !atDocumentStart p && !atDocumentEnd p
end P287

namespace P287
def keyOkB (s p t : ScannerState) (c : Char) : Bool :=
  t.simpleKeyAllowed || !keyColonB t ||
    (P278.clearB s p t c || P285.compactClearB s p t c ||
      -- item 759: a body over a line break whose key was saved at its start
      -- item 761: … or that stands on an implicit value's line
      (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
        (t.line != p.line || p.implicitValueLine == some p.line ||
          -- item 765: … or at the top sequence level's column
          (match p.indents.back? with
            | some top => top.isSequence && top.column == (p.col : Int)
            | none => false)))) ||
    (P278.propB s && P281.propClearB s p t c)
end P287

namespace P287
def aheadB (t : ScannerState) : Bool :=
  !P278.propB t ||
    match scanNextToken_preprocess t, scanNextToken t with
    | .ok (some (p, c)), .ok (some u) => u.simpleKeyAllowed || !P281.propClearB t p u c || !keyColonB u
    | _, _ => true
end P287

namespace P287
def propStepClearB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) =>
    let p := P205.prepS s
    (c == '&' || c == '!') && contentArmB s c &&
      (P278.clearB s p (P214.contS p c) c || P285.compactClearB s p (P214.contS p c) c)
  | _ => false
end P287

namespace P287
def propRunClearB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) =>
    (c == '&' || c == '!') && contentArmB s c && !decide (s.line < p.line) && s.col != 0 &&
      p.offset != s.offset && !fullB s && !(c == '&' && anchorLastB s) &&
      !(c == '!' && tagLastB s)
  | _ => false
end P287

namespace P287
def stepOkB (s : ScannerState) : Option ScannerState :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) =>
    let p := P205.prepS s
    if contentArmB s c then
      let t := P214.contS p c
      if contentClearB s p c && keyOkB s p t c && t.flowLevel == 0 then some t else none
    else if c == ':' && indicatorArmB s ':' then
      let t := P222.indS p ':'
      if colonClearB s p && (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0
      then some t else none
    else if (c == '-' || c == '?') && indicatorArmB s c then
      let t := P222.indS p c
      if owedClearB s p c && (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0 then some t else none
    else if markerArmB s c then
      let t := markS p
      if (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0 then some t else none
    else if directiveArmB s c then
      match scanDirective p with
      | .ok t =>
        if (t.col != 0 || t.simpleKeyAllowed) && (t.simpleKeyAllowed || !keyColonB t) && t.flowLevel == 0
        then some t else none
      | _ => none
    else none
  | _ => none
end P287

namespace P287
def flowOpenClearB (s p : ScannerState) : Bool :=
  !P166.residueB s && (s.offset == 0 || !P269.finLastB s) &&
    (((s.col != 0 || decide (s.currentIndent < 0)) && p.peek? != some '#') || P278.noTabB p) &&
    decide (L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf s ≤ p.col)
end P287

namespace P287
def ksClearB (s : ScannerState) : Bool :=
  let p := P205.prepS s
  -- item 775: at a mapping level's column the open owes the later entry's residue alone;
  -- so under the sequence at its key's column (`SeqTop`)
  if P278.topB p || P278.seqTopB p then
    !s.directivesPresent && P278.noTabB p && (s.col == 0 || p.col + s.offset != s.col + p.offset)
  else
  -- item 857: the key's white run reads the tab still
  flowOpenClearB s p && P278.noTabB p && (s.col != 0 || s.allowDirectives) &&
    (s.col == 0 || p.col + s.offset != s.col + p.offset ||
      -- item 749: the compact key's line behind a `-` / `?` (`CompactGuard` refuted)
      (!s.allowDirectives && P165.entryLastB s && decide (p.line ≤ s.line) && P285.noRunTabB s p &&
        !P278.topB p)) &&
    decide (p.currentIndent < (p.col : Int))
end P287

namespace P287
def slotOpenB (p t : ScannerState) : Bool :=
  p.indents.any (fun e => e.column == (t.tokens[p.tokens.size]!.pos.col : Int)) &&
    (propsRunStart p.tokens p.tokens.size == p.tokens.size ||
      match prevRealIdx? p.tokens (propsRunStart p.tokens p.tokens.size) with
      | some j => p.tokens[j]!.val.offersNodeSlot
      | none => false)
end P287

namespace P287
def propOpenB (p : ScannerState) : Bool :=
  (match prevRealIdx? p.tokens p.tokens.size with
    | some k => p.tokens[k]!.val.isNodeProperty
    | none => false) && !p.simpleKeyAllowed && (danglingNodePos? p).isSome
end P287

namespace P287
def propOpenClearB (s : ScannerState) : Bool :=
  let p := P205.prepS s
  decide (p.line ≤ s.line) && s.col != 0 && p.offset != s.offset && s.simpleKey.pos.line == p.line
end P287

namespace P287
def nextFlag (s : ScannerState) (b : Bool) (s' : ScannerState) : Bool :=
  if s.flowLevel == 0 then
    if decide (1 ≤ s'.flowLevel) then !(ksClearB s || (!s.directivesPresent && b && propOpenClearB s))
    else propStepClearB s || (b && propRunClearB s)
  else b && s'.flowLevel != 0
end P287

namespace P287
def stepB (s : ScannerState) (b : Bool) : Option ScannerState :=
  if s.flowLevel == 0 then
    match stepOkB s with
    | some t => if aheadB t || propStepClearB s || (b && propRunClearB s) then some t else none
    | none =>
      match scanNextToken_preprocess s, scanNextToken s with
      | .ok (some (p, c)), .ok (some t) =>
        if decide (1 ≤ t.flowLevel) && (c == '[' || c == '{') &&
            (flowOpenClearB s p || (!P166.residueB s && (slotOpenB p t || propOpenB p))) then some t else none
      | _, _ => none
  else
    match scanNextToken s with
    | .ok (some t) =>
      if (t.flowLevel == 0 && ((t.col == 0 && !t.simpleKeyAllowed) || (b && !t.simpleKeyAllowed && keyColonB t) ||
        !aheadB t))
      then none else some t
    | _ => none
end P287

namespace P287
def walk : Nat → ScannerState → Bool → Bool
  | 0, _, _ => false
  | n + 1, s, b => okN (scanNextToken s) ||
      (match stepB s b with | some t => walk n t (nextFlag s b t) | none => false)
end P287

namespace P287
def stopOf (s : ScannerState) : String :=
  match scanNextToken_preprocess s with
  | .ok (some (_, c)) =>
    let p := P205.prepS s
    if contentArmB s c then
      let t := P214.contS p c
      if !contentClearB s p c then
        (if !(s.offset == 0 || !P269.finLastB s) then "content: behind a finished node"
          else if c == '&' || c == '!' || c == '*' then "content: property or alias"
          else if !decide (p.currentIndent < (p.col : Int)) then "content: at or left of the top level"
          else "content: under the floor or behind a tab")
      else if !keyOkB s p t c then "content: the key's side"
      else if !(aheadB t || propStepClearB s) then "content: a property no key's state is behind" else "content: into flow"
    else if indicatorArmB s c then
      (if c == ':' then (if !colonClearB s p then
          (if (p.simpleKey.pos.offset == p.offset || !p.simpleKey.possible) && !(s.offset == 0 || !P269.finLastB s) then "colon: self-saved behind a finished node"
            else if (p.simpleKey.pos.offset == p.offset || !p.simpleKey.possible) && !(s.needIndentCheck || !nextIsSepB s || P269.nodeLastB s) then "colon: self-saved behind a separator"
            else if !decide (p.currentIndent < (p.col : Int)) then "colon: at or left of the top level"
            else if !decide (p.currentIndent < (p.simpleKey.pos.col : Int)) then "colon: key at the top level"
            else if !decide (p.offset < s.offset + p.col) then "colon: a line start behind the park"
            else "colon: other")
          else "colon: the key's side")
        else if decide (p.currentIndent < (p.col : Int)) then
          (if !(s.offset == 0 || !P269.finLastB s) then s!"indicator {c}: right of the top level behind a finished node"
            else if !(s.needIndentCheck || !nextIsSepB s || P269.nodeLastB s) then s!"indicator {c}: right of the top level on a `:` park's or a property's line"
            else s!"indicator {c}: right of the top level, other")
        else if !(match levelsOf p with | l :: _ => l == ({ width := p.col, isSeq := c == '-' } : FrameLevel) | [] => false) then
          s!"indicator {c}: no level of its kind at its column"
        else if !(s.needIndentCheck || !nextIsSepB s || P269.nodeLastB s) then s!"indicator {c}: at its level behind a separator"
        else s!"indicator {c}: at its level on the node's line")
    else if markerArmB s c then "marker: the key's side"
    else if c == '%' then "directive"
    else if s.flowLevel != 0 then "flow: the base close"
    else if !(c == '[' || c == '{') then "flow: other"
    else if P166.residueB s then "flow open: residue"
    else if !(s.offset == 0 || !P269.finLastB s) then "flow open: behind a finished node"
    else "flow open: under the floor or behind a tab"
  | _ => "refused"
end P287

namespace P287
def firstStop : Nat → ScannerState → Bool → String
  | 0, _, _ => "fuel"
  | n + 1, s, b => if okN (scanNextToken s) then "clear" else
      match stepB s b with | some t => firstStop n t (nextFlag s b t) | none => stopOf s
end P287

namespace P287
def tally (rows : List String) : List (String × Nat) := Id.run do
  let mut m : List (String × Nat) := []
  for r in rows do
    if (scan r).toOption.isSome then
      m := P274.bump m (firstStop ((r.utf8ByteSize + 1) * 4) (scanSeed r) false)
  return m
end P287

namespace P287
def corpus : List (String × Nat) := tally (P113.allRows ++ P118.extraRows ++ P135.extraRows)
end P287

namespace P287
def clearB (r : String) : Bool := walk ((r.utf8ByteSize + 1) * 4) (scanSeed r) false
end P287

namespace P287
def stop (r : String) : String := firstStop ((r.utf8ByteSize + 1) * 4) (scanSeed r) false
end P287

namespace P737
def parses (r : String) : Bool := match L4YAML.TokenParser.parseYaml r with | .ok _ => true | .error _ => false
end P737

namespace P739
def gen (al : List Char) : Nat → List String
  | 0 => [""]
  | n + 1 => (gen al n).flatMap fun w => al.map fun c => w.push c
end P739

namespace P739
def tally (al : List Char) : Nat × List (String × Nat) := Id.run do
  let mut m : List (String × Nat) := []
  let mut acc := 0
  for r in (List.range 5).flatMap (gen al) do
    if (scan r).toOption.isSome && P737.parses r then
      acc := acc + 1
      let l := P287.firstStop ((r.utf8ByteSize + 1) * 4) (scanSeed r) false
      if l != "clear" then m := P274.bump m l
  return (acc, m)
end P739

namespace P757
def stopsAll (r : String) : List String := Id.run do
  let mut s := scanSeed r
  let mut b := false
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      if (P287.stepB s b).isNone then out := out ++ [P287.stopOf s]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out
end P757

namespace P757
def tally (al : List Char) : List (String × Nat × Nat) := Id.run do
  let mut m : List (String × Nat × Nat) := []
  for r in (List.range 5).flatMap (P739.gen al) do
    let ls := stopsAll r
    if !ls.isEmpty then
      let acc := (scan r).toOption.isSome
      for l in ls.eraseDups do
        match m.find? (·.1 == l) with
        | some _ =>
          m := m.map fun e => if e.1 == l then (l, e.2.1 + (if acc then 1 else 0), e.2.2 + (if acc then 0 else 1)) else e
        | none => m := m ++ [(l, (if acc then 1 else 0), (if acc then 0 else 1))]
  return m
end P757

namespace P757
def noColonWhy (t : ScannerState) : String :=
  if !P287.preB t ':' then "no `:` next" else
    let p := P205.prepS t
    if p.simpleKey.pos.offset == p.offset then "the key saved at the `:`"
    else if !p.simpleKey.possible then "no key possible"
    else if !(match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) then
      "a `?` pending on the key's line"
    else "the `:` refused"
end P757

namespace P757
def valueParkB (s p : ScannerState) : Bool :=
  (match s.tokens.back? with | some t => (match t.val with | .value => true | _ => false) | none => false) &&
    p.line == s.line && s.implicitValueLine != some s.line
end P757

namespace P757
def openSideArmsP (r : String) : List (String × Bool) := Id.run do
  let mut s := scanSeed r
  let mut b := false
  let mut v := false
  let mut out : List (String × Bool) := []
  let mut vo := false
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        let right := decide (p.currentIndent < (p.col : Int))
        let vp := valueParkB s p
        if s.flowLevel == 0 && t.flowLevel == 0 then
          if P287.contentArmB s c then
            if !P269.nodeLastB s then
              let prop := c == '&' || c == '!' || c == '*'
              out := out ++ [((if !P287.contentClearB s p c then "contentRest | STOP"
                else if !right then "contentRest | at or left of the top level: on an open level's column"
                else if P287.stayRunB p && c != '&' && c != '!' && !s.allowDirectives then "contentRest | right: a body behind a run at an open level's column"
                else if P287.propDupB s p c then "contentRest | right: a property behind one of its kind"
                else if !prop then "contentRest | right: a body"
                else if !P281.propLastB s then "contentRest | right: a property or alias behind no property"
                else "contentRest | right: a property behind a run"), vp)]
            if !t.simpleKeyAllowed then
              out := out ++ [((if !P287.keyOkB s p t c then "key | STOP"
                else if !P287.keyColonB t then s!"key | no inherited key's `:`: {noColonWhy t}"
                else if P278.clearB s p t c then "key | `KeyOwed` refuted (`clearB`)"
                else if P285.compactClearB s p t c then "key | `KeyOwed` refuted (`compactClearB`)"
                else if P278.propB s && P281.propClearB s p t c then "key | `PropOwed` refuted"
                else "key | a body over a break, on a value's line or at the sequence's column"), vp)]
          else if (c == '-' || c == '?') && P287.indicatorArmB s c && !P269.nodeLastB s then
            out := out ++ [((if !P287.owedClearB s p c then "indicatorRest | STOP"
              else if right then "indicatorRest | right of the top level"
              else "indicatorRest | at or left of the top level"), vp)]
          else if c == ':' && P287.indicatorArmB s ':' then
            out := out ++ [((if !P287.colonClearB s p then
                (if P269.nodeLastB s then "colonRest | STOP behind a node" else "colonRest | STOP behind no node")
              else if P269.nodeLastB s then
                (if right then "colonRest | behind a node, right of the top level" else "colonRest | behind a node, at or left of the top level")
              else if right then "colonRest | behind no node, right of the top level"
              else "colonRest | behind no node, at or left of the top level"), vp)]
          -- `SideAheadRest`: off `PropValueStep` and `PropSeqStep`
          let pv := (c == '&' || c == '!') && P287.contentArmB s c && p.simpleKeyAllowed &&
            (p.implicitValueLine == some p.line ||
              (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false))
          if !pv && P278.propB t then
            out := out ++ [((
              match scanNextToken_preprocess t, scanNextToken t with
              | .ok (some (q, d)), .ok (some u) =>
                if u.simpleKeyAllowed then "aheadRest | the next step leaves the key allowed"
                else if !P287.keyColonB u then s!"aheadRest | no inherited key's `:` behind the next step: {noColonWhy u}"
                else if !P281.propClearB t q u d then "aheadRest | `PropOwed` at the next step"
                else if P287.propStepClearB s then "aheadRest | the property's `KeyOwed` refuted"
                else if b && P287.propRunClearB s then "aheadRest | the run's `PropRunOwed` refuted"
                else "aheadRest | STOP"
              | _, _ => "aheadRest | no next step"), vp)]
        if s.flowLevel == 0 && t.flowLevel != 0 then
          vo := vp
          v := (p.simpleKeyAllowed && p.implicitValueLine == some p.line) || (p.simpleKeyAllowed &&
            (match p.indents.back? with | some e => e.isSequence && e.column == (p.col : Int) | none => false))
        if s.flowLevel != 0 && t.flowLevel == 0 && b && !v then
          out := out ++ [((if t.simpleKeyAllowed then "closeKeyRest | the key allowed behind the close"
            else if !P287.keyColonB t then s!"closeKeyRest | no inherited key's `:`: {noColonWhy t}"
            else "closeKeyRest | STOP"), vo)]
      | _ => pure ()
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out
end P757

namespace P757
def openSideArms (r : String) : List String := (openSideArmsP r).map (·.1)
end P757

namespace P757
def openSideTally (n : Nat) (al : List Char) : List (String × Nat × Nat) := Id.run do
  let mut m : List (String × Nat × Nat) := []
  for r in (List.range n).flatMap (P739.gen al) do
    let ls := openSideArms r
    if !ls.isEmpty then
      let acc := (scan r).toOption.isSome
      for l in ls do
        match m.find? (·.1 == l) with
        | some _ =>
          m := m.map fun e => if e.1 == l then (l, e.2.1 + (if acc then 1 else 0), e.2.2 + (if acc then 0 else 1)) else e
        | none => m := m ++ [(l, (if acc then 1 else 0), (if acc then 0 else 1))]
  return m.mergeSort (fun a b => a.1 ≤ b.1)
end P757

namespace P757
def openSideStops (n : Nat) (al : List Char) : List (String × Bool × Bool × List String) :=
  ((List.range n).flatMap (P739.gen al)).filterMap fun r =>
    let l := (openSideArms r).filter fun x => (x.splitOn "STOP").length > 1
    if l.isEmpty then none else some (r, (scan r).toOption.isSome, (L4YAML.TokenParser.parseYaml r).toOption.isSome, l)
end P757

namespace P757
def openSideStopsBehind (pre : String) (n : Nat) (al : List Char) : List (String × Nat × Nat × String) :=
  let st := (((List.range n).flatMap (P739.gen al)).map (pre ++ ·)).filterMap fun r =>
    let l := (openSideArms r).filter fun x => (x.splitOn "STOP").length > 1
    if l.isEmpty then none else some (r, (scan r).toOption.isSome, l)
  ((st.flatMap (·.2.2)).eraseDups).map fun l =>
    let acc := st.filter fun r => r.2.1 && r.2.2.contains l
    let ref := st.filter fun r => !r.2.1 && r.2.2.contains l
    (l, acc.length, ref.length, ((acc ++ ref).head?.map (·.1)).getD "")
end P757

namespace P757
def openSideParksBehind (pre : String) (n : Nat) (al : List Char) :
    List (String × Nat × Nat × Nat × String) × Nat × Nat :=
  let isStop := fun (x : String) => (x.splitOn "STOP").length > 1
  let st := (((List.range n).flatMap (P739.gen al)).map (pre ++ ·)).map fun r =>
    (r, (scan r).toOption.isSome, openSideArmsP r)
  let labs := (((st.flatMap (·.2.2)).filter (isStop ·.1)).map (·.1)).eraseDups
  (labs.map fun l =>
    let acc := (st.filter (·.2.1)).flatMap fun r => (r.2.2.filter (·.1 == l)).map fun x => (r.1, x.2)
    let ref := (st.filter (!·.2.1)).flatMap fun r => (r.2.2.filter (·.1 == l)).map fun x => (r.1, x.2)
    (l, acc.length, ref.length, ((acc ++ ref).filter (·.2)).length,
      ((((acc ++ ref).filter (!·.2)).head?).map (·.1)).getD ""),
   ((st.flatMap (·.2.2)).filter fun x => x.2 && !isStop x.1).length, ((st.flatMap (·.2.2)).filter (·.2)).length)
end P757

namespace P879
def pop (n : Nat) : List String := (List.range n).flatMap (P739.gen ['?', ':', '-', ' ', '\n', 'a'])
end P879

namespace P901
def prefixes : List String := ["&a a: b\n", "&a a:\n  ", "- &a a\n- ", "&a a: b\n?\n: ", "&a a: b\n? "]
end P901

namespace P901
def pop (n : Nat) : List String :=
  ((List.range n).flatMap (P739.gen ['a', ':', '-', ' ', '\n', '*', '&', '?'])).flatMap fun r => prefixes.map (· ++ r)
end P901

namespace P901
def popF (n : Nat) : List String :=
  ((List.range n).flatMap (P739.gen ['a', ':', '*', '[', ']', ' ', '\n', '&'])).flatMap fun r => prefixes.map (· ++ r)
end P901

namespace P901
def keyRows (r : String) : List (Char × String) := Id.run do
  let mut s := scanSeed r
  let mut out : List (Char × String) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !t.simpleKeyAllowed then
          let unowed := P278.clearB s p t c || P285.compactClearB s p t c || (P278.propB s && P281.propClearB s p t c)
          out := out ++ [(c,
            if P287.keyColonB t then (if unowed then "`:` next, not owed" else if P287.keyOkB s p t c then "`:` next, saved" else "STOP")
            else if unowed then "not owed"
            else s!"owed, {P757.noColonWhy t}")]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out
end P901

namespace P901
def cls (c : Char) : Char :=
  if c == '&' || c == '!' then '&' else if c == '*' || c == '|' || c == '>' || c == '"' || c == '\'' then c else 'a'
end P901

namespace P901
def hist (rs : List String) : List (Bool × Char × String × Nat) :=
  let rows := rs.flatMap fun r => let ok := P737.parses r; (keyRows r).map fun (c, a) => (ok, cls c, a)
  let ks := [true, false].flatMap fun ok => ['a', '&', '*', '|', '>', '"', '\''].flatMap fun c =>
    ["`:` next, not owed", "`:` next, saved", "STOP", "not owed", "owed, no `:` next", "owed, the key saved at the `:`",
      "owed, no key possible", "owed, a `?` pending on the key's line", "owed, the `:` refused"].map fun a => (ok, c, a)
  ks.filterMap fun k => let n := (rows.filter (· == k)).length; if n == 0 then none else some (k.1, k.2.1, k.2.2, n)
end P901

namespace P901
def stops (rs : List String) : List ((Bool × String) × Nat) :=
  rs.foldl (fun m r => let ok := P737.parses r
    (((P757.openSideArms r).filter fun x => (x.splitOn "STOP").length > 1).eraseDups).foldl (fun m a => let k := (ok, a)
    match m.find? (·.1 == k) with
    | some _ => m.map fun x => if x.1 == k then (x.1, x.2 + 1) else x
    | none => m ++ [(k, 1)]) m) []
end P901
-- Replay the precise first-stop walk on the published populations.
def hist (rs : List String) : List (String × Nat) :=
  let ss := (rs.filter P737.parses).map P287.stop
  ss.eraseDups.map fun s => (s, (ss.filter (· == s)).length)
#eval P757.openSideTally 5 ['a', ':', '-', '?', ' ', '\n', '[', ']', '&', '!']
#eval P757.openSideStops 6 ['a', ':', '-', '?', ' ', '\n', '[', ']', '&', '!']
#eval P757.openSideStopsBehind "a: b\n" 5 ['a', ':', '-', '?', ' ', '\n', '[', ']', '&', '!']
#eval P757.openSideParksBehind "? ?\n  : " 5 ['a', ':', '-', '?', ' ', '\n', '[', ']', '&', '!']
end Tests.AdversarialInstantiation
