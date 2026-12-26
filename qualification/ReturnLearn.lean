import L4YAML.Scanner.Scanner
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
namespace ScalarLearning

def bit (b : Bool) (n : Nat) := if b then n else 0
def features (w : String) (xs : List Char) :=
  let h := xs.head?
  let n := xs[1]?
  bit h.isNone 1 + bit (h==some '#') 2 + bit (!w.isEmpty) 4 +
  bit (h==some ':') 8 + bit n.isNone 16 + bit (n.any isBlankBool) 32 +
  bit (h.any isFlowIndicatorBool) 64 + bit (w.contains '\t') 128

def observe (pre w : String) (xs : List Char) : Nat × Bool :=
  let s := ScannerState.mk' (pre ++ w ++ String.ofList xs)
  (features w xs, match scanPlainScalar s with
   | .ok t => t.offset == pre.length + w.length
   | .error _ => false)

def samples (prefixes whites heads followers : List String) :=
  prefixes.flatMap fun p => whites.flatMap fun w =>
    observe p w [] :: heads.flatMap fun h => followers.map fun n => observe p w (h++n).toList

def minimal (rows : List (Nat × Bool)) :=
  let pairs := (rows.flatMap fun a => rows.filterMap fun b =>
    if a.2 && !b.2 then some (a.1 ^^^ b.1) else none).eraseDups
  let ok := (List.range 256).filter fun m => pairs.all fun p => m &&& p != 0
  ok.filter fun m => !(ok.any fun n => n != m && n &&& m == n)

/- Enumerate monotone clauses only after discovering the separating
   features. Require the resulting classifier to cover every positive. -/
def clauses (rows : List (Nat × Bool)) (mask : Nat) :=
  let ok := (List.range 256).filter fun m => m &&& mask == m &&
    rows.any (fun r => r.1 &&& m == m) && rows.all (fun r => r.1 &&& m != m || r.2)
  ok.filter fun m => !(ok.any fun n => n != m && n &&& m == n)

def train := (samples ["x"] [""," ","\t"] ["a",":","#","]",","] ["","a"," ",":","#"]).eraseDups
def test := samples ["xy","a#b","a:b","?x","-x"] ["","  "," \t","\t ","\t\t"]
  ["z",":","#","@","&","!","?","-","[","]","{","}",",","~","é","π","🚀"]
  ["","[","]","\t","\r","\n","\r\n","#","z","{}","α","🚀"]
end ScalarLearning
open ScalarLearning

def main : IO Unit := do
  let ms := minimal train
  let rules := clauses train (ms.headD 0)
  let wrong := (train ++ test).filter fun r => (rules.any fun m => r.1 &&& m == m) != r.2
  IO.println s!"train={train.length} minimal={ms} clauses={rules} test={test.length} wrong={wrong.length}"
  for b in [1,2,4,8,16,32] do
    let pairs := train.flatMap fun a => train.filterMap fun d =>
      if a.2 && !d.2 && (a.1 ^^^ d.1) == b then some (a.1,d.1) else none
    IO.println s!"{b} {repr pairs.head?}"
  if !wrong.isEmpty then throw (IO.userError s!"inspect {repr (wrong.take 4)}")
