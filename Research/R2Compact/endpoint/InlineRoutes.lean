import L4YAML.Parser.IndexedComposition
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner L4YAML.Proofs L4YAML.TokenParser
namespace InlineRoutes
def sample (key item : String) :=
  "---\n?\n  ? f\n  :\n    ? " ++ key ++ "\n    : -" ++ item ++ "\n  ? b\n: d\n? t\n: u\n"

def states : Nat → ScannerState → List ScannerState
  | 0, _ => []
  | k+1,s => s :: ((scanNextToken s).toOption.join.map (states k)).getD []

def row (key item : String) :=
  let src := sample key item
  let t := (states 75 ((ScannerState.mk' src).emit .streamStart)).map
    fun s => (s.line,s.col, RegisterWitness.markedCols s)
  let old := (parseYamlRaw src).toOption.map Array.size == some 1
  let ix := (Indexed.parseYamlRawIx src).toOption.map Array.size == some 1
  (key,item,old,ix,t.contains (6,5,[0,2]),t.contains (7,1,[]),t.filter (fun v => v.1 == 5))
def keys := ["g","[]","{}","&k []","&k {}","[g]","{g: h}"]
def items := ["", " x"," &a x"," !local x"," &a !local x"," !local &a x"]
def good := keys.flatMap (fun k => items.map (row k))
def bad := ["[}","{]","&k [}","&k {]"].flatMap (fun k => items.map (row k))
#guard good.all (fun (_,_,a,b,q,v,_) => a && b && q && v)
#guard bad.all (fun (_,_,a,b,_,_,_) => !a && !b)
#eval (good.length,bad.length,good)
end InlineRoutes
