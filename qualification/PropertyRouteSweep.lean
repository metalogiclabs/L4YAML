import DoublePropertyWitness
import CloseKeyRoute
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackCover
open L4YAML.Tests.Guards.IndicatorCounterexample (gatesB okN okU)
open L4YAML.Tests.Guards.DoublePropertyWitness (fullB)
namespace PropertyRouteSweep

def lastVal (s : ScannerState) := s.tokens.back?.map (·.val)
def propertyLast (s : ScannerState) : Bool := match lastVal s with | some t => t.isNodeProperty | none => false
def firstOrigin (s p : ScannerState) (c : Char) : Bool :=
  s.flowLevel == 0 && decide (0 < s.col) && decide (0 ≤ s.currentIndent) &&
  (lastVal s == some .value || lastVal s == some .key) &&
  (c == '&' || c == '!') && decide (p.currentIndent < (p.col : Int))
def moreOrigin (s p : ScannerState) (c : Char) : Bool :=
  s.flowLevel == 0 && decide (0 < s.col) && !fullB s &&
  (match lastVal s with | some t => (c == '!' && t.isAnchorProperty) || (c == '&' && t.isTagProperty) | none => false) &&
  decide (p.currentIndent < (p.col : Int))
def actualContent (s p : ScannerState) (c : Char) : Bool :=
  gatesB s p c && okN (scanNextToken_dispatchBlockIndicators (adOf p) c) &&
  okU (scanNextToken_checkAdjacentValue (adOf p) c) && !p.directivesPresent &&
  ((adOf p).col != 0 || !atDocumentBoundary (adOf p))
def seqAtProp (s p t : ScannerState) (c : Char) : Bool :=
  s.flowLevel == 0 && t.flowLevel == 0 && c == '-' && decide ((p.col : Int) ≤ p.currentIndent) &&
  decide (s.currentIndent ≤ p.currentIndent) && propertyLast s &&
  (match levelsOf p with | f :: _ => decide (f = FrameLevel.map p.col) | [] => false) &&
  (match scanNextToken_dispatchBlockIndicators (adOf p) c with | .ok (some _) => true | _ => false)
structure Counts where
  inputs : Nat := 0
  accepted : Nat := 0
  propSeqSteps : Nat := 0
  covered : Nat := 0
  missed : Nat := 0
  witnesses : List String := []
  deriving Repr, Inhabited, BEq

def row (a : Counts) (r : String) : Counts := Id.run do
  let mut a := {a with inputs := a.inputs+1}
  if !(parseYaml r).toOption.isSome then return a
  a := {a with accepted := a.accepted+1}
  let mut s := scanSeed r
  let mut route := false
  let mut fuel := (r.utf8ByteSize+1)*4
  while fuel>0 do
    fuel := fuel-1
    match scanNextToken s, scanNextToken_preprocess s with
    | .ok (some t), .ok (some (p,c)) =>
      if seqAtProp s p t c then
        a := {a with propSeqSteps := a.propSeqSteps+1, covered := a.covered+(if route then 1 else 0), missed := a.missed+(if route then 0 else 1), witnesses := if !route && a.witnesses.length<16 then a.witnesses++[r] else a.witnesses}
      route := actualContent s p c && (firstOrigin s p c || (route && moreOrigin s p c))
      s := t
    | _,_ => fuel := 0
  return a

def gen (alpha : List Char) : Nat → List String
  | 0 => [""]
  | n+1 => (gen alpha n).flatMap fun s => alpha.map fun c => s.push c

def prefixes := ["&a a: b\n", "&a a:\n  ", "- &a a\n- ", "&a a: b\n?\n: ", "&a a: b\n? "]
def anchoredBlock := ((List.range 5).flatMap (gen ['a', ':', '-', ' ', '\n', '*', '&', '?'])).flatMap fun r => prefixes.map (· ++ r)
def anchoredFlow := ((List.range 5).flatMap (gen ['a', ':', '*', '[', ']', ' ', '\n', '&'])).flatMap fun r => prefixes.map (· ++ r)
def suffixes := (List.range 5).flatMap (gen ['a', ':', '-', '?', ' ', '\n', '[', ']', '&', '!'])
def direct := (List.range 6).flatMap (gen ['a', ':', '-', '?', ' ', '\n', '[', ']', '&', '!'])
def expected (inputs accepted propSeqSteps : Nat) : Counts :=
  { inputs := inputs, accepted := accepted, propSeqSteps := propSeqSteps, covered := propSeqSteps, missed := 0, witnesses := [] }
#eval do
  let a := anchoredBlock.foldl row {}
  let b := anchoredFlow.foldl row {}
  let c := direct.foldl row {}
  unless a == expected 23405 12540 18 do throw (IO.userError s!"anchored block changed: {repr a}")
  unless b == expected 23405 6401 0 do throw (IO.userError s!"anchored flow changed: {repr b}")
  unless c == expected 111111 58430 2 do throw (IO.userError s!"short inputs changed: {repr c}")
  IO.println (repr a)
  IO.println (repr b)
  IO.println (repr c)
  let cases := [("?\n: ",5437,18),("a: ",4605,18),("- ?\n  : ",5136,0),("a:\n  ?\n  : ",5310,0),
    ("? ?\n  : ",5313,0),("? a\n:\n  ",5437,18),("{a: b}: ",4605,18)]
  for (p,accepted,n) in cases do
    let v := (suffixes.map (p ++ ·)).foldl row {}
    unless v == expected 11111 accepted n do throw (IO.userError s!"prefix {repr p} changed: {repr v}")
    IO.println (repr (p,v))
#eval ([": ! &a\n-", ": &a !\n-", "? !\n-", ": !\n-", "a: !\n-", "a: \n  !\n-"] : List String).map fun r => (r,row {} r)
end PropertyRouteSweep
