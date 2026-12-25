import CloseKeyRoute
open L4YAML.Tests.Guards.CloseKeyRoute
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace CloseKeyDemandSweep
-- Independent native observation: successful indicator dispatch after preprocessing,
-- with all three non-inherited alternatives explicitly checked.
def demandB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, ':')) =>
    !p.directivesPresent && p.simpleKey.pos.offset != p.offset && p.simpleKey.possible &&
    (match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) &&
    (match scanNextToken_dispatchBlockIndicators (adOf p) ':' with | .ok (some _) => true | _ => false)
  | _ => false

def liveB (s : ScannerState) : Bool :=
  !s.simpleKeyAllowed && s.simpleKey.possible && s.simpleKey.pos.line == s.line &&
  s.implicitValueLine != some s.line && !s.markerOnLine

structure Counts where
  inputs : Nat := 0
  states : Nat := 0
  demands : Nat := 0
  live : Nat := 0
  offLive : Nat := 0
  bad : Nat := 0
  deriving Repr, Inhabited, BEq

def row (a : Counts) (r : String) : Counts := Id.run do
  let mut s := scanSeed r
  let mut a := {a with inputs := a.inputs + 1}
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    if s.flowLevel == 0 then
      let h := demandB s
      let l := liveB s
      a := {a with states := a.states+1, demands := a.demands+(if h then 1 else 0), live := a.live+(if l then 1 else 0), offLive := a.offLive+(if l then 0 else 1), bad := a.bad+(if (h && !l) || h != inheritedColonB s then 1 else 0)}
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return a

def gen (alpha : List Char) : Nat → List String
  | 0 => [""]
  | n+1 => (gen alpha n).flatMap fun s => alpha.map fun c => s.push c

def al := ['a', ':', '?', '-', ' ', '\n', '\t', '[', ']']
def al2 := ['a', ':', '?', ' ', '\n', '!', '&', '[', ']', '{', '}']
def pop := (List.range 6).flatMap (gen al)
def prefixPop := ["?\n: ", "a: ", "- ", "--- ", "! ", "&a ", "a:\n  ", "? a\n: "].flatMap fun p => ((List.range 4).flatMap (gen al2)).map (p ++ ·)
#guard pop.foldl row {} == {inputs := 66430, states := 115884, demands := 5745, live := 29063, offLive := 86821, bad := 0}
#guard prefixPop.foldl row {} == {inputs := 11712, states := 36254, demands := 3264, live := 10978, offLive := 25276, bad := 0}
#eval pop.foldl row {}
#eval prefixPop.foldl row {}
#eval ["a: b", "[]: b", "! a: b", "a: b: c", "--- a: b", "[\na]: b", "? a\n: b"].map fun r => (r,row {} r)
end CloseKeyDemandSweep
