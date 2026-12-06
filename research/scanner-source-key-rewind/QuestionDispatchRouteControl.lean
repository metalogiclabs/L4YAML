import NoPendingRootSources
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
namespace QuestionDispatchRouteControl
/-- These controls distinguish an indicator from a scalar beginning with ?.
    They also retain refusal and flow cases outside the bare-root branch. -/
def first (s : String) : Option (ScannerState × Char) :=
  (scanNextToken_preprocess (StreamBridge.scanSeed s)).toOption.join
#guard ((first "? a\n: b\n").map (fun p => p.2 == '?' && isKeyCandidate p.1)) == some true
#guard ((first "?a\n").map (fun p => p.2 == '?' && isKeyCandidate p.1)) == some false
#guard (scan "\t? a\n: b\n").isOk == false
#guard (scan "[? a: b]\n").isOk == true
#guard (scan "?\n").isOk == true
end QuestionDispatchRouteControl
