import QuestionDispatchRoute
import RunReceiptAdversarial
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
namespace FrozenRootQuestionControl
def stableToClose : Nat → ScannerState → Bool
  | 0,_ => false
  | fuel+1,sc => match scanNextToken sc with
    | .ok (some after) =>
      after.indents == sc.indents && after.pendingKeys == sc.pendingKeys &&
        if after.inFlow then stableToClose fuel after else true
    | _ => false
def check (body : String) : Bool :=
  let input := "? " ++ body ++ "\n: b\n"
  match prefixAt input 1,prefixAt input 2 with
  | some question,some opened =>
    opened.inFlow && question.indents == opened.indents &&
    question.pendingKeys == opened.pendingKeys && stableToClose 32 opened && (scan input).isOk
  | _,_ => false
#guard check "[]"
#guard check "[a]"
#guard check "[[a]]"
#guard check "{a: [b]}"
#guard check "[&a x, *a]"
end FrozenRootQuestionControl
