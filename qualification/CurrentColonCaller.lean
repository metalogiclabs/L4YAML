import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackCover
namespace CurrentCaller
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def input := "?\n :"
def after (s : ScannerState) : ScannerState := match scanNextToken s with
  | .ok (some z) => z
  | _ => s
def before := after (scanSeed input)
def prep := match scanNextToken_preprocess before with
  | .ok (some (p, _)) => p
  | _ => before
def disp := scanNextToken_dispatchBlockIndicators
  (if prep.allowDirectives then { prep with allowDirectives := false, documentEverStarted := true } else prep) ':'
def afterColon := match disp with
  | .ok (some p) => p
  | _ => prep
#eval (prep.currentIndent, prep.col, prep.explicitKeyLine, prep.line, emptyKeyNested prep,
  prep.simpleKey.possible, prep.simpleKey.pos.line, (scanValueClearKey prep).simpleKey.possible)
#guard prep.explicitKeyLine == some 0 && prep.line == 1 && emptyKeyNested prep
#guard prep.currentIndent < (prep.col : Int)

def preB : Bool := match scanNextToken_preprocess before with
  | .ok (some (_, c)) => c == ':'
  | _ => false
lemma pre_eq : scanNextToken_preprocess before = .ok (some (prep, ':')) := by
  have h : preB = true := by native_decide
  unfold preB at h; unfold prep
  rcases hh : scanNextToken_preprocess before with e | (_ | ⟨p, c'⟩) <;>
    rw [hh] at h <;> simp at h
  subst h; rfl

def dispB : Bool := match disp with
  | .ok (some p) => reprStr p == reprStr (after before)
  | _ => false
lemma disp_eq : IndicatorStep prep afterColon ':' := by
  refine ⟨by native_decide, ?_⟩
  change disp = .ok (some afterColon)
  have h : dispB = true := by native_decide
  unfold dispB at h; unfold afterColon
  rcases hh : disp with e | (_ | p) <;> rw [hh] at h <;> simp at h
lemma sentinel : L4YAML.Proofs.IndentStackBase.SentinelBase before := by
  have h : before.indents[0]?.map (fun e => (e.column, e.isSequence)) = some (-1, false) := by native_decide
  unfold L4YAML.Proofs.IndentStackBase.SentinelBase
  cases hh : before.indents[0]? with
  | none => rw [hh] at h; cases h
  | some e => rw [hh] at h; cases e; simp at h; simp [h]
lemma actualRightColon : levelsOf afterColon = FrameLevel.map prep.col :: levelsOf before :=
  levelsOf_open_colon_of_right pre_eq disp_eq (by native_decide) sentinel
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
#print axioms actualRightColon
end CurrentCaller
