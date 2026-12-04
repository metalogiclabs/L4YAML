import Endpoint
open L4YAML L4YAML.Surface
set_option maxHeartbeats 2000000
namespace R2Domain

def landing (rest : List Char) : SurfPos := ⟨' ' :: ' ' :: '?' :: rest, 0⟩

-- Nothing on the question line is a full line of comments.
theorem stops (rest : List Char) (m : SurfPos) (hist : GStar SLComment (landing rest) m) :
    m = landing rest := by
  unfold landing at *
  cases hist with
  | nil => rfl
  | cons _ _ _ head tail =>
    cases head
    repeat' first
      | cases ‹SSWhite _ _›
      | cases ‹SSeparateInLine _ _›
      | cases ‹GPlus SSWhite _ _›
      | cases ‹GStar SSWhite _ _›
      | cases ‹GOpt SCNbCommentText _ _›
      | cases ‹SCNbCommentText _ _›
      | cases ‹SBComment _ _›
      | cases ‹SBBreak _ _›

theorem uniqueStart (rest : List Char) (col : Nat) (m : SurfPos)
    (ws : SSLComments ⟨'\n' :: (landing rest).chars, col+1⟩ m) : m = landing rest := by
  cases ws
  cases ‹SSBComment _ _› <;>
    repeat' first
      | exact stops _ _ ‹GStar SLComment _ _›
      | cases ‹SSWhite _ _›
      | cases ‹SSeparateInLine _ _›
      | cases ‹GPlus SSWhite _ _›
      | cases ‹SBComment _ _›
      | cases ‹SBBreak _ _›

theorem noItemCompletion {rest : List Char} {col n : Nat} {m e : SurfPos}
    (ws : SSLComments ⟨'\n' :: (landing rest).chars, col+1⟩ m)
    (different : e ≠ landing rest) : ¬ SCompactSeqTail n m e := by
  obtain rfl := uniqueStart rest col m ws
  intro seq
  have ind : SIndent 2 (landing rest) ⟨'?' :: rest,2⟩ :=
    .succ _ _ _ _ (.succ _ _ _ _ (.zero _))
  exact different (R2Endpoint.sequenceEndsAtQuestionLanding ind (.mk _ _) seq)

#print axioms noItemCompletion
end R2Domain
