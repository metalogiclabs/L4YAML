/- Independent lower bound on fixture identity errors from recorded histograms.
   Unit loss for a wrong answer. No claim about future inputs. -/
namespace FixtureEvidence
def mistakes (equal different : Nat) (predictEqual : Bool) : Nat :=
  if predictEqual then different else equal

-- A scorer outcome alone, all 354 rows with counterparts.
theorem scoreOnly (green red : Bool) :
    18 ≤ mistakes 327 18 green + mistakes 0 9 red := by
  cases green <;> cases red <;> decide
theorem scoreTight : mistakes 327 18 true + mistakes 0 9 false = 18 := by decide

-- Split by the native acceptance bit. All three acceptance readings coincide.
theorem withAcceptance (greenYes greenNo redYes : Bool) :
    18 ≤ mistakes 240 11 greenYes + mistakes 87 7 greenNo + mistakes 0 9 redYes := by
  cases greenYes <;> cases greenNo <;> cases redYes <;> decide

-- Add expected event file equality. Input identity is still ambiguous
-- for accepted green cases with byte-identical expected events.
theorem withTree (a b c d e : Bool) :
    12 ≤ mistakes 240 11 a + mistakes 86 0 b + mistakes 1 7 c +
      mistakes 0 3 d + mistakes 0 6 e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
theorem treeTight : mistakes 240 11 true + mistakes 86 0 true + mistakes 1 7 false +
    mistakes 0 3 false + mistakes 0 6 false = 12 := by decide
#print axioms scoreOnly
#print axioms withAcceptance
#print axioms withTree
end FixtureEvidence
