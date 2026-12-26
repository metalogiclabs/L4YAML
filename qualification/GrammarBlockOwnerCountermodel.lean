import GrammarBlockPlainReplay
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarRoleTape (Read Action)
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard)
open L4YAML.Tests.Guards.GrammarBlockPlainReplay
namespace L4YAML.Tests.Guards.GrammarBlockOwnerCountermodel

def shortStart : SurfPos := ⟨['a','b'],0⟩
def shortEnd : SurfPos := ⟨['b'],1⟩

/-- The original weak tape reading can split a lexical token: outside flow
its guard has no terminal evidence. This is a representation countermodel,
not an assertion that the original whole document grammar chooses this span. -/
theorem weak_outside_read_underreads : Read false shortStart shortEnd .plain := by
  have hfirst : SNsPlainFirst .flowOut shortStart shortEnd :=
    .nonIndicator _ 'a' ['b'] 0 (by change isNsChar 'a'; unfold isNsChar; decide) (by decide)
  have hline : SNsPlainOneLine .flowOut shortStart shortEnd :=
    .mk _ _ _ _ hfirst (.nil _)
  have hplain : SNsPlain 0 .flowOut shortStart shortEnd :=
    .mk 0 .flowOut _ _ _ hline (.nil _)
  exact .plain hplain rfl (by intro h; cases h)

lemma no_white_after_short {r : SurfPos}
    (h : GStar SSWhite shortEnd r) : r=shortEnd := by
  cases h with
  | nil => rfl
  | cons _ _ _ h _ => cases h

/-- At 'b', no genuine block plain stop or implicit key colon exists.
The current source read loses the distinction the new source receipt needs. -/
theorem short_read_has_no_receipt (p : ScannerState) :
    ¬ SourcePlainReceipt p shortStart shortEnd := by
  intro h
  cases h with
  | key _ hf =>
    obtain ⟨r,hw,hcol⟩ := hf
    have he := no_white_after_short (GOpt_sepInLine_to_gstar hw)
    subst r
    simp [shortEnd,colonAt] at hcol
  | node hc hg hfloor hmin hw hstop hh =>
    have he := no_white_after_short hw
    subst he
    rcases hstop with hstop|hstop
    · simp [shortEnd,PlainStopOk,isPlainSafeBool,isPrintableBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at hstop; exact hstop (by decide)
    · cases hstop <;> (rename_i hb; first | cases ‹SBBreakOk shortEnd _› | contradiction)

#print axioms weak_outside_read_underreads
#print axioms short_read_has_no_receipt
end L4YAML.Tests.Guards.GrammarBlockOwnerCountermodel
