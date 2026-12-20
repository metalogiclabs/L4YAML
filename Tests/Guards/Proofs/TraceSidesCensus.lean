import Lean
import Tests.Guards.Proofs.IffGapCensus

/-!
# The sides of the `trace` leaf (item 790)

`IffGapCensus`'s `trace` leaf (`TraceAll`) is one statement, so nothing short of all of it moves the
dashboard's first line.  This census cuts it: `TraceSides` (StreamBridge) is a structure with one
field per side `FramesColonGap` still asks of an input, and `framesColonGap_of_sides` closes the
list (the sides give `FramesColonGap`, hence `ScanTraceGap`, at that input).

A side is PAID when `sidePayers` names a declaration whose type is `SideAll S` for that side's
statement `S`: the side at every scanned input that parses or is in the language.  The guard reads
the sides off the structure's fields, checks each payer's type by `isDefEq` and its axioms for
`sorryAx`.  `traceAll_of_sides`: every side paid gives `TraceAll`.

The list is closed but not final.  A side is a statement over every step of its kind; the shapes
still owed inside a side (an indicator on a value `:`'s line, the landings behind a tab, …) are not
counted here: they are the side's proof.
-/

namespace L4YAML.Tests.Guards.TraceSidesCensus

open Lean Elab Command Meta
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus

/-- A side at every input `TraceAll` asks about. -/
def SideAll (S : String → Prop) : Prop :=
  ∀ input tokens, scan input = .ok tokens →
    ((∃ docs, parseYaml input = .ok docs) ∨ (ExactSurfaceLanguage input ∧ TraceWellFormed input)) →
    S input

/-- **The list is closed**: every side at every such input gives the `trace` leaf. -/
lemma traceAll_of_sides
    (directive : SideAll SideDirective) (content : SideAll SideContent)
    (indicator : SideAll SideIndicator) (colon : SideAll SideColon) (key : SideAll SideKey)
    (keyStay : SideAll SideKeyStay) (ahead : SideAll SideAhead) (flowOpen : SideAll SideOpen)
    (closeLine : SideAll SideCloseLine) (closeKey : SideAll SideCloseKey)
    (closeAhead : SideAll SideCloseAhead) : TraceAll :=
  fun input tokens h hq => scanTraceGap_of_sides
    ⟨directive input tokens h hq, content input tokens h hq, indicator input tokens h hq,
      colon input tokens h hq, key input tokens h hq, keyStay input tokens h hq,
      ahead input tokens h hq, flowOpen input tokens h hq, closeLine input tokens h hq,
      closeKey input tokens h hq, closeAhead input tokens h hq⟩

open L4YAML.Proofs.ScannerCorrectness
namespace CloseLine
lemma col_after (s : ScannerState) (t : YamlToken) (c : Char)
    (hp : s.peek? = some c) (hl : c ≠ '\n') (hr : c ≠ '\r') :
    (s.emit t).advance.col ≠ 0 := by
  unfold ScannerState.peek? at hp
  split at hp
  · rename_i h
    simp only [Option.some.injEq] at hp
    simp [ScannerState.advance, ScannerState.emit, h, hp, hl, hr]
  · contradiction
lemma flow {s s' : ScannerState} {c : Char}
    (hp : s.peek? = some c) (hl : 1 ≤ s.flowLevel) (hz : s'.flowLevel = 0)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) : s'.col ≠ 0 := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · repeat' split at h
    all_goals first
      | cases h
      | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
      | skip
    · simp [scanFlowSequenceStart] at hz
    · have hc : c = ']' := beq_iff_eq.mp (by assumption)
      subst c; exact col_after s .flowSequenceEnd _ hp (by decide) (by decide)
    · simp [scanFlowMappingStart] at hz
    · have hc : c = '}' := beq_iff_eq.mp (by assumption)
      subst c; exact col_after s .flowMappingEnd _ hp (by decide) (by decide)
    · have he := scanFlowEntry_preserves_flowLevel s s' (by assumption)
      omega
lemma baseClose {sc s' : ScannerState} (h : scanNextToken sc = .ok (some s'))
    (hl : 1 ≤ sc.flowLevel) (hz : s'.flowLevel = 0) : s'.col ≠ 0 := by
  obtain ⟨sp,c,pre,_,hd⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc sp c pre
  have hp := preprocess_peek_eq sc sp c pre
  rcases hd with hs | ⟨sa,ha,hd⟩
  · have := dispatchStructural_preserves_flowLevel sp c s' hs
    omega
  have he : sa.flowLevel = sp.flowLevel ∧ sa.peek? = sp.peek? := by
    rcases ha with rfl | rfl <;> exact ⟨rfl,rfl⟩
  rcases hd with hflow | hb | hc
  · exact flow (he.2.trans hp) (by omega) hz hflow
  · have := dispatchBlockIndicators_preserves_flowLevel sa c s' hb
    omega
  · have := dispatchContent_preserves_flowLevel sa c s' hc
    omega
end CloseLine

/-- A base close consumes a non-break character, so the column is positive.
Neither reachability nor a claim about the restored key is needed. -/
lemma closeLine_all : SideAll SideCloseLine := by
  intro input tokens _ _ sc s' h bad
  exact CloseLine.baseClose h.1 h.2.1 h.2.2.1 bad.1

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.Proofs
open Serialization.TraceOf.StreamBridge StructureProduction CouplingBridge PreprocessProduction
lemma tail_col {a b} (ht : DirectiveTail a b) : a.col ≤ b.col := by
  obtain ⟨m,hw,_,hc⟩ := ht
  exact Nat.le_trans (gstar_sswhite_col_ge _ _ hw) (gstar_snbchar_col_ge _ _ hc)
/-- The three directive forms consume at least the percent sign. The trailing
whitespace and comment stop before the first line break. -/
lemma landed {a b} (h : ScannedDirective a b) : 0 < b.col := by
  cases h with
  | yaml _ _ _ _ _ _ _ _ _ _ _ digits tail =>
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le (StreamAccum.gplus_gchar_col_lt digits) (tail_col tail))
  | tag _ _ _ _ _ _ _ _ hw htag _ _ hw' huri ht _ =>
    apply Nat.lt_of_lt_of_le _ (tail_col ht)
    apply Nat.lt_of_lt_of_le _ (gstar_gchar_col_le huri)
    apply Nat.lt_of_lt_of_le _ (gstar_sswhite_col_ge _ _ hw')
    apply Nat.lt_of_lt_of_le _ (gstar_gchar_col_le htag)
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (gstar_sswhite_col_ge _ _ hw)
  | reserved _ _ _ _ hn _ _ _ hc =>
    apply Nat.lt_of_lt_of_le _ (gstar_snbchar_col_ge _ _ hc)
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (gstar_gchar_col_le hn)
lemma directive_all : SideAll SideDirective := by
  intro input tokens _ _ sc s' p B _ pre _ _ hd bad
  obtain ⟨⟨_,_,sp,_,_,_,_,_,hc,_⟩,_⟩ := B.2.2.2.1
  obtain ⟨_,_,a,_,_,_,ha,_⟩ := StreamAccum.preprocess_some_ssl_comments_anyCol _ sp _ _ hc pre
  obtain ⟨b,hb,hcorr,_⟩ := scanDirective_prod p a ha (StreamAccum.preprocess_some_peek pre) s' hd
  exact (Nat.ne_of_gt (landed hb)) (hcorr.col_eq.trans bad.1)

/-- `(side, the declaration whose type is `SideAll` of the side's statement)`. -/
def sidePayers : List (String × Name) :=
  [("directive", ``directive_all), ("closeLine", ``closeLine_all)]

def expectedSides : String :=
  "sides=11 paid=2 open=9 [directive,content,indicator,colon,key,keyStay,ahead,flowOpen,closeLine,closeKey,closeAhead]"

run_cmd do
  let env ← getEnv
  let fields := (getStructureFields env ``TraceSides).toList
  -- each field's statement: the head constant of its projection's result
  let sides : List (String × Name) ← fields.mapM fun f => do
    let some ci := env.find? (``TraceSides ++ f) | throwError "TraceSidesCensus: no projection `{f}`"
    let head ← liftTermElabM <| forallTelescope ci.type fun _ body => pure body.getAppFn
    let .const n _ := head | throwError "TraceSidesCensus: field `{f}` is not a named side"
    pure (toString f, n)
  for (l, d) in sidePayers do
    let some (_, s) := sides.find? (·.1 == l) | throwError "TraceSidesCensus: `{l}` is not a side"
    let some ci := env.find? d | throwError "TraceSidesCensus: payer `{d}` of `{l}` is not declared"
    unless ← liftTermElabM (isDefEq ci.type (mkApp (mkConst ``SideAll) (mkConst s))) do
      throwError "TraceSidesCensus: payer `{d}` does not state `{l}`"
    if (← liftCoreM (collectAxioms d)).contains ``sorryAx then
      throwError "TraceSidesCensus: payer `{d}` of `{l}` depends on `sorryAx`"
  let paid := (sides.filter fun (l, _) => sidePayers.any (·.1 == l)).length
  let got := s!"sides={sides.length} paid={paid} open={sides.length - paid} [{",".intercalate (sides.map (·.1))}]"
  if got != expectedSides then
    throwError "TraceSidesCensus sides moved.\nexpected: {expectedSides}\ngot:      {got}"

end L4YAML.Tests.Guards.TraceSidesCensus
