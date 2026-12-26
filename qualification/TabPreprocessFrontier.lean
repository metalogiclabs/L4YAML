import GrammarIndicatorTab
import GrammarPreprocessTab

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.ScalarTabContent

namespace L4YAML.Tests.Guards.TabPreprocessFrontier

/-- The source-phase component of the stream simulation. No successful
preprocessing is assumed at the refusal site. -/
def BlockPreprocessSafe : Prop :=
  ∀ i s, Member i → ScanPrefix i s → s.inFlow = false →
    ∀ l c, scanNextToken_preprocess s ≠ .error (.tabInIndentation l c)

set_option maxHeartbeats 1200000

local instance yaml_safe : ∀ s p pos, Ok false (scanYamlDirective s p pos) := by
  intros; unfold scanYamlDirective; stcokw
  all_goals exact True.intro
local instance tag_safe : ∀ s p pos, Ok false (scanTagDirective s p pos) := by
  intros; unfold scanTagDirective; stcokw
  all_goals exact True.intro
local instance directive_safe : ∀ s, Ok false (scanDirective s) := by
  intros; unfold scanDirective; stcokw
  all_goals exact True.intro
local instance doc_end_safe : ∀ s, Ok false (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; stcokw
  all_goals exact True.intro
local instance structural_safe : ∀ s c, Ok false (scanNextToken_dispatchStructural s c) := by
  intros; unfold scanNextToken_dispatchStructural; stcokw
  all_goals exact True.intro
local instance dangling_safe : ∀ s p, Ok false (scanNextToken_checkDanglingNode s p) := by
  intros; unfold scanNextToken_checkDanglingNode; stcokw
  all_goals exact True.intro
local instance floor_safe : ∀ s p, Ok false (scanNextToken_checkFlowValueIndent s p) := by
  intros; unfold scanNextToken_checkFlowValueIndent; stcokw
  all_goals exact True.intro
local instance pending_safe : ∀ s, Ok false (scanNextToken_checkNoPendingDirectives s) := by
  intros; unfold scanNextToken_checkNoPendingDirectives; stcokw
  all_goals exact True.intro
local instance bare_safe : ∀ s, Ok false (scanNextToken_checkBareDocument s) := by
  intros; unfold scanNextToken_checkBareDocument; stcokw
  all_goals exact True.intro
local instance adjacency_safe : ∀ s c, Ok false (scanNextToken_checkFlowAdjacency s c) := by
  intros; unfold scanNextToken_checkFlowAdjacency; stcokw
  all_goals exact True.intro
local instance close_safe : ∀ s, Ok false (validateFlowClose s) := by
  intros; unfold validateFlowClose; stcokw
  all_goals exact True.intro
local instance flow_entry_safe : ∀ s, Ok false (scanFlowEntry s) := by
  intros; unfold scanFlowEntry; stcokw
  all_goals exact True.intro
local instance flow_safe : ∀ s c, Ok false (scanNextToken_dispatchFlowIndicators s c) := by
  intros; unfold scanNextToken_dispatchFlowIndicators; stcokw
  all_goals exact True.intro
local instance adjacent_value_safe : ∀ s c, Ok false (scanNextToken_checkAdjacentValue s c) := by
  intros; unfold scanNextToken_checkAdjacentValue; stcokw
  all_goals exact True.intro

lemma step_safe {i : String} {s : ScannerState} (hm : Member i)
    (path : ScanPrefix i s) (hpre : Ok false (scanNextToken_preprocess s)) :
    Ok false (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq hpre fun r hr => ?_
  cases r with
  | none => stcokw
  | some x =>
    obtain ⟨p,c⟩ := x
    refine ok_bind_eq inferInstance fun u hd => ?_
    cases u
    refine ok_bind_eq inferInstance fun u hv => ?_
    cases u
    refine ok_bind_eq inferInstance fun a hs => ?_
    cases a with
    | some => stcokw
    | none =>
      refine ok_bind_eq inferInstance fun u hn => ?_
      cases u
      refine ok_bind_eq inferInstance fun u hb => ?_
      cases u
      refine ok_bind_eq inferInstance fun b hf => ?_
      cases b with
      | some => stcokw
      | none =>
        have h := GrammarIndicatorTab.member_indicator_tab (tc:=false) hm path hr hs
        unfold adOf at h
        refine ok_bind_eq h fun z hz => ?_
        cases z with
        | some => stcokw
        | none =>
          have hc := ScalarTabContent.content_ok (tc:=false) hm path hr hz
          unfold adOf at hc
          stcokw

lemma end_not_tab (s : ScannerState) (l c : Nat) :
    ¬ EndError s (.tabInIndentation l c) := by
  intro h
  rcases h with ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,_,h⟩
  · cases h
  · cases h
  · unfold scanLoop_checkDanglingNode at h
    split at h <;> cases h
  · unfold scanLoop_checkFlowValueIndent at h
    split at h <;> cases h

/-- Exact source-phase frontier: composing the owner's indicator, content
and flow-preprocessing certificates leaves only non-flow preprocessing.
No new original leaf is paid until that final condition is proved. -/
theorem exact_block_preprocess : ScansAt 0 ↔ BlockPreprocessSafe := by
  constructor
  · intro h i s hm path _ l c he
    have hs : scanNextToken s = .error (.tabInIndentation l c) := by
      simp only [scanNextToken,he,bind,Except.bind]
    exact h i _ (site_implies_refusal ⟨s,path,.inl hs⟩) rfl hm
  · intro h i e he hk hm
    cases e <;> simp [ScanError.ctorIdx] at hk
    rename_i l c
    obtain ⟨s,path,hx⟩ := refusal_local he
    rcases hx with hx | ⟨_,hx⟩
    · have hpre : Ok false (scanNextToken_preprocess s) := by
        constructor
        intro err herr
        cases err <;> first | exact True.intro | skip
        rename_i a b
        cases hf : s.inFlow
        · exact h i s hm path hf a b herr
        · exact GrammarPreprocessTab.member_flow_preprocess_tab hm path hf a b herr
      exact (step_safe hm path hpre).ok _ hx
    · exact end_not_tab s l c hx

#print axioms exact_block_preprocess
end L4YAML.Tests.Guards.TabPreprocessFrontier
