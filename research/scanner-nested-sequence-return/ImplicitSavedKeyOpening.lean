import OriginalSequenceImplicitRead
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.TabIndentBridge L4YAML.Proofs.SurfaceSpan
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual successful implicit colon's tab guard pays for its SAVED
KEY's leading run. No tab-free grammar or after-row premise is supplied. -/
lemma scanValue_live_saved_key_no_tab {before after : ScannerState}
    (block : before.inFlow=false) (live : (scanValueClearKey before).simpleKey.possible=true)
    (step : scanValue before=.ok after) :
    ScannerState.hasTabInPrecedingWhitespaceLoop before.input before.simpleKey.pos.offset before.simpleKey.pos.offset=false := by
  have clearKey := L4YAML.Proofs.KeySnapshot.surviving_clear_identity before live
  have clearBlock := (L4YAML.Proofs.ColFloor.scanValueClearKey_fields before).2.2.2.2.1.trans block
  have clearInput : (scanValueClearKey before).input=before.input := by
    unfold scanValueClearKey
    repeat' first | split | rfl
  by_cases tab : ScannerState.hasTabInPrecedingWhitespaceLoop before.input before.simpleKey.pos.offset before.simpleKey.pos.offset=true
  · have bad : ∃ error, scanValueIndentTabCheck (scanValueClearKey before)=.error error := by
      unfold scanValueIndentTabCheck
      rw [clearBlock]
      simp only [Bool.false_eq_true,ite_false]
      by_cases inIndent : (scanValueClearKey before).tabInLineIndent=true
      · rw [ite_eq_left inIndent]
        exact ⟨_,rfl⟩
      · rw [ite_eq_right inIndent,ite_eq_left live,clearInput,clearKey,ite_eq_left tab]
        exact ⟨_,rfl⟩
    obtain ⟨error,bad⟩ := bad
    unfold scanValue at step
    simp only [bind,Except.bind] at step
    split at step
    · cases step
    · rw [bad] at step
      cases step
  · exact Bool.eq_false_iff.mpr tab

/-- Rewind is only a CURRENT saved-position projection used to apply the
existing scanner/tab bridge. No historical scanner is stored or assumed. -/
lemma SavedScalarRead.original_cursor_of_walk {sc prep : ScannerState} {first cursor : SurfPos} {ch : Char}
    (current : SavedScalarRead sc first)
    (walk : scanNextToken_preprocess sc=.ok (some (prep,ch)))
    (prepared : ScannerSurfCorr prep cursor) (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ScannerSurfCorr {prep with offset:=prep.simpleKey.pos.offset,col:=prep.simpleKey.pos.col} first := by
  have key := L4YAML.Proofs.SavedFramePath.post_close_nonempty_identity rfl walk nonempty
  have input := preprocess_input walk
  refine ⟨?_,?_,prepared.end_eq,?_,prepared.indent_cols_nonneg⟩
  · change CharsFromOffset prep.input prep.simpleKey.pos.offset first.chars
    rw [input,key]
    exact current.chars
  · change first.col=prep.simpleKey.pos.col
    rw [key]
    exact current.column
  · change ∃ leading,prep.input.toList=leading++first.chars ∧ listByteSize leading=prep.simpleKey.pos.offset
    rw [input,key]
    exact current.sourcePrefix

/-- ACTUAL saved-key tab validation rules out a tab in ANY located leading
run ending at the produced key's first cursor. This is the geometry needed
for MapOpening;plain key reading itself does not commit that opening. -/
lemma SavedScalarRead.actual_colon_key_spaces {sc prep after : ScannerState} {first : SurfPos}
    (current : SavedScalarRead sc first)
    (walk : scanNextToken_preprocess sc=.ok (some (prep,':'))) (block : prep.inFlow=false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ':'=.ok (some after))
    (live : (scanValueClearKey (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep)).simpleKey.possible=true)
    (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ∀ leading, leading.chars <:+ sc.input.toList →
      ¬ (∃ a b, GStar SSWhite leading a ∧ SSWhite a b ∧ a.chars.head?=some '\t' ∧ GStar SSWhite b first) := by
  obtain ⟨_,scan,_,_,corr,_,_⟩ := current.reading
  obtain ⟨colon,prepared⟩ := scanNextToken_preprocess_corr sc scan corr prep ':' walk
  have atKey := current.original_cursor_of_walk walk prepared nonempty
  let active := if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep
  have activeBlock : active.inFlow=false := by dsimp [active]; split <;> exact block
  have activeInput : active.input=prep.input := by dsimp [active]; split <;> rfl
  have activeKey : active.simpleKey=prep.simpleKey := by dsimp [active]; split <;> rfl
  have keyCorr : ScannerSurfCorr {active with offset:=active.simpleKey.pos.offset,col:=active.simpleKey.pos.col} first := by
    dsimp [active]
    split
    · exact ⟨atKey.chars_from,atKey.col_eq,atKey.end_eq,atKey.input_prefix,atKey.indent_cols_nonneg⟩
    · exact atKey
  have noTab := scanValue_live_saved_key_no_tab activeBlock live (dispatchBlock_colon_scanValue dispatch)
  intro leading located tab
  have locatedActive : leading.chars <:+ active.input.toList := by rw [activeInput,preprocess_input walk]; exact located
  have found := tabRun_scan_of_located keyCorr locatedActive tab
  change ScannerState.hasTabInPrecedingWhitespaceLoop active.input active.simpleKey.pos.offset active.simpleKey.pos.offset=true at found
  rw [noTab] at found
  cases found

/-- A helper for the actual producer:the real colon pays spaces in the
already-produced pre-key layout,then actual parent/child projections pay
MapOpening. The public transition must produce these row projections. -/
lemma ScalarKeyLayout.map_opening {sc : ScannerState} {parent child : Fin sc.indents.size}
    {slot first : SurfPos} {input : String}
    (layout : ScalarKeyLayout slot first) (located : slot.chars <:+ input.toList)
    (noTabs : ∀ leading,leading.chars <:+ input.toList →
      ¬ (∃ a b,GStar SSWhite leading a ∧ SSWhite a b ∧ a.chars.head?=some '\t' ∧ GStar SSWhite b first))
    (slotColumn : slot.col=width sc parent+1) (childColumn : width sc child=first.col)
    (proper : width sc parent<width sc child) : MapOpening sc parent child slot first := by
  rcases layout with inline | landed
  · rcases gstar_white_sIndent_or_tab inline with spaces | tab
    · obtain ⟨offset,indent⟩ := spaces
      have cols := L4YAML.Proofs.LandingTab.SIndent_col' indent
      exact .compact (by omega) indent
    · exact (noTabs slot located tab).elim
  · obtain ⟨line,comments,atZero,white⟩ := landed
    rcases gstar_white_sIndent_or_tab white with spaces | tab
    · obtain ⟨offset,indent⟩ := spaces
      have cols := L4YAML.Proofs.LandingTab.SIndent_col' indent
      have sameOffset : offset=width sc child := by omega
      exact .landed (by omega) comments (sameOffset ▸ indent)
    · exact (noTabs line ((sslComments_suffix comments).trans located) tab).elim

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
