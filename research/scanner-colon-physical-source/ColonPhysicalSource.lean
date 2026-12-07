import ActualValueExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual marked rows are nonnegative and at/left of the current top.
    Feeds generic actual-colon metadata, then scanner trace converse/R2. -/
lemma marked_column_le_current {sc : ScannerState} {column : Nat}
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk sc)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (marked : column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) :
    (column : Int) ≤ sc.currentIndent := by
  obtain ⟨i,l,c,pending,atColumn,equals⟩ := L4YAML.Proofs.RegisterWitness.markedCols_mem.mp marked
  obtain ⟨c',same,nonnegative⟩ := slots.2 i l pending
  have equal : c' = c := Option.some.inj (same.symm.trans atColumn)
  subst c'
  simp only [ScannerState.indentColumns,Array.getElem?_map,Option.map_eq_some_iff] at atColumn
  obtain ⟨entry,read,columnEq⟩ := atColumn
  have bound := (Array.getElem?_eq_some_iff.mp read).1
  have actual : sc.indents[i] = entry := by
    rw [Array.getElem?_eq_getElem bound] at read
    exact Option.some.inj read
  have below := mono.le_currentIndent entry (Array.mem_iff_getElem.mpr ⟨i,bound,actual⟩)
  omega

/-- The physical later-line marked landing pins the CURRENT top exactly.
    The landing splitter already proves its floor; this producer retains it.
    No row/floor/layout is supplied by the caller. -/
lemma actual_marked_colon_top {before prep : ScannerState} {gram scan : SurfPos}
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before scan) (whites : GStar SSWhite gram scan)
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (block : prep.inFlow = false)
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep) :
    prep.currentIndent = (prep.col : Int) := by
  obtain ⟨_,_,_,split,_,_,_,_,_⟩ :=
    preprocess_some_ssl_comments_landing before scan prep ':' corr walk whites (fun _ _ => next.gate)
  have floor : prep.currentIndent ≤ (prep.col : Int) ∨ prep.indents.size ≤ 1 := by
    rcases split with landed | inline
    · exact (landed.2.2 (by rw [corr.col_eq]; exact nonzero) block).2.2.2
    · have equal := (inline.2.2.1 nic real).1
      omega
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk bundle.mono
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have lower := marked_column_le_current sound.slots mono marked
  rcases floor with upper | tiny
  · omega
  · have base := L4YAML.Proofs.IndentStackBase.preprocess_base walk bundle.base
    have negative := base.currentIndent_of_size_le_one tiny
    omega

/-- At a marked current top, Sound identifies the live original register
    at exactly that column, even with older pending marks below it. -/
lemma marked_register_at_top {sc : ScannerState}
    (sound : L4YAML.Proofs.PendingKeySound.Sound sc)
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) (zero : sc.flowLevel = 0)
    (top : sc.currentIndent = (sc.col : Int))
    (marked : sc.col ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) :
    sc.explicitKeyLine.isSome = true ∧ sc.explicitKeyCol = (sc.col : Int) := by
  obtain ⟨i,l,c,pending,atColumn,equals⟩ := L4YAML.Proofs.RegisterWitness.markedCols_mem.mp marked
  have hr := sound.reg zero
  rw [L4YAML.Proofs.PendingKeySound.innermostPendingKey_eq,L4YAML.Proofs.PendingKeySound.innermost_eq_go] at hr
  have inBounds : i < sc.pendingKeys.size := by
    rcases Nat.lt_or_ge i sc.pendingKeys.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none_iff.mpr h] at pending
  have notNone := L4YAML.Proofs.PendingKeySound.go_fst_some_of_marked sc.indentColumns sc.pendingKeys _ i l inBounds pending
  have lower := L4YAML.Proofs.PendingKeySound.marked_le_innermost sound.slots mono i l pending
  obtain ⟨c',same,nonnegative⟩ := sound.slots.2 i l pending
  have sameColumn : c' = c := Option.some.inj (same.symm.trans atColumn)
  subst c'
  rw [atColumn] at lower
  simp only [Option.getD_some] at lower
  change c ≤ (PendingKeys.innermost sc.indentColumns sc.pendingKeys).2 at lower
  rw [L4YAML.Proofs.PendingKeySound.innermost_eq_go] at lower
  cases hgo : L4YAML.Proofs.PendingKeySound.go sc.indentColumns sc.pendingKeys sc.pendingKeys.size with
  | mk ol registered =>
    rw [hgo] at hr notNone lower
    cases ol with
    | none => exact absurd rfl notNone
    | some keyLine =>
      obtain ⟨j,_,markedJ,columnJ⟩ := L4YAML.Proofs.PendingKeySound.go_some_mem _ _ _ _ _ hgo
      obtain ⟨cj,atJ,positiveJ⟩ := sound.slots.2 j keyLine markedJ
      have markJ : cj.toNat ∈ L4YAML.Proofs.RegisterWitness.markedCols sc :=
        L4YAML.Proofs.RegisterWitness.markedCols_mem.mpr ⟨j,keyLine,cj,markedJ,atJ,rfl⟩
      have upper := marked_column_le_current sound.slots mono markJ
      rw [atJ] at columnJ
      simp only [Option.getD_some] at columnJ
      have fields := Prod.mk.inj hr
      refine ⟨by rw [fields.1]; rfl,?_⟩
      rw [fields.2]
      omega

/-- Fresh raw ':' preparation has its top pinned by existing two-sided
    scanner bounds; no specific post-row observation is supplied. -/
lemma scanValue_top_at_cursor {before after : ScannerState}
    (block : before.inFlow = false)
    (fresh : before.simpleKey.possible = true → before.simpleKey.pos.col = before.col)
    (top : before.currentIndent ≤ (before.col : Int)) (step : scanValue before = .ok after) :
    after.currentIndent = (before.col : Int) := by
  have lower := L4YAML.Proofs.PreprocessIndentStable.scanValue_col_le_currentIndent block fresh step
  have upper := L4YAML.Proofs.IndentStackCover.scanValue_top_le step fresh top
  omega

/-- The selected live top mark cannot survive its own fresh ':'; older
    original registers may remain. All inputs are physical scanner facts. -/
lemma scanValue_selected_survives_false {sc : ScannerState}
    (block : sc.inFlow = false) (live : sc.explicitKeyLine.isSome = true)
    (registered : sc.explicitKeyCol = (sc.col : Int))
    (fresh : sc.simpleKey.possible = true → sc.simpleKey.pos.col = sc.col) :
    scanValueKeySurvives sc (scanValueClearKey sc) = false := by
  have core := L4YAML.Proofs.PendingKeySound.scanValueClearKey_core sc
  have clearLive : (scanValueClearKey sc).explicitKeyLine.isSome = true := by rw [core.2.2.2.1]; exact live
  have clearColumn : (scanValueClearKey sc).explicitKeyCol = (sc.col : Int) := core.2.2.2.2.1.trans registered
  have clearFresh : (scanValueClearKey sc).simpleKey.possible = true →
      (scanValueClearKey sc).simpleKey.pos.col = sc.col := by
    intro possible
    rcases L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_simpleKey sc with same | cleared
    · rw [same] at possible ⊢; exact fresh possible
    · rw [cleared] at possible; cases possible
  unfold scanValueKeySurvives
  rw [block,clearLive,clearColumn]
  cases possible : (scanValueClearKey sc).simpleKey.possible with
  | false => simp
  | true => rw [clearFresh possible]; simp

/-- The real closeAt in scanValue removes the selected own column. This
    does not require every mark to be outermost or at the same column. -/
lemma scanValue_selected_consumed {before after : ScannerState}
    (sound : L4YAML.Proofs.PendingKeySound.Sound before)
    (block : before.inFlow = false) (live : before.explicitKeyLine.isSome = true)
    (registered : before.explicitKeyCol = (before.col : Int))
    (fresh : before.simpleKey.possible = true → before.simpleKey.pos.col = before.col)
    (step : scanValue before = .ok after) :
    before.col ∉ L4YAML.Proofs.RegisterWitness.markedCols after := by
  have outputSound := L4YAML.Proofs.PendingKeySound.scanValue_sound step sound
  have survives := scanValue_selected_survives_false block live registered fresh
  have core := L4YAML.Proofs.PendingKeySound.scanValueClearKey_core before
  have clearColumn : (scanValueClearKey before).explicitKeyCol = (before.col : Int) := core.2.2.2.2.1.trans registered
  unfold scanValue at step
  simp only [bind,Except.bind] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> try contradiction
  simp only [Except.ok.injEq] at step
  subst step
  intro marked
  obtain ⟨i,l,c,pending,atColumn,equals⟩ := L4YAML.Proofs.RegisterWitness.markedCols_mem.mp marked
  obtain ⟨c',same,nonnegative⟩ := outputSound.slots.2 i l pending
  have equal : c' = c := Option.some.inj (same.symm.trans atColumn)
  subst c'
  have columnEq : c = (before.col : Int) := by omega
  let advanced := ((scanValuePrepare (scanValueClearKey before)).emit .value).advance
  have pendingClosed : (PendingKeys.closeAt advanced.indentColumns advanced.pendingKeys
      (scanValueClearKey before).explicitKeyCol)[i]? = some (some l) := by
    simpa only [block,Bool.false_eq_true,ite_false,survives,PendingKeys.close] using pending
  have removed := (L4YAML.Proofs.PendingKeySound.closeAt_marked _ _ _ i l pendingClosed).2
  apply removed
  change advanced.indentColumns[i]? = some c at atColumn
  rw [columnEq,← clearColumn] at atColumn
  exact atColumn

/-- Actual marked later-line ':' produces BOTH physical guards consumed
    by the subsequent proper value reader. No after-row or consumed-mark
    input, and no finite execution observation supplies either conclusion. -/
lemma actual_marked_colon_physical {before prep after : ScannerState} {gram scan : SurfPos}
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before scan) (whites : GStar SSWhite gram scan)
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some after))
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep) :
    after.currentIndent+1 = (after.col : Int) ∧
      after.col-1 ∉ L4YAML.Proofs.RegisterWitness.markedCols after := by
  have top := actual_marked_colon_top bundle corr whites next nic real later nonzero walk block marked
  obtain ⟨line,colon,_,_,prepared,_,fresh⟩ :=
    actual_landed_colon_layout corr whites next nic real later nonzero walk block dispatch
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk bundle.mono
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have rows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeSound : L4YAML.Proofs.PendingKeySound.Sound active := sound.of_eq
    (by dsimp [active]; split <;> rfl) rows (by dsimp [active]; split <;> rfl)
    (by dsimp [active]; split <;> rfl) (by dsimp [active]; split <;> rfl)
    (by dsimp [active]; split <;> rfl)
  have activeMono : L4YAML.Proofs.IndentStackMono.Mono active := mono.of_indents_eq rows
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have zero : active.flowLevel = 0 := by simpa [ScannerState.inFlow] using activeBlock
  have activeTop : active.currentIndent = (active.col : Int) := by
    rw [currentIndent_of_indents_eq rows,activeCol]; exact top
  have activeMarked : active.col ∈ L4YAML.Proofs.RegisterWitness.markedCols active := by
    dsimp [active]; split <;> exact marked
  have activeFresh : active.simpleKey.possible = true → active.simpleKey.pos.col = active.col := by
    intro _
    dsimp [active]; split <;> exact fresh
  have register := marked_register_at_top activeSound activeMono zero activeTop activeMarked
  have raw := dispatchBlock_colon_scanValue dispatch
  have actualTop := scanValue_top_at_cursor activeBlock activeFresh (Int.le_of_eq activeTop) raw
  have consumed := scanValue_selected_consumed activeSound activeBlock register.1 register.2 activeFresh raw
  have activeCorr : ScannerSurfCorr active colon := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some ':' := by
    have h := preprocess_some_peek walk
    dsimp [active]; split <;> exact h
  obtain ⟨value,token,afterCorr⟩ := dispatchBlockValue_full_prod active colon activeCorr peek dispatch
  have nextColumn : after.col = prep.col+1 := by
    have literal : value.col = colon.col+1 := by cases token; rfl
    have actual := afterCorr.col_eq
    have prior := prepared.col_eq
    omega
  rw [activeCol] at actualTop consumed
  constructor
  · omega
  · simpa only [nextColumn,Nat.add_sub_cancel] using consumed

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
