import MatchedExistingQuestion
import HistoryLanding
import TracePrefixRuntimeFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.ScalarProduction OwnerSource StreamBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace QuestionHistorySeedFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
lemma result_default_eq {E A : Type} (r : Except E (Option A))
    (h : r.toOption.join.isSome) (fallback : A) : r = .ok (some (r.toOption.join.getD fallback)) := by
  cases r with
  | error e => cases h
  | ok value => cases value with
    | none => cases h
    | some a => rfl
lemma ok_of_toOption {E A : Type} {r : Except E A} {a : A}
    (h : r.toOption = some a) : r = .ok a := by
  cases r with
  | error e => cases h
  | ok b => exact congrArg Except.ok (Option.some.inj h)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev cGram : SurfPos := ⟨['\n'],3⟩
abbrev cValue : SurfPos := ⟨' '::'c'::cGram.chars,1⟩
abbrev cColon : SurfPos := ⟨':'::cValue.chars,0⟩
abbrev bGram : SurfPos := ⟨'\n'::cColon.chars,5⟩
abbrev bValue : SurfPos := ⟨' '::'b'::bGram.chars,3⟩
abbrev bColon : SurfPos := ⟨':'::bValue.chars,2⟩
abbrev bLine : SurfPos := ⟨' '::' '::bColon.chars,0⟩
abbrev gram : SurfPos := ⟨'\n'::bLine.chars,7⟩
abbrev right : SurfPos := ⟨']'::gram.chars,6⟩
abbrev inside : SurfPos := ⟨'a'::right.chars,5⟩
abbrev flowOpening : SurfPos := ⟨'['::inside.chars,4⟩
abbrev slot : SurfPos := ⟨' '::flowOpening.chars,3⟩
abbrev nestedQ : SurfPos := ⟨'?'::slot.chars,2⟩
abbrev rootSlot : SurfPos := ⟨' '::nestedQ.chars,1⟩
abbrev opening : SurfPos := ⟨'?'::rootSlot.chars,0⟩
abbrev firstValue : SurfPos := ⟨'\n'::opening.chars,2⟩
abbrev firstColon : SurfPos := ⟨':'::firstValue.chars,1⟩
abbrev start : SurfPos := ⟨'k'::firstColon.chars,0⟩
abbrev input := String.ofList start.chars
abbrev seed := scanSeed input
lemma seedCursor : TracePrefixRuntimeFixture.cursor seed = start := by native_decide
lemma seedCorr : ScannerSurfCorr seed start := by
  obtain ⟨position,_,corr,_,_⟩ := initial_stream_and_prefix input
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans seedCursor) ▸ corr
lemma seedState : DocBridge.TSLYamlStream start seed start [] [] [] := by
  apply DocBridge.TSLYamlStream.seed
  unfold seed scanSeed
  split
  · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]
    simp [ScannerState.emit,ScannerState.mk']
  · simp [ScannerState.emit,ScannerState.mk']
lemma keyPrepFound : (scanNextToken_preprocess seed).toOption.join.isSome := by native_decide
def keyPair := (scanNextToken_preprocess seed).toOption.join.getD (seed,'k')
lemma keyChar : keyPair.2 = 'k' := by native_decide
lemma keyWalk : scanNextToken_preprocess seed = .ok (some (keyPair.1,'k')) := by
  have actual := result_default_eq (scanNextToken_preprocess seed) keyPrepFound (seed,'k')
  change scanNextToken_preprocess seed = .ok (some (keyPair.1,keyPair.2)) at actual
  rwa [keyChar] at actual
def keyPrep := if keyPair.1.allowDirectives then
  {keyPair.1 with allowDirectives := false,documentEverStarted := true} else keyPair.1
lemma keyPrepCursor : TracePrefixRuntimeFixture.cursor keyPair.1 = start := by native_decide
lemma keyCorr : ScannerSurfCorr keyPrep start := by
  obtain ⟨position,atPosition⟩ := scanNextToken_preprocess_corr seed start seedCorr keyPair.1 'k' keyWalk
  have actual : ScannerSurfCorr keyPair.1 start :=
    ((TracePrefixRuntimeFixture.cursor_eq atPosition).symm.trans keyPrepCursor) ▸ atPosition
  exact corr_of_allowDirectives_update actual
lemma keyFound : (scanNextToken seed).toOption.join.isSome := by native_decide
def afterKey := (scanNextToken seed).toOption.join.getD seed
lemma keyStep : scanNextToken seed = .ok (some afterKey) := result_default_eq _ keyFound seed
lemma keyRaw : scanNextToken_dispatchContent keyPrep 'k' = .ok afterKey := by
  apply ok_of_toOption
  native_decide
lemma keyCursor : TracePrefixRuntimeFixture.cursor afterKey = firstColon := by native_decide
lemma keySyntax : SImplicitKey start firstColon ∧ TImplicitKey start firstColon [] ∧ ScannerSurfCorr afterKey firstColon := by
  obtain ⟨_,make⟩ := dispatchContent_plainScalar_key_prod keyPrep start keyCorr
    (by native_decide) (by native_decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by native_decide) keyRaw
  obtain ⟨gram,scan,plain,white,_,corr⟩ := make (by native_decide)
  have same : scan = firstColon := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans keyCursor
  subst scan
  have sep := gstar_sswhite_to_gopt_sep white
  exact ⟨.yamlKey _ _ _ plain sep,.yamlKey _ _ _ plain sep,corr⟩
lemma keyEvents : goOut afterKey.tokens.toList [] = ([],[]) := by
  have prepared : goOut keyPrep.tokens.toList [] = ([],[]) := by
    have actual := (preprocess_goOut keyWalk).trans seedState.events
    dsimp [keyPrep]
    split <;> exact actual
  obtain ⟨str,tokens⟩ := ContentBridge.dispatchContent_plain_tokens keyRaw
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have push : ContentBridge.PushesTrace keyPrep.tokens afterKey.tokens [] := by
    rw [tokens]
    exact ContentBridge.pushesTrace_push_scalar _ _ rfl
  have result := push.goOut_at []
  simpa only [prepared,List.append_nil] using result
lemma colonPrepFound : (scanNextToken_preprocess afterKey).toOption.join.isSome := by native_decide
def colonPair := (scanNextToken_preprocess afterKey).toOption.join.getD (seed,':')
def colonPrep := colonPair.1
lemma colonChar : colonPair.2 = ':' := by native_decide
lemma colonWalk : scanNextToken_preprocess afterKey = .ok (some (colonPrep,':')) := by
  have actual := result_default_eq (scanNextToken_preprocess afterKey) colonPrepFound (seed,':')
  change scanNextToken_preprocess afterKey = .ok (some (colonPrep,colonPair.2)) at actual
  rwa [colonChar] at actual
lemma colonCursor : TracePrefixRuntimeFixture.cursor colonPrep = firstColon := by native_decide
lemma colonCorr : ScannerSurfCorr colonPrep firstColon := by
  obtain ⟨position,corr⟩ := scanNextToken_preprocess_corr afterKey firstColon keySyntax.2.2 colonPrep ':' colonWalk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans colonCursor) ▸ corr
lemma colonFound : (scanNextToken afterKey).toOption.join.isSome := by native_decide
def afterColon := (scanNextToken afterKey).toOption.join.getD seed
lemma colonStep : scanNextToken afterKey = .ok (some afterColon) := result_default_eq _ colonFound seed
lemma colonRaw : scanNextToken_dispatchBlockIndicators colonPrep ':' = .ok (some afterColon) := by
  apply TracePrefixRuntimeFixture.result_eq_of_join
  native_decide
lemma valueCursor : TracePrefixRuntimeFixture.cursor afterColon = firstValue := by native_decide
lemma valueCorr : ScannerSurfCorr afterColon firstValue := by
  obtain ⟨position,_,corr⟩ := dispatchBlockValue_full_prod colonPrep firstColon colonCorr
    (preprocess_some_peek colonWalk) colonRaw
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans valueCursor) ▸ corr
lemma nextAfterColon : NextIsSep afterColon := by
  have peek : afterColon.peek? = some '\n' := by native_decide
  unfold NextIsSep
  rw [peek]
  decide
lemma openPrepFound : (scanNextToken_preprocess afterColon).toOption.join.isSome := by native_decide
def openPair := (scanNextToken_preprocess afterColon).toOption.join.getD (seed,'?')
def openPrep := openPair.1
lemma openChar : openPair.2 = '?' := by native_decide
lemma openWalk : scanNextToken_preprocess afterColon = .ok (some (openPrep,'?')) := by
  have actual := result_default_eq (scanNextToken_preprocess afterColon) openPrepFound (seed,'?')
  change scanNextToken_preprocess afterColon = .ok (some (openPrep,openPair.2)) at actual
  rwa [openChar] at actual
lemma openCursor : TracePrefixRuntimeFixture.cursor openPrep = opening := by native_decide
lemma openCorr : ScannerSurfCorr openPrep opening := by
  obtain ⟨position,corr⟩ := scanNextToken_preprocess_corr afterColon firstValue valueCorr openPrep '?' openWalk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans openCursor) ▸ corr
lemma actualComments : SSLComments firstValue opening :=
  comments_of_preprocess_to_zero valueCorr openWalk nextAfterColon openCorr rfl
lemma colonToken : GLit ':' firstColon firstValue := by
  obtain ⟨position,token,corr⟩ := dispatchBlockValue_full_prod colonPrep firstColon colonCorr
    (preprocess_some_peek colonWalk) colonRaw
  obtain rfl := ScannerSurfCorr_unique corr valueCorr
  exact token
lemma firstEntryS : SBlockMapEntry 0 start opening := .implicitKeyEmpty _ _ _ _ _ keySyntax.1 colonToken actualComments
lemma firstEntryT : TBlockMapEntry 0 start opening [] := .implicitKeyEmpty _ _ _ _ _ _ keySyntax.2.1 colonToken actualComments
lemma originalTraceContext : ∀ e events, TCompactMap 0 start e events → TLYamlStream start e events := by
  intro e events body
  have node : TBlockNode 0 .blockIn start e events := compactMap_to_blockNode (by decide)
    (sslComments_refl_of_col0 rfl) (.zero _) body
  simpa using TLYamlStream.single _ _ _ _ events [] (.nil _)
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ node))) (.nil _)
lemma completedFirstMap : TLYamlStream start opening [] := by
  exact originalTraceContext opening [] (by simpa using TCompactMap.mk _ _ _ _ _ _ firstEntryT (.nil _ _))

lemma colonFloor : IndentFloor afterColon 1 := ⟨by native_decide,by native_decide⟩
lemma valueRoute : ∀ slot e events, GLit ':' firstColon slot → TBlockNode 1 .blockOut slot e events →
    TLYamlStream start e events := by
  intro slot e events lit node
  have body : TCompactMap 0 start e events := by
    simpa using TCompactMap.mk _ _ _ _ _ _ (.implicitKeyNode _ _ _ _ _ _ _ keySyntax.2.1 lit node) (.nil _ _)
  exact originalTraceContext e events body
lemma afterColonState : DocBridge.TSLYamlStream start afterColon start [] [] [] := by
  have state : DocBridge.TSLYamlStream start colonPrep start [] [] [] :=
    ⟨seedState.stream,(preprocess_goOut colonWalk).trans keyEvents⟩
  have slots : colonPrep.simpleKey.possible = true → ∀ i t,
      i = colonPrep.simpleKey.tokenIndex ∨ i = colonPrep.simpleKey.tokenIndex+1 →
      colonPrep.tokens.toList[i]? = some t → t.val = .placeholder := by
    intro hp i t hi ht
    obtain ⟨h1,h2,h3,h4⟩ :=
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv
        afterKey colonPrep ':' colonWalk ((scanSeed_depth0 input).2.2.2.step keyStep).akpi).1 hp
    rw [Array.getElem?_toList] at ht
    rcases hi with rfl | rfl
    · rw [Array.getElem?_eq_getElem h1] at ht
      cases ht
      exact h3 h1
    · rw [Array.getElem?_eq_getElem h2] at ht
      cases ht
      exact h4 h2
  obtain ⟨slot,lit,corr,state,_⟩ := TPendingNode.colon_step state colonCorr
    (preprocess_some_peek colonWalk) colonRaw slots
    (fun slot e events lit node => by simpa using valueRoute slot e events lit node) colonFloor nextAfterColon
  exact state
lemma openEvents : goOut openPrep.tokens.toList [] = ([],[]) :=
  (preprocess_goOut openWalk).trans afterColonState.events
lemma colonRows : afterColon.indents = #[{column := -1,isSequence := false},
    {column := 0,isSequence := false}] := by native_decide
def mapRow : Fin afterColon.indents.size := ⟨1,by rw [colonRows]; decide⟩
lemma mapWidth : width afterColon mapRow = 0 := by simp [width,colonRows,mapRow]
lemma originalSourceS : MapSource start start afterColon mapRow := by
  exact .root (by simp [colonRows,mapRow]) (fun c _ lower => by rw [mapWidth] at lower; omega)
    rfl (GStar.nil _) (by rw [mapWidth]; exact SIndent.zero _)
lemma historyS : MapPrefix afterColon mapRow start opening := by
  change GStar (GSeq (SBlockMapEntry (width afterColon mapRow)) (SIndent (width afterColon mapRow))) start opening
  rw [mapWidth]
  exact .cons _ _ _ (.mk _ _ _ firstEntryS (SIndent.zero _)) (.nil _)
lemma historyT : TMapPrefix 0 start opening [] := by
  have initial : TMapPrefix 0 start start [] := TStar.nil _
  simpa using initial.push firstEntryT (SIndent.zero _)
lemma advancedSourceS : MapSource start opening afterColon mapRow := originalSourceS.after_history historyS
lemma advancedTraceContext : ∀ e events, TCompactMap 0 opening e events → TLYamlStream start e events := by
  have result := trace_context_after_history (prior := []) originalTraceContext historyT
  simpa only [List.nil_append] using result

lemma fullScanFound : (scan input).toOption.isSome := by native_decide
def fullTokens := (scan input).toOption.getD #[]
lemma fullAccepted : scan input = .ok fullTokens := by
  apply ok_of_toOption
  cases result : (scan input).toOption with
  | none => have found := fullScanFound; rw [result] at found; cases found
  | some tokens => simp [fullTokens,result]
lemma acceptedFuture : RunReceipt fullTokens afterColon :=
  ((RunReceipt.seed fullAccepted).step keyStep).step colonStep

lemma pairedHistoryProduced : MapSource start opening afterColon mapRow ∧
    (∀ e events, TCompactMap 0 opening e events → TLYamlStream start e events) ∧
    TMapPrefix 0 start opening [] ∧ start ≠ opening ∧
    goOut openPrep.tokens.toList [] = ([],[]) ∧ RunReceipt fullTokens afterColon :=
  ⟨advancedSourceS,advancedTraceContext,historyT,(by decide),openEvents,acceptedFuture⟩

lemma rootFound : (scanNextToken afterColon).toOption.join.isSome := by native_decide
def root := (scanNextToken afterColon).toOption.join.getD seed
lemma rootStep : scanNextToken afterColon = .ok (some root) := result_default_eq _ rootFound seed
lemma flags : openPrep.allowDirectives = false ∧ openPrep.inFlow = false ∧
    openPrep.needIndentCheck = false ∧ isKeyCandidate openPrep = true ∧
    openPrep.currentIndent = (openPrep.col : Int) := by native_decide
lemma rootRaw : scanNextToken_dispatchBlockIndicators openPrep '?' = .ok (some root) := by
  have actual := question_dispatch_of_next openWalk flags.2.1
    (by simpa [flags.1] using flags.2.2.2.1) rootStep
  simpa only [flags.1,Bool.false_eq_true,↓reduceIte] using actual
lemma prepRows : openPrep.indents = #[{column := -1,isSequence := false},
    {column := 0,isSequence := false}] := by native_decide
def prepRow : Fin openPrep.indents.size := ⟨1,by rw [prepRows]; decide⟩
lemma prepWidth : width openPrep prepRow = 0 := by simp [width,prepRows,prepRow]
lemma prepSource : MapSource start opening openPrep prepRow := by
  have row : openPrep.indents[prepRow] = afterColon.indents[mapRow] := by
    simp only [prepRows,colonRows]
    rfl
  exact advancedSourceS.preprocess openWalk row
lemma family : MappingSources start openPrep := by
  intro level nonnegative kind
  have size : openPrep.indents.size = 2 := by rw [prepRows]; rfl
  have bound : level.val < 2 := Nat.lt_of_lt_of_le level.isLt (Nat.le_of_eq size)
  have choices : level.val = 0 ∨ level.val = 1 := by omega
  rcases choices with zero | one
  · have impossible : width openPrep level = 0 := by simp [width,prepRows,zero]
    have negative : openPrep.indents[level].column = -1 := by simp [prepRows,zero]
    omega
  · have same : level = prepRow := Fin.ext one
    subst level
    exact ⟨opening,prepSource⟩
lemma rootProduced : PrefixedQuestionProduced start [] root := by
  have bundle := ((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound openWalk bundle.sound bundle.mono
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base openWalk bundle.base
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono openWalk bundle.mono
  have state : DocBridge.TSLYamlStream start openPrep start [] [] [] :=
    ⟨afterColonState.stream,openEvents⟩
  exact matched_existing_question family prepSource
    (by simp [prepRows,prepRow]) (by simp [prepRow,prepRows]) state rfl
    openCorr (preprocess_some_peek openWalk) flags.2.1 sound.slots base mono
    flags.2.2.1 flags.2.2.2.2 rootRaw (by simpa using advancedTraceContext)

end QuestionHistorySeedFixture
