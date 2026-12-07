import FlowValueHistory
import TracePrefixRuntimeFixture
import RightOpeningMetadata
import ColonDispatchRoute
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.ScalarProduction OwnerSource StreamBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace FreshEmptyActualFixture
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
abbrev flowGram : SurfPos := ⟨['\n',':',' ','c','\n'],6⟩
abbrev right : SurfPos := ⟨']'::flowGram.chars,5⟩
abbrev inside : SurfPos := ⟨'b'::right.chars,4⟩
abbrev opening : SurfPos := ⟨'['::inside.chars,3⟩
abbrev firstValue : SurfPos := ⟨' '::opening.chars,2⟩
abbrev firstColon : SurfPos := ⟨':'::firstValue.chars,1⟩
abbrev start : SurfPos := ⟨'a'::firstColon.chars,0⟩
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
def keyPair := (scanNextToken_preprocess seed).toOption.join.getD (seed,'a')
lemma keyChar : keyPair.2 = 'a' := by native_decide
lemma keyWalk : scanNextToken_preprocess seed = .ok (some (keyPair.1,'a')) := by
  have actual := result_default_eq (scanNextToken_preprocess seed) keyPrepFound (seed,'a')
  change scanNextToken_preprocess seed = .ok (some (keyPair.1,keyPair.2)) at actual
  rwa [keyChar] at actual
def keyPrep := if keyPair.1.allowDirectives then
  {keyPair.1 with allowDirectives := false,documentEverStarted := true} else keyPair.1
lemma keyPrepCursor : TracePrefixRuntimeFixture.cursor keyPair.1 = start := by native_decide
lemma keyCorr : ScannerSurfCorr keyPrep start := by
  obtain ⟨position,atPosition⟩ := scanNextToken_preprocess_corr seed start seedCorr keyPair.1 'a' keyWalk
  have actual : ScannerSurfCorr keyPair.1 start :=
    ((TracePrefixRuntimeFixture.cursor_eq atPosition).symm.trans keyPrepCursor) ▸ atPosition
  exact corr_of_allowDirectives_update actual
lemma keyFound : (scanNextToken seed).toOption.join.isSome := by native_decide
def afterKey := (scanNextToken seed).toOption.join.getD seed
lemma keyStep : scanNextToken seed = .ok (some afterKey) := result_default_eq _ keyFound seed
lemma keyRaw : scanNextToken_dispatchContent keyPrep 'a' = .ok afterKey := by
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
  have peek : afterColon.peek? = some ' ' := by native_decide
  unfold NextIsSep
  rw [peek]
  decide
lemma openPrepFound : (scanNextToken_preprocess afterColon).toOption.join.isSome := by native_decide
def openPair := (scanNextToken_preprocess afterColon).toOption.join.getD (seed,'[')
def openPrep := openPair.1
lemma openChar : openPair.2 = '[' := by native_decide
lemma openWalk : scanNextToken_preprocess afterColon = .ok (some (openPrep,'[')) := by
  have actual := result_default_eq (scanNextToken_preprocess afterColon) openPrepFound (seed,'[')
  change scanNextToken_preprocess afterColon = .ok (some (openPrep,openPair.2)) at actual
  rwa [openChar] at actual
lemma openCursor : TracePrefixRuntimeFixture.cursor openPrep = opening := by native_decide
lemma openCorr : ScannerSurfCorr openPrep opening := by
  obtain ⟨position,corr⟩ := scanNextToken_preprocess_corr afterColon firstValue valueCorr openPrep '[' openWalk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans openCursor) ▸ corr
lemma colonToken : GLit ':' firstColon firstValue := by
  obtain ⟨position,token,corr⟩ := dispatchBlockValue_full_prod colonPrep firstColon colonCorr
    (preprocess_some_peek colonWalk) colonRaw
  obtain rfl := ScannerSurfCorr_unique corr valueCorr
  exact token
lemma originalTraceContext : ∀ e events, TCompactMap 0 start e events → TLYamlStream start e events := by
  intro e events body
  have node : TBlockNode 0 .blockIn start e events := compactMap_to_blockNode (by decide)
    (sslComments_refl_of_col0 rfl) (.zero _) body
  simpa using TLYamlStream.single _ _ _ _ events [] (.nil _)
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _ node))) (.nil _)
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
lemma fullScanFound : (scan input).toOption.isSome := by native_decide
def fullTokens := (scan input).toOption.getD #[]
lemma fullAccepted : scan input = .ok fullTokens := by
  apply ok_of_toOption
  cases result : (scan input).toOption with
  | none => have found := fullScanFound; rw [result] at found; cases found
  | some tokens => simp [fullTokens,result]
lemma acceptedFuture : RunReceipt fullTokens afterColon :=
  ((RunReceipt.seed fullAccepted).step keyStep).step colonStep


lemma openedFound : (scanNextToken afterColon).toOption.join.isSome := by native_decide
def opened := (scanNextToken afterColon).toOption.join.getD seed
lemma openedStep : scanNextToken afterColon = .ok (some opened) := result_default_eq _ openedFound seed
lemma middleFound : (scanNextToken opened).toOption.join.isSome := by native_decide
def middle := (scanNextToken opened).toOption.join.getD seed
lemma middleStep : scanNextToken opened = .ok (some middle) := result_default_eq _ middleFound seed
lemma closedFound : (scanNextToken middle).toOption.join.isSome := by native_decide
def closed := (scanNextToken middle).toOption.join.getD seed
lemma closedStep : scanNextToken middle = .ok (some closed) := result_default_eq _ closedFound seed
lemma depths : seed.flowLevel = 0 ∧ afterKey.flowLevel = 0 ∧ afterColon.flowLevel = 0 ∧
    1 ≤ opened.flowLevel ∧ 1 ≤ middle.flowLevel ∧ closed.flowLevel = 0 := by native_decide
lemma actualPath : FlowClosePath opened closed := .step middleStep depths.2.2.2.2.1 (.close closedStep depths.2.2.2.2.2)
lemma beforeS : SDepth0 start afterColon := by
  have initial := scanSeed_depth0 input
  have keyS := initial.2.2.1.step keyStep depths.1 depths.2.1 initial.2.2.2
  exact keyS.step colonStep depths.2.1 depths.2.2.1 (initial.2.2.2.step keyStep)
lemma motion : FlowMotion start opening [] opened :=
  FlowMotion.open openedStep depths.2.2.1 depths.2.2.2.1 openWalk openCorr
    ((preprocess_goOut openWalk).trans afterColonState.events) beforeS
    (by native_decide) (((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep)
lemma sourceAtOpen : ∃ level : Fin opened.indents.size,
    level.val = 1 ∧ PairedMapSource start start opened level [] := by
  have original : PairedMapSource start start afterColon mapRow [] :=
    ⟨originalSourceS,fun e events body => by simpa using originalTraceContext e events (by simpa only [mapWidth] using body)⟩
  obtain ⟨prepLevel,index,atPrep⟩ := original.preprocess_survives openWalk (by simp [colonRows,mapRow])
  have raw := flow_open_dispatch_of_next openedStep depths.2.2.1 depths.2.2.2.1 openWalk
  have clear : openPrep.allowDirectives = false := by native_decide
  simp only [clear,Bool.false_eq_true,↓reduceIte] at raw
  obtain ⟨level,same,atOpen⟩ := atPrep.flow_dispatch raw
  exact ⟨level,same.trans index,atOpen⟩
lemma closedRows : closed.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] := by native_decide
def closedRow : Fin closed.indents.size := ⟨1,by rw [closedRows]; decide⟩
lemma closedWidth : width closed closedRow = 0 := by simp [width,closedRows,closedRow]
lemma originalAtClose : PairedMapSource start start closed closedRow [] := by
  obtain ⟨old,index,source⟩ := sourceAtOpen
  obtain ⟨level,same,atClose⟩ := source.flow_path depths.2.2.2.1 actualPath
  have eq : level = closedRow := Fin.ext (same.trans index)
  simpa only [eq] using atClose
lemma closedContent : ClosedFlowAt opening [] closed := (motion.close_path depths.2.2.2.1 actualPath).2
lemma closedCursor : TracePrefixRuntimeFixture.cursor closed = flowGram := by native_decide
lemma closedCorr : ScannerSurfCorr closed flowGram := by
  obtain ⟨ending,events,corr,_,_⟩ := closedContent
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans closedCursor) ▸ corr
lemma closedBundle : ScanBundle closed :=
  (((((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep).step openedStep).step middleStep).step closedStep
lemma closeFlags : closed.needIndentCheck = false ∧ closed.simpleKeyAllowed = false ∧ CompletedTail closed := by
  obtain ⟨prep,ch,walk⟩ := next_preprocessed closedStep
  exact flow_exit_flags closedStep depths.2.2.2.2.1 depths.2.2.2.2.2 walk
lemma closeComment : ¬ L4YAML.Proofs.ScannerCoupling.CommentOk closed := by
  obtain ⟨p,atOpened⟩ := scanNextToken_corr afterColon firstValue valueCorr opened openedStep
  obtain ⟨q,atMiddle⟩ := scanNextToken_corr opened p atOpened middle middleStep
  obtain ⟨prep,ch,walk⟩ := next_preprocessed closedStep
  exact flow_exit_comment_gate atMiddle closedStep depths.2.2.2.2.1 depths.2.2.2.2.2 walk
abbrev freshColon : SurfPos := ⟨[':',' ','c','\n'],0⟩
lemma freshPrepFound : (scanNextToken_preprocess closed).toOption.join.isSome := by native_decide
def freshPair := (scanNextToken_preprocess closed).toOption.join.getD (seed,':')
def freshPrep := freshPair.1
lemma freshChar : freshPair.2 = ':' := by native_decide
lemma freshWalk : scanNextToken_preprocess closed = .ok (some (freshPrep,':')) := by
  have actual := result_default_eq (scanNextToken_preprocess closed) freshPrepFound (seed,':')
  change scanNextToken_preprocess closed = .ok (some (freshPrep,freshPair.2)) at actual
  rwa [freshChar] at actual
lemma freshCursor : TracePrefixRuntimeFixture.cursor freshPrep = freshColon := by native_decide
lemma freshCorr : ScannerSurfCorr freshPrep freshColon := by
  obtain ⟨position,corr⟩ := scanNextToken_preprocess_corr closed flowGram closedCorr freshPrep ':' freshWalk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans freshCursor) ▸ corr
lemma freshStepFound : (scanNextToken closed).toOption.join.isSome := by native_decide
def afterFresh := (scanNextToken closed).toOption.join.getD seed
lemma freshStep : scanNextToken closed = .ok (some afterFresh) := result_default_eq _ freshStepFound seed
lemma freshFlags : freshPrep.inFlow = false ∧ freshPrep.allowDirectives = false ∧
    isValueCandidate freshPrep = true ∧ (scanValueClearKey freshPrep).simpleKey.possible = true ∧
    freshPrep.simpleKey.pos = freshPrep.currentPos ∧
    closed.simpleKey.pos.offset < closed.offset := by native_decide
lemma freshRaw : scanNextToken_dispatchBlockIndicators freshPrep ':' = .ok (some afterFresh) := by
  have candidate : isValueCandidate (if freshPrep.allowDirectives then
      {freshPrep with allowDirectives := false,documentEverStarted := true} else freshPrep) = true := by
    simpa only [freshFlags.2.1,Bool.false_eq_true,↓reduceIte] using freshFlags.2.2.1
  simpa only [freshFlags.2.1,Bool.false_eq_true,↓reduceIte] using
    colon_dispatch_of_next freshWalk freshFlags.1 candidate freshStep
lemma actualLanding : ∃ line, SSLComments flowGram line ∧ SIndent 0 line freshColon := by
  have landing := fresh_colon_landing closedCorr freshWalk freshCorr closeComment closeFlags.1
    closeFlags.2.1 freshFlags.2.2.2.2.2 freshFlags.2.2.2.2.1 freshFlags.1 freshFlags.2.1 freshRaw
  have column : freshPrep.col = 0 := by native_decide
  simpa only [column] using landing
lemma actualSeparation : SSeparate 1 .flowOut firstValue opening := by
  exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
lemma producedHistory : ∃ events, MapPrefix closed closedRow start freshColon ∧
    TMapPrefix 0 start freshColon events ∧ PairedMapSource start freshColon closed closedRow events ∧
    goOut closed.tokens.toList [] = (events,[]) := by
  obtain ⟨line,comments,indent⟩ := actualLanding
  have head : MapValueHead 0 start firstValue [] := .implicit keySyntax.2.1 colonToken
  have floor := originalAtClose.surface.content_floor closedBundle.base closedBundle.mono
  have result := originalAtClose.flow_value_history
    (GStar.nil start) (TStar.nil start) (closedWidth ▸ head)
    (by simpa using closedContent) (by simpa only [closedWidth] using actualSeparation)
    floor closedCorr comments (closedWidth ▸ indent)
  simpa only [closedWidth,List.nil_append] using result

lemma freshRows : freshPrep.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] := by native_decide
def preparedRow : Fin freshPrep.indents.size := ⟨1,by rw [freshRows]; decide⟩
lemma preparedWidth : width freshPrep preparedRow = 0 := by simp [width,freshRows,preparedRow]
lemma originalAtPrep : PairedMapSource start start freshPrep preparedRow [] := by
  obtain ⟨level,index,source⟩ := originalAtClose.preprocess_survives freshWalk (by simp [closedRows,closedRow])
  have same : level = preparedRow := Fin.ext index
  simpa only [same] using source
lemma freshAfterMetadata : afterFresh.needIndentCheck = false ∧ afterFresh.currentIndent = 0 ∧
    afterFresh.peek? = some ' ' ∧ freshPrep.col = 0 ∧ afterFresh.flowLevel = 0 := by native_decide

/-- The previously refuting accepted example now reaches the real T value
    park via empty-key grammar, while keeping the original paired map
    source and its full future-entry continuation at the CURRENT row. -/
lemma producedFreshValuePhase : Depth0 start afterFresh ∧
    ∃ (events : List Event) (level : Fin afterFresh.indents.size) (value : SurfPos),
      GLit ':' freshColon value ∧ ScannerSurfCorr afterFresh value ∧
      DocBridge.TSLYamlStream start afterFresh start [] events [] ∧
      TPendingNode start afterFresh false start value [] events [] ∧
      PairedMapSource start start afterFresh level [] ∧
      PairedMapSource start freshColon afterFresh level events := by
  obtain ⟨events,historyS,historyT,_,coupling⟩ := producedHistory
  have before : DocBridge.TSLYamlStream start freshPrep start [] events [] :=
    ⟨seedState.stream,by simpa using (preprocess_goOut freshWalk).trans coupling⟩
  have sHistory : MapPrefix freshPrep preparedRow start freshColon := by
    simpa only [MapPrefix,closedWidth,preparedWidth] using historyS
  have tHistory : TMapPrefix (width freshPrep preparedRow) start freshColon events := by
    simpa only [preparedWidth] using historyT
  have placeholders := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv
    closed freshPrep ':' freshWalk closedBundle.akpi
  have slots := (L4YAML.Proofs.PendingKeySound.preprocess_sound freshWalk closedBundle.sound closedBundle.mono).slots
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base freshWalk closedBundle.base
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono freshWalk closedBundle.mono
  have floor : IndentFloor afterFresh (width freshPrep preparedRow+1) := by
    rw [preparedWidth]
    refine ⟨freshAfterMetadata.1,?_⟩
    unfold minContentIndentOf
    rw [freshAfterMetadata.2.1]
    decide
  have next : NextIsSep afterFresh := by unfold NextIsSep; rw [freshAfterMetadata.2.2.1]; decide
  have column : width freshPrep preparedRow = freshPrep.col := by rw [preparedWidth,freshAfterMetadata.2.2.2.1]
  obtain ⟨level,value,index,token,corr,state,park,original,advanced⟩ := originalAtPrep.fresh_colon
    sHistory tHistory before rfl freshCorr (preprocess_some_peek freshWalk) freshRaw placeholders slots base mono
    freshFlags.2.2.2.1 freshFlags.2.2.2.2.1 column floor next
  have surface := ((motion.close_path depths.2.2.2.1 actualPath).1).step freshStep
    depths.2.2.2.2.2 freshAfterMetadata.2.2.2.2 closedBundle
  have tDepth : TDepth0 start afterFresh := ⟨false,start,value,[],events,[],state,park,corr,nofun⟩
  exact ⟨⟨tDepth,surface,closedBundle.step freshStep⟩,events,level,value,token,corr,state,park,original,advanced⟩

lemma verifiedFreshReturn : scan input = .ok fullTokens ∧ Depth0 start afterFresh ∧
    ∃ (events : List Event) (level : Fin afterFresh.indents.size) (value : SurfPos),
      GLit ':' freshColon value ∧ ScannerSurfCorr afterFresh value ∧
      DocBridge.TSLYamlStream start afterFresh start [] events [] ∧
      TPendingNode start afterFresh false start value [] events [] ∧
      PairedMapSource start start afterFresh level [] ∧
      PairedMapSource start freshColon afterFresh level events :=
  ⟨fullAccepted,producedFreshValuePhase⟩

end FreshEmptyActualFixture
