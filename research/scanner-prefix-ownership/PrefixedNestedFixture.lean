import DocumentRootSource
import PrefixedQuestionFlow
import RebuiltOwnerTransport
import RightOpeningMetadata
import TracePrefixRuntimeFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TokenEvents
open OwnerSource StreamBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PrefixedNestedFixture
lemma result_default_eq {E A : Type} (r : Except E (Option A))
    (h : r.toOption.join.isSome) (fallback : A) :
    r = .ok (some (r.toOption.join.getD fallback)) := by
  cases r with
  | error e => cases h
  | ok value => cases value with
    | none => cases h
    | some a => rfl
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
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
abbrev opening : SurfPos := ⟨'['::inside.chars,4⟩
abbrev slot : SurfPos := ⟨' '::opening.chars,3⟩
abbrev nestedQ : SurfPos := ⟨'?'::slot.chars,2⟩
abbrev rootSlot : SurfPos := ⟨' '::nestedQ.chars,1⟩
abbrev rootQ : SurfPos := ⟨'?'::rootSlot.chars,0⟩
abbrev docSlot : SurfPos := ⟨'\n'::rootQ.chars,3⟩
abbrev start : SurfPos := ⟨'-'::'-'::'-'::docSlot.chars,0⟩
abbrev input := String.ofList start.chars
abbrev seed := scanSeed input
/- Every state selector is independent of its successful-step proof. Native
   observations concern execution/metadata only; the assurance prefix and
   original node sources below come from the actual DocStart producer. -/
lemma markerFound : (scanNextToken seed).toOption.join.isSome := by native_decide
def markerState := (scanNextToken seed).toOption.join.getD seed
lemma markerStep : scanNextToken seed = .ok (some markerState) := result_default_eq _ markerFound seed
lemma markerPrepFound : (scanNextToken_preprocess seed).toOption.join.isSome := by native_decide
def markerPair := (scanNextToken_preprocess seed).toOption.join.getD (seed,'-')
lemma markerChar : markerPair.2 = '-' := by native_decide
lemma markerWalk : scanNextToken_preprocess seed = .ok (some (markerPair.1,'-')) := by
  have actual := result_default_eq (scanNextToken_preprocess seed) markerPrepFound (seed,'-')
  change scanNextToken_preprocess seed = .ok (some (markerPair.1,markerPair.2)) at actual
  rwa [markerChar] at actual
lemma rawMarker : scanDocumentStart markerPair.1 = markerState := by native_decide
lemma markerPrepCursor : TracePrefixRuntimeFixture.cursor markerPair.1 = start := by native_decide
lemma seedCursor : TracePrefixRuntimeFixture.cursor seed = start := by native_decide
lemma markerCursor : TracePrefixRuntimeFixture.cursor markerState = docSlot := by native_decide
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
lemma markerProduced : SCDirectivesEnd start docSlot ∧
    ScannerSurfCorr markerState docSlot ∧
    DocBridge.TSLYamlStream start markerState start [] [.beginDocument] [] := by
  obtain ⟨position,atPosition⟩ := scanNextToken_preprocess_corr seed start seedCorr markerPair.1 '-' markerWalk
  have atMarker : ScannerSurfCorr markerPair.1 start :=
    ((TracePrefixRuntimeFixture.cursor_eq atPosition).symm.trans markerPrepCursor) ▸ atPosition
  have markerPrepState : DocBridge.TSLYamlStream start markerPair.1 start [] [] [] :=
    ⟨seedState.stream,(preprocess_goOut markerWalk).trans seedState.events⟩
  obtain ⟨ending,marker,corr,state⟩ := markerPrepState.docStart start atMarker docSlot.chars rfl rfl
  rw [rawMarker] at corr state
  have same : ending = docSlot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans markerCursor
  subst ending
  exact ⟨marker,corr,by simpa using state⟩
lemma prepFound : (scanNextToken_preprocess markerState).toOption.join.isSome := by native_decide
def firstPrep := (scanNextToken_preprocess markerState).toOption.join.getD (seed,'?')
lemma prepChar : firstPrep.2 = '?' := by native_decide
lemma prepEq : scanNextToken_preprocess markerState = .ok (some (firstPrep.1,'?')) := by
  have actual := result_default_eq (scanNextToken_preprocess markerState) prepFound (seed,'?')
  change scanNextToken_preprocess markerState = .ok (some (firstPrep.1,firstPrep.2)) at actual
  rwa [prepChar] at actual
lemma prepCursor : TracePrefixRuntimeFixture.cursor firstPrep.1 = rootQ := by native_decide
lemma rootFound : (scanNextToken markerState).toOption.join.isSome := by native_decide
def root := (scanNextToken markerState).toOption.join.getD seed
lemma rootStep : scanNextToken markerState = .ok (some root) := result_default_eq _ rootFound seed
lemma rootActive : firstPrep.1.allowDirectives = false ∧ firstPrep.1.inFlow = false ∧
    isKeyCandidate firstPrep.1 = true := by native_decide
lemma rootRaw : scanNextToken_dispatchBlockIndicators firstPrep.1 '?' = .ok (some root) := by
  have actual := question_dispatch_of_next prepEq rootActive.2.1
    (by simpa [rootActive.1] using rootActive.2.2) rootStep
  simpa only [rootActive.1,Bool.false_eq_true,↓reduceIte] using actual
lemma rootFlags : firstPrep.1.inFlow = false ∧ firstPrep.1.needIndentCheck = false ∧ firstPrep.1.col = 0 := by native_decide
lemma rootIndents : firstPrep.1.indents = #[{column := -1,isSequence := false}] := by native_decide
lemma rootMarks : firstPrep.1.pendingKeys = #[none] := by native_decide

lemma rootProduced : PrefixedQuestionProduced start [.beginDocument] root := by
  have corrDoc := markerProduced.2.1
  obtain ⟨position,atPosition⟩ := scanNextToken_preprocess_corr markerState docSlot corrDoc firstPrep.1 '?' prepEq
  have atQ : ScannerSurfCorr firstPrep.1 rootQ :=
    ((TracePrefixRuntimeFixture.cursor_eq atPosition).symm.trans prepCursor) ▸ atPosition
  have comments : SSLComments docSlot rootQ := TracePrefixFixture.comments _ _
  have original : ∀ e, SBlockNode 0 .blockIn docSlot e → SLYamlStream start e := by
    intro e node
    exact .single start start e e (.nil _) (.some _ _
      (.explicit _ _ (.withContent _ _ _ markerProduced.1 (.left _ _ (.mk _ _ node))))) (.nil _)
  have trace : ∀ e events, TBlockNode 0 .blockIn docSlot e events →
      TLYamlStream start e ([.beginDocument] ++ events) := by
    intro e events node
    simpa using DocBridge.TLYamlStream.explicitRoute seedState.stream (GStar.nil start)
      markerProduced.1 (TAlt.left _ _ _ (TLBareDocument.mk _ _ _ node))
  have state : DocBridge.TSLYamlStream start firstPrep.1 start [] [.beginDocument] [] :=
    ⟨markerProduced.2.2.stream,(preprocess_goOut prepEq).trans markerProduced.2.2.events⟩
  exact prefixed_root_question_from_slot rootIndents rootMarks state rfl atQ
    (preprocess_some_peek prepEq) rootFlags.1 rootFlags.2.1 rootRaw original trace comments
    (by rw [rootFlags.2.2]; exact .zero _)

lemma rootCursor : TracePrefixRuntimeFixture.cursor root = rootSlot := by native_decide
lemma nestedPrepFound : (scanNextToken_preprocess root).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess root).toOption.join.getD (seed,'?')
def prep := prepPair.1
lemma nestedChar : prepPair.2 = '?' := by native_decide
lemma walk : scanNextToken_preprocess root = .ok (some (prep,'?')) := by
  have actual := result_default_eq (scanNextToken_preprocess root) nestedPrepFound (seed,'?')
  change scanNextToken_preprocess root = .ok (some (prep,prepPair.2)) at actual
  rwa [nestedChar] at actual
lemma nestedPrepCursor : TracePrefixRuntimeFixture.cursor prep = nestedQ := by native_decide
lemma flags : prep.allowDirectives = false ∧ prep.inFlow = false ∧
    prep.needIndentCheck = false ∧ isKeyCandidate prep = true := by native_decide
lemma rightLanding : root.currentIndent < (prep.col : Int) := by native_decide
lemma nestedFound : (scanNextToken root).toOption.join.isSome := by native_decide
def nested := (scanNextToken root).toOption.join.getD seed
lemma nestedStep : scanNextToken root = .ok (some nested) := result_default_eq _ nestedFound seed
lemma dispatch : scanNextToken_dispatchBlockIndicators prep '?' = .ok (some nested) := by
  have h := question_dispatch_of_next walk flags.2.1 (by simpa [flags.1] using flags.2.2.2) nestedStep
  simpa only [flags.1,Bool.false_eq_true,↓reduceIte] using h
lemma sizes : root.indents.size = 2 ∧ prep.indents.size = 2 ∧ nested.indents.size = 3 := by native_decide
def rootRow : Fin root.indents.size := ⟨1,by rw [sizes.1]; decide⟩
def oldParent : Fin prep.indents.size := ⟨1,by rw [sizes.2.1]; decide⟩
def parent : Fin nested.indents.size := ⟨1,by rw [sizes.2.2]; decide⟩
def child : Fin nested.indents.size := ⟨2,by rw [sizes.2.2]; decide⟩
lemma actualRows : nested.indents = #[{column := -1,isSequence := false},
    {column := 0,isSequence := false},{column := 2,isSequence := false}] := by native_decide
lemma widths : width nested parent = 0 ∧ width nested child = 2 := by
  simp [width,actualRows,parent,child]
lemma typedOpening : MapOpening nested parent child rootSlot nestedQ :=
  .compact (offset := 1) (by rw [widths.1,widths.2]) (.succ _ _ _ _ (.zero _))
lemma left_unique {q₁ q₂ p : SurfPos} (a : GLit '?' q₁ p) (b : GLit '?' q₂ p) : q₁=q₂ := by
  cases a
  cases b
  rfl
lemma ok_of_toOption {E A : Type} {r : Except E A} {a : A}
    (h : r.toOption = some a) : r = .ok a := by
  cases r with
  | error e => cases h
  | ok b => exact congrArg Except.ok (Option.some.inj h)

/- The new matched factory is in this concrete proof's dependency chain.
   Its T whole-map premise is embedded from the actual original root
   source. Only cursor/flag/index observations use native evaluation. -/
lemma nestedProduced : PrefixedQuestionProduced start [.beginDocument] nested := by
  obtain ⟨frame,family,q,oldSlot,level,top,column,lit,corr,source,original,trace,history,block,closedEvents,openEvents,state,pending,coupled⟩ := rootProduced
  have slotEq : oldSlot = rootSlot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans rootCursor
  subst oldSlot
  have qEq : q = rootQ := left_unique lit (.mk _ _)
  subst q
  have levelEq : level = rootRow := Fin.ext (by change level.val = 1; have := sizes.1; omega)
  subst level
  have keyTop : root.explicitKeyCol ≤ root.currentIndent := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,keyAt,_⟩ := frame
    exact Int.le_of_eq keyAt
  have arrays := preprocess_arrays_of_right walk keyTop rightLanding
  have row : prep.indents[oldParent] = root.indents[rootRow] := by
    simp only [arrays.1]
    rfl
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols root := by
    intro c mark
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,
      arrays.1,arrays.2] using mark
  have parentSource : ParentSlot start rootSlot prep oldParent :=
    original.reindex row (fun c marked _ => cover c marked)
  obtain ⟨actual,atActual⟩ := scanNextToken_preprocess_corr root rootSlot corr prep '?' walk
  have atQ : ScannerSurfCorr prep nestedQ :=
    ((TracePrefixRuntimeFixture.cursor_eq atActual).symm.trans nestedPrepCursor) ▸ atActual
  have rootBundle := ((scanSeed_depth0 input).2.2.2.step markerStep).step rootStep
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk rootBundle.sound rootBundle.mono
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base walk rootBundle.base
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk rootBundle.mono
  have stateAtPrep : DocBridge.TSLYamlStream start prep block closedEvents openEvents [] :=
    ⟨state.stream,(preprocess_goOut walk).trans state.events⟩
  have context : ∀ e events, TCompactMap nestedQ.col nestedQ e events → TLYamlStream start e ([.beginDocument] ++ events) := by
    intro e events body
    have key : TBlockIndented 0 .blockOut rootSlot e events :=
      .compactMap 0 .blockOut 1 _ _ _ _ (.succ _ _ _ _ (.zero _)) body
    have whole : TCompactMap 0 rootQ e events := by
      simpa using TCompactMap.mk _ _ _ _ _ _
        (.explicitEmpty _ _ _ _ _ (.mk _ _) key) (.nil _ _)
    have zeroWidth : width root rootRow = 0 := column.symm
    exact trace e events (zeroWidth ▸ whole)
  exact prefixed_matched_question_push (family.preprocess walk) (.inl parentSource)
    stateAtPrep coupled atQ (preprocess_some_peek walk) flags.2.1 sound.slots base mono flags.2.2.1
    dispatch (by native_decide) rfl (by change 2 = prep.indents.size; exact sizes.2.1.symm)
    rfl typedOpening context

lemma nestedCursor : TracePrefixRuntimeFixture.cursor nested = slot := by native_decide
lemma nestedCorr : ScannerSurfCorr nested slot := by
  obtain ⟨_,_,_,oldSlot,_,_,_,_,corr,_⟩ := nestedProduced
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans nestedCursor) ▸ corr
lemma zeroDepths : seed.flowLevel = 0 ∧ root.flowLevel = 0 ∧ nested.flowLevel = 0 := by native_decide
lemma depthNested : Depth0 start nested := by
  have initial := scanSeed_depth0 input
  have markerZero : markerState.flowLevel = 0 := by native_decide
  have markerBundle := initial.2.2.2.step markerStep
  have markerS := initial.2.2.1.step markerStep zeroDepths.1 markerZero initial.2.2.2
  have rootBundle := markerBundle.step rootStep
  have rootS := markerS.step rootStep markerZero zeroDepths.2.1 markerBundle
  exact ⟨question_frame_depth0 nestedProduced.1,
    rootS.step nestedStep zeroDepths.2.1 zeroDepths.2.2 rootBundle,
    rootBundle.step nestedStep⟩
lemma openPrepFound : (scanNextToken_preprocess nested).toOption.join.isSome := by native_decide
def openPair := (scanNextToken_preprocess nested).toOption.join.getD (seed,'[')
def openPrep := openPair.1
def openChar := openPair.2
lemma openWalk : scanNextToken_preprocess nested = .ok (some (openPrep,openChar)) :=
  result_default_eq _ openPrepFound (seed,'[')
lemma openCursor : TracePrefixRuntimeFixture.cursor openPrep = opening := by native_decide
lemma openingCorr : ScannerSurfCorr openPrep opening := by
  obtain ⟨p,corr⟩ := scanNextToken_preprocess_corr nested slot nestedCorr openPrep openChar openWalk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans openCursor) ▸ corr
lemma openedFound : (scanNextToken nested).toOption.join.isSome := by native_decide
def opened := (scanNextToken nested).toOption.join.getD seed
lemma openedStep : scanNextToken nested = .ok (some opened) := result_default_eq _ openedFound seed
lemma openPositive : 1 ≤ opened.flowLevel := by native_decide
lemma openRight : nested.currentIndent < (openPrep.col : Int) := by native_decide
lemma lastKey : nested.tokens.back?.map (·.val) = some YamlToken.key := by native_decide
lemma newestKey : nested.tokens.toList.reverse.head?.map (·.val) = some YamlToken.key := by native_decide
lemma parked : OpenParked nested openPrep := by
  refine ⟨openRight,?_,?_⟩
  · have key := newestKey
    cases history : nested.tokens.toList.reverse with
    | nil => trivial
    | cons t ts =>
      simp only [history,List.head?_cons,Option.map_some,Option.some.injEq] at key
      simp only [PropsRight,key]
  · have key := lastKey
    cases back : nested.tokens.back? with
    | none => simp [back] at key
    | some t =>
      simp only [back,Option.map_some,Option.some.injEq] at key
      simp only [key]
lemma whiteStopAtOpen {e : SurfPos} (whites : GStar SSWhite opening e) : e = opening := by
  cases whites with
  | nil => rfl
  | cons _ _ _ first _ => cases first
lemma noCommentsAtSlot {e : SurfPos} (comments : SSLComments slot e) : False := by
  cases comments with
  | withComment _ mid _ before _ =>
    cases before with
    | noSep _ line => cases line with | «break» _ _ br => cases br
    | withSep a b _ separation comment line =>
      cases separation with
      | whites _ _ run =>
        cases run with
        | mk mid _ first rest =>
          cases first
          have same := whiteStopAtOpen rest
          subst a
          cases comment with
          | none => cases line with | «break» _ _ br => cases br
          | some _ text => cases text
lemma openingFacts : OpenFacts start nested openPrep openChar := by
  obtain ⟨frame,family,q,oldSlot,level,top,column,lit,corr,source,parent,trace,history,block,closedEvents,openEvents,state,pending,coupled⟩ := nestedProduced
  have slotEq : oldSlot = slot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans nestedCursor
  subst oldSlot
  have qEq : q = nestedQ := left_unique lit (.mk _ _)
  subst q
  have park : TPendingNode.ContentPark start slot openChar closedEvents 3 openEvents := by
    refine .mapValue 2 openEvents ?_
    intro e events node
    have body : TCompactMap 2 nestedQ e events := by
      simpa using TCompactMap.mk _ _ _ _ _ _
        (.explicitEmpty _ _ _ _ _ lit (.node _ _ _ _ _ node)) (.nil _ _)
    simpa only [← coupled,List.append_assoc] using trace e events (column ▸ body)
  obtain ⟨flag,g,bl,fl,sn,stream,flow,pendingS,flagClear,corrS,stack⟩ := depthNested.2.1
  have same : sn = slot := ScannerSurfCorr_unique corrS nestedCorr
  subst sn
  have clear : nested.directivesPresent = false := by native_decide
  have flagFalse : flag = false := by
    cases flag with
    | false => rfl
    | true => have := flagClear rfl; simp [clear] at this
  subst flag
  have floor : IndentFloor nested 3 := ⟨by native_decide,by native_decide⟩
  have next : NextIsSep nested := by
    have peek : nested.peek? = some ' ' := by native_decide
    unfold NextIsSep
    rw [peek]
    decide
  exact ⟨g,bl,bl,fl,slot,block,closedEvents,openEvents,3,stream,stack,
    tflowStackK_of_depth0 zeroDepths.2.2 flow,pendingS,nestedCorr,depthNested.2.2,
    state.stream,(preprocess_goOut openWalk).trans state.events,
    .inl ⟨park,floor,next,fun _ _ _ comments _ => (noCommentsAtSlot comments).elim⟩⟩
lemma prefixBefore : goOut nested.tokens.toList [] = ([.beginDocument],[]) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,closedEvents,openEvents,state,_,coupled⟩ := nestedProduced
  simpa only [coupled] using state.events
lemma alignedOpen : ∃ m, FlowAt start opening m [.beginDocument] opened :=
  FlowAt.open_of_facts openedStep zeroDepths.2.2 openPositive openWalk openingCorr
    ((preprocess_goOut openWalk).trans prefixBefore) openingFacts
lemma frozenOpen : PrefixedQuestion start nestedQ slot [.beginDocument] opened := by
  obtain ⟨q,oldSlot,corr,frozen⟩ := prefixed_question_freeze_of_open nestedProduced openedStep
    zeroDepths.2.2 openPositive openWalk openRight
  have slotEq : oldSlot = slot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans nestedCursor
  subst oldSlot
  have lit : GLit '?' q slot := by obtain ⟨_,_,_,_,token,_⟩ := frozen; exact token
  have qEq : q = nestedQ := left_unique lit (.mk _ _)
  exact qEq ▸ frozen
lemma phaseOpen : PrefixedQuestionFlow start nestedQ slot opening [.beginDocument] opened := by
  obtain ⟨m,aligned⟩ := alignedOpen
  exact .of_aligned openPositive frozenOpen (TracePrefixFixture.separated 3 _ _) aligned
lemma middleFound : (scanNextToken opened).toOption.join.isSome := by native_decide
def middle := (scanNextToken opened).toOption.join.getD seed
lemma middleStep : scanNextToken opened = .ok (some middle) := result_default_eq _ middleFound seed
lemma middlePositive : 1 ≤ middle.flowLevel := by native_decide
lemma phaseMiddle : PrefixedQuestionFlow start nestedQ slot opening [.beginDocument] middle := phaseOpen.step middleStep middlePositive
lemma closedFound : (scanNextToken middle).toOption.join.isSome := by native_decide
def closed := (scanNextToken middle).toOption.join.getD seed
lemma closedStep : scanNextToken middle = .ok (some closed) := result_default_eq _ closedFound seed
lemma closedZero : closed.flowLevel = 0 := by native_decide
lemma closedCursor : TracePrefixRuntimeFixture.cursor closed = gram := by native_decide
lemma closedOwner : Owner start gram closed 2 := by
  obtain ⟨_,ending,events,corr,_,_,owner,_⟩ := phaseMiddle.close closedStep closedZero
  have same : ending = gram := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans closedCursor
  exact same ▸ owner

lemma colonPrepFound : (scanNextToken_preprocess closed).toOption.join.isSome := by native_decide
def colonPair := (scanNextToken_preprocess closed).toOption.join.getD (seed,':')
def colonPrep := colonPair.1
lemma colonChar : colonPair.2 = ':' := by native_decide
lemma colonWalk : scanNextToken_preprocess closed = .ok (some (colonPrep,':')) := by
  have actual := result_default_eq (scanNextToken_preprocess closed) colonPrepFound (seed,':')
  change scanNextToken_preprocess closed = .ok (some (colonPrep,colonPair.2)) at actual
  rwa [colonChar] at actual
lemma colonFound : (scanNextToken closed).toOption.join.isSome := by native_decide
def afterColon := (scanNextToken closed).toOption.join.getD seed
lemma colonStep : scanNextToken closed = .ok (some afterColon) := result_default_eq _ colonFound seed
/- These are operational equalities to the independently selected real
   full-step result, not native proofs of grammar, sources, or owners. -/
lemma colonRaw : scanValue colonPrep = .ok afterColon := by
  apply ok_of_toOption
  native_decide
lemma valuePrepFound : (scanNextToken_preprocess afterColon).toOption.join.isSome := by native_decide
def valuePair := (scanNextToken_preprocess afterColon).toOption.join.getD (seed,'b')
def valuePrep := valuePair.1
lemma valueChar : valuePair.2 = 'b' := by native_decide
lemma valueWalk : scanNextToken_preprocess afterColon = .ok (some (valuePrep,'b')) := by
  have actual := result_default_eq (scanNextToken_preprocess afterColon) valuePrepFound (seed,'b')
  change scanNextToken_preprocess afterColon = .ok (some (valuePrep,valuePair.2)) at actual
  rwa [valueChar] at actual
lemma valueFound : (scanNextToken afterColon).toOption.join.isSome := by native_decide
def afterValue := (scanNextToken afterColon).toOption.join.getD seed
lemma valueStep : scanNextToken afterColon = .ok (some afterValue) := result_default_eq _ valueFound seed
lemma valueRaw : scanNextToken_dispatchContent valuePrep 'b' = .ok afterValue := by
  apply ok_of_toOption
  native_decide
lemma originalOwnerAfterValue : Owner start gram afterValue 2 := by
  have closedDepth := (phaseMiddle.close closedStep closedZero).1
  have slots := (L4YAML.Proofs.PendingKeySound.preprocess_sound colonWalk
    closedDepth.2.2.sound closedDepth.2.2.mono).slots
  have atColon := closedOwner.preprocessOriginal colonWalk
  have atValue := atColon.scanValueOriginal slots colonRaw
  exact (atValue.preprocessOriginal valueWalk).contentOriginal valueRaw
lemma actualRemainingDomain : L4YAML.Proofs.RegisterWitness.markedCols afterValue = [0] := by native_decide
lemma nonemptyAncestor : 0 ∈ L4YAML.Proofs.RegisterWitness.markedCols afterValue := by
  rw [actualRemainingDomain]
  exact List.mem_cons_self

lemma bValueSyntax : SBlockIndented 2 .blockOut bValue cColon := by
  refine .node _ _ _ _ (.flowInBlock 3 .blockOut bValue ⟨'b'::bGram.chars,4⟩ bGram cColon
    (TracePrefixFixture.separated 3 _ _) ?_ (TracePrefixFixture.comments _ _))
  exact .content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _
    (.nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide)
      (by decide)) (.nil _)) (.nil _)))
lemma cValueSyntax : SBlockIndented 0 .blockOut cValue eof := by
  refine .node _ _ _ _ (.flowInBlock 1 .blockOut cValue ⟨'c'::cGram.chars,2⟩ cGram eof
    (TracePrefixFixture.separated 1 _ _) ?_ (TracePrefixFixture.comments _ _))
  exact .content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _
    (.nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide)
      (by decide)) (.nil _)) (.nil _)))

/- The column-2 mark has disappeared. Its original certificate still
   pays the live proper ancestor at column 0; no freshly supplied Owner
   or preconstructed flow key is used by this EOF derivation. -/
lemma originalAncestorPaysEOF : SLYamlStream start eof := by
  have payment : ExplValueLine start 0 cColon :=
    originalOwnerAfterValue.colonAncestorReturn
      (TracePrefixFixture.comments _ _) (.succ _ _ _ _ (.succ _ _ _ _ (.zero _)))
      (.mk _ _) 0 nonemptyAncestor (by decide) cColon bValueSyntax cColon (.nil _ _)
  exact (payment cColon cValue (.zero _) (.mk _ _) eof cValueSyntax).close


end PrefixedNestedFixture
