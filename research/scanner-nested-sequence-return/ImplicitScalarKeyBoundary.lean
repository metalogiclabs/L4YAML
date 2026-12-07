import ImplicitScalarKeyExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CursorSpan
open L4YAML.Proofs.CouplingBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
private def dependencyClosure (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then pending := info.getUsedConstantsAsSet.toList ++ pending
  return seen
/- ConstantInfo.getUsedConstantsAsSet deliberately enumerates ALL
   constructors of every mentioned inductive type (Lean FoldConsts.lean).
   That closure remains correct for required dependencies, but cannot test
   whether a proof CONSTRUCTS a forbidden grammar arm. The construction
   closure follows actual declaration types/values, omitting constructor
   rosters. An existing real counterexample must trip this gate. -/
private def constructionClosure (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        let body := match info.value? (allowOpaque := true) with
          | some value => value.getUsedConstantsAsSet
          | none => ({} : NameSet)
        pending := (info.type.getUsedConstantsAsSet ++ body).toList ++ pending
  return seen




run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let pureRoots := #[``scalar_dispatch_key_motion]
  let producedRoots := #[``scalar_content_at_with_gate,``actual_saved_scalar_read,
    ``content_inline_colon,``SavedScalarRead.actual_colon_key]
  let actualRoots := #[``ImplicitScalarKeyExecuted.producedReading,``ImplicitScalarKeyExecuted.actualKey,
    ``ImplicitScalarKeyExecuted.rejected_guards,``ImplicitScalarKeyExecuted.accepted]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original construction positive control lost"
  let shape := (← getConstInfo ``SavedScalarRead.mk).type.getUsedConstantsAsSet
  for required in #[``ScannerState.simpleKey,``SimpleKeyState.pos,``CharsFromOffset,``listByteSize,
      ``TFlowContent,``ScannerSurfCorr,``LineSpan.LineRead] do
    unless shape.contains required do throwError "Actual saved-position/source/line reading link lost:{required}"
  if shape.contains ``True then throwError "True escape in saved scalar reading"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in actual implicit scalar key"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Scalar motion standard profile exceeded:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Actual implicit scalar-key Boolean replay failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Actual implicit scalar key constructs forbidden bare append:{root}"
    logInfo m!"Implicit-key profile PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  logInfo m!"Implicit-key admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in #[``actual_saved_scalar_read,``SavedScalarRead.actual_colon_key] do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``TImplicitKey,``SImplicitKey,``BreakBetween,``SSeparateInLine,``LineSpan.LineRead,
          ``TFlowContent,``FlowMotion,``TLYamlStream,``Owner,``TraceOwner,``MapOpening,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Actual key caller semantic/no-break/after-key escape:{root}:{forbidden}"
      if root == ``SavedScalarRead.actual_colon_key && binder.getUsedConstantsAsSet.contains ``NextIsSep then
        throwError "Unusable node-separator premise at adjacent implicit colon"
      ty := body
  let key ← dependencyClosure ``SavedScalarRead.actual_colon_key
  for required in #[``L4YAML.Proofs.SavedFramePath.post_close_nonempty_identity,
      ``L4YAML.Proofs.KeySnapshot.surviving_clear_identity,``L4YAML.Proofs.ColFloor.scanValueValidate_key_line,
      ``Motion.line_read,``LineSpan.LineRead.trans,``LineSpan.LineRead.no_break,``content_inline_colon,
      ``KeyConversion.trace_flowContent_toKey,``TImplicitKey.jsonKey] do
    unless key.contains required do throwError "Actual original key/line/no-break/inline/conversion production lost:{required}"
  for root in #[``ImplicitScalarKeyExecuted.producedReading,``ImplicitScalarKeyExecuted.actualKey] do
    let used ← dependencyClosure root
    for required in #[``actual_saved_scalar_read,``scalar_dispatch_key_motion,``scalar_content_at_with_gate,
        ``ImplicitScalarKeyExecuted.flags,``ImplicitScalarKeyExecuted.corrAt] do
      unless used.contains required do throwError "Actual scalar saved-position source disconnected:{root}:{required}"
    for forbidden in #[`ProducedImplicitKeyFixture.noBreak,`ProducedImplicitKeyFixture.actualKey,
        `ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.route,
        `RebuiltNestedFixture.closedOwner,``RebuiltQuestionFlow] do
      if used.contains forbidden then throwError "Concrete semantic/no-break fixture substituted:{root}:{forbidden}"
  logInfo "Actual plain/quoted reading produces live saved-position S/T key source and real line/span evidence;mutable endLine is not original-key identity."
  logInfo "Actual successful live nonempty colon PRODUCES original identity,same-line/no-break,inline separator and S/T implicit key;no caller key/no-break/inline premise."
  logInfo "Eight real root/nested compact/landed plain/quoted executions USE the producer. Negative controls prove old-live flag and false NextIsSep at adjacent colon."
  logInfo "SAME original outer owner/open-map route and full implicit mapping return remain OPEN;local qualification only;not universal B/BF."
  logInfo "Original broad implicitContinue ban/P171 control/native policy unchanged;all3 GLOBAL R2/B/BF/ScanTraceGap OPEN;retirements0."
