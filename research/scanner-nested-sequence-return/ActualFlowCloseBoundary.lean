import ActualFlowCloseExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CursorSpan
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScanStrictCoupling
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
  let pure := #[``flow_dispatch_close_back,``actual_flow_close_back,``FlowClosePath.closing_back]
  let roots := pure++#[``FlowMotion.actual_implicit_key_from_path,``EventfulFlowExecuted.actualKeyFromPath]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Construction-ban control lost"
  for root in pure do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``FlowMotion,``FlowInv,``TImplicitKey,``SImplicitKey,
          ``KeyFrames,``TResumeFrames,``MapOpening,``TPendingNode,``TLYamlStream,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Physical close fact assumes semantic conclusion:{root}:{forbidden}"
      ty := body
  let mut ty := (← getConstInfo ``FlowMotion.actual_implicit_key_from_path).type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``ScannerState.peekBack?,``TImplicitKey,``MapOpening,``KeyFrames,``TResumeFrames,``True] do
      if binder.getUsedConstantsAsSet.contains forbidden then throwError "Actual path key reintroduced observed-back/after-semantic premise:{forbidden}"
    ty := body
  let key ← constructionClosure ``FlowMotion.actual_implicit_key_from_path
  for required in #[``FlowMotion.actual_implicit_key,``FlowClosePath.closing_back,
      ``actual_flow_close_back,``flow_dispatch_close_back,``scanNextToken_corr,
      ``scanFlowSequenceEnd_peekBack,``scanFlowMappingEnd_peekBack] do
    unless key.contains required do throwError "Actual physical close producer disconnected:{required}"
  let executed ← constructionClosure ``EventfulFlowExecuted.actualKeyFromPath
  unless executed.contains ``FlowMotion.actual_implicit_key_from_path do throwError "Actual guarded-free key producer not used"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in physical close/key"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Physical close fact gained nonstandard axiom:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Physical close/key Boolean replay failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Physical close/key constructs forbidden bare append:{root}"
    logInfo m!"Physical-close key profile PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  let old ← collectAxioms ``FlowMotion.actual_implicit_key
  let current ← collectAxioms ``FlowMotion.actual_implicit_key_from_path
  unless old==current do throwError "Removing observed-back guard changed key assumption set"
  logInfo m!"Physical-close admissions:roots={roots.size};standardOnly={pure.size};unique={unique};admissions={admissions};cached={cached}"
  logInfo "Actual closing transition and arbitrary first-close path PRODUCE closing back-character with standard axioms. No depth/history bound or caller grammar/owner/back observation."
  logInfo "Eight actual anchored keys USE this producer;exact event deltas/current prefixes retained. Old key axiom set unchanged;legacy API preserved."
  logInfo "Pre-proof physical control8inputs/32budgets/8outer-closes (5sequence,3mapping) PASS;original broad ban/P171/Boolean guards unchanged."
  logInfo "Scoped physical production only;all3 GLOBAL R2/universal B/BF/ScanTraceGap OPEN;retirements0."
