import TokenPreprocessLineRead
import Lean
open Lean L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf.LineSpan
set_option maxRecDepth 10000
/-- An isolated LF skip at the same line count cannot have this read
    certificate. Runtime control supplies the actual CRLF example. -/
lemma raw_lf_skip_not_line_read : ¬ LineRead ⟨['\n','x'],0⟩ ⟨['x'],0⟩ 1 1 := by
  intro read
  exact read.no_break rfl ⟨['\n'],rfl,'\n',List.mem_cons_self,(by decide)⟩

private def dependencies (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut used : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless used.contains name do
      used := used.insert name
      if let some info := env.find? name then pending := info.getUsedConstantsAsSet.toList ++ pending
  return used
run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let roots := #[``no_break_trans,``no_break_refl,``no_break_single,
    ``LineRead.refl,``LineRead.no_break,``LineRead.of_strict,``LineRead.of_unbroken,``LineRead.trans,
    ``advance_read,``newline_line_succ,``newline_read,
    ``advances_read,``advanceN_read,``skip_whitespace_loop_read,``skip_whitespace_read,
    ``skip_spaces_loop_read,``skip_spaces_read,``comment_text_loop_read,
    ``end_of_line_loop_read,``end_of_line_read,
    ``content_whitespace_read,``content_comment_read,``content_loop_read,``content_read,
    ``unwind_loop_at,``unwind_at,``save_key_line,``token_preprocess_read,``raw_lf_skip_not_line_read]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Line/span law exceeded standard foundations: {root}: {axioms}"
    logInfo m!"Line/span standard boundary PASS: {root}: raw={axioms.size}"
  for root in #[``advances_read,``skip_whitespace_loop_read,``skip_spaces_loop_read,
      ``comment_text_loop_read,``end_of_line_loop_read] do
    let used ← dependencies root
    unless used.contains ``advance_read && used.contains ``LineRead.trans do
      throwError "Loop reader does not consume actual primitive/composition: {root}"
    for bad in #[``L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ,
        `L4YAML.Proofs.Serialization.TraceOf.ScanTraceGap,`ProducedImplicitKeyFixture.noBreak] do
      if used.contains bad then throwError "Native helper or semantic/key premise in reader: {root}: {bad}"
  let newline ← dependencies ``newline_read
  for required in #[``newline_line_succ,``L4YAML.Proofs.ScalarProduction.consumeNewline_sbreak_corr] do
    unless newline.contains required do throwError "Whole newline producer disconnected: {required}"
  if newline.contains ``L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ then
    throwError "Used native constant decisions instead of kernel newline law"
  let preprocess ← dependencies ``token_preprocess_read
  for required in #[``content_read,``content_loop_read,``content_whitespace_read,``content_comment_read,
      ``newline_read,``unwind_at,``L4YAML.Proofs.StructureCoupling.saveSimpleKey_corr,
      ``L4YAML.Proofs.ScanStrictCoupling.closeStaleExplicitKey_corr] do
    unless preprocess.contains required do throwError "Actual preprocessing producer disconnected: {required}"
  for bad in #[`L4YAML.Proofs.Serialization.TraceOf.ScanTraceGap,`ProducedImplicitKeyFixture.noBreak,
      ``L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ] do
    if preprocess.contains bad then throwError "Forbidden assumption/native helper in actual preprocessing: {bad}"
  logInfo m!"All {roots.size} actual primitive/composition/loop/preprocessing laws use standard foundations only"
  logInfo "Raw CRLF LF-skip counterexample is kernel-refuted; whole consumeNewline produces the valid read"
  logInfo "Actual complete content-producing preprocessing read established; scalar/flow read production and actual implicit-role line/span integration remain OPEN; no universal scanner/R2/B/BF root retired"
