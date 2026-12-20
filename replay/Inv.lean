import Lean
open Lean Meta Elab Tactic
elab "invOnly " ids:ident+ : tactic => withMainContext do
  let goal ← getMainGoal
  let ctx ← getLCtx
  for id in ids do
    for d in ctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.getAppFn.constName?.map (fun n => n.getString!) == some id.getId.eraseMacroScopes.toString then
        let gs ← goal.cases d.fvarId
        replaceMainGoal (gs.toList.map (·.mvarId))
        return
  throwError "no matching hypothesis"
