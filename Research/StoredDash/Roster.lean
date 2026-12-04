import MeasureDefs
namespace Tests.Guards.CapstonePathAudit
open Lean Elab Command
open Scripts.Path.CapstonePath
open Lean Elab Command in

/- Regression (PR #249 review): `rootOf` follows `Or.imp f g h` / `Or.imp_left f h` to the SOURCE
    disjunction `h`, and gives a partial application (a function, not a fact) no root. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  let keys : Std.HashSet String := Std.HashSet.ofList ["T[0].h"]
  let ctx : Array (Option Scripts.Path.CapstonePath.Root) := #[some ("T[0].h", none)]
  let env ← Lean.getEnv
  let check (stx : Lean.Term) (want : Option String) : Lean.Elab.TermElabM Unit := do
    let e ← Lean.Elab.Term.elabTerm stx none
    let e ← Lean.instantiateMVars e
    let .lam _ _ b _ := e | throwError "regression: expected a lambda"
    let got := (Scripts.Path.CapstonePath.rootOf env keys {} ctx b).map (·.1)
    unless got == want do throwError "regression: rootOf gave {got}, wanted {want} on {e}"
  check (← `(fun (h : True ∨ True) => Or.imp id id h)) (some "T[0].h")
  check (← `(fun (h : True ∨ True) => Or.imp_left id h)) (some "T[0].h")
  check (← `(fun (h : True ∨ True) => Or.imp_right id h)) (some "T[0].h")
  check (← `(fun (h : True ∨ True) => Or.imp (fun (_ : True) => h) id)) none

run_cmd do
  let env ← getEnv
  IO.FS.writeFile "phase" "following the two capstone roots"
  let r := reach env roots
  IO.FS.writeFile "phase" s!"reached {r.size} declarations"
  let shown := shownSet r
  -- the StreamAccum conclusions the capstones consume directly
  let consumed := (roots.foldl (fun acc n => acc ++ (rawRefs env n).toList) [])
    |>.filter (fun n => (`L4YAML.Proofs.StreamAccum).isPrefixOf n) |>.eraseDups
    |>.map (fun n => (privateToUserName n).toString.drop "L4YAML.Proofs.StreamAccum.".length |>.toString)
  let positions := ((← IO.FS.readFile "positions.txt").splitOn "\n")
  let keys : Std.HashSet String := positions.foldl (fun acc l => match parsePos l with
    | some p => acc.insert s!"{p.decl}{p.site}" | none => acc) {}
  let drop : Std.HashSet Name := Std.HashSet.ofList (dropSet.filter env.contains)
  let decls := r.toArray.filter fun n => saNs.isPrefixOf n || (`L4YAML.Proofs.PreprocessIndentStable).isPrefixOf n
  let rets := retsOf decls keys
  let mut w : Walk := {}
  for i in [:decls.size] do
    if i % 25 == 0 then IO.FS.writeFile "phase" s!"walk {i}/{decls.size}"
    w := walkDecl env drop keys rets w decls[i]!
  let cs := classify shown positions [] [] w.arms w.relays
  let (saR, saT) := moduleReach env r `L4YAML.Proofs.StreamAccum
  let summ := summary cs consumed saR saT w.unrooted.size ++ s!" arms={w.arms.size} relays={w.relays.size} drop-set={drop.size}/{dropSet.length}"
  let on := (cs.filter (·.cls.startsWith "on-")).map Classed.line |>.toList
  -- the residue: every row not ON, the `nested-unresolved` rows included (a third bucket, pinned too)
  let off := (cs.filter (fun c => !c.cls.startsWith "on-")).map Classed.line |>.toList
  let fams := (families cs).toList
  let show_ (xs : List String) := String.intercalate "\n" (xs.map fun x => s!"    \"{x}\",")
  logInfo m!"ACTUAL {summ}\n{show_ on}"
  IO.FS.writeFile "capstone-summary.txt" summ
  IO.FS.writeFile "on.txt" (String.intercalate "\n" on)
end Tests.Guards.CapstonePathAudit
