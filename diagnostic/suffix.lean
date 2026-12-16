
-- DIAGNOSTIC ONLY. Original prefix above is byte-identical, including every pin.
-- This new current-module namespace is excluded only by the original module filter.
namespace CensusDiagnostic

def namesJson (ns : Array Name) : Json :=
  toJson ((sorted ns).map Name.toString)

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println ("CENSUS_JSON " ++ (Json.mkObj fields).compress)

def kind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let (authored0, _) := usesAll env
  let authored := sorted authored0
  let mut locals : Array Name := #[]
  let mut imported : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isSome then
      imported := imported.push n
    else
      locals := locals.push n
      if Tests.Guards.DropDependents.inScope env n then
        throwError "diagnostic current-module declaration entered original scope: {n}"
  emit [("record", toJson "header"), ("schema", toJson (1 : Nat)),
    ("modules", namesJson env.header.moduleNames),
    ("moduleOrder", toJson (env.header.moduleNames.map Name.toString)),
    ("imports", toJson (env.header.imports.map fun i => i.module.toString)),
    ("currentModuleExcluded", namesJson locals),
    ("authored", namesJson authored), ("importedCount", toJson imported.size)]
  let mut prodTyped : Std.HashSet Name := {}
  let mut prodSurf : Std.HashSet Name := {}
  let mut prodSpec : Std.HashSet Name := {}
  for n in authored do
    if ← isProd n then
      prodTyped := prodTyped.insert n
      if (`L4YAML.Surface).isPrefixOf (modOf env n) then prodSurf := prodSurf.insert n
      if (getYamlSpecRefs env n).any (fun r => r.rule.isSome) then prodSpec := prodSpec.insert n
  for n in sorted imported do
    let some ci := env.find? n | throwError "missing imported constant {n}"
    let «scoped» := Tests.Guards.DropDependents.inScope env n
    let body := ci.value? (allowOpaque := true)
    let axioms ← if «scoped» then Lean.collectAxioms n else pure #[]
    emit [("record", toJson "declaration"), ("name", toJson n.toString),
      ("module", toJson (modOf env n).toString), ("kind", toJson (kind ci)),
      ("scoped", toJson «scoped»),
      ("authored", toJson («scoped» && Tests.Guards.DropDependents.isAuthored env n)),
      ("levelParams", toJson (ci.levelParams.map Name.toString)),
      ("axioms", namesJson axioms), ("unsafe", toJson ci.isUnsafe),
      ("type", if «scoped» then toJson (reprStr ci.type) else Json.null),
      ("typeDeps", namesJson ci.type.getUsedConstants),
      ("valueDeps", namesJson (body.map Expr.getUsedConstants |>.getD #[])),
      ("hasValue", toJson body.isSome),
      ("valueStructuralHash64", toJson (body.map fun e => toString (hash e))),
      ("definitionValue", if «scoped» && kind ci == "definition" then
        toJson (body.map reprStr) else Json.null)]
  for (tag, prods) in [("TYPED", prodTyped), ("SURF", prodSurf), ("SPEC", prodSpec)] do
    let mut stepHolders : Array Name := #[]
    let mut dispHolders : Array Name := #[]
    let mut dispTwoCorr : Array Name := #[]
    let mut fnsAll : Std.HashSet Name := {}
    for n in authored do
      let r ← readDecl prods n
      let some ci := env.find? n | throwError "missing authored constant {n}"
      let corrCount ← forallTelescope ci.type fun xs _ => do
        let mut count := 0
        for x in xs do
          if (← inferType x).isAppOfArity ``ScannerSurfCorr 2 then count := count + 1
        pure count
      emit [("record", toJson "classification"), ("tag", toJson tag),
        ("name", toJson n.toString), ("fns", namesJson r.fns),
        ("edgeFns", namesJson r.edgeFns), ("chainFns", namesJson r.chainFns),
        ("twoCorr", toJson r.twoCorr), ("directCorrCount", toJson corrCount)]
      if r.fns.isEmpty then continue
      stepHolders := stepHolders.push n
      for f in r.fns do fnsAll := fnsAll.insert f
      if r.fns.any (fun f => "scanNextToken_dispatch".isPrefixOf f.getString!) then
        dispHolders := dispHolders.push n
        if r.twoCorr then dispTwoCorr := dispTwoCorr.push n
    emit [("record", toJson "sets"), ("tag", toJson tag),
      ("alphabet", namesJson prods.toArray),
      ("stepHolders", namesJson stepHolders), ("dispHolders", namesJson dispHolders),
      ("dispTwoCorr", namesJson dispTwoCorr), ("fns", namesJson fnsAll.toArray),
      ("fnsIx", namesJson (fnsAll.toArray.filter (`L4YAML.Scanner.Indexed).isPrefixOf))]
  emit [("record", toJson "complete"), ("schema", toJson (1 : Nat)),
    ("importedCount", toJson imported.size), ("authoredCount", toJson authored.size),
    ("tags", toJson (["TYPED", "SURF", "SPEC"] : List String))]

end CensusDiagnostic
end Tests.Guards.DispatchPrice
