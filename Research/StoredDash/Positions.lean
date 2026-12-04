import MeasureDefs
namespace Tests.Guards.OrTrueAudit
open Lean Elab Command Meta
run_cmd liftTermElabM do
  let consts ← authored
  IO.FS.writeFile "phase" s!"{consts.size} declarations"
  let mut allRows : Array String := #[]
  for k in [:((consts.size+127)/128)] do
    let chunk := consts.extract (128*k) (128*(k+1))
    let file := s!"positions/rows-{k}.json"
    let names := toJson (chunk.map (fun p => p.1.toString))
    let mut rows : Array String := #[]
    if ← System.FilePath.pathExists file then
      let saved ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
      unless (← IO.ofExcept (saved.getObjVal? "names")) == names do throwError "Input declaration mismatch"
      rows ← IO.ofExcept (saved.getObjValAs? (Array String) "rows")
    else
      for (nm, m) in chunk do
        let poss ← positionsOf nm m
        rows := rows ++ poss.map posLine
      IO.FS.writeFile (file++".tmp") (Json.mkObj [("names",names),("rows",toJson rows)]).compress
      IO.FS.rename (file++".tmp") file
    allRows := allRows ++ rows
    IO.FS.writeFile "phase" s!"position chunks {k+1}/{(consts.size+127)/128}, rows {allRows.size}"
  IO.FS.writeFile "positions.txt" (String.intercalate "\n" allRows.toList)
end Tests.Guards.OrTrueAudit
