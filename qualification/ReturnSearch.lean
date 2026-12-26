import Tests.TraceEnum
open L4YAML L4YAML.Scanner Tests.TraceEnum

/- Adversarial search only. An executable trace must be promoted to an
   actual derivation before it refutes any original leaf. -/
def main : IO Unit := do
  let mut count := 0
  let mut refs := Array.replicate 47 0
  let mut hits := 0
  for pre in ["",": ","- ","? k\n: ","a: &a b\nc: ","- k: ","--- ","!t ","? ","a: \n  "] do
    for (l,r) in [("[","]"),("{","}"),("[{","}]"),("{[","]}")] do
      for key in ["x","? x","!t x","!t","&a","[]","{}","[a]","? []","? \"x\"","'x'","\"x\"","&a []","!t ''","?","!t &a","a:b","---abc"] do
        for sep in ["",":",": ",",",", ","\n  :","\n\t#\n   :","\t#\r\n   ,"," #\n    ","\n\t#\n   ",":\n\t#\n   "] do
          for v in ["","a","[]","!t","*a","'['","\"}\"","[a, {}]","? a",":",": b","\n   #\n   "] do
            let i := pre++l++key++sep++v++r
            count := count+1
            if let .error e := scan i then
              refs := refs.modify e.ctorIdx (·+1)
              let rows := traces i
              if !rows.isEmpty && rows.all wf then
                hits := hits+1
                if hits ≤ 30 then IO.println s!"candidate {e.ctorIdx} {repr i}"
  IO.println s!"cases={count} rejected={refs.foldl (·+·) 0} byIndex={refs} candidates={hits}"
  -- Calibration: remove just the outer close. Count actual constructor 33
  -- and require that the mirror sees a well-formed positive control.
  let mut pos := 0
  let mut neg := 0
  let mut falseHit := 0
  for pre in ["",": ","- ","a: ","--- ","&a ","!t ","? k\n: "] do
    for (l,r) in [("[","]"),("{","}"),("[{","}]"),("{[","]}")] do
      for x in ["","x","[]","{}","[[]]","a: b","\"}\"","']'","!t []","&a {}","a\n\t#\n   "] do
        let ok := pre++l++x++r
        let cut := pre++l++x++(r.dropEnd 1).toString
        let rows := traces ok
        if !rows.isEmpty && rows.all wf && (scan ok).isOk then pos := pos+1
        if let .error e := scan cut then
          if e.ctorIdx == 33 then
            neg := neg+1
            let bad := traces cut
            if !bad.isEmpty && bad.all wf then falseHit := falseHit+1
  IO.println s!"controls=352 positive={pos} truncated33={neg} candidates33={falseHit}"
  if neg != 352 || pos != 352 || falseHit != 0 || hits != 0 then throw (IO.userError "inspect candidates")
