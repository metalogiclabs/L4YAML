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
