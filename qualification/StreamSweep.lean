import Tests.TraceEnum
open L4YAML L4YAML.Scanner Tests.TraceEnum
def main : IO Unit := do
  let mut n := 0
  let mut m := 0
  let mut seen : Std.HashMap Nat Nat := {}
  for p in ["","?","-","? k","? a:","? -","? - a","? &a","? &a x","? x\n:","? ?","?\n  ?","- ? a","?\n  x","?\n  - a","?\n  a: b","?\n  :","a:","a: &a","x: a\n:","&a","---","x: |\n  b","[a]","!<a>","- &a x","a: &a x","--- &a","!t &a","&a !t","-\txy","? a\n: &a x"] do
    for gap in [" ","\t"," \t","\n","\n ","\n  ","\n   ","\n    ","\n     ","\n      ","\n\t","\n \t","\n  \t","\n\t  ","\n#\n ","\r\n  ","\n\t#\n  ","\n#x\n","\n\n  "] do
      for t in [":",": ",":\t",":\tx",": x",": -",": *a",": :","?","? x","? :","-","- x","&b","&b a","&b :","!t","*a","*a :",": !t","x: y","[]","[]: v","a\t:","\"a\":","!<a>:","a #","a\n:","a\n :","a\n  :","\n  :","&a !t x","---","..."] do
        for z in ["","\n:","\n  :","\n  x","\n- a","\n...","\n  *a"] do
          let i := p ++ gap ++ t ++ z
          n := n+1
          let .error e := scan i | continue
          if ![0,19,25,26,30,36,41,42].contains e.ctorIdx then continue
          seen := seen.insert e.ctorIdx (seen.getD e.ctorIdx 0+1)
          let es := traces i
          if es.isEmpty || !es.all wf then continue
          m := m+1
          if m < 24 then IO.println s!"candidate {e.ctorIdx} {repr i}"
  IO.println s!"tested {n} candidates {m} {repr seen.toList}"
  if m != 0 || seen.size != 8 then throw (IO.userError "Check candidates or missing coverage")
