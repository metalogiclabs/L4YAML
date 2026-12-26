import StreamDistinctions
import Tests.TraceEnum
open L4YAML L4YAML.Scanner Tests.TraceEnum StreamDistinctions
def frontier (i : String) := Id.run do
  let mut s := seed i
  for _ in [:i.utf8ByteSize+1] do
    let .ok (some t) := scanNextToken s | break
    s := t
  return s.offset
def main : IO Unit := do
  let mut found : List Nat := []
  for p in ["-","?",":","!t","&a","&b","- a","? a","- x","? k","? x","- &a","? &a","-\tx","? k:","? k :","- []","? []","? -","? - a","?\n  -","?\n  x","a:","a: &a","x: a\n:","---","!<a>","- &a x","a: &a x","--- &a","!t &a","&a !t","-\txy","? a\n: &a x"] do
    for gap in [" ","\n","\t"," \t","\n ","\n  ","\n   ","\n    ","\n\t","\n \t","\n  \t","\r\n  "] do
      for t in [":","-","*a","x: y","a","a:","x\t:","k\t:","[a]","[]","[a]:","x}","a]","&b","&b a","&b :","!t","*a :",": x",": -",": *a",": :","?","? x","? :","- x","[]: v","a\t:","\"a\":","!<a>:","a #","a\n:","a\n :","a\n  :","\n  :","&a !t x","---","..."] do
        for z in ["","\n:","\n  :","\n  x","\n- a","\n...","\n  *a"] do
          let i := p ++ gap ++ t ++ z
          let some k := result i | continue
          if found.contains k || ![0,19,25,26,30,36,41,42].contains k then continue
          let n := frontier i
          let v := viewAt i n 5
          for j in [:n] do
            if found.contains k then break
            for c in "-:?a&! \t[]x".toList do
              let x := String.ofList (i.toList.set j c)
              if result x != none || viewAt x n 5 != v then continue
              let es := traces x
              if es.isEmpty || !es.all wf then continue
              IO.println s!"  refine ⟨{repr x}, {repr i}, {n}, {j}, by decide +kernel, by decide +kernel, ?_⟩"
              (← IO.getStdout).flush
              found := k::found
              break
          if found.length == 8 then return
