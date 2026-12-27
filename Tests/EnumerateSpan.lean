import Tests.TraceEnum
open Tests.TraceEnum

def main : IO Unit := do
  for n in [1023, 1024, 1025] do
    let k := List.replicate n 'a'
    let block := (tImplicitKey ⟨k ++ [':'], 0⟩).any fun (s, _) => s.chars == [':']
    let pair := (tFlowSeqEntry 0 .flowIn ⟨k ++ [':', ']'], 0⟩).any fun (s, _) => s.chars == [']']
    IO.println s!"{n} block={block} pair={pair}"
    unless block == decide (n ≤ 1024) && pair == block do throw (IO.userError "key bound")
