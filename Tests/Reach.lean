import L4YAML.Proofs.Output.EmitterScannability.ScanSteps
open L4YAML L4YAML.Scanner L4YAML.Proofs.EmitterScannability

def main : IO Unit := do
  for bom in [false, true] do
   for ch in ['a', 'λ', '🚀'] do
    for n in [1024,1025] do
      for seq in [true,false] do
        let key := String.ofList (List.replicate n ch)
        let body := if seq then "[" ++ key ++ ": v]" else "{" ++ key ++ ": v}"
        let y := if bom then "\uFEFF" ++ body else body
        let s := (ScannerState.mk' y).emit .streamStart
        let s := if bom then s.consumeBOM else s
        let .ok (some a) := scanNextToken s | throw (IO.userError "open")
        let .ok (some b) := scanNextToken a | throw (IO.userError "scalar")
        let i := b.simpleKey.tokenIndex
        let boundary := i == 0 || (b.tokens[i-1]?.map (·.val)) != some .value
        let expected := !seq || n ≤ 1024
        let rejected := match scanValueValidate b with
          | .error (.invalidImplicitKey _) => true
          | _ => false
        let check := b.inFlow && b.isInFlowSequence == seq && b.explicitKeyLine.isNone &&
          b.simpleKey.possible && b.simpleKey.endLine == b.line && b.simpleKey.pos.line == b.line &&
          b.peek? == some ':' && b.col - b.simpleKey.pos.col == n && boundary && !flowGluedCollectionValue b
        IO.println s!"bom={bom} ch={ch} seq={seq} n={n} oldPremises={check} guardRejection={rejected} fullScan={(scan y).isOk}"
        unless check && rejected == !expected && (scanValueValidate b).isOk == expected &&
            (scanNextToken b).isOk == expected && (scan y).isOk == expected do
          throw (IO.userError "unexpected validation or scanner outcome")
