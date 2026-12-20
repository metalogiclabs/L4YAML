module

public import Tests.AdversarialInstantiation.LFBridge.Certificate
public import Tests.VerifiedResult

@[expose] public section Blanket

namespace Tests.AdversarialInstantiation.LFBridge
open Tests.AdversarialInstantiation P744

set_option autoImplicit false

/-- Old and new certificates, plus disagreements in each direction. -/
def certificateTally (rows : List String) : Nat × Nat × Nat × Nat := Id.run do
  let mut oldCount := 0
  let mut newCount := 0
  let mut lost := 0
  let mut added := 0
  for i in rows do
    let old := P738.stepB i && P738.textB i
    let new := bridge3B i
    if old then oldCount := oldCount + 1
    if new then newCount := newCount + 1
    if old && !new then lost := lost + 1
    if new && !old then added := added + 1
  return (oldCount, newCount, lost, added)

/-- Append the proof certificate's executable checks to the native suite. -/
def collect : IO (Array VerifiedTestCase) := do
  let state ← IO.mkRef ({} : TestCollector)
  setCategory state "LF scanner certificate"
  checkImpl state "generated roster agrees in both directions" (certificateTally P736.inputs == (28, 28, 0, 0))
  checkImpl state "probe, grid, corpus, and word rosters agree" (
    [P260.probes, P260.gridRows, P260.corpus, P164.allWords].map certificateTally ==
      [(1, 1, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)])
  checkImpl state "bare LF landing" (bridge3B "- a\n\tb")
  checkImpl state "comment and gap line" (bridge3B "- a b # c\n\n\t- d")
  checkImpl state "tab as comment separator" (bridge3B "- a\t# c\n\tb")
  checkImpl state "multiline scalar excluded" (!bridge3B "- a\n b\n\tc")
  checkImpl state "CRLF excluded" (!bridge3B "- a\r\n\tb")
  checkImpl state "embedded hash excluded" (!bridge3B "- a#c\n\tb")
  checkImpl state "accepted control excluded" (!bridge3B "- a\n  b")
  return (← state.get).results

/-- Shared entry point for the standalone executable and the suite reports. -/
def collectTests : IO VerifiedSuiteResult := do
  let upstream ← AdversarialInstantiation.collectTests
  let lfBridge ← collect
  return { upstream with tests := upstream.tests ++ lfBridge }

end Tests.AdversarialInstantiation.LFBridge
end Blanket
