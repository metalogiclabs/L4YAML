module

public import Tests.SuiteRunner.Driver

@[expose] public section Blanket

/-- The comparison launches this executable once per backend and preset.
Keep the verified suite collectors in the full HTML/JSON runner. -/
def main (args : List String) : IO UInt32 := do
  if args.contains "--html" || args.contains "--json" then
    IO.eprintln "Use suiterunner for reports containing the verified test suites."
    return 2
  Tests.SuiteRunner.runWith #[] args

end Blanket
