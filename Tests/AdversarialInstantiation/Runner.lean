module

public import Tests.AdversarialInstantiation
public import Tests.AdversarialInstantiation.LFBridge.Checks
public import Tests.VerifiedResult

@[expose] public section Blanket

open Tests

def main : IO Unit := AdversarialInstantiation.LFBridge.collectTests >>= reportSuite

end Blanket
