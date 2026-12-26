s/Tests.TraceEnum/Tests.ReturnOracle/g
/^mutual$/i\
def stamp (kind : String) (n : Nat) (s z : SurfPos) : Event :=\
  .defineAnchor s!"@{kind}/{n}/{s.chars.length}/{(skipSep z).chars.length}"\
def stamped (n : Nat) (c : YamlContext) (s : SurfPos) : List (SurfPos × List Event) :=\
  (sPlain n c s).map fun z => (z, [stamp (if c == .blockKey then "key" else if c == .flowOut then "plain" else "inside") n s z])\

s/ends.contains p \&\& (sSLComments p).contains s').map (·, e))/ends.contains p \&\& (sSLComments p).contains s').map (fun z => (z, stamp "block" n s₂ z :: e)))/
s/lift (sPlain 0 .blockKey) s/stamped 0 .blockKey s/
s/lift (sPlain n c) s/stamped n c s/
