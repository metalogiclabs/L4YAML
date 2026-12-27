import L4YAML.Scanner.IndexedScanner
open L4YAML L4YAML.Indexed L4YAML.Scanner.Indexed

theorem flowMarkerStops {input : String} (c : IxCursor input) (n k : Nat) (indent : Int)
    (ch : Char) (h : c.peek? = some ch) (m : atDocumentBoundaryIx c = true) :
    plainScalarErrLoopIx c n indent (k+1) = some (.documentMarkerInFlow c.pos.line) := by
  simp [plainScalarErrLoopIx, h, m]
#print axioms flowMarkerStops
