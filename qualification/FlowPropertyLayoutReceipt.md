# Parser property layout reduction

Pinned actual source 84c6080f04d369d0fe23b7a35df74a371939c9ca.

The exact two-iteration parser property loop is kernel-checked as one of
three layouts (0, 1 or 2 properties consumed, with the exact lookahead
classification). These layout proofs use the three standard axioms only.

`node_delimiter_of_propertySafe` reduces every successful parseNode stopping
at a flow delimiter to the scanner's two concrete property layout cases:
no property directly followed by an alias, and no consecutive triple of
properties, at positive flow nesting. Those two facts are enforced by the
actual scanner's content guards at dispatch but have not yet been transported
to filtered token positions. This is a conditional reduction, not closure.
No new axioms, sorry, runtime code changes or paid shape leaf.
