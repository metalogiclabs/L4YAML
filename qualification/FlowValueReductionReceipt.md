# Reduction of the complete flow-closer obligation to one scanner theorem

Pinned actual source 84c6080f04d369d0fe23b7a35df74a371939c9ca.

FlowNodeSpan.clean_node proves successful flow-node parsing consumes no
key, value or comma token at its starting flow depth; nested markers are
allowed because the actual inner parser never descends below its floor.

FlowValueReduction.closers_of_valueWitness now proves the complete
FlowClosers condition given just one scanner theorem, ValueWitness:
each value marker at positive flow depth has a preceding same-frame key,
with no comma or another value marker at that depth between key and value,
and no intervening descent below the frame. Both sequence and mapping
entry conditions follow, then the typed recursive loop induction and
matching closer theorem discharge the previously remaining AnyCloser
premise. The proof composes actual parser calls, property handling,
optional key/value markers and saved paths. No runtime edits, new axioms
or admitted proofs. ValueWitness itself remains open; no complete shape
leaf or Section 7.7 closure claimed.
