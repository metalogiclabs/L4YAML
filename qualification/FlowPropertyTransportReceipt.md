# Unconditional flow node delimiter

Pinned actual library source 84c6080f04d369d0fe23b7a35df74a371939c9ca.

New module: FlowPropertyTransport.lean. The two scanner property guards are
proved on all successful scanner results, through exact old-slot writes,
preprocessing, the reachable dispatcher steps, EOF, and final filtering.

- property_raw: no property/alias consecutive pair and no consecutive
  triple of properties at positive flow nesting, on raw tokens ignoring
  placeholders.
- property_safe: the same facts on scanner-filtered parser states, without
  supplied hypotheses.
- node_delimiter: every successful parseNode at positive flow nesting on
  successful scanner output returns at one of comma, either closer, key or
  value marker. The prior conditional property-layout proof now has its
  premises discharged.

All proofs kernel-checked with Lean 4.37.1; dispatcher guard and raw index
converse use standard axioms only; final theorem uses standard axioms and
inherited native_decide sites. No sorry, custom axioms, library change, or
claim that the enclosing sequence or mapping entry has already consumed
its key/value markers. Section 7.7 equivalence not yet closed.
