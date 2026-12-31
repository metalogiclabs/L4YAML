# Filtered flow follow
Pinned library source: `84c6080f04d369d0fe23b7a35df74a371939c9ca`.
No library or parser implementation changes.

`FlowFollowTransport.follow_filtered` proves that, in every successful scanner output,
a token completing a flow value at positive following flow nesting is followed
(if there is a following token) by a comma, either flow closer, a value marker,
or a key marker. The proof explicitly transports the property through dispatch,
retroactive placeholder filling, preprocessing, EOF, and filtering.

The earlier universal parser-floor theorem establishes equal start/end flow
depth and no intermediate descent for all successful arbitrary-array calls.
The typed stack then establishes the matching closer whenever a flow loop
returns at either closer. This file is additional scanner evidence, not a
proof that a parser flow loop always returns at a closer: key/value markers,
properties-only and empty entry sites still require parser-side composition.
No new shape leaf or Section 7.7 equivalence is claimed.

Local exact Lean compilation completed. The earlier hosted run
51837497889 compiled all proof modules but its final fixed-string axiom
assertion failed on Lean line wrapping. The workflow normalizes whitespace
in its axiom assertions and includes the additional transport proof.
