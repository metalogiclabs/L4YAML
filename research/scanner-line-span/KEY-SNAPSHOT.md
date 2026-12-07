# Reduce implicit-key provenance to the saved frame

Boundary: local Lean 4.36.0 check on source descending from independently
qualified daf228f4, production owner9a179760. Eight new general lemmas are
checked with standard foundations only. This is not a new full hosted replay.

REJECTED: preserve the active simpleKey register through flow opening. For
every live key, both actual opening operations change that register. Kernel
negative controls prove this. The outer key lives on simpleKeyStack instead.

WARRANTED locally: both actual opening operations save exactly the original
key as their stack top. Either actual closing operation restores exactly the
key returned by its stack-top lookup. No token, cursor, grammar, event, or
other state equality is needed for that restoration. Actual colon key clearing
either kills the key or preserves its entire identity. Thus a surviving key's
original line follows from identity, rather than a separate line premise.

Two transition boundaries remain OPEN: preserve the saved outer frame through
the arbitrary first-close path, and connect the restored key to the survivor
after actual post-close preprocessing. Preprocessing may save another key;
successful colon validation alone cannot identify its original owner. Do not
replace these obligations with an assumed post-state identity.

This narrows implicit-key provenance. It does not prove semantic MapSource
ownership, the three universal R2 roots, B/BF, or unconditional scanner trace.
Existing stepwise push/pop/preservation lemmas should supply the path proof;
do not re-prove scalar source motion or event conversion.

Verification: compile KeySnapshot.lean against the qualified research import
graph using Lean 4.36.0. Its run_cmd audits all eight new dependency closures
against propext, Classical.choice and Quot.sound. The adjacent log records
the successful local boundary. No runtime or existing replay manifest changed.
