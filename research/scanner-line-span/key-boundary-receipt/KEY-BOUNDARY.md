# Actual saved frame, preprocessing roles, and the source-span consumer

Capstone chain: 7.7 scanner correspondence -> scan_trace_of_gap -> flow close
and implicit-key production -> TImplicitKey and the actual colon consumer.
The general B/BF producers and all three R2 roots are still OPEN.

## Locally warranted

SavedFramePath.close_path_identity proves exact bottom-key identity through
every actual finite first-outer-close path. It assumes ordinary stack synchrony,
positive starting flow depth, and no directives; it does not assume cursor,
token, grammar, semantic ownership, or future key identity. Each actual step
preserves the protected frame or restores it at the outer close. All ten named
path/boundary lemmas and eight generated helpers use standard foundations only.

post_close_key_cases is the correct universal preprocessing boundary: the
resulting key is either that original key or a fresh key at the current cursor.
post_close_nonempty_identity eliminates the fresh alternative when the key's
source offset is strictly before the colon. This is an explicit role condition,
not a claim to have universally produced that role.

FlowMotion.implicit_key_of_original_frame consumes those producers and the
actual colon validation to construct the event-preserving implicit key. It
no longer assumes originalLine at the colon. It still requires fresh-line
metadata at the opening and the earlier-key role. Its complete profile has
76 axioms: three standard foundations and 73 inherited closed Boolean claims,
all independently replayed by the new audit. No new native axiom is introduced.

## Rejected universal preservation claim

The exact accepted source `a: [b]\n: c` replaces the old key at offset3 with
a fresh empty key at offset7. Both scanValue and the full next-token transition
succeed, and the complete scanner accepts. The mapping variant
`a: {b: c}\n: d` does the same at offsets3 and10. Thus neither successful
colon validation nor successful whole scanning can imply unconditional
post-close identity. The prior two-boundary plan is superseded at that scope.

The root source `[a]\n: b` is a useful separate control: direct scanValue
succeeds after replacement, but the full scanner refuses a second bare document.
The legal empty-key cases demonstrate that adding that refusal guard alone
does not repair the universal claim.

## Remaining semantic boundary

The consumer must distinguish a collection acting as the original implicit
key from a collection that already completed a value before a NEW empty-key
entry. The existing grammar has distinct TBlockMapEntry.implicitKeyNode and
emptyKeyNode constructors. A fresh key cannot be forced through the former.
Producing that phase/owner distinction universally is still unpaid; these
lemmas do not construct universal MapSource, sequence ownership, B/BF, or R2.

## Verification scope

Lean4.36.0; local fresh compilation against the qualified predecessor research
import graph on production owner9a179760. Fifteen inputs include nested maps,
sequences, empty and rejected runs, explicit multiline keys, CRLF and Unicode;
all 103 successful token transitions satisfy the saved-frame check. Accepted
fresh-key counterexamples are required observations. The new script runs the
controls before compiling the two new proof modules and replays all 73 consumer
claims. Logs and hash manifests are preserved. This is not an independent
hosted run or latest-owner integration qualification. No production source,
runtime, grammar, guard, protected test, or predecessor replay manifest changes.
