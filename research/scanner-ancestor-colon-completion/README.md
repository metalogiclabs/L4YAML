# Ancestor colon completion experiment

Objective: actual ancestor colon -> completed value -> older ancestor return,
feeding StreamAccum.scan_content_gives_stream_v2 and TraceOf's converse.
Base: 448f1babc5b4bcdc12575e24787d23fef539c588 (owner item576).

## Verified boundary

OwnerSource.actual_colon_landing derives
comments and exact indentation from actual preprocess/dispatch, physical line
crossing, current scanner flags and the completed phase's trailing whitespace.
Lean4.36.0 compiles it with only propext,Classical.choice,Quot.sound.
No caller-supplied comments/indentation grammar, custom axiom, production edit
or weakened gate. The no-break branch is excluded using physical line numbers;
a successful colon dispatch alone is insufficient.

The copied preserved ancestor control passes:72 inputs/72 accepts/120 marked
colon returns/48 multiple marks/0 newly unowned marks. This runtime control
checks mark preservation; the semantic guarantee comes from the Lean proof.
Targeted baseline production qualification passes299 jobs. Full integrated
default/native/bindings/API qualification has not run.

## Verified consumer and remaining residual

ActualColonReturn selects the original TraceOwner from the completed phase,
uses the new derived layout and constructs its colon return packet. It compiles against the exact base private proof modules with only
propext,Classical.choice,Quot.sound. Its value is still a future grammar operand; this consumer does not produce an actual
completed-value phase or a subsequent real ancestor return.

All three global R2 roots, all-phase B/BF and remaining ScanTraceGap remain
OPEN. Universal retirements0. No closure PR or universal proof claimed.

The consumer dependency pass omitted audit-only Boundary modules. It is
compilation evidence only, not a complete fresh independent replay. The full
private replay was interrupted before completion. No audit exemption was
introduced into the original replay script or production gates.
