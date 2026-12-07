# Actual scanner line/span production — reconstructed source

This is new source, not recovery of any of the twelve missing reviewed files.
The exact production base is item573 `1d50c91879c8647851f424cbcddec4028366c1c6`.
Owner item573 supplies bracket and no-directive-residue production inside the fold;
its ScanTraceGap.flowOpen no longer asks the block source for these two facts.
That owner contribution is not attributed to this research.
All earlier research remains byte-identical to independently qualified source `10a7ba9df2b4866017c1d71d364ecf7c79bd3655`, apart from the
separate role controls in `research/scanner-key-line-controls`.

`LineRead` relates a consumed character span to actual scanner line counters:
line counters are monotone, and a break in the span makes the end line strictly
larger. Producers derive it through real character advances, whole newline
consumption (including CRLF), whitespace/space/comment/end-of-line loops,
successful skipToContent, and complete content-producing scanNextToken_preprocess.
These are actual operational producers. No after-correspondence, grammar,
implicit-key witness, ScanTraceGap, or original-owner continuation is an added
premise. The 29 audited results use only the three standard foundations
propext, Classical.choice and Quot.sound (several use fewer).

The critical negative control is an isolated raw LF offset skip inside CRLF:
it consumes LF without another line increment. A universal claim for arbitrary
raw updates is REJECTED. The whole consumeNewline operation is the valid
composition boundary; its line law uses kernel literal decisions, avoiding
an existing helper's two native literal decisions. A kernel negative theorem
rejects a LineRead certificate for the same-line isolated LF span.

Controls run before proof construction: nine character/newline observations,
four successful UTF-8/comment/newline preprocessing cases and one rejected tab
indentation case. The initial expectation that a tab before block content was
accepted was REJECTED by the actual scanner and is retained as an explicit
refusal assertion. Separate preserved role controls reject nine multiline
implicit keys and accept one multiline explicit question key. Consequently
an unrestricted no-break assertion for all accepted flow keys is REJECTED.

Boundary: scalar readers, actual flow dispatch and the original implicit-key
role/line guard are not yet connected to this relation. None of the three R2
roots, universal B/BF or remaining ScanTraceGap fields is retired. This source
does not modify the independently qualified EOF contribution cd7163c6.

Run `bash research/scanner-line-span/replay.sh`. The replay compiles only the
six new modules freshly on item573; previous 83 proof/control sources are byte-guarded
against their qualified source, not recompiled. It also builds the three
existing production/census targets. This is a scoped research qualification,
not final integrated qualification or a closure PR.

The coupling/preservation proof structure adapts existing Apache-2.0 L4YAML
helpers while retaining the actual runtime operations and constructor logic.
