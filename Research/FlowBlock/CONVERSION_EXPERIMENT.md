# Event-preserving flow-key conversion experiment

Target: preserve the annotated flow derivation and exact Event list when converting flowOut to blockKey, or flowIn to flowKey. Feed the base-close evidence into the ImplicitKeyHandoff producer; capstone path remains scan_trace_of_gap / Group 7.7.

Predictions recorded before writing the converter:

1. All eight flow types can convert mutually without touching the ten block types.
2. Anchor/tag/alias leaves retain exactly the same Event list. Nested key/value forms must preserve concatenation in source order.
3. The only declining outcome is the existing SepResidue (a line break or EOF). No True residual is admitted.
4. The conversion itself needs only standard foundations, no new native equality claims and no sorry.
5. Surface no-break plus a following colon eliminates that residual. Producing the no-break fact from scanner lines is a distinct obligation; it must not be silently assumed paid.

Upstream reconciliation: #411 advanced to 62c923029f94f921579127c9cf55bcd06cccd599, adding independent grammar examples and reference-event checks. StreamBridge's implementation is unchanged from a7efe3f8. Items 560–562 still described as unpublished. No production branch is edited.
