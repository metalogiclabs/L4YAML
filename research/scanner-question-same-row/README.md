# Actual same-row question history · new candidate

Parent source8c0b6dd9, production44b41bfc/item576. This new cohort is NOT
covered by the older independent qualification or a green upstream build.
Original reviewed-source recovery0/12; EOFcd7163c6 remains separate.

Before proofs:28 real scanner inputs;20 reach same-row later questions;
8 other/refused;24 whole-input scanner accepts;0 row/history refutations.
Rows before/prepared/after agree; the real later question crossed a break;
actual goOut event prefixes agree. Counts overlap: full accepts include
some deeper questions; it is not20/20 full acceptance evidence.

actual_same_question_history consumes the real previous question token,
current cursor/NextIsSep, actual walk and successful question dispatch,
plus physical same-column equality. It derives the landed arm itself:
an inline SIndent would require new column at least old column+1. The
previous key completes with T/SBlockIndented.empty and matching explicit
empty entry. Both S and T histories are produced at the same origin and
endpoint; T history events are exactly empty.

MapSourcePair.actual_same_question folds BOTH histories into the SAME
original context. QuestionSourcePairs.actual_same_question_source gets
that original source/row from the CURRENT phase, producing the advanced
context at the selected BEFORE row. No completed history, source/context
at the next question or deep-child opening is a premise.

Boundary audit demands standard foundations for all3 generic roots and
requires actual layout, empty entry, history fold and current original
phase dependencies. It rejects calling the deeper-opening producer and
bare-document append (P171 positive control).

Local-only CANDIDATE until an exact independent receipt. Runtime survival
of the selected row and assembly of the live AFTER phase remain OPEN;
this is not a proof of after-row/current T park. Dedented questions,
other phases, universal B/BF, all3 R2 roots and ScanTraceGap remain OPEN;
zero universal retirements; no production/guard/census changes or PR.
