# Bounded independent review — QuestionSwitch

Reviewed read-only against clean main worktree HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e` in `/workspace/scratch/6c2d6aafbd92/l4yaml-completion`:

- `/tmp/r2-producer-campaign/QuestionSwitch.lean` (six new lemmas).
- `/tmp/r2-producer-campaign/QuestionSwitchFixture.lean`.
- `/tmp/r2-producer-campaign/QuestionSwitchAdversarial.lean` and supplied build/axiom/refuter logs.
- Relevant retained definitions in `/tmp/r2-current-base-check/R2Retained.lean` and `SourceEntry` in the longer strict replay.

Verdict: no correctness, circularity, or hidden conclusion weakening found in the six conditional lemmas. They preserve an original source question and its enclosing syntax, and the consumer keeps the complete entry and an arbitrary supplied mapping tail. The experiment does not supply universal scanner-maintained source certificates or close R2. The same-width returned mapping question remains a consequential representation gap.

## Critical

None found.

## Important — remaining representation boundary, not a defect in the proved statements

1. **Current `Steps` cannot advance from an explicit value to a later mapping question at that same mapping width.** The definition at `R2Retained.lean:10551` has eight transition forms plus `stop`. Both question forms introduce a strictly larger width; `explicitValue` and `landedValue` also enter a strictly larger child width. Its only `sibling` is sequence-only: its source mode is `false`, it consumes `SBlockIndented k .blockIn` plus a `'-'`, and it returns mode `false` (`:10573`–`:10576`). A source path parked at mode `true` after an explicit value therefore cannot consume its value and install the later same-width `?` as a new source question. `Steps.switchQuestion` rewrites the original enclosing path through the actual colon (`QuestionSwitch.lean:55`, `:74`); it does not add that missing mapping sibling transition.

   This matters for the fixture's actual text: `QuestionSwitchFixture.lean:10` includes the width-4 `? h` after `: w`. The new `paid` result can accept that question inside a supplied `SCompactMapTail 4`, but it does not maintain a `DocumentSlot` at that new question for the next scanner step. A source-context rewrite retaining the earlier full entry and mapping tail, or a narrowly suitable use of the existing `SourceEntry.At.sibling`, is still required. In the longer strict replay, `SourceEntry.At.sibling` is at `/tmp/r2-current-base-check/L4YAML/Proofs/Production/StreamAccum.lean:27461`; `At.resume` folds the retained earlier entry into the mapping tail at `:27479`–`:27481`. That existing export directly supports ancestor entry payment; using it does not by itself construct a new general `DocumentSlot` for every scanner state.

## Minor — finite experiment qualification

1. **The 2,197 root rewinds cover width 0 only.** `QuestionSwitchAdversarial.lean:48` tries widths `[0,1,2,5]`, while `:49` supplies only `[0]` among singleton initial-column lists. The special root branch at `:73` requires `initial == [width]`, so it runs only for width 0. Add `[width]` to the initial cases, or report the count explicitly as width-0 root observations. This does not undermine the universal kernel lemma.
2. **The model totals count observations, including repeated shorter paths.** `paths` at `QuestionSwitchAdversarial.lean:37`–`:39` includes `paths n` both directly and below each prepended operation, so shorter operation lists recur at multiple generation depths. Counts are not distinct paths. The scope string at `:86` would also be clearer as “all eight transition forms, plus stop,” because `Steps` has nine constructors. The supplied log already correctly restricts the experiment to a width/column projection; it does not establish grammar substitution, mode validity, or actual scanner reachability.

## Detailed proof assessment

- **`Steps.columns_below` (`QuestionSwitch.lean:13`)** is a valid structural invariant. Newly introduced question columns are strictly larger than the source width; every other transition preserves the column list, and source widths are nondecreasing. No ordering, uniqueness, or sorting of the inherited list is assumed.
- **`Steps.switchQuestion` (`:36`)** selects a column introduced along the path (`selected ∈ ls` and `selected ∉ ns`). On the introducing question, it reuses the original indent and question literal, folds the complete remaining syntax into that question's key with `EnclosingReturn.fillBack`, and attaches the actual supplied colon. The new path ends at that colon's value slot; the selected mark is spent and all strictly older final columns survive. It deliberately does not retain arbitrary greater columns or inherited-column selections. Those exclusions are explicit, not hidden weakenings.
- **`Steps.focusQuestion` (`:96`)** factors the supplied original source path into a prefix ending immediately after the selected original question and the original suffix from there. The introducing branches return the original `after` position and `rest`; earlier grammar constructors are reconstructed around the prefix. It does not discover another question by rescanning or reconstruct the origin from a closed stream conclusion.
- **`DocumentSlot.rewindKey` (`:154`)** handles both initial singleton-question origins and later introduced questions. The all-mark bound at `:157` is essential: it justifies dropping deeper columns from the rewound source's cover. The fresh/sequence/mapping-value initial cases have empty initial marks and cannot select an inherited root question. The completion premise at `:158` provides the actual whole fragment needed by `fillBack`; the proof does not manufacture that content from scanner acceptance.
- **`DocumentKey.ancestorReturn` (`:194`)** obtains the original question/key certificate, constructs the entire `SBlockMapEntry.explicit` using the supplied key, indentation, colon, and arbitrary value node, and passes the original arbitrary `tail` through unchanged (`:203`–`:204`). It neither substitutes a nil mapping tail nor proves only the own-column close. Its domain is strictly older marked columns, exactly as stated.
- **`DocumentSlot.colonAncestorReturn` (`:208`)** composes the two prior results without a vacuous empty bank, an optional success branch, or an extra finished-stream premise. It still requires the full source certificate, selected-mark membership, bound, completed fragment, and actual colon grammar.

`EnclosingReturn.fillBack` at `R2Retained.lean:19474` is a grammar-folding lemma. Its `question` cases close nested empty-valued entries inside the selected key; its sequence sibling case preserves the earlier sequence item and tail. It does not assert scanner preservation and does not introduce a stream continuation. These facts are sufficient for the uses here.

## `implicitContinue` and inherited origins

There is **no newly introduced marker-free bare-after-bare continuation** in these helpers. They add no `implicitContinue` application and preserve their supplied origin certificates.

A generic transitive dependence on the broader constructor does remain through existing origins: `DocumentKey.owner` → `SourceSlot.witness` → `DocumentOpening.slot` can use `markedQuestion`/`markedSequence` → `PrefixOwner.MarkerOrigin.close`. Its explicit arm (`R2Retained.lean:2123`) uses `implicitContinue` with a real `SCDirectivesEnd` and an `SLExplicitDocument`. That is the explicit-marker continuation permitted after a preceding document, not the known marker-free bare-after-bare loophole. `HeadContext.afterBareSuffix` uses the corresponding suffix route. General source certificates can also contain inherited stream proofs or continuation fields (for example `FreshEntry.close` and `MarkerOrigin.directives`' route); these new lemmas do not certify the language restriction of those inputs.

The concrete fixture chooses the bare root `.question (.bare (.nil _) rfl)` (`QuestionSwitchFixture.lean:34`), whose mapping route bottoms out in `nodocMapRouteF` and `SLYamlStream.single` (`R2Retained.lean:9440`–`:9455`). Keep that specific construction claim distinct from an assertion that the generic exported consumers are transitively constructor-free.

## Fixture and evidence boundary

The fixture constructs an actual depth-3 compact source certificate at the original question slots. `sc` is definitionally the third reached scanner state, with an explicit reachability control (`QuestionSwitchFixture.lean:20`–`:30`) and mark census `[0,2,4]`. The grammar certificate retains the source positions of all three question literals (`:32`–`:40`); its completed empty key and actual width-4 colon grammar are separately constructed (`:42`–`:48`). Its ancestor payment is nonempty in the mark domain (older marks 0 and 2), with an arbitrary provided value node and arbitrary full width-4 mapping tail (`:50`–`:57`).

However, it does **not** construct a particular inhabited value-node/nonempty-tail derivation through `? h` or apply the result at concrete endpoints before the width-2/width-0 ancestor colons. Whole-input scan success is a scanner control, not that grammar witness. Constructing the actual nonempty tail is a useful next control; maintaining the source certificate at the returned same-width question is the stronger next obligation.

The supplied `question-switch-axioms.log` reports only `propext`/`Quot.sound` for the three structural lemmas and at most the standard three axioms for the three document/key consumers. `question-switch-fixture.log` explicitly reports native test axioms for `reached`, `fullScan`, and the marks used by `source`/`paid`. They are test evidence, not additional axioms of the six generic lemmas. The finite refuter log reports 29,238 applicable selections, 85,176 below-column checks, 2,197 root observations, and zero refutations under its stated projection scope. I inspected the source and existing logs rather than rerunning Lean.

## Exact remaining proof boundary

To use these helpers on the strict R2 producer path, production must still establish and preserve `DocumentSlot`/the appropriate original source context for the actual scanner state; supply the completed grammar fragment at the consuming colon; prove selected-mark membership and the all-mark bound after preprocessing; and connect the actual scanner colon to its comment/indent/literal grammar. Same-width mapping siblings require the source-context extension described above. The subsequent accumulator/producer application and full qualification remain unproved here. These six lemmas do not establish universal B, retire R2, or close capstone 7.7.

No repository changes, index/HEAD changes, broad builds, new agents, or probe execution were performed. The only file written by this review is this requested report.

---

## Follow-up — retained-owner handoff across the same-width question

This section supplements the original review; the earlier reviewed state and findings above are preserved. Main worktree HEAD remained `488b334a67c0737c86e72f0b011035efbcd6a42e`, with no reported worktree changes. Reviewed source/evidence SHA-256 hashes at this follow-up:

| File | SHA-256 |
|---|---|
| `QuestionSwitch.lean` | `1d42e8cb086054f210589b49b282bac25c4935eacfcf3798e53f3ca196caa195` |
| `QuestionSwitchFixture.lean` | `5e49c58f87277b5b407817b1c5f1188dc6d2a2e86a96480bf40dab07d1ca8c7d` |
| `QuestionSwitchAdversarial.lean` | `63c9e4d090280f2be21d2d79f7a4210da7276e1c72866c93465a3709eb5b917f` |
| Imported `/tmp/r2-current-base-check/R2Retained.lean` | `fe2a7ffd974d08f5aeaec116f3cd59833dc18a955cf0e35adc88c00c2d873811` |
| `question-switch-axioms.log` | `8d7f321547b357ac13bcf5883810ab270cc48f596c5e5ee0d083d48edf7337cb` |
| `question-switch-fixture.log` | `c25ffdd4753aea6d49882dea3d5c6cc61ed52c40501d876c743c0481c3355cf7` |
| `question-switch-adversarial.log` | `94420f3a8b853d535d439688c634738a436d40a48932fe2f0bf98e4814707a71` |

### Critical

None found.

### Important

1. **The latest reached-state owner-handoff fixture still fails elaboration; its printed owner/payment claims are not yet clean evidence.** At `QuestionSwitchFixture.lean:108`, the `nextKey` proof unfolds the nonexistent name `L4YAML.CharPredicates.isNsChar`. The latest `question-switch-fixture.log` begins with `error(lean.unknownIdentifier)` at that location and reports `sorryAx` in both `nextOwner` and `actualReturnedOuterColon`. These are error-recovery proofs, not warranted finished results. Correct the character-predicate proof, obtain a zero-exit fixture compile, and require the two refreshed axiom profiles to contain no `sorryAx` before promoting the actual reached-state handoff/payment. This does not implicate the two generic lemmas: their refreshed profiles are clean, as discussed below.

### Minor

The earlier projection coverage/counting issues are resolved in the reviewed refuter source. `paths` now generates each bounded operation list once; singleton `[width]` is included for every tested width, with duplicate initial lists removed. The new log records 31,894 applicable selection observations, 85,627 below-column checks, 7,540 root rewinds and zero refutations. Its scope remains the column/width projection, not a grammar or scanner-preservation experiment. The scope text still says “eight Steps constructors”; “eight transition forms plus stop” would be exact.

### Review of the two new generic lemmas

`ContentOwnership.At.returnedQuestion` (`QuestionSwitch.lean:228`–`:248`) is a valid alternative owner builder for the same-width mapping return. It constructs the entire previous explicit entry from the old literal/key certificate, actual comment/indent/colon grammar and actual completed value (`:240`–`:241`). For each future complete new entry and arbitrary mapping tail, it calls the old owner with that previous entry followed by a genuine `.cons` containing the new entry and the unchanged arbitrary tail (`:243`–`:244`). The original prefix and preceding entries therefore remain captured by the old CPS continuation. This is not an own-column-only close and does not reset the mapping tail to nil.

For strict ancestors, the `MarkedColsIn after (width :: markedCols before)` premise transports every required mark into the old owner's domain. The `x < width` premise excludes the newly installed own column (`:245`–`:247`), so no new strict-ancestor payment is fabricated. There is no hidden ordering or maximum-mark assumption. The conclusion is an owner certificate at the new question/key end; its definition does not itself require that `width` is marked in `after`. A caller building a total marked-owner bank must still establish the appropriate membership/domain separately.

`ContentOwnership.At.colonAncestorReturn` (`:250`–`:261`) is the direct generic owner consumer corresponding to the earlier `DocumentKey.ancestorReturn`. It reconstructs the whole current explicit entry and supplies the full arbitrary tail to the inherited strict-ancestor continuation. Its conclusion is unchanged in strength. It introduces no optional branch, empty bank, or finished-stream premise.

Neither new proof is circular. The first consumes an earlier owner, concrete completed source grammar, a mark-preservation relation and a new key-completion certificate. It does not assume the new owner or its desired ancestor return. The second destructures an already supplied owner. Neither introduces an `implicitContinue` application; the prior distinction between valid explicit-marker continuation and the known marker-free language loophole remains unchanged.

The refreshed `question-switch-axioms.log` now covers all eight generic lemmas. `At.returnedQuestion` uses only `[propext, Quot.sound]`; `At.colonAncestorReturn` uses `[propext]`. The original six retain their previously reported standard-axiom profiles. No generic lemma uses `sorryAx` or the fixture's native checks in this evidence snapshot.

### What is newly demonstrated by the fixture

The original missing actual-tail control is now supplied by `wBlock`, `returnedEntry` and `actualTail` (`QuestionSwitchFixture.lean:73`–`:83`): an actual completed `w` value is followed by a nonempty width-4 mapping tail containing the returned `? h` entry and its real `: i` value. `nonemptyPayment` consumes that tail, and `actualOuterColon` spends its resulting ancestor continuation at the actual width-2 `: y` (`:84`–`:93`). Its printed profile contains standard and explicitly visible native test axioms, with no `sorryAx`. Thus the previous review's lack of an inhabited actual nonempty-tail payment is resolved for this fixture.

The later extension defines the actual scanner state at step 7, checks reachability, cursor equality and marks (`:97`–`:100`), and attempts a source owner handoff and next actual payment (`:109`–`:131`). The source construction follows the new generic builder correctly, but its preceding `nextKey` character proof has the elaboration failure identified above. Those final two claims remain pending rather than established by the current log. The separate successful native cursor/mark controls do not repair the missing kernel grammar proof.

### Updated remaining proof boundary

The same-width mapping return now has a conditional **owner-level** closure law. That reduces the original representation residual: maintaining a suitable retained `ContentOwnership.At` certificate can carry the original full-entry CPS across this return without extending `Steps` immediately. `Steps` itself is unchanged and still cannot directly encode that transition; `At.returnedQuestion` does not construct a `DocumentSlot` or recover an explicit `Steps` spine.

Universal production work remains: obtain the initial owner/source certificate for every applicable scanner path; preserve it through the other scanner transitions; derive the real completed prior value and new key-completion grammar; establish the actual `MarkedColsIn` relation and required bank coverage; and apply the consumer at each actual colon. The private conditional laws and one concrete fixture do not establish universal B, discharge the R2 root obligations, retire R2 or complete production qualification. The latest reached-state handoff fixture additionally requires the local proof repair and clean replay described above.

No Lean execution, broad builds, repository mutation, or agent delegation was performed for this follow-up. This requested report was the only written file.

---

## Final resolution snapshot — 2026-12-06T09:16:32Z

The immediately preceding fixture failure is **resolved in the new snapshot**. The earlier failure and its hashes above remain as historical evidence; they do not describe the current fixture.

| File | Current SHA-256 |
|---|---|
| `QuestionSwitch.lean` (unchanged core) | `1d42e8cb086054f210589b49b282bac25c4935eacfcf3798e53f3ca196caa195` |
| `QuestionSwitchFixture.lean` | `481806c96185db60f2c66e69fc78ff2b78549b179bf0ca70f503338194a1932c` |
| `question-switch-fixture.log` | `2cc63543514abe8e9341890a44a7d53c16e2daeebb32eb9df564cfe5eae728f8` |
| Independent `question-switch-fixture-review-replay.log` | `2cc63543514abe8e9341890a44a7d53c16e2daeebb32eb9df564cfe5eae728f8` |

I independently reran only this single fixture with the supplied Lean toolchain and the two existing private import paths. The process completed with **exit 0**. Its entire output matches the fresh supplied fixture log byte-for-byte: no elaboration errors and no `sorryAx`. The character premise now uses `unfold isNsPlainSafe isNsChar; decide` (`QuestionSwitchFixture.lean:108`). `nextOwner` and `actualReturnedOuterColon` have only the standard axioms and their explicitly listed native test sites. This retires the previous follow-up's Important fixture blocker; no new correctness finding was introduced by this repair.

The current geometry and actual scanner alignment are consistent. The returned question is at width/column 4, followed by `qSlot` at column 5. Its scalar `h` begins at column 6 and ends at the column-7 `nextGram`, whose remaining characters begin with the newline before `    : i`. `nextSc` is the actual step-7 scanner state; separately compiled native controls prove that this state exists, that `readCursor nextSc = nextGram`, and that its marks are `[0,2,4]` (`:97`–`:100`). The kernel grammar proof completes the same `h` key from `qSlot` through any supplied trailing comments. The owner handoff retains the earlier completed `w` entry, then `nextPayment` consumes the real width-4 `: i`, and `actualReturnedOuterColon` spends the resulting ancestor continuation at the actual width-2 `: y` with its completed `y` node (`:123`–`:131`). The earlier actual nonempty width-4-tail control also remains compiled.

The demonstrated endpoint is still `ResumeFrames (SLYamlStream start) [.map 2] yEnd`, not a proof of the complete remaining input or universal scanner-path coverage. The generic owner handoff is clean; `Steps` remains unchanged. Initial owner coverage, preservation through all other transitions, production integration, R2/root obligations, universal B and full qualification remain outside this experiment's warranted boundary.

The main worktree stayed clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`. No broad build or repository edit was performed. This final pass wrote only the independent replay log and this appended report note.
