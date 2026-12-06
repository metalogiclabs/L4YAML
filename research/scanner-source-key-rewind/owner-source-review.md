# Independent bounded review — OwnerSource interface

Snapshot: 2026-12-06T11:35:05Z. Production worktree clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed artifact | SHA-256 |
|---|---|
| `OwnerSource.lean` | `d95923eaf81ffd5b2c6eb6fa25c9bba7c1e35a7f98a23b77aca3621ce5440632` |
| `OwnerSourceFixture.lean` | `3aa741709690052510c04544dd623d2d03d3a4200f177642e074a9f257b01252` |
| Fresh independent `OwnerSource.olean` | `de151560e3807cdfe6c686c76a5fb1f30816f2246328683637c880d2255a029a` |

**Verdict: no correctness or circularity defect found in the two generic lemmas or the root fixture.** The port preserves the important S-side owner continuation, including the full entry and arbitrary mapping tail, and replaces independent width/mode/column-list parameters with an actual selected row and current marked-domain queries. It is a changed, restricted interface rather than a proved general equivalence with every old `Slot` instance.

## Critical / Important / Minor findings

No actionable defects in the bounded implementation. The grammar-role/coverage qualifications below remain necessary before general reuse; they are not counterexamples to the proved statements.

## Semantics compared with the old interface

`OwnerSource.Owner` (`OwnerSource.lean:21`–`:28`) preserves the substantive contract of old `ContentOwnership.At`: the actual question/key slot, key completion through supplied comments, a continuation over a complete entry and arbitrary mapping tail, and a strict-ancestor continuation over the current scanner's actual marks. The tail is not reduced to nil in the interface. It does not require that the owner's own column is still marked; that also matches the earlier owner predicate. Future-query state indexing controls the strict-ancestor domain, not an assertion of own-column membership.

The old `PointerRoute.Slot` (`R2Retained.lean:9731` onward) used independently supplied `cols`, width k and a grammar slot-kind Bool. The new `ParentSlot` retains the same three kinds of capability—`complete`, `resume`, and `retain`—but changes their indexing:

- Width comes from `sc.indents[level].column.toNat`.
- Sequence/mapping completion shape comes from that actual row's `isSequence` field.
- The local owner domain is precisely current `markedCols sc` bounded by `column ≤ width sc level`, rather than an arbitrary persistent column list.
- The retained future-domain cover is explicit, and is restricted to that same bound.

The inclusive bound matters: a mapping question can own its own column, not just strict ancestors. Strictness is retained inside `Owner` for the owner's ancestors. Full sequence tails remain present on the actual sequence-row `Fill` arm; mapping-row completion remains a `.blockOut` node. The nonnegative row premise prevents the sentinel's negative column from being silently turned into width zero.

This is not a drop-in theorem converting every old Bool-indexed `Slot` to a row-indexed `ParentSlot`. In the old API the Bool expresses the current grammar role, while the new Bool is a real stack-row kind. Those must agree for any proposed source case, or the producer must embed the active fragment in the appropriate enclosing row's grammar slot. In particular, an indentless sequence may occur at a mapping row: the active sequence-entry/tail grammar role cannot simply be identified with that row's mapping `Fill` by definition. This observation does not refute the root mapping construction; it identifies a real coverage boundary for future sequence/indentless cases.

Also, restricting to current marked columns deliberately drops claims for marks no longer queried by the state. Reintroducing a new mark at or below the parent width requires new source evidence; it is not supplied by a restriction lemma. The interface does not preserve an arbitrary old column roster behind the state.

## Reindex correctness and conditional cover

`ParentSlot.reindex` (`OwnerSource.lean:47`–`:67`) requires equality of the two actual selected row values and survival of every queried after-mark at or below the selected width. Equal rows give both equal widths and equal kind, so `Fill` is genuinely equivalent on both sides. Requiring only equal columns would not justify this conversion between mapping and sequence completion shapes; the current stronger row equality is appropriate.

The new `resume` queries are restricted through `survives`. For `retain`, the proof composes a later future-to-after cover with after-to-before survival, then invokes the original parent's retained owner family for that **same later future state**. It does not reuse an owner with a stale ancestor domain or assume the desired new `ParentSlot`. The bound transports follow the actual equal row width.

New marks deeper than the parent are genuinely allowed: neither the local domain nor any strict ancestor of a queried column at or below the parent can require those deeper columns. New queried marks at or below the parent are deliberately not allowed by `survives`. This is a real premise, not an unconditional mark-preservation result for arbitrary scanner steps. The theorem permits selecting a new Fin coordinate when rows change position, but equality is structural equality of row contents; it does not claim an independent causal birth identity for a row.

## Root source construction and non-vacuity

`root_question` (`:72`–`:101`) derives its route from actual root S syntax using `nodocMapRouteF`, not from a caller-supplied finished stream or owner conclusion. The complete-node arm builds the original explicit-empty-value entry; the resume arm preserves arbitrary later value and mapping-tail completion through `ResumeFrames.one`. The retain arm builds the real root owner and excludes strictly older future marks using the explicit cover and `rootDomain`. No lower root owner is invented.

`rootDomain` is an input fact about the actual marked projection. It is not itself proved generically from a question scan, and it does not assert that the root width is marked: on an empty local mark domain, owner queries could be vacuous while the source `complete` continuation remains meaningful. This is the exact generic statement, not a hidden contradiction.

The fixture avoids that vacuity. It obtains the actual reached step-1 state of `? [a]\n: b\n` by `Option.get`, proves actual row index 1 exists, pins that row as nonnegative mapping width zero and pins the current marks to `[0]` (`OwnerSourceFixture.lean:9`–`:16`). `rootDomain` then follows from the actual singleton projection, and the source question/indent are constructed at the true root positions (`:17`–`:23`). Thus the parent has a nonempty local queried owner domain in this case.

This fixture does not instantiate the sequence arm, a nontrivial `reindex` with newly added deeper marks, or future retained owner calls at concrete grammar ends. The generic reindex proof is universal under its premises; the empirical source example is intentionally the root mapping case only.

## Rule 8 and dependency assessment

`level : Fin sc.indents.size` is a selector into the **current actual scanner array**. The selected row then supplies both width and kind; owner domains are read from the current actual mark array. There is no independent mirrored column list, separate stored mode, saved scanner snapshot or chosen width bank. The `future` scanner in `retain` is a universally quantified argument of a Prop obligation, not an opening-time snapshot saved in the output.

A bounded row selector is not a canonical source-row resolver: future producers still need to establish which actual row corresponds to the grammar slot, and reindexing must prove the declared row equality/domain facts. The present pointwise family over real rows is consistent with the stated projection discipline; this review does not certify a future wrapper that stores unaligned selectors or duplicate row metadata, and no production GhostIndex census was run.

The module imports current `StreamBridge`, not conflicting `R2Retained` definitions. The old file was read only to compare statements. The new owner interface is **S-side** (`SLYamlStream`/`ExplValueLine`), not an event-indexed trace interface; no T-event/handle coupling is thereby proved. The constructed root route uses `nodocMapRouteF`/`single`, introducing no marker-free continuation escape. Arbitrary supplied `ParentSlot` instances remain conditional source obligations, not automatically validated grammar origins.

## Fresh independent replay and axioms

Compiled the exact current core with `-o` into a separate review directory using Lean 4.36 and the campaign package root. Replayed the fixture with that fresh directory before the campaign path so it could not use a stale `OwnerSource.olean`. Both processes exited **0**, with no error or `sorryAx`.

| Independent log | SHA-256 |
|---|---|
| `owner-source-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `owner-source-review-fixture.log` | `e66dc08a3a1efc7f5cafc22f6a5080bd2b4de9245695666ee130834518feccbc` |

Profiles reproduced: `ParentSlot.reindex` uses `[propext, Quot.sound]`; `root_question` uses only the standard three. The concrete `parent` adds exactly the six visible local native sites `reached`, `rowExists`, `width`, `nonnegative`, `mapping`, `marks`. No detector assumption, desired trace, old R2 helper, native owner conclusion or new authored axiom is present.

## Remaining boundary

Warranted: the minimal owner/full-entry/tail contract, actual-row-selected parent completion roles, restriction under actual row equality and bounded mark survival, and a concrete nonvacuous root parent at the actual reached state.

Still OPEN: producing parent/source evidence for every relevant actual row/grammar role; sequence and indentless embeddings; concrete survival/row reindex obligations for scanner transitions; owner births at newly queried columns; ancestor-family coverage; T-event/handle alignment; universal B/BF, all R2 roots and the full gap. The interface is useful candidate structure, not a completed invariant or universal owner-coverage theorem.

No source/repository/index/HEAD edit, broad build, new proof development or agent delegation was performed. Only this requested report, independent logs and freshly compiled review artifacts were written.
