# Independent bounded review — routing an actual full question step

Snapshot: 2026-12-06T15:02:20Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `QuestionDispatchRoute.lean` | `d1967fb7edb6cbe715923e678f975c15baa19bdc894205316126a33fda502c75` |
| `QuestionDispatchRouteAxioms.lean` | `b029ad28df79cf7bbaee71f7947e2ef0d5b10e27662cd10a1d72a37da2c9f3c2` |
| `QuestionDispatchRouteControl.lean` | `6935d3d524058bf8986d8f5cc95ca03cf39e009024c3ef0a15aec91e637728d8` |
| `QuestionDispatchRouteFixture.lean` | `c04cdb2b898c8b51162fc102965b0204217042b0099d0a5d6f9cf401d2d19590` |
| Unchanged aligned root core | `03e3c7fb5896dd21000431d2fa413f26359034e787f67aef4a243e92043b4ceb` |
| Unchanged exported root fixture source | `149c184c8a8c467e9818f0cb778ec3aceb474d4c2a217381205ffd1aac423249` |
| Imported root fixture artifact | `b40924e3a0a6c52cfcff5926f6235b9796b5068aae7de385e2e73b09f69f68e7` |
| Fresh independent route core artifact | `8f13a4a262368b024eff2298d37e42579a5383577e9d63e5d0deebd28852f169` |

**Verdict: no actionable validation-gate, indicator/plain, state-update, circularity or source-payment defect found.** The raw question-dispatch output is now extracted from actual full scanNextToken success, rather than assumed. The fixture's after state is obtained from that full operation, and the newly produced source is genuinely spent through S grammar EOF.

## Critical / Important / Minor findings

No actionable defects found. The essential scope condition is retained correctly: this route requires the real block-state **isKeyCandidate projection**, in addition to preprocessing's `?` character. A scalar beginning with `?` is a separate case and must not be routed to the explicit-key producer merely from its first character.

The seed specialization covers this root-question branch only. It does not classify other first characters or remaining block/flow phases and does not construct a global B/BF or full gap.

## Full-step gate preservation and exact output

`question_dispatch_of_next` (`QuestionDispatchRoute.lean:19`–`:67`) receives actual successful preprocessing, actual block context, the exact post-flag-update isKeyCandidate value and actual **full** successful scanNextToken output. It has no raw-dispatch-result premise.

The private `peel_unit` (`:9`–`:14`) is safe success inversion for an Except Unit validation followed by a fixed rest computation. An error check cannot lead to the asserted successful full result; a successful Unit check supplies no replacement ScannerState. Thus peeling does not erase a state mutation or allow a failed validation gate to pass. It is used only under the existing full-success equality, not to prove that a raw step makes the full scanner succeed.

The four peeled checks are the production dangling-node, flow-value-indent, no-pending-directives and bare-document validations in their actual order (`L4YAML/Scanner/Scanner.lean:1184`). In particular, the bare-after-bare refusal gate is not bypassed by a new raw-route assumption. If any gate fails, the full-success premise is false and the route is unavailable.

Actual preprocessing establishes peek `?`. In block context this rules out every structural/document/directive branch, so structural dispatch is proved `.ok none` (`QuestionDispatchRoute.lean:28`–`:32`). It does not assume structural fallthrough independently of the actual current character.

The local active state is **exactly** the production allowDirectives/documentEverStarted update (`:33`–`:35`). Flow-indicator dispatch on this block `?` falls through; its flow-adjacency check is also reduced under the actual block premise (`:36`–`:37`). No validation/update output state is confused with the prepared state.

After rewriting the successful full-step equation, actual candidate=true and block context force the explicit-question branch. Flow predecessor/follower predicates are true by their actual block definitions. The proof case-splits real scanKey: error contradicts full success; success must equal the **same after state** returned by the full operation (`:57`–`:67`). Hence the conclusion preserves full-state identity, not just cursor, tokens or row shape. The adjacent-value/content fallback cannot be selected in this candidate case.

## Indicator/plain distinction and finite controls

`isKeyCandidate` is the scanner's actual lookahead projection: in block context it recognizes blank-followed or EOF `?`, while a following ordinary character makes `?a` plain content. This hypothesis is a real current-state projection, not a copied mode flag or guessed semantic role. The route theorem intentionally leaves the candidate=false content branch untouched.

The five independently replayed #guards (`QuestionDispatchRouteControl.lean:9`–`:13`) check:

| Fixed control | Asserted observation |
|---|---|
| `? a\n: b\n` | actual first `?` and candidate=true |
| `?a\n` | actual first `?` and candidate=false |
| tab-indented `? a` | full scan refuses |
| `[? a: b]\n` | full flow scan accepts |
| `?\n` | empty-content question full scan accepts |

Both lookahead controls require a present actual preprocessing result (`some true/false`), not a missing-state default. The flow/empty controls are acceptance guards, not applications of this block inversion theorem; the `?a` control checks the candidate distinction rather than separately asserting a complete plain parse. These five fixed guards are not exhaustive character/phase or validation-gate coverage. The generic proof, rather than a control count, establishes the declared success inversion.

## Seed factory now consumes full scanNextToken

`seed_question_sources_of_next` (`QuestionDispatchRoute.lean:71`–`:81`) takes only the actual scanSeed preprocessing result, the real candidate projection and the actual full step. It derives prepared block context from the existing seed depth/flow invariant and actual preprocessing flow preservation. It invokes the aligned source factory with the **derived** raw dispatch. No source, prefix, indentation, post metadata, output frame or desired trace is added as a premise.

The returned RootQuestionProduced retains the previously reviewed same-question/top-row/width S/T map source, typed nil history and actual empty-event T stream/pending state at the same slot. The routing addition changes neither that semantic contract nor its source-prefix/tab/metadata proofs. Its generic inversion makes no assumption of final scan acceptance or desired TraceOf.

The explicit remaining candidate/walk hypotheses identify this actual root phase; the code does not prove a universal case partition for every successful scanner transition. The actual after state may later belong to an accepted or refused run; this is a first-step phase construction, not the full accepted-run invariant.

## Fixture provenance and actual source payment

The fixture reuses the actual BOM + `# café` Unicode comment + blank-line + two-space root source and its real preprocessing definitions. It defines **after directly from full `scanNextToken seed`** via `.get nextFound` (`QuestionDispatchRouteFixture.lean:12`–`:15`), without a default or raw dispatcher result. The generic result_get_eq supplies the exact full successful equality. This fixes the raw-after-input boundary present in the earlier constructor fixture; actual prefix 1 is the result of this same operation by definition.

`produced` calls only the new full-step seed producer (`:18`). It uses the observed actual candidate, not the prior root fixture's raw dispatch/native found observation or its produced source. `trace` consumes the aligned packet's actual state/pending/correspondence to construct TDepth0 at that same after state (`:19`–`:21`). The lemma name still denotes prefix TDepth0, not a final TraceOf.

`ownSlotPays` (`:24`–`:41`) destructs the newly produced ParentSlot. An actual cursor observation identifies the typed suffix; its real literal determines question column 2, and the joint width equation determines the actual source row width. Kind and nonempty own mark come from the produced actual-top frame helpers. No native width, kind, marked-domain, source, Owner, packet or EOF grammar is supplied.

Only the direct a/b scalar and indentation syntax helpers from the earlier root fixture are used. The new ParentSlot's own resume is actually queried at its derived mark, then paid with the real colon and b-value through true EOF. No pre-existing source/grammar payment is substituted. Prefix BOM/comments/blank line remain in the generic root context, and the source stays within one bare document without an implicitContinue restart.

## Fresh replay and native boundary

Using Lean 4.36, freshly compiled the route core with `-o` into `question-dispatch-route-review-olean`, then replayed the axiom file, control and fixture serially. The fresh route and previously fresh aligned root core preceded unchanged reviewed prerequisites on LEAN_PATH; the imported root fixture artifact is recorded above. All four processes exited **0**, with no errors, warnings or sorryAx.

The dispatch inversion is **standard-three only**. The seed factory uses the standard three plus **exactly the two existing dispatchBlockKey_full_prod native sites**, inherited from the source/literal producer. There is no new generic native site.

Concrete produced/trace profiles contain only existing preprocessing prepFound/prepChar observations, new full-step nextFound and actual candidate observations, plus those two old sites. The EOF payment adds only the cursor observation. They do not depend on an observed raw dispatcher output, a native target source/Owner, prior grammar or post root metadata oracle. Full profiles are retained in the log.

| Independent log | SHA-256 |
|---|---|
| `question-dispatch-route-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `question-dispatch-route-review-axioms.log` | `f2a6c69a463f0bcdc68ada0cbfee3f12d04cf7d4d909fe7d12a4dfbab20db20d` |
| `question-dispatch-route-review-control.log` (empty; five #guards passed) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `question-dispatch-route-review-fixture.log` | `d0d66707beb80f2314d041da3edfc1875a539b8e008e0f8fa766d46804b4d1e7` |

The earlier pure-simplification and cursor-Decidable failure logs remain separate failed elaboration evidence. They are not the current clean replay and were not modified.

## Remaining proof boundary

Warranted: actual successful full block question steps with the real candidate projection determine their exact raw question dispatch after all production gates; from scanSeed, this feeds the aligned root source factory without an assumed dispatcher output. The concrete full-step-based fixture obtains and spends the newly constructed own source through S grammar EOF.

OPEN: all other first-character/candidate/phase cases, complete root and global scanner routing, future histories/active syntax/ancestor-family/event evolution, B/BF, remaining critical R2 roots, full gap and strict production integration. Zero obligations retired. No production/source/index/HEAD mutation, broad build, proof development or delegation was performed; only this report, four bounded logs and a fresh review artifact were written.
