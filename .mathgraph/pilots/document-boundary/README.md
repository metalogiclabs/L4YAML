# L4YAML document-boundary pilot

The candidate claim concerns the five-character string `&a\n*a` (the middle character is a line feed). On the candidate grammar, no event list witnesses a whole-input annotated `TraceOf` for this string. PR #403 at `7966a7f` has an explicit witness with events `defineAnchor "a"` and `useAlias "a"`. Both revisions scan the string successfully and pass the event-state check. Both reject its token shape and the parser rejects the input.

The candidate chooses absence as the expected result. Nicolas or another maintainer can decide whether that expectation belongs in their workflow. The pilot runs on a fork. Its result concerns one annotated grammar and one input. The general converse and the unannotated surface grammar have separate obligations.

## Try it

Use a disposable checkout of the candidate branch. Install the project's Lean 4.36.0 toolchain and activate a Python environment with this version of MathGraph:

```sh
python -m pip install 'git+https://github.com/metalogiclabs/mathgraph.git@e1e6d302491e9925394baea70d946466cc572220'
lake build +L4YAML.Proofs.Serialization.TraceOf.Converse +L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
```

From the checkout root, one command verifies the passing baseline, adopts the claim and installs the selected post-edit callback:

```sh
.mathgraph/pilots/document-boundary/pilot adopt --agent devin
```

Select `--agent codex` for the Codex callback. In clients that request project-hook trust, review the displayed local command. The pilot keeps its evidence state outside the checkout. It preserves existing hook definitions and declines to replace an unrelated adoption manifest.

Use `.mathgraph/pilots/document-boundary/pilot gate` for a fresh check. Use `pilot direct` for the identical native checker without the controller. Its exit codes are 0 for a proved absence, 1 for a proved presence and 2 for insufficient evidence. Both outcomes are backed by typed Lean declarations about the live relation, with a standard-axiom allowlist. A proof that stops compiling is insufficient to establish its opposite. The fork qualification records scanner diagnostics separately so that an observation about the scanner cannot change the identity of the grammar claim. The diagnostics include a same-events flow control and two explicit-boundary controls. The controller conservatively tracks all checked-in L4YAML Lean source files at enrollment. Re-enroll if new independent build inputs need watching. The gate builds the declared targets on each replay.

## Independent use

Time the first adoption and one later revision. Record the native-only command, the MathGraph result, hands-on minutes, and whether someone had to reconstruct the expectation or locate its previous witness. Count a tie if the same work was required. The scripted transport run measures feedback delivery. A maintainer choosing the claim and using it later supplies separate evidence of adoption and practical benefit.

[Upstream question](https://github.com/nasa-jpl/L4YAML/pull/403) · [MathGraph controller](https://github.com/metalogiclabs/mathgraph/tree/e1e6d302491e9925394baea70d946466cc572220)

## Carry the reviewed evidence to a different branch

The fork's expectation remains that no whole-input annotated trace exists for this input. Upstream may make a different choice. Switching branches can remove the pilot checker while leaving the enrollment and editor callback on disk. The explicit gate then reports UNKNOWN.

Keep a separate local copy of this pilot branch. From the already enrolled checkout, run the following with the state path printed by the original adoption and the path to that separate copy.

```sh
python3 "$PILOT_COPY/.mathgraph/pilots/document-boundary/branch-transfer/restore_evidence.py" \
  --source "$PILOT_COPY" --state "$ADOPTION_STATE"
```

The command reads the five reviewed files from the original pilot commit, compares each one with the saved enrollment, creates any missing files and runs the gate. It preserves existing modifications and reports UNKNOWN if one differs. Running it again on the same checkout rechecks the claim. The adoption and manifest must still exist. On the selected real PR #403 revision, FAIL means that Lean proved a trace exists under the upstream grammar. On the clean integration with the candidate repair, PASS means that Lean proved the trace is absent. Neither operation changes upstream grammar files.
