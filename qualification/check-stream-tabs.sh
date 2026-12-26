#!/usr/bin/env bash
# Compile the pinned owner proofs with the stream branch's unchanged scanner.
# Only the overlapping module and namespace names differ.
set -euo pipefail
owner=719e13784d64028323d78dc8daf2f12e31b60090
test "$(git rev-parse "$owner^{tree}")" = a8c72e4b3e367a0bf91a0eef9505e13af339c4e9
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
export LEAN_PATH="$(lake env printenv LEAN_PATH):$(realpath qualification):$stage"
rename_layout() {
  sed -E 's/GrammarLayout(ScheduleNative|Schedule|KeyProgram|Entry|BodyRun|StreamPlan|StreamRun)\b/OwnerLayout\1/g'
}
check_module() {
  local name="$1"
  lean --root="$stage" -DautoImplicit=false -o "$stage/$name.olean" "$stage/$name.lean" 2>&1 | tee "$name.log"
  if grep -E 'sorryAx|declaration uses .sorry.' "$name.log"; then exit 1; fi
}
for module in GrammarPropertyLexical GrammarRenewalProperty GrammarScalarHeader GrammarRenewalScalarHeader HashBoundarySource GrammarHashReady GrammarHashReceipts GrammarEntryOrigin GrammarLayoutSchedule GrammarLayoutScheduleNative GrammarEntryTab GrammarLayoutKeyProgram GrammarLayoutEntry GrammarLayoutBodyRun GrammarLayoutStreamPlan GrammarLayoutStreamRun BlockScalarSourceAccept GrammarRenewalScalarAccept GrammarQuoteFloor QuotedSentinel QuotedFloorWalk QuotedTabFold QuotedTabWalk GrammarLayoutQuoteFloor GrammarLayoutPlainFloor ScalarTabContent; do
  name=$(echo "$module" | rename_layout)
  git show "$owner:qualification/$module.lean" | rename_layout > "$stage/$name.lean"
  check_module "$name"
done
cp qualification/StreamTabSites.lean "$stage/"
check_module StreamTabSites
grep -F "StreamTabSites.exact_remaining' depends on axioms" StreamTabSites.log
