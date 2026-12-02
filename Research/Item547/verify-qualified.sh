#!/usr/bin/env bash
# Run from a fetch-depth: 0 checkout of the fork. Receipt rows are populated
# from the successful jobs and the provider's artifact metadata.
set -Eeuo pipefail
owner=86170c44be95bd8163c19dc4ba259a1115c1d68a
run="$GITHUB_RUN_ID"
harness="$GITHUB_SHA"
project=metalogiclabs/L4YAML
test "$(gh api "repos/$project/actions/runs/$run" --jq '.head_sha')" = "$harness"
git fetch --no-tags https://github.com/nasa-jpl/L4YAML.git "$owner"
test "$(git rev-parse FETCH_HEAD)" = "$owner"
while read -r pr job artifact digest old inittree source tree; do
  test "$(gh api "repos/$project/actions/jobs/$job" --jq '[.run_id,.name,.conclusion]|@tsv')" = "$(printf '%s\titem 547 (%s) / qualify (%s)\tsuccess' "$run" "$pr" "$pr")"
  test "$(gh api "repos/$project/actions/artifacts/$artifact" --jq '[.workflow_run.id,.name,.digest,.expired]|@tsv')" = "$(printf '%s\tpr-%s-refresh-evidence\tsha256:%s\tfalse' "$run" "$pr" "$digest")"
  tmp="$RUNNER_TEMP/qualified-$pr"
  test -s "$tmp/evidence.zip"
  echo "$digest  $tmp/evidence.zip" | sha256sum -c -
  unzip -tq "$tmp/evidence.zip"
  for f in qualified.bundle source.txt qualified-source.txt final-snapshot.patch; do unzip -p "$tmp/evidence.zip" "$f" > "$tmp/$f"; done
  readarray -t reproduced < "$tmp/qualified-source.txt"
  test "${reproduced[0]}" = "$source"; test "${reproduced[1]}" = "$tree"
  init=$(sed -n 's/^INITIAL_SOURCE=//p' "$tmp/source.txt")
  git fetch --no-tags origin "$old"
  git bundle verify "$tmp/qualified.bundle"
  git fetch --no-tags "$tmp/qualified.bundle" HEAD
  test "$(git rev-parse FETCH_HEAD)" = "$source"
  test "$(git rev-parse "$source^{tree}")" = "$tree"
  test "$(git rev-parse "$init^{tree}")" = "$inittree"
  test "$(git show -s --format=%P "$init")" = "$old $owner"
  if [ "$source" != "$init" ]; then test "$(git show -s --format=%P "$source")" = "$init"; fi
  (
    export GIT_INDEX_FILE="$tmp/verified.index"
    git read-tree "$init"
    if [ -s "$tmp/final-snapshot.patch" ]; then git apply --cached "$tmp/final-snapshot.patch"; fi
    test "$(git write-tree)" = "$tree"
  )
  git diff --exit-code "$init" "$source" -- . ':!Tests/Guards/Proofs/DeadDeclarationCensus.lean' ':!Tests/Guards/Proofs/DispatchPrice.lean' ':!Tests/Guards/Proofs/ProducerDerivation.lean'
  for pair in 'DeadDeclarationCensus population' 'DispatchPrice stepHolders' 'ProducerDerivation corrHyp'; do
    read -r module field <<< "$pair"
    file="Tests/Guards/Proofs/$module.lean"
    for side in "$init" "$source"; do
      git show "$side:$file" > "$tmp/$side.lean"
      test "$(grep -c "^  \"$field=" "$tmp/$side.lean")" = 1
      FIELD="$field" perl -pe 'if (/^  "\Q$ENV{FIELD}\E=/) { s{^  "([^"]*)"}{my $s=$1; $s=~s/\d+/#/g; qq{  "$s"}}e }' "$tmp/$side.lean" > "$tmp/$side.normalized"
    done
    cmp "$tmp/$init.normalized" "$tmp/$source.normalized"
  done
  git diff --exit-code "$old" "$source" -- Tests/Guards/Proofs/DeadDeclarationRoster.lean
  git merge-base --is-ancestor "$owner" "$source"
  git merge-base --is-ancestor "$old" "$source"
  git push origin "$source:refs/heads/test/item547-qualified-$pr"
  printf 'QUALIFIED_SOURCE %s %s %s\n' "$pr" "$source" "$tree"
done < "$1"
