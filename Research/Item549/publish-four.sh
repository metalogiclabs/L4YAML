#!/usr/bin/env bash
set -Eeuo pipefail
fork=metalogiclabs/L4YAML
upstream=nasa-jpl/L4YAML
owner=881d6dc5ebc4808bcd22f735f9cdbe0feab40be9
pr="$PR"
read -r row run harness job artifact digest old init inittree source tree branch < <(awk -v pr="$pr" '$1==pr {print}' Research/Item549/publish-four.tsv)
test "$row" = "$pr"
test "$(gh api "repos/$fork/actions/runs/$run" --jq '.head_sha')" = "$harness"
test "$(gh api "repos/$fork/actions/jobs/$job" --jq '[.run_id,.name,.conclusion]|@tsv')" = "$(printf '%s\tqualify (%s)\tsuccess' "$run" "$pr")"
test "$(gh api "repos/$fork/actions/artifacts/$artifact" --jq '[.workflow_run.id,.name,.digest,.expired]|@tsv')" = "$(printf '%s\tpr-%s-refresh-evidence\tsha256:%s\tfalse' "$run" "$pr" "$digest")"
tmp="$RUNNER_TEMP/qualified-$pr"
mkdir -p "$tmp"
gh api "repos/$fork/actions/artifacts/$artifact/zip" > "$tmp/evidence.zip"
echo "$digest  $tmp/evidence.zip" | sha256sum -c -
unzip -tq "$tmp/evidence.zip"
for f in qualified.bundle source.txt qualified-source.txt final-snapshot.patch qualified.sha256; do unzip -p "$tmp/evidence.zip" "$f" > "$tmp/$f"; done
test "$(cat "$tmp/qualified-source.txt")" = "$(printf '%s\n%s' "$source" "$tree")"
test "$(cat "$tmp/source.txt")" = "$(printf 'OLD=%s\nINITIAL_SOURCE=%s\nINITIAL_TREE=%s\nOWNER=%s' "$old" "$init" "$inittree" "$owner")"
(cd "$tmp"; sed 's#../results/##' qualified.sha256 | sha256sum -c -)
git fetch --no-tags https://github.com/nasa-jpl/L4YAML.git "$owner"
test "$(git rev-parse FETCH_HEAD)" = "$owner"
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
test "$(gh api "repos/$upstream/git/ref/heads/fix-a-grammar-completeness" --jq '.object.sha')" = "$owner"
gh api "repos/$upstream/pulls/$pr" > "$tmp/pr.json"
jq -e --arg repo "$fork" --arg branch "$branch" --arg old "$old" --arg source "$source" '.state=="open" and .base.ref=="fix-a-grammar-completeness" and .head.repo.full_name==$repo and .head.ref==$branch and (.head.sha==$old or .head.sha==$source)' "$tmp/pr.json" >/dev/null
remote=$(git ls-remote --exit-code --heads origin "refs/heads/$branch" | cut -f1)
if [ "$remote" = "$old" ]; then
  # The expected old head is a checked ancestor. The explicit lease rejects
  # any intervening writer; it cannot authorize a non-fast-forward update.
  git merge-base --is-ancestor "$old" "$source"
  git push --force-with-lease="refs/heads/$branch:$old" origin "$source:refs/heads/$branch"
else
  test "$remote" = "$source"
fi
test "$(git ls-remote --exit-code --heads origin "refs/heads/$branch" | cut -f1)" = "$source"
echo "PUBLISHED PR=$pr SOURCE=$source TREE=$tree ARTIFACT=$artifact"
