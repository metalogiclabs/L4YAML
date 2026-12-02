#!/usr/bin/env bash
set -Eeuo pipefail
run="$GITHUB_RUN_ID"
harness="$GITHUB_SHA"
owner=86170c44be95bd8163c19dc4ba259a1115c1d68a
fork=metalogiclabs/L4YAML
upstream=nasa-jpl/L4YAML
declare -A heads=(
  [370]=fix/dump-expanded-tags [371]=fix/axiom-admission
  [302]=fix/core-schema-spec-correspondence [361]=fix/tag-directive-uniqueness
  [384]=fix/content-slot-state-domain [392]=fix/value-park-ownership
)
git show "$harness:Research/Item547/sources.tsv" > "$RUNNER_TEMP/sources.tsv"
test "$(wc -l < "$RUNNER_TEMP/sources.tsv")" -eq 6
pr="$PR"
read -r old inittree < <(awk -v pr="$pr" '$1==pr {print $2,$3}' "$RUNNER_TEMP/sources.tsv")
[[ "$old" =~ ^[a-f0-9]{40}$ && "$inittree" =~ ^[a-f0-9]{40}$ ]]
job_name="item 547 ($pr) / qualify ($pr)"
gh api "repos/$fork/actions/runs/$run/jobs?per_page=100" > "$RUNNER_TEMP/jobs.json"
job=$(jq -er --arg n "$job_name" '[.jobs[] | select(.name==$n and .conclusion=="success")] | select(length==1) | .[0].id' "$RUNNER_TEMP/jobs.json")
gh api "repos/$fork/actions/runs/$run/artifacts?per_page=50" > "$RUNNER_TEMP/artifacts.json"
row=$(jq -er --arg n "pr-$pr-refresh-evidence" '[.artifacts[] | select(.name==$n and .expired==false)] | select(length==1) | .[0] | [.id,.digest]|@tsv' "$RUNNER_TEMP/artifacts.json")
read -r artifact tagged <<< "$row"
digest=${tagged#sha256:}
[[ "$digest" =~ ^[a-f0-9]{64}$ ]]
tmp="$RUNNER_TEMP/qualified-$pr"
mkdir -p "$tmp"
gh api "repos/$fork/actions/artifacts/$artifact/zip" > "$tmp/evidence.zip"
echo "$digest  $tmp/evidence.zip" | sha256sum -c -
mapfile -t qualified < <(unzip -p "$tmp/evidence.zip" qualified-source.txt)
test "${#qualified[@]}" = 2
source=${qualified[0]}; tree=${qualified[1]}
[[ "$source" =~ ^[a-f0-9]{40}$ && "$tree" =~ ^[a-f0-9]{40}$ ]]
printf '%s %s %s %s %s %s %s %s\n' "$pr" "$job" "$artifact" "$digest" "$old" "$inittree" "$source" "$tree" > "$tmp/row.tsv"
bash Research/Item547/verify-qualified.sh "$tmp/row.tsv"
upstream_owner=$(gh api "repos/$upstream/git/ref/heads/fix-a-grammar-completeness" --jq '.object.sha')
test "$upstream_owner" = "$owner"
branch=${heads[$pr]}
gh api "repos/$upstream/pulls/$pr" > "$tmp/pr.json"
jq -e --arg repo "$fork" --arg branch "$branch" --arg old "$old" --arg source "$source" '.state=="open" and .base.ref=="fix-a-grammar-completeness" and .head.repo.full_name==$repo and .head.ref==$branch and (.head.sha==$old or .head.sha==$source)' "$tmp/pr.json" >/dev/null
remote=$(git ls-remote --exit-code --heads origin "refs/heads/$branch" | cut -f1)
if [ "$remote" = "$old" ]; then
  git merge-base --is-ancestor "$old" "$source"
  git push --force-with-lease="refs/heads/$branch:$old" origin "$source:refs/heads/$branch"
else
  test "$remote" = "$source"
fi
test "$(git ls-remote --exit-code --heads origin "refs/heads/$branch" | cut -f1)" = "$source"
echo "PUBLISHED PR=$pr SOURCE=$source TREE=$tree ARTIFACT=$artifact"
echo "[PR #$pr](https://github.com/$upstream/pull/$pr) published at $source from artifact $artifact." >> "$GITHUB_STEP_SUMMARY"
