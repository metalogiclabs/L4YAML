#!/usr/bin/env bash
set -Eeuo pipefail
run=46767223040
harness=a647874a809838452dbba873871635d0a0a6c807
owner=4072317fa10579453b417fd2ac81663458d496bd
fork=metalogiclabs/L4YAML
upstream=nasa-jpl/L4YAML
declare -A heads=(
  [370]=fix/dump-expanded-tags [371]=fix/axiom-admission
  [302]=fix/core-schema-spec-correspondence [361]=fix/tag-directive-uniqueness
  [384]=fix/content-slot-state-domain [392]=fix/value-park-ownership
)
git show "$harness:Research/Item546/sources.tsv" > "$RUNNER_TEMP/sources.tsv"
test "$(wc -l < "$RUNNER_TEMP/sources.tsv")" -eq 6
mkdir -p "$RUNNER_TEMP/resolved"
echo 'PR | Result | Source | Artifact' >> "$GITHUB_STEP_SUMMARY"
echo '--- | --- | --- | ---' >> "$GITHUB_STEP_SUMMARY"
failures=0
while :; do
  gh api "repos/$fork/actions/runs/$run/jobs?per_page=50" > "$RUNNER_TEMP/jobs.json"
  while read -r pr old inittree; do
    if [ -e "$RUNNER_TEMP/resolved/$pr" ]; then continue; fi
    status=$(jq -er --arg n "qualify ($pr)" '.jobs[] | select(.name==$n) | .status' "$RUNNER_TEMP/jobs.json")
    if [ "$status" != completed ]; then continue; fi
    conclusion=$(jq -er --arg n "qualify ($pr)" '.jobs[] | select(.name==$n) | .conclusion' "$RUNNER_TEMP/jobs.json")
    if [ "$conclusion" != success ]; then
      echo "$pr | Qualification $conclusion | |" >> "$GITHUB_STEP_SUMMARY"
      touch "$RUNNER_TEMP/resolved/$pr"; failures=1; continue
    fi
    job=$(jq -er --arg n "qualify ($pr)" '.jobs[] | select(.name==$n) | .id' "$RUNNER_TEMP/jobs.json")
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
    bash Research/Item546/verify-qualified.sh "$tmp/row.tsv"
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
    touch "$RUNNER_TEMP/resolved/$pr"
    echo "PUBLISHED PR=$pr SOURCE=$source TREE=$tree ARTIFACT=$artifact"
    echo "[#$pr](https://github.com/$upstream/pull/$pr) | Published | [${source:0:8}](https://github.com/$fork/commit/$source) | [$artifact](https://github.com/$fork/actions/runs/$run/artifacts/$artifact)" >> "$GITHUB_STEP_SUMMARY"
  done < "$RUNNER_TEMP/sources.tsv"
  if [ "$(find "$RUNNER_TEMP/resolved" -type f | wc -l)" = 6 ]; then break; fi
  sleep 55
done
exit "$failures"
