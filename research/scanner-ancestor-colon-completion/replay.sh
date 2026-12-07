#!/usr/bin/env bash
set -Eeuo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
private=${1:?Pass the colon-separated paths of exact base private proof modules}
export LEAN_NUM_THREADS=1
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge
base=$(lake env printenv LEAN_PATH)
run=$(mktemp -d /tmp/ancestor-colon-check.XXXXXX)
record=research/scanner-ancestor-colon-completion
LEAN_PATH="$base" lean --run "$record/AncestorColonControl.lean" > "$run/control.log" 2>&1
LEAN_PATH="$base" lean -j1 -DElab.async=false -o "$run/ActualColonLanding.olean" "$record/ActualColonLanding.lean" > "$run/landing.log" 2>&1
LEAN_PATH="$base:$private:$run" lean -j1 -DElab.async=false -o "$run/ActualColonReturn.olean" "$record/ActualColonReturn.lean" > "$run/return.log" 2>&1
if rg -n 'error[:(]|sorryAx|declaration uses .sorry' "$run/"*.log; then exit 1; else test "$?" -eq 1; fi
printf 'Local two-lemma check passed; universal/integrated qualification not claimed. Evidence: %s\n' "$run"
