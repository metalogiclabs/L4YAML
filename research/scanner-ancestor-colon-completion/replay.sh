#!/usr/bin/env bash
set -Eeuo pipefail
root=$(git rev-parse --show-toplevel)
cd "$root"
export LEAN_NUM_THREADS=1
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge
lake env lean --run research/scanner-ancestor-colon-completion/AncestorColonControl.lean
lake env lean -j1 -DElab.async=false -o research/scanner-ancestor-colon-completion/ActualColonLanding.olean research/scanner-ancestor-colon-completion/ActualColonLanding.lean
# ActualColonReturn additionally needs the exact qualified base's private
# modules on LEAN_PATH. Run the frozen base replay before checking that file.
