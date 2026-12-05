#!/usr/bin/env bash
set -euo pipefail
mkdir -p qualification
lean --version | tee qualification/toolchain.txt
git rev-parse HEAD | tee qualification/head.txt
lake build > qualification/default-build.log 2>&1
mkdir -p .lake/build/lib/lean/Research/FlowBlock
for module in ProofPacket TraceKeyLift RetainedClose FrozenFlow OpenOrigin Producer ProducerTests MappingContinuation SavedFlowKey LocalKeySpan FlowToColon RootProducer EndToEndWitness UnifiedWitness; do
  lake env lean -j1 "Research/FlowBlock/$module.lean" -o ".lake/build/lib/lean/Research/FlowBlock/$module.olean" > "qualification/$module.log" 2>&1
  if rg -n 'sorryAx|error:' "qualification/$module.log"; then exit 1; fi
done
lake env lean -j1 Research/FlowBlock/Audit.lean > qualification/axiom-replay.log 2>&1
lake run check-theorem-keyword > qualification/theorem-keyword.log 2>&1
lake run check-import-closure > qualification/import-closure.log 2>&1
lake run check-serialization-proofs > qualification/serialization-proofs.log 2>&1
lake run check-gate-vocab > qualification/gate-vocab.log 2>&1
lake run check-closure-log > qualification/closure-log.log 2>&1
lake run check-doc-graphs > qualification/doc-graphs.log 2>&1
lake exe collect-stats qualification/stats.json > qualification/collect-stats.log 2>&1
lake run check-hygiene -- qualification/stats.json > qualification/proof-hygiene.log 2>&1
lake run dead-census -- --check > qualification/dead-census.log 2>&1
lake run census-dashboard -- --check > qualification/census-dashboard.log 2>&1
git diff --exit-code
sha256sum Research/FlowBlock/*.lean > qualification/source-sha256.txt
printf 'PASS\n' > qualification/result.txt
