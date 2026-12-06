#!/usr/bin/env bash
set -Eeuo pipefail
rewind_record=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
git diff --exit-code 488b334a67c0737c86e72f0b011035efbcd6a42e -- L4YAML lean-toolchain lake-manifest.json lakefile.lean
lake build L4YAML.Proofs.Serialization.TraceOf.StreamBridge
(cd "$rewind_record" && sha256sum -c SHA256SUMS)
rewind_run=$(mktemp -d /tmp/l4yaml-key-rewind.XXXXXX)
tar -xJf "$rewind_record/evidence.tar.xz" -C "$rewind_run"
(cd "$rewind_run" && sha256sum -c MANIFEST.sha256)
cp "$rewind_record"/*.lean "$rewind_run/"
rewind_base_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$rewind_base_path:$rewind_run"
(
  cd "$rewind_run"
  lean -o R2Register.olean R2Register.lean > register.log 2>&1
  lean -o R2Retained.olean R2Retained.lean > prefix.log 2>&1
  lean -o QuestionSwitch.olean QuestionSwitch.lean > proof.log 2>&1
  lean QuestionSwitchAxioms.lean > axioms.log 2>&1
  lean --run QuestionSwitchAdversarial.lean > adversarial.log 2>&1
  lean -o QuestionSwitchFixture.olean QuestionSwitchFixture.lean > fixture.log 2>&1
  lean -o MapSibling.olean MapSibling.lean > map-proof.log 2>&1
  lean MapSiblingAxioms.lean > map-axioms.log 2>&1
  lean --run MapSiblingAdversarial.lean > map-adversarial.log 2>&1
  lean MapSiblingFixture.lean > map-fixture.log 2>&1
  lean -o TracePrefix.olean TracePrefix.lean > trace-proof.log 2>&1
  lean TracePrefixAxioms.lean > trace-axioms.log 2>&1
  lean --run TracePrefixAdversarial.lean > trace-adversarial.log 2>&1
  lean -o TracePrefixFixture.olean TracePrefixFixture.lean > trace-fixture.log 2>&1
  lean -o RunReceipt.olean RunReceipt.lean > receipt-proof.log 2>&1
  lean RunReceiptAxioms.lean > receipt-axioms.log 2>&1
  lean -o RunReceiptAdversarial.olean RunReceiptAdversarial.lean > receipt-adversarial-build.log 2>&1
  lean --run RunReceiptAdversarial.lean > receipt-adversarial.log 2>&1
  lean RunReceiptRefusalFixture.lean > receipt-refusal-fixture.log 2>&1
  lean -o TracePrefixRuntimeFixture.olean TracePrefixRuntimeFixture.lean > trace-runtime-fixture.log 2>&1
  lean -o MapQuestionFrame.olean MapQuestionFrame.lean > question-frame-proof.log 2>&1
  lean MapQuestionFrameFixture.lean > question-frame-fixture.log 2>&1
  lean -o FrozenMapHistory.olean FrozenMapHistory.lean > frozen-history-proof.log 2>&1
  lean FrozenMapHistoryAxioms.lean > frozen-history-axioms.log 2>&1
  lean FrozenMapHistoryFixture.lean > frozen-history-fixture.log 2>&1
  lean -o OwnerSource.olean OwnerSource.lean > owner-source-proof.log 2>&1
  lean OwnerSourceFixture.lean > owner-source-fixture.log 2>&1
  lean -o OwnerMapPrefix.olean OwnerMapPrefix.lean > owner-map-proof.log 2>&1
  lean OwnerMapPrefixAxioms.lean > owner-map-axioms.log 2>&1
  lean -o OwnerMapPrefixFixture.olean OwnerMapPrefixFixture.lean > owner-map-fixture.log 2>&1
  lean -o OwnerRowGeometry.olean OwnerRowGeometry.lean > owner-row-proof.log 2>&1
  lean OwnerRowGeometryAxioms.lean > owner-row-axioms.log 2>&1
  lean -o OwnerRowGeometryFixture.olean OwnerRowGeometryFixture.lean > owner-row-fixture.log 2>&1
  lean -o OwnerContinuation.olean OwnerContinuation.lean > owner-continuation-proof.log 2>&1
  lean OwnerContinuationAxioms.lean > owner-continuation-axioms.log 2>&1
  lean OwnerContinuationFixture.lean > owner-continuation-fixture.log 2>&1
  lean --run OwnerRoleControl.lean > owner-role-control.log 2>&1
  lean -o IndentlessSequenceSource.olean IndentlessSequenceSource.lean > indentless-source-proof.log 2>&1
  lean IndentlessSequenceSourceAxioms.lean > indentless-source-axioms.log 2>&1
  lean IndentlessSequenceSourceFixture.lean > indentless-source-fixture.log 2>&1
  lean --run IndentlessReturnControl.lean > indentless-return-control.log 2>&1
  lean -o SequenceMapPrefix.olean SequenceMapPrefix.lean > sequence-map-proof.log 2>&1
  lean SequenceMapPrefixAxioms.lean > sequence-map-axioms.log 2>&1
  lean -o BareSequenceQuestionFixture.olean BareSequenceQuestionFixture.lean > sequence-bare-fixture.log 2>&1
  lean IndentlessReturnQuestionFixture.lean > indentless-return-fixture.log 2>&1
  lean -o QuestionAncestorTransport.olean QuestionAncestorTransport.lean > question-ancestor-proof.log 2>&1
  lean QuestionAncestorTransportAxioms.lean > question-ancestor-axioms.log 2>&1
  lean -o SequenceTracePrefix.olean SequenceTracePrefix.lean > sequence-trace-proof.log 2>&1
  lean SequenceTracePrefixAxioms.lean > sequence-trace-axioms.log 2>&1
  lean -o SequenceTraceRuntimeFixture.olean SequenceTraceRuntimeFixture.lean > sequence-trace-runtime-fixture.log 2>&1
  lean -o MapSource.olean MapSource.lean > map-source-proof.log 2>&1
  lean MapSourceAxioms.lean > map-source-axioms.log 2>&1
  lean --run QuestionReplacementControl.lean > question-replacement-control.log 2>&1
  lean -o QuestionReplacementFixture.olean QuestionReplacementFixture.lean > question-replacement-fixture.log 2>&1
  lean -o FrozenMapSource.olean FrozenMapSource.lean > frozen-map-source-proof.log 2>&1
  lean FrozenMapSourceAxioms.lean > frozen-map-source-axioms.log 2>&1
  lean FrozenMapSourceFixture.lean > frozen-map-source-fixture.log 2>&1
  lean -o PreprocessRows.olean PreprocessRows.lean > preprocess-rows-proof.log 2>&1
  lean -o MappingSources.olean MappingSources.lean > mapping-sources-proof.log 2>&1
  lean MappingSourcesAxioms.lean > mapping-sources-axioms.log 2>&1
  lean MappingSourcesFixture.lean > mapping-sources-fixture.log 2>&1
  lean -o QuestionMappingSources.olean QuestionMappingSources.lean > question-mapping-sources-proof.log 2>&1
  lean QuestionMappingSourcesAxioms.lean > question-mapping-sources-axioms.log 2>&1
  lean -o QuestionMappingSourcesFixture.olean QuestionMappingSourcesFixture.lean > question-mapping-sources-fixture.log 2>&1
  lean QuestionMappingSourcesPaymentFixture.lean > question-mapping-sources-payment-fixture.log 2>&1
  lean -o RootQuestionMappingSources.olean RootQuestionMappingSources.lean > root-question-mapping-sources-proof.log 2>&1
  lean RootQuestionMappingSourcesAxioms.lean > root-question-mapping-sources-axioms.log 2>&1
  lean -o RootQuestionMappingSourcesFixture.olean RootQuestionMappingSourcesFixture.lean > root-question-mapping-sources-fixture.log 2>&1
  lean -o NoPendingRootSources.olean NoPendingRootSources.lean > no-pending-root-sources-proof.log 2>&1
  lean NoPendingRootSourcesAxioms.lean > no-pending-root-sources-axioms.log 2>&1
  lean -o NoPendingRootSourcesFixture.olean NoPendingRootSourcesFixture.lean > no-pending-root-sources-fixture.log 2>&1
  lean QuestionDispatchRouteControl.lean > question-dispatch-route-control.log 2>&1
  lean -o QuestionDispatchRoute.olean QuestionDispatchRoute.lean > question-dispatch-route-proof.log 2>&1
  lean QuestionDispatchRouteAxioms.lean > question-dispatch-route-axioms.log 2>&1
  lean QuestionDispatchRouteFixture.lean > question-dispatch-route-fixture.log 2>&1
  lean -o FrozenRootQuestionControl.olean FrozenRootQuestionControl.lean > frozen-root-question-control.log 2>&1
  lean -o FrozenRootQuestion.olean FrozenRootQuestion.lean > frozen-root-question-proof.log 2>&1
  lean FrozenRootQuestionAxioms.lean > frozen-root-question-axioms.log 2>&1
  lean -o FrozenRootQuestionFixture.olean FrozenRootQuestionFixture.lean > frozen-root-question-fixture.log 2>&1
  lean RightOpeningControl.lean > right-opening-control.log 2>&1
  lean -o RightOpeningMetadata.olean RightOpeningMetadata.lean > right-opening-metadata-proof.log 2>&1
  lean RightOpeningMetadataAxioms.lean > right-opening-metadata-axioms.log 2>&1
  lean -o RightOpeningMetadataFixture.olean RightOpeningMetadataFixture.lean > right-opening-metadata-fixture.log 2>&1
  lean -o FlowCloseRuntimeControl.olean FlowCloseRuntimeControl.lean > flow-close-runtime-control.log 2>&1
  lean -o AlignedFlow.olean AlignedFlow.lean > aligned-flow-proof.log 2>&1
  lean AlignedFlowAxioms.lean > aligned-flow-axioms.log 2>&1
  lean -o AlignedFlowFixture.olean AlignedFlowFixture.lean > aligned-flow-fixture.log 2>&1
  lean -o AlignedFlowOpeningFixture.olean AlignedFlowOpeningFixture.lean > aligned-flow-opening-fixture.log 2>&1
  lean FlowSurfaceControl.lean > flow-surface-control.log 2>&1
  lean -o FlowSurfaceProjection.olean FlowSurfaceProjection.lean > flow-surface-projection-proof.log 2>&1
  lean FlowSurfaceProjectionAxioms.lean > flow-surface-projection-axioms.log 2>&1
  lean -o FlowKeyFromClose.olean FlowKeyFromClose.lean > flow-key-from-close-proof.log 2>&1
  lean FlowKeyFromCloseAxioms.lean > flow-key-from-close-axioms.log 2>&1
  lean -o FlowKeyFromCloseFixture.olean FlowKeyFromCloseFixture.lean > flow-key-from-close-fixture.log 2>&1
  lean FlowKeyBoundary.lean > flow-key-boundary.log 2>&1
  lean FlowAncestorControl.lean > flow-ancestor-control.log 2>&1
  if rg -q 'sorryAx|error:' proof.log axioms.log fixture.log map-proof.log map-axioms.log map-fixture.log trace-proof.log trace-axioms.log trace-fixture.log receipt-proof.log receipt-axioms.log receipt-refusal-fixture.log trace-runtime-fixture.log; then exit 1; fi
  if rg -q 'sorryAx|error:' question-frame-proof.log question-frame-fixture.log frozen-history-proof.log frozen-history-axioms.log frozen-history-fixture.log; then exit 1; fi
  if rg -q 'sorryAx|error:' owner-source-proof.log owner-source-fixture.log owner-map-proof.log owner-map-axioms.log owner-map-fixture.log owner-row-proof.log owner-row-axioms.log owner-row-fixture.log owner-continuation-proof.log owner-continuation-axioms.log owner-continuation-fixture.log; then exit 1; fi
  if rg -q 'sorryAx|error[:(]|declaration uses .sorry' indentless-source-*.log indentless-return-*.log sequence-map-*.log sequence-bare-fixture.log question-ancestor-*.log sequence-trace-*.log map-source-*.log question-replacement-*.log frozen-map-source-*.log; then exit 1; fi
  if rg -q 'sorryAx|error[:(]|declaration uses .sorry' preprocess-rows-proof.log mapping-sources-*.log; then exit 1; fi
  if rg -q 'sorryAx|error[:(]|declaration uses .sorry' question-mapping-sources-*.log; then exit 1; fi
  if rg -q 'sorryAx|error[:(]|declaration uses .sorry' root-question-mapping-sources-*.log; then exit 1; fi
  if rg -q 'sorryAx|error[:(]|declaration uses .sorry' no-pending-root-sources-*.log question-dispatch-route-*.log; then exit 1; fi
  if rg -q 'sorryAx|error[:(]|declaration uses .sorry' frozen-root-question-*.log right-opening-*.log; then exit 1; fi
  if rg -q 'sorryAx|error[:(]|declaration uses .sorry' flow-close-runtime-control.log aligned-flow-*.log flow-surface-*.log flow-key-*.log flow-ancestor-control.log; then exit 1; fi
)
printf 'Targeted replay passed; logs: %s\n' "$rewind_run"
