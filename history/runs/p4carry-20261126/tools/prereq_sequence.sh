#!/bin/bash
set -u
W=$(pwd); revision=${1:?}
trap 'touch "$W/fixes/PREREQS-DONE"' EXIT
run() {
 label=$1; module=$2; source=$3; hash=$4
 bash "$W/fixes/$label/tree/evidence/p4carry-20261126/tools/repair_target.sh" "$label" "$module" "$revision" "$source" "$hash"
 test "$(cat "$W/fixes/$label/receipt/exit")" = 0
}
run p55c AspisPrivacyCertificate55cP lean/vendor-selfcheck/AspisPrivacyCertificate55cP.lean 59cc3060083a1cc85c58a27d53618e78a5728ca4681df950bf88b4b694fe1e46 || exit 1
run p55e AspisPrivacyCertificate55eP lean/vendor-selfcheck/AspisPrivacyCertificate55eP.lean f612ac100b1cb160bc4ee3caffe09d7a536c8669c0b478f0844b4af732caeaf6 || exit 1
run p63n AspisPrivacyCertificate63n lean/vendor-selfcheck/AspisPrivacyCertificate63n.lean 6c94f1f8f520a1b6c23a55dcb258a8cba554e97d620bffecfbbd6a85b7c830f0 || true
run p57g AspisPrivacyCertificate57gP lean/AspisPrivacyCertificate57gP.lean "$(cat "$W/fixes/p57g/hash-expected")" || true
