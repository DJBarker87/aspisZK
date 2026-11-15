#!/bin/bash
# V2G review: the SBF builds of the round (568e34ed9c3) and of its base (093bd37aef4), one after the other, in one slot.
set -u
B=$(cd $(dirname $0) && pwd)
rc=0
for C in 568e34ed9c3 093bd37aef4; do bash $B/v2g_sbf.sh $C || rc=$?; done
exit $rc
