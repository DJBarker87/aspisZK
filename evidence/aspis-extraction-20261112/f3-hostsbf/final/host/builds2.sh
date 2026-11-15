#!/bin/bash
# Status: target not yet established
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3f
mkdir -p "$F/logs"
job() { a=$1; shift; FV_CAP_G=4 bash "$W/fv_slot.sh" "$a" 2400 "$@" > "$F/logs/$a.log" 2>&1; }
cleanup() { rm -rf "$F/target"; du -sh "$F"; }
P=r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit
job F3F-vdep-2 bash "$F/bin/f3_build_sbf.sh" F3F-vdep-2 src aspis
cleanup
job F3F-vins-1 bash "$F/bin/f3_build_sbf.sh" F3F-vins-1 src aspis,f3-digest-log
cleanup
job F3F-pdep-1 bash "$F/bin/f3_build_pool_sbf.sh" F3F-pdep-1 src "$P"
cleanup
job F3F-pins-1 bash "$F/bin/f3_build_pool_sbf.sh" F3F-pins-1 src "$P,f3-tree-log"
cleanup
job F3F-vhost-1 bash "$F/bin/f3_build_host.sh" F3F-vhost-1 src
cleanup
job F3F-phost-1 bash "$F/bin/f3_build_pool_host.sh" F3F-phost-1 src
cleanup
job F3F-tools-1 bash "$F/bin/f3_build_tools2.sh" F3F-tools-1 src f3_sbf
job F3F-ptools-1 bash "$F/bin/f3_build_tools2.sh" F3F-ptools-1 src f3_pool_sbf
cleanup
echo complete > "$F/builds.done.new"; mv "$F/builds.done.new" "$F/builds.done"
