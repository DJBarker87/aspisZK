#!/bin/bash
# Status: target not yet established
set -eu
W=/home/dombarker/project-offloads/future-version-20261111; F=$W/f3f
job() { a=$1; shift; FV_CAP_G=4 bash "$W/fv_slot.sh" "$a" 2400 "$@" > "$F/logs/$a.log" 2>&1; }
job F3F-vaspis-dep-1 bash "$F/bin/f3_build_sbf_aspis.sh" F3F-vaspis-dep-1 src aspis
rm -rf "$F/aspis-target"
job F3F-vaspis-ins-1 bash "$F/bin/f3_build_sbf_aspis.sh" F3F-vaspis-ins-1 src aspis,f3-digest-log
rm -rf "$F/aspis-target"
job F3F-vaspis-host-1 bash "$F/bin/f3_build_host_aspis.sh" F3F-vaspis-host-1 src
rm -rf "$F/aspis-target"
echo complete > "$F/additional.done.new"; mv "$F/additional.done.new" "$F/additional.done"
