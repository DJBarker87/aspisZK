#!/usr/bin/env bash
# tm.sh start|end LABEL : append a wall-clock stamp (epoch seconds, UTC time) to logs/timing.tsv
source "$(dirname "$0")/env.sh"
printf '%s\t%s\t%s\t%s\n' "$1" "$2" "$(date +%s.%N)" "$(date -u +%T)" >> "$W/logs/timing.tsv"
