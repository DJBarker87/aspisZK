#!/usr/bin/env bash
set -euo pipefail
mod=${1:?module}
read -r name blocks sha < <(awk -v want="$mod" '$1==want' chunks.tsv)
[[ $name == Part14_* && $blocks -gt 0 ]]
echo "$sha  src/$name.lean" | sha256sum -c --quiet -
# The pilot's 42.39 s for 50 blocks includes loading. Round the watchdog up.
limit=$(( (8478 * blocks + 4999) / 5000 ))
bash one.sh "$name" "$limit"
