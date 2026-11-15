#!/bin/bash
# V2G review: plant the review tests into a scratch copy of a tree (never into a round branch).
# Usage: apply.sh <tree root> <base|round>
# Adds programs/aspis-pool/src/v2g_review.rs (same text in both trees) and, for the round, v2g_review_round_only.rs,
# and appends their cfg(test) module lines at the end of pair_forest.rs (after every existing line).
set -eu
T=$1; K=$2; D=$(cd $(dirname $0) && pwd)
P=$T/programs/aspis-pool/src
cp $D/v2g_review.rs $P/v2g_review.rs
printf '\n#[cfg(test)]\n#[path = "v2g_review.rs"]\nmod v2g_review;\n' >> $P/pair_forest.rs
if [ "$K" = round ]; then
  cp $D/v2g_review_round_only.rs $P/v2g_review_round_only.rs
  printf '\n#[cfg(test)]\n#[path = "v2g_review_round_only.rs"]\nmod v2g_review_round_only;\n' >> $P/pair_forest.rs
fi
