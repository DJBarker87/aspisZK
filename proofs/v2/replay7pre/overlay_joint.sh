#!/usr/bin/env bash
# REPLAY7PRE staging-time overlay for sources written before JOINT (unified
# Pool/verifier/prover externals).  After JOINT, AspisV2Pool/Funs.lean calls the
# shared externals as _root_.*; JointAliases keeps AspisV2Pool.* spellings as
# protected abbreviations, which are definitionally equal but do not match
# syntactically in `rw`.  Only the spelling of two external names changes.
# usage: overlay_joint.sh <coupling15 join/src dir>
set -euo pipefail
f="$1/Pool15.lean"
sed -i 's/AspisV2Pool\.solana_sha256_hasher\.hashv/solana_sha256_hasher.hashv/g; s/AspisV2Pool\.solana_hash\.Hash\.to_bytes/solana_hash.Hash.to_bytes/g' "$f"
grep -n "solana_sha256_hasher.hashv\|solana_hash.Hash.to_bytes" "$f" | head
