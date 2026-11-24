Tool record, nothing proved. Item-29 verifier in X20 packaging: PASS.

Source revision `c88da9f6fbdf13b28290757f36ef3b03494e268d`; raw on-chain emission and x7 receipt: `evidence/node-tag-20261123/ONCHAIN-EXTRACTION.md` (caeba5ecb92). X20 cutover `e5c6d4de07d`.

Control reused: X20 raw verifier passed the identical transformation; all four resulting module sources are byte-identical to X20 and compiled. The lead ruled this source identity plus clean compilation sufficient; differing `.olean` hashes are not the identity gate. Control output and original hash receipts are retained under `x20pack/control` and `x20pack/receipts/X20PACK-control-1`.

Packaging follows X20 joint stage and `x19/scripts-final03/package.py`: copy Funs and Types, move the exact X20 shared external blocks into `AspisShared`, import those modules, and wrap remaining external blocks in `AspisX1`. The replay verifies each selected shared raw block is byte-identical. Script and source comparison are retained in `x20pack`.

Item-29 TypesExternal, Types, FunsExternal, Funs compiled in that order, all exit 0, Lean 4.36.0-rc2; scoped receipt `X20PACK-item29-1`: wall 0:39.23, process peak RSS 3483896 KiB, cgroup peak 2312323072 bytes, swap 0. MemoryHigh 4.5 GiB, MemoryMax 6 GiB, MemorySwapMax 0.

Source comparison across all four modules, ignoring only `Source:` line metadata, found exactly these changed declarations:
- `aspis_r1_cost_probe.multiproof.merged_level_loop.body`
- `aspis_r1_cost_probe.multiproof.merged_level_loop`
- `aspis_r1_cost_probe.multiproof.merged_level`
- `aspis_r1_cost_probe.multiproof.BINARY_NODE_SEP` (new).

Separately, `Source:` line shifts affect `Counted`, `MAX_MERGED`, the three `well_formed_merged` declarations, the three `merged_level` declarations, and the three `verify_counting_merged` declarations. External sources have no differences. The comparison script and output are `x20pack/compare.py` and `x20pack/item29/source-comparison.txt`.

Closure test `x20pack/item29/Closure.lean` imports `AspisRRKS24Digest`, `AspisX1.Funs`, and `AspisX2.Funs`, checks the lane theorem, SolanaDigest instance, merged_level, and separator. With the new object directory first and round-24 lane paths following, it compiled exit 0 without duplicate or mismatch errors. Receipt `X20PACK-closure-1`: wall 0:01.59, process peak RSS 4431796 KiB, cgroup peak 382832640 bytes, swap 0; same caps.

`#print axioms` in the closure test: `merged_level` depends on `propext`, `Classical.choice`, `Quot.sound`; `AspisRR.RoundKS24.solana_nodeC` additionally depends on `solana_hash.Hash`, `solana_sha256_hasher.hashv`, `AspisX1.solana_hash.Hash.to_bytes`. This is an import and packaging check, not a proof of the changed call sites or a soundness release.

OFFLOADS/node-tag-20261123/x20pack/item29/out; LEAN_PATH=$OFFLOADS/node-tag-20261123/x20pack/item29/out:$OFFLOADS/future-version-20261111/p0/rr-ks/objs-x20:$OFFLOADS/future-version-20261111/p0/rr/objs-x20:$OFFLOADS/future-version-20261111/p0/rebuild-x20/round8/out:$OFFLOADS/future-version-20261111/p0/rebuild-x20/round7/bound/out:$OFFLOADS/future-version-20261111/p0/rebuild-x20/round6/bound/out:$OFFLOADS/future-version-20261111/x20/joint/out:$OFFLOADS/future-version-20261111/x20/aeneas-objs:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
