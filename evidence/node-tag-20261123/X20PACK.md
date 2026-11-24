Tool record, nothing proved. Item-29 verifier in X20 packaging: STOP; control object hashes differ.

Source target `c88da9f6fbdf13b28290757f36ef3b03494e268d`; X20 cutover `e5c6d4de07d`; control raw verifier `OFFLOADS/future-version-20261111/x7/runs/d634ff96a62/verifier/aeneas/raw/AspisX1`. No item-29 packaging or closure check was attempted after the control failed.

X20 `scripts/run.py` joint stage copies `x19/final03/src`; `x19/scripts-final03/package.py` copies Funs and Types, moves selected external blocks to `AspisShared`, and wraps the remainder in `AspisX1`. The control replay uses X20's actual shared blocks as the fixed selection, verifies each is byte-identical to the raw block, and applies those transformations. All four resulting sources are byte-identical to `x20/joint/src/AspisX1`. The replay script SHA-256 is `8a5bda91ea9ce237ed2e3cb5330eccbc0608629ea1740ebff53d4f40417504b6`.

Control compilation of TypesExternal, Types, FunsExternal, Funs: all exit 0 using Lean 4.36.0-rc2 and the X20 patched library and shared modules; scoped job exit 0, wall 0:41.33, process peak 3484580 KiB, cgroup peak 2310934528 bytes, swap 0; MemoryHigh 4.5 GiB, MemoryMax 6 GiB, MemorySwapMax 0. Receipts and scripts are under the output directory below. This was an object reproduction check, not a formal theorem release; `#print axioms` was not run.

| Module | Control `.olean` SHA-256 | X20 recorded `.olean` SHA-256 |
|---|---|---|
| TypesExternal | `7df8301b09e9404c2ff22c06175b0bfc3922da3560fd10fd5d573cb13ac97680` | `380d9910219ca3a36234a062e05d8d804bd8a756915fd525d47c92bdf140f83f` |
| Types | `c3111580103f5fc1b32c5f150fe9a90c9c651c8848ba356e369ae6525220d1d2` | `60239b16e0da095627fe2a4617379c0c003f16a1aeef04d808bd99afea166977` |
| FunsExternal | `1720b8ba6e0f1808cbe5875905c72535b8e89d51f85d1f8b2e0ae699d4789f95` | `22f224d79bea60cc0f0bca56560fab8e584354024f9e484a4af1fe979e968ab3` |
| Funs | `ef84d27e258c9f530ca29fd1c1e5776960d899a20ae4e2075b411b6ff852a05c` | `0a8c8817df5aa241b0ee51c6438cc5bfa36432d92c41f5a5d6961f29e4b70e6c` |

The source control passes but the recorded object-hash control does not. The cause is not established; successful import or matching source bytes do not establish object reproduction. No item-29 verifier directory or approved lane LEAN_PATH exists. The following is the exact control LEAN_PATH order, not a release path.

OFFLOADS/node-tag-20261123/x20pack/control/out; LEAN_PATH=$OFFLOADS/node-tag-20261123/x20pack/control/out:$OFFLOADS/future-version-20261111/x20/joint/out:$OFFLOADS/future-version-20261111/x20/aeneas-objs:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:$OFFLOADS/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
