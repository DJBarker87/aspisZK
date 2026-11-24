Tool record, nothing proved. Item-29 client emission committed: focused compile passed.

The RR-KS round-10 emission receipt `rr-ks-r10-emission-4` reused `objs-x20/ProverAspis`; its ordered path and source hash are in `RR-KS-ROUND10-RECEIPTS.json` on `aspis/rr-ks-20261123`. The corresponding retained directory links to `OFFLOADS/node-tag-20261123/callgraph/out/ProverAspis`; its source copies hash-identically to the item-29 union emission. Round 88 also lists `objs-x20` first; the round-10 record identifies item-29 Funs explicitly. Historical receipt pins the Funs source hash, not the object hashes.

The compiled non-template External sources are byte-identical to the respective union templates, renamed to their module names. Raw SHA-256:

| Source | Raw SHA-256 |
|---|---|
| TypesExternal | `a92a39d809a3c2ea6900c7ef9c926f2ac34dc30dabbfb3fd1d5d7dbcf125dd58` |
| Types | `f19faea397f9c62eb640394152a53a0d6a267940a70a460fef6ba602bc438cdb` |
| FunsExternal | `ac68a6c80b32473c9daf9d9a7a43f2ae9fe047bc2e1798d7787a3ac747d978ff` |
| Funs | `1b83828b21773166d165e871e3a5e008df5e8b44c93fd74c4f492aa038cab75c` |

`ProverAspis/SHA256SUMS` pins normalized bytes. `normalize.py RAW_DIR OUTPUT_DIR` replaces the source-tree prefix with `<SOURCE_TREE>` only on generated `Source:` lines in block comments, including macro locations. It verifies exact reverse reconstruction, so all other bytes are unchanged. Counts: TypesExternal 0, Types 191, FunsExternal 15, Funs 2174 lines. This matches the PIN3 convention. No declarations or proofs changed.

Compile order is TypesExternal, Types, FunsExternal, Funs: Types imports TypesExternal and FunsExternal imports Types. The historical NODE4 build used this order. The focused check will use the same order.

Retained `objs-x20/ProverAspis` object SHA-256 observed 24 November, in compile order:

| Object | SHA-256 |
|---|---|
| TypesExternal.olean | `cf27e2238352aafcef584b9bbf4e9bf9e8b9a2aa91e5d4049f19a641c1e49c33` |
| Types.olean | `37fb89f0255c7eb6fcc5807918d014429cde21a3a242362fd285930158aa864c` |
| FunsExternal.olean | `f0482346fcc06d608de5c6c458d3b0fc6f89ebe5da7e7fe0d84a01c7d4a924f1` |
| Funs.olean | `367de25e3e63f09a7a7fa7d6bb30022827eb45df6d0274580e1d08264b4b37bd` |

Focused check `ITEM29-CLIENT`: source commit `49088c614144cffab844b4f00617aa0e2d19cbe4`; the four committed files passed `sha256sum -c`, then compiled in the order above and `AspisRRKS10Emission.lean` compiled, exit 0. The theorem source SHA-256 was `d0fb9673ae392cf81a05e40ee37b953d26b943bb0392ce7e30953783b73f1302`, matching round 10. Lean 4.36.0-rc2, `-j1 -M7000 -DElab.async=false -DmaxErrors=100000 -DmaxRecDepth=16384`, using fresh output first and the pinned PIN3 library path by reference; no object cache was copied. Work and retained receipt: `OFFLOADS/item29-client-20261124/runs/ITEM29-CLIENT/`. Disk free before launch 96 GiB. Scope: High 7 GiB, Max 8 GiB, SwapMax 0; wall 2:33.37, process peak RSS 5,936,740 KiB, cgroup peak 4,872,638,464 bytes, swap peak 0, no memory events. The receipt's generic `print_axioms` field is inapplicable; stdout records the actual queries.

`#print axioms` for `AspisRR.RoundKS10.emitted_node_tag`, `emitted_node_separator`, and `binary_parent_parts` each reports `[propext, Classical.choice, Quot.sound]`. This checks source-helper theorems against the rebuilt emission; it is not a full manifest replay or a security conclusion.
