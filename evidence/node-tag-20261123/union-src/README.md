Tool record, nothing proved. Item-29 client emission committed: focused compile pending.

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
