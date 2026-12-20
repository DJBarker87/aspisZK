# Upstream proof sources

I copied the transitive imports of the finite-domain curve theorem from the versions in the [original manifest](../lean-arklib/lake-manifest.json). Every changed file has a modification notice above the original copyright header. Both projects distribute these sources under Apache 2.0.

| Source | Revision | Licence and notices |
| --- | --- | --- |
| [ArkLib](https://github.com/Verified-zkEVM/ArkLib/tree/08dd9464aa25b80202f3877103676d59f24aa013) | `08dd9464aa25b80202f3877103676d59f24aa013` | [Licence](vendor/ArkLib/LICENSE) |
| [CompPoly](https://github.com/Verified-zkEVM/CompPoly/tree/ab99722d732540d50314d07589c202266ed0b845) | `ab99722d732540d50314d07589c202266ed0b845` | [Licence](vendor/CompPoly/LICENSE), [notice](vendor/CompPoly/NOTICE) |

I retained the two bivariate degree declarations from CompPoly. In ArkLib I restricted the agreement and batching modules to the polynomial results, kept the coordinate reindexing lemmas and removed the import for the separate constant-code bound. The proof for curves of degree zero in the Johnson theorem still uses the singleton result in the power agreement module.

For the earlier Mathlib I used the polynomial coefficient identities, wrote the intersection of finite sets explicitly, supplied the order topology assumption for the auxiliary growth lemmas and used the finite set of cuts obtained from its finiteness proof. In the strong induction proofs I changed the case label to match Lean 4.36.0-rc2. The application of the Johnson theorem checks the required instances. No extra hypothesis passes into the V2 bridge.
