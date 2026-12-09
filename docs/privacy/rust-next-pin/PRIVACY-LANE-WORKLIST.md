# Privacy Lane Worklist Summary (`PRIVACY-LANE-WORKLIST.tsv`)

Total modules in worklist: **423** (398 direct + 25 transitive `shared` under `proofs/privacy/one-payment-relayer`), sorted by `layer` (longest import chain to a re-emitted package module), then `source_path`.

## Repair Triage (Direct Modules: 398)

- **Only removed declarations or gone opaque functions** (drop hypothesis/import): **21**
- **At least one `body-changed` or `signature-changed` declaration** (inspect/repair proof): **377**
- **Transitive `shared` under `proofs/privacy/one-payment-relayer`** (no direct mention): **25**

## Counts per Lane

| Lane | Status | Count |
|---|---|---:|
| `privacy-only` | `direct` | 173 |
| `prover-rust-chain` | `direct` | 163 |
| `shared (one-payment-relayer)` | `transitive` | 25 |
| `completeness-link` | `direct` | 19 |
| `privacy-real-prover` | `direct` | 16 |
| `privacy-quick-only` | `direct` | 14 |
| `completeness` | `direct` | 5 |
| `privacy-redirect-support` | `direct` | 5 |
| `privacy-quick-override` | `direct` | 3 |
| **TOTAL** | | **423** |
