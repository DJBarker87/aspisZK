# Real-prover privacy theorems (`real-prover`)

This folder holds the 93 modules lifting multi-payment simulation zero-knowledge onto the translated Rust prover (`ProverAspis`: the build the page uses, `client-quick`; the modules compiled against the default build `client-default`, which the release of 8 December 2026 retires, are kept in the archive) and the translated browser page wrapper (`WrapD`), without any 64-bit word-size assumption and with zero references to the retired `WrapAspis` package.

| Subfolder | Contents | Environment |
| :--- | :--- | :--- |
| `assembly/` | Multi-payment campaign and retry assembly (`R2LAsm*`, `R2LAsm2*`, `R2LAsm3*`, 12 modules) | default & quick |
| `all-slots/` | All-8-slot real-prover campaign and two-payment satisfier (`R2LPAll*`, 10 modules) | default & quick |
| `final/` | Default-build emitted Rust multi-payment privacy (`R2LFinal*`, 3 modules) | default & quick |
| `publication-fixes/` | Pack/verify, closure, upload-keys, general-store, `client-quick`, and digest-parameterization theorems (`Fix*`, 26 modules) | default (20) & quick-only (6) |
| `page-final/` | Rust page-level publication privacy over `client-quick` (`PvFinal*`, 6 modules) | quick only |
| `platform-free/` | Platform-word-free default headline wrappers (`W32iDefault*`, `W32iStdRowsNoPlatform`, 6 modules) | default |
| `bound/` | Release privacy bound arithmetic (`Fix31BoundArith`, `Fix31RelBound`, 2 modules) | quick only |
| `store-and-randomness/` | Live store-failure and RNG-failure campaign contracts (`Fix31Live*`, `Fix32Live*`, 7 modules) | quick only |
| `page-object/` | `WrapD` object equivalence and pack/verify bridges (`WrapDCore`, `WrapDRel`, `Fix32ObjCorePack`, `Fix32ObjCoreVerify`, 4 modules) | quick only |
| `release/` | Final browser-page and Rust-page release privacy headlines (`Rel2*`, `Fix32RelRust`, `Fix32RowDerivations`, 7 modules) | quick only |
| `redirect-support/` | `WrapAspis`-free query-classification, coincidence, and explicit post-processing read-list modules (`RSup*`, 10 modules, plus `CARRIED-NAMES.tsv` and `check_rsup_closure.py`) | quick redirect-support |

- **Status**: closed pending the release rebuild.
- **Headlines**: listed in `build/proofs/selection/HEADLINES.tsv` (40 rows: 22 default, 18 quick).
- **Approval list & scope**: see `docs/privacy/real-prover/OWNER-APPROVAL-LIST.md` and `docs/privacy/real-prover/SCOPE-PAGE-PRIVACY.md`. The page theorems in `release/` have 34 explicit hypotheses (33 `Prop`-sorted plus `wc`) after the prover pin step; the change from 43 is in `docs/privacy/real-prover/CHANGES-PIN-STEP.md`.
