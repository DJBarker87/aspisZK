# Redirect-support modules (`redirect-support`)

This folder holds the 10 `WrapAspis`-free, family-free `quick`-environment modules exported for the redirect-resistance page theorem, together with their carried-name map and mechanical closure checker:

- `RSupQClassBase.lean`, `RSupQClassGrammar.lean`, `RSupQClassPack.lean`, `RSupQClassVerify.lean` — query classification over `WrapD` / `client-quick` packing and verification.
- `RSupQCoinBase.lean`, `RSupQCoinBytes.lean`, `RSupQCoinPrograms.lean`, `RSupQCoinMain.lean` — query coincidence lemmas for the explicit post-processing program.
- `RSupWrapDPost.lean`, `RSupWrapDPostDistinct.lean` — explicit `wrapDPostProgExplicit` read-list and distinctness theorems for `WrapD` post-processing.
- `CARRIED-NAMES.tsv` — mapping of carried declaration names from the retired `Fix32QClass*` / `Fix32QCoin*` / `WrapDPost*` modules to `RSup*`.
- `check_rsup_closure.py` — mechanical closure checker verifying zero `WrapAspis` imports or references and zero family-module imports (`python3 proofs/privacy/real-prover/redirect-support/check_rsup_closure.py`).

- **Status**: closed pending the release rebuild.
- **Selection**: `build/proofs/selection/SELECTION-QUICK-REDIRECT-SUPPORT.tsv` (10 rows, on top of `SELECTION-QUICK.tsv`).
