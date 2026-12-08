# Live store-failure and RNG-failure contracts (`store-and-randomness`)

This folder holds the 7 `quick`-environment modules replacing the superseded global `ioOk` assumption with per-call live store failure and mid-campaign / mid-retry OS RNG (`getrandom`) failure contracts:

- `Fix31LiveStore.lean`, `Fix31LiveNoTerm.lean`, `Fix31LivePerCall.lean`, `Fix31LiveCampaign.lean` — live store contract (`WalletStoreContractLive`), per-call termination/failure handling, and campaign lifting.
- `Fix32LiveNoTerm.lean`, `Fix32LivePerCall.lean`, `Fix32LiveCampaign.lean` — slot-0-only RNG availability weakening (`rngCap` with arbitrary draw `1..15` failures) and campaign composition.

- **Status**: closed pending the release rebuild.
- **Environment**: `quick` (`build/proofs/selection/SELECTION-QUICK.tsv`).
