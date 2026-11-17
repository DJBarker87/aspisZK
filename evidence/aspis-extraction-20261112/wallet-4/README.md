# WALLET-4 — current client pin

Status: target not yet established.

Merged `dd3a383a63f81e33cd14c9b36a846dd8580a1aa7` into
`aspis/wallet-20261117` with merge commit
`48c29c0c3d120f3e4e8679ad2f645df97e55f91e`. No conflicts or lock changes.
The 17 incoming paths are exactly the current pin's client changes. Wallet,
programs, root and standalone locks are unchanged by the merge.

The release unit tests passed (52 passed, zero failed, one ignored).
The ONE fresh local-pool end-to-end flow FAILED at checkpoint-1 before
withdrawal proving: the unchanged Pool exhausted 1,400,000 CU in simulation.
No new pool, retry or note reroll was attempted. See REPORT.md.

Only the wallet release unit tests and ONE fresh local-pool end-to-end flow
were launched. The original local harness includes public keeper rollover,
a deliberately rejected terminal, and fresh re-proof of the same payment;
these occur within that one fresh-pool flow. No standalone mutation suite or
paired timing run is launched. The original harness's incidental elapsed
fields are not a G-SIZE measurement.

Host ownership: `W/wallet-4`, own source tree, own target, source revision in
REVISION.json. Read-only copies of WALLET-3's compiled cache and immutable
artifacts seed the new directory; the standalone release target rebuilds the
changed dependency graph. Every one of 1,245 staged files matches the merge
(SOURCE-MANIFEST.json and host-source.sha256). Previous lane directories are
read-only; all new authority is retained in `W/wallet-4/local-01/private`,
with its ledger, external anchor, genesis accounts and validator ledger.
No key cleanup, deployment or remote-chain transaction is performed.

`WALLET4-build-01` stopped before compilation/tests because staging omitted
the `docs/.../z4` path dependency. The dependency tree was restored read-only
from WALLET-3 and both changed glue paths overlaid from the merge. This is
an input correction, not a repeated gate on unchanged complete inputs.
`WALLET4-build-03` runs release unit tests once, then builds only example local.
`WALLET4-local-02` runs the one fresh pool with real OS publication calls from
the current prover. The earlier shell launch before script staging failed
with missing host-run.sh and created no scoped receipt or gate execution.
All failures and successful resource receipts remain under receipts/.

Cited, never rerun:

- WALLET-3 `SIZE.md`, `SIZE-CHECK.json`, `size/size-result.json` and receipt
  `WALLET3-size-34`: maximum wallet/direct ratio 1.005571 (+0.5571%). Wallet
  overhead bytes are unchanged; the same ten pairs were not run again.
- Privacy lead, `codex/pv-aspis-cand2-20261117` evidence revision
  `27bf88bea229459196b5c5b2568d53c96faef42b`,
  `evidence/pv-guard4-20261117/REPORT.md`, `core-timing-summary.json`,
  `core-timing-launch.json`, and CAND2 `REPORT.md`: actual CoreCheck sample,
  100 attempts, median guard4 overhead 0.82731015% (rounded +0.83%),
  maximum 1.3626796%, shared host; laptop unmeasured. The copied summary is
  labelled cited, not a WALLET-4 run.
- WALLET-1 and WALLET-2 `CONFORMANCE.md`, WALLET-3 `CONFORMANCE.md` and its
  named plants-13/plants-18 receipts: unchanged wallet plants. No plants
  were recompiled or rerun in this lane.
- WALLET-3 `REPORT.md`, `WALLET3-loaded-17`, CAND2 G2/G3 and pin-record
  (a)(b)(c): unchanged on-chain source, ELFs and emissions. No SBF rebuild,
  loaded-byte mutation campaign, extraction, Lean compile, replay or axioms
  audit. The local startup hashes the four artifacts against the recorded
  deployable hashes; that is input authentication for the new E2E.
- CAND2's statement/prover suites, seed-proof equality and emission receipts
  stand on the exact current-pin source; no separate prover/statement suite.

Out of scope: keeper redemption dust (with the privacy lead and owner),
`broadcast_supported()`, production UI and keychain. All existing qualifications
in WALLET-1 to 3 remain, including E2 operating assumptions and no established
redirect resistance. This lane makes no production-release or proof claim.
