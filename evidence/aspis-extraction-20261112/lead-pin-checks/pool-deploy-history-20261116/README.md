# Devnet Pool deployment history (16 November 2026)

Status: target not yet established. Lead (zk-73) evidence for the premise PoolHistoryCanonical named in
docs/research/future-version/refine/POOL-CANONICAL-SIGNING.md (P1-ACC rounds 14-15). Nothing proved.

Read-only queries to the public Solana devnet RPC endpoint (no key), 16 November 2026. The devnet Pool program is
4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1, with ProgramData account HQYymGASjX7GnpDZLmQ1qPdE2KWYB29St84UVqMPrsxH.

1. getSignaturesForAddress(ProgramData, limit 1000) returned exactly ONE signature, at slot 521353809, with no error.
   That is the recorded deploy (evidence/aspis-freeze-20261112/devnet/deploy/deploy-pool.log). Raw response:
   programdata-signatures.json. Deploys, upgrades and authority changes write the ProgramData account; program
   invocations do not list it.
2. getAccountInfo(ProgramData) header: owner BPFLoaderUpgradeab1e11111111111111111111111, variant 3 (ProgramData),
   last-deployed slot 521353809, upgrade authority PRESENT.
3. getAccountInfo(ProgramData, bytes 45 to 45+340,320): sha256
   0553a8bd5ef5c5ff93023b1923f96f9651a23f5aa4e50855baebe29109799cec. This equals the recorded Pool ELF in
   evidence/aspis-freeze-20261112/devnet/README.md (340,320 bytes).

Conclusion, as of the query time: the only program version ever deployed at the devnet Pool id is the recorded frozen
ELF. P1-ACC round 15 classified its source (3d700effcabe, 19 Pool files matching the build manifests) as creating the
vault and setting its token authority only with canonical bumps. So PoolHistoryCanonical holds for the devnet
deployment up to this point. It does not cover the future, because PoolUpgradeAuthority remains open: the upgrade
authority is retained, so a later upgrade could change this. That premise stays a trust row unless the program is
made immutable.

Note: the deployed devnet Pool ELF (0553a8bd…) is the frozen build, not the pin's Pool ELF of check (b) (ef97f4f2…).
These records concern what is deployed. The pin's Pool source is classified separately in the same P1-ACC records.
