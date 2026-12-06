# REBUILD-X20 Round 6 evidence

Frozen source revision: `9d87f43ff6fd4499c475ec0012d5cedc9b58f640`.
Initial merged revision: `eb78aea11cff925c2e5ab398e837c4c83614d95e`;
initial upstream: `4deb899b65580c6942be85f74b030b953cb1a82f`.
The approved contract rename is its own commit,
`48c1800709be2e954b7135203bfd472dea8466e2`.
The final merge includes upstream `783df0b05e068c91d59b67e2dc9e2ee9052fb273`.
The rename remains branch-local; upstream contract bytes still hash to `5bfdb209…`.

The source replay is 367 successful fresh compiles (the contract, all 255
previously blocked contexts, 86 initial upstream additions and 25 delta additions),
3,903 exact-key reuses, two retained unchanged diagnostic failures, and no blocked
contexts. There are 4,272 source contexts and 1,418 branch refine modules, including
the branch-only shim. These counts are compilation evidence, not security claims.

- `source-plan.json` and `initial-source-plan.json`: committed paths, Git blobs,
  source hashes, imports, recursive closure keys, classifications and orders.
- `replay-receipts.json.gz`: complete source-context results and compile receipts.
- `audit-receipts.json.gz`: all 91 inspectors, including all five failed attempts.
- `resource-metrics.json`, `validation.json`: all 458 new capped attempts, source
  revisions/hashes, commands, exits, wall times, RSS, swaps and scope checks.
- `blocked-context-results.json`: the exact 255-context recovery.
- `oca-focused-results.json`: six/seven/lib compiles and exact mapped axiom sets.
- `landing-axioms.json.gz`: historical declaration observations, preserving their
  provenance and variants. Both `source_sha256` and `source-sha256` are normalized;
  target/sha256 source receipts are normalized too. A different source hash is
  excluded, never treated as an unversioned baseline. The two geometry observations
  initially appearing to differ have different explicit source hashes; see
  `excluded-different-source-observations.json`.
- `axiom-comparisons.json.gz`, `module-gates.json`, `axiom-findings.json`: final
  comparisons. There are zero mismatches and zero unaccepted axioms. All requested
  current observations were found. The 669 missing-baseline observations concern
  supporting contexts (608 unbound non-primary contexts and 61 bound non-landed
  support observations); none is a missing-baseline observation of a primary landed
  module. They remain uncredited and are listed individually.
- `old-recovery.json`, `missing-baseline-results.json`: old-environment evidence.
  Of the original 39 modules, 36 have recovered baselines and three remain
  unrecovered: `AspisRefineEnv`, `BindImpactAudit`, `TrustedStd_rangeClone`.
  Eight of nine additional gaps were recovered; `AspisRRObligationPublicHybridLaw`
  remains unrecovered. Four axiom-investigation modules also have old baselines.
  These are new observations of retained old objects on recorded old paths, not
  fabricated historical receipts. Each records the retained source and object
  hashes; a matching source is required. Missing/changed retained inputs are listed.
- `weights-printed-statement.json`: byte-identical old/current printed statement,
  SHA-256 `a1a27ef19b571ca9c6ffc9037dde21b7be4137539bd520e1c960e07c2c01d7db`.
- `choice-per-observation.json`: every one of the ten historical bare-choice
  observations, with its exact recorded-source hash and `open Classical` line.
- `seed-diagnostic.json`, `CollectAxioms.lean.txt`: imported-cache omission,
  fresh collection, and constructor-first reproduction. The loaded external is
  still an axiom. Fresh `SeedCreationCalls` collection includes
  `AspisX2.solana_system_interface.instruction.create_account_with_seed` and equals
  the landing set under the verified map. The inspector copies the toolchain
  collector into its own diagnostic namespace to access the non-public operation;
  it changes no installed library, emitted source, theorem or proof object.
- `observed-externals-trust-rows.json`: every observed external and its trust row,
  referring to the unchanged verified round-5 maps.
- `compiler-errors.md`: every non-zero Lean exit, with full stdout/stderr/time/exit,
  including the two retained round-5 diagnostic failures. All failed inspector
  observations are rejected; repaired inspectors have new attempt names.
- `operational-nonzero.json`, `preflight-v1.log`: non-Lean discovery/tooling errors.
- `host-evidence.tar.gz`: complete host evidence, sources of inspectors, controller
  logs/checkpoints, old-path provenance, path scans and receipt files; no objects.

The comparison rule is: removing a logical axiom is allowed only with an unchanged
statement; adding a logical axiom is forbidden. An external may be neither added
nor removed without explanation. The weights strict-subset condition is verified explicitly; matching successful
landing records already have the smaller set (see `weights-ruling.json`). The seed difference is a reproduced cache-display
artifact, not permission to remove the external. Bare `choice` is resolved only
per the recorded source evidence, never by a global spelling assumption.

All replay paths are symlink-free. Cached objects are referenced by individual
hard links with exact recursive-key, byte-hash and inode checks. No scratch object,
old proof-lane overlay, or unfiltered x6 root is on a replay path. No object tree is
copied. The absent unused Cli package root is excluded explicitly. Old baselines
use their recorded historical paths separately, as required for recovery.

One 8 GiB admitted scope runs at a time; every compile checks HOLD and uses
`lean -j1 -M7000 -DElab.async=false`. Peak RSS is 5,493,384 KiB; swaps and OOM events
are zero; no scopes overlap. The lane footprint is 1.6 GiB. One inspector controller
was stopped while its capped child completed normally; its receipt was recovered
and is included. No Lean process was killed and no passing source compile was
repeated. Resumes reuse successful inspectors, with provenance retained.

Gate: **NOT APPROVED**. Of 1,418 primary modules, 1,408 have passing comparisons,
four have independently observed empty old/new declaration inventories, four lack
independent old evidence, and two retain diagnostic compilation failures
(`P0EnvAudit`, `AspisR33ConstantWalk`, denied hard-coded writes outside the lane).
The three required OCA modules pass compilation and exact axiom equality.
No theorem or hypothesis is added or discharged. This is packaging/replay and
axiom-provenance evidence; source-to-model and security targets remain open.

Status: target not yet established.
