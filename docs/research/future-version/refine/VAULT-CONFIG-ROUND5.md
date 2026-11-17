# Round 5 — System callee instances

Status: target not yet established.

This appends Round 5 in a new continuation file to respect **new files only**. Read the accepted round-4 lead review in [VAULT-CONFIG-20261117.md](VAULT-CONFIG-20261117.md). Merged `origin/future-version` first: `7f4c2e578f77aa90abfa2334dbc41998f0186afd`. Source commit: `182b477d3d819794d3d966abbe95f96a7bf1fb92`. No existing tracked file, Rust, emission, library, or protocol model was edited.

## Adopted projection

[contracts/RuntimeCpi_poolSystem.lean](../lean/refine/contracts/RuntimeCpi_poolSystem.lean) quotes the entire corrected ADOPTED RuntimeCpi row **verbatim**, obtained from `research:docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/ASPIS-TRUST-ROWS-20261112.md:103`. The operative text explicitly includes “The callee's semantics (System create_account/assign/allocate/transfer and seeded forms, SPL Token instructions) are part of the row”. This supports the callee field-effect projection, rather than deriving it from SDK read-back alone. No new adoption is requested. The row's deployed program-version/manifest linkage remains a release obligation; no deployment measurement is claimed.

`AspisContracts.RuntimeCpi.poolSystem` (line 69) is a **Prop contract** on the identical `InvocationPostState` and `SignedInvocationPostState` supplied to `Faithful31.poolEffect`, `effect`, and `fold`. It specifies successful callee footprints on physical predecessor states. Exact emitted SDK builder equations identify the operation and addressed keys (`systemCall5`, line 25); they do not assume an instruction is System based on a variable name. All seven builders are covered: create_account, allocate, assign, their with_seed forms, and transfer. The seed/base are retained in the builder equations, not included as extra writable targets.

| Operation | Possible data/owner change | Possible lamports change |
|---|---|---|
| create_account / create_account_with_seed | addressed new account only | payer and addressed account |
| allocate / allocate_with_seed | addressed account only | none |
| assign / assign_with_seed | addressed account only | none |
| transfer | none, including both endpoints | payer/source and addressed destination |

This is a footprint projection, deliberately leaving new balances, allocated size/contents and assigned owner unspecified. It does not specify amount arithmetic, seed/address validation, rejection paths, or the complete System transition. Identity is a satisfier of this projection only, not of full positive create/transfer semantics.

`systemFields5` (line 56) states four primitive clauses: accounts outside the addressed target and payer are wholly unchanged; data/owner are unchanged outside the config target (everywhere for transfer); a config change at the target requires its predecessor owner to be System; and lamports are unchanged outside the payer/target, everywhere for allocate/assign. The target clause retains an unchanged alternative because assign to the existing owner may succeed without changing a non-System-owned account. It would be incorrect to require every successful assign target to be System-owned. This no-op case is supported, not excluded by an extra hypothesis.

The vault theorem uses its **non-System physical owner**, the weakest ownership part of the brief's token-owned vault domain. No distinct-key hypothesis is required: the vault may alias payer or transfer destination, or even the config target if the instruction succeeds without changing it. Configuration is full `copied_data` and `copied_owner` (`systemConfig5`, line 50), with a corollary for the accepted `configurationBytes` projection. Lamports are absent from both configuration projections. Source-to-physical ownership/read-back correspondence and canonical Token/System id linkage must be supplied when applying this primitive theorem to a concrete configured vault; they are not silently inferred from an AccountInfo display owner. There is no new assumption of vault preservation.

## Exact statements, hypotheses, classification

[ROUND5-STATEMENTS](VAULT-CONFIG-ROUND5-STATEMENTS.md) contains the complete numbered source, every definition and full theorem statement, plus the elaborated statements and all five `#print axioms` results. The following names are in `AspisRefine.Pool.VaultConfig.System5`:

- `occurrence_fields`, source line 100: for arbitrary unsigned/signed interpretations satisfying `poolSystem`, arbitrary `CallRecord R`, physical predecessor, System/payer/target keys and operation flags, System id success, exact `systemCall5 (instruction call)` builder provenance and underlying invocation success imply `systemFields5 ... before (poolEffect unsigned signed before call)`. This is the conditional primitive callee-to-fold instance for **all seven** log call constructors, including every copy wrapper, with the exact infos and seeds. It is universal over occurrences, so applies to each such entry of any Pool handler's log; no log membership restriction or fold induction is needed. It does not prove source-to-builder provenance for every handler or derive opaque invoke success from a wrapper result.
- `fields_vault`, line 117: for arbitrary before/after states and keys/flags, `systemFields5` and `(before vault).copied_owner ≠ system` imply full data/owner equality at vault. A local consequence of the primitive callee effects. The fields premise is the preceding theorem's intermediate conclusion, not a new release assumption. Non-System ownership is the named token-owned vault domain; it is not a preservation premise.
- `occurrence_vault`, line 131: the hypotheses of `occurrence_fields`, plus that physical non-System vault ownership, imply both `systemConfig5` and `configurationBytes` equality at the **same** `poolEffect` occurrence. This is the requested conditional System callee instance. No clean/delegate assumption, platform-width hypothesis, key-separation assumption, entry-owner proposal, whole-fold invariant, or endpoint equation is used.
- `satisfier`, line 152: `poolSystem identityUnsigned identitySigned`, with no hypotheses. This checks logical satisfiability of the footprint projection, not concrete deployment semantics.
- `violator`, line 164: for a supplied builder-identified successful unsigned System occurrence, supplied System id, non-System-owned vault and an owner distinct from its predecessor owner, `poolSystem (changedOwner owner) signed` is false. The concrete bad function (line 158) replaces every returned account owner. The inequalities select a deliberately invalid witness; no successful opaque call, inhabited Pubkey, or distinct key is fabricated. This is a contract test, not a finding about a deployed program.

All other arguments are universally quantified data. The contract is precisely the named adopted RuntimeCpi callee-semantics projection. System id success, builder success and invocation success select the successful System instruction domain named in the brief; non-System vault ownership selects the token-owned vault domain. `success` (line 88) explicitly spells out the underlying unsigned or signed invocation for each wrapper. Its source/runtime linkage remains the already adopted boundary's responsibility, just as in round 4. No theorem assumes the requested final configuration equality. No structure/class stores it.

## Validation and receipts

[ROUND5-COMPILES](VAULT-CONFIG-ROUND5-COMPILES.json) retains the exact command, committed source revision/hash, expanded X20 LEAN_PATH, all receipt files, scope limits/admission, stdout/stderr, wall time, peak RSS and swap. The sole compile targeted the smallest changed module, `contracts/RuntimeCpi_poolSystem.lean`:

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| `VAULT-CONFIG-r5-system-01` | 0 | 0:02.22 | 4672528 | 0 |

Source SHA256: `257094915bd514b08cd31f382285e5a58853645118d15e1266487e0fc3ee8d7c`. Host receipt: `W/receipts/VAULT-CONFIG-r5-system-01/`. HOLD was absent immediately before launch. The prescribed `FV_CAP_G=8 bash W/fv_slot.sh`, `lean -j1 -M7000 -DElab.async=false` ran serially, with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0. The source was committed before upload; upload used `.next` then rename. Existing X20 lane overlay was reused, never the retired overlay or a copied object tree. Lane footprint was 70,548,796 bytes.

X20 path hash rechecked: `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`. The four pinned raw source hashes were also rechecked and matched the brief: verifier Funs `7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`, Types `83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40`; Pool Funs `af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13`, Types `dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35`. No emission rebuild was run.

[ROUND5-AXIOMS](VAULT-CONFIG-ROUND5-AXIOMS.json) records all five theorem audits and maps **every** external to its exact trust-map row: Pubkey → SdkTypeModels (HM-A); Rc/RefCell → S2TrustedSdkBorrow; invoke/invoke_signed → RuntimeCpi; system_program.id → SdkConstant; all seven System builders → SdkInstructionBuilders. Other axioms are only propext, Classical.choice and Quot.sound. No new axiom or rejected proof construct appears.

[ROUND5-REUSE](VAULT-CONFIG-ROUND5-REUSE.json) cites unchanged direct-import source hashes and prior accepted receipts (`VAULT-r3-primitive-03`, the original vault-call-safety receipt, `P1-ACC-r31-contract-2`), with currently resolved host object paths/fingerprints. Transitive evidence is reused through the accepted round-4 reuse record, not replayed. No unchanged regression, adversarial/runtime suite, package-wide build or manifest replay was launched for this single contract module. Landing review: [ROUND5-LANDING](VAULT-CONFIG-ROUND5-LANDING.json).

## Handoff

Established: the adopted System semantics' successful field-footprint Prop contract and primitive callee-to-fold instances covering create/allocate/assign, seeded forms and transfer, for all seven Pool log invocation forms, with a structural satisfier and concrete owner-changing violator. Assumptions retained: the adopted callee contract on actual execution interpretations; successful builder/runtime occurrence and System id; physical non-System token-vault ownership. Source call provenance and physical ownership linkage are not supplied by these local theorems. Validation run: one clean capped X20 compile and five axiom audits; unchanged dependencies and pinned environment reused.

**Out of scope: the source facts for all WRITEs; the fold induction; conservation.** Remaining blocker for whole-handler persistence: establish the source/physical domain facts at each actual prefix, close all WRITE effects and induct through the successful computed log before using its endpoint equation. Next deliverable: all-WRITE source witnesses, then the fold induction; deployment-image/base evidence remains a release input. Status: target not yet established.
