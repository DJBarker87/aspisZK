# FINDING — terminal withdrawal signing uses a caller-supplied authority bump

Round 14, 16 November 2026. Source inventory only; stopped at the brief's
explicit “caller-supplied or non-canonical bump” condition.

The terminal withdrawal signing site is
`programs/aspis-pool/src/pair_forest.rs:2696–2704`. Its bump is
`plan.authority_bump`, originating in the caller's instruction-data suffix,
not a fresh `find_program_address` result, stored account bump or constant.
This establishes caller-supplied bump provenance. It does **not** establish
that a non-canonical pair can reach the CPI from any recorded deployed state.
The existing initialized-vault premise remains material.

## Source identity and exact trace

Inspected source: `ea976ef67b607cd4895de3663cc24d4e05965f87`
(`aspis-next` locally). The entire `programs/aspis-pool` subtree has no diff
against the emission pin `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`;
therefore these line references apply to both revisions. This is source
identity, not an ELF/deployment equivalence claim.

All paths below are relative to `programs/aspis-pool/src/` at those revisions.

| Stage | File:line | Bump source / behavior |
| --- | --- | --- |
| Caller bytes | `pair_forest.rs:140–158` | `split_pair_forest_terminal_bump_hints_v1` reads authority and vault bumps from suffix bytes 2 and 3. |
| Handler decode | `pair_forest.rs:2339–2340` | Terminal input is split into request and hints. |
| Custody planning | `pair_forest.rs:2440`, `2650–2669` | Passes `inputs.hints` to the withdrawal planner as `Some(hints.vault())`; conversion at `132–136` copies both bytes. |
| Authority authentication | `vault.rs:565–593` | `Some` branch checks the supplied authority key with the supplied authority bump, then returns that same bump (`580`). The `None` branch uses canonical derivation (`582`). |
| Address primitive | `registry.rs:271–280` | `stored_bump_address_matches` calls `create_program_address`; its comment explicitly says it does not establish canonicality. |
| Plan field | `vault.rs:534–544`, `620–629`, `656–669` | Carries `authority_bump` unchanged into the transfer plan. |
| Signing seeds | `pair_forest.rs:2696–2704` | `[POOL_V1_VAULT_AUTHORITY_SEED, master_account.key.as_ref(), &[plan.authority_bump]]`, passed to `runtime.invoke_signed_copy_two_v1`. |
| Production forwarding | `processor.rs:234–242` | Forwards signer seeds unchanged to the account-write boundary. |
| Actual signed CPI | `account_write.rs:159–166` | Calls `program::invoke_signed(instruction, account_infos, signer_seeds)`. |

The client-side canonical hint generator does not change the provenance of
arbitrary instruction bytes accepted by this handler. Conversely, a hinted
address check alone does not demonstrate non-canonical signing on an actual
execution: the other account, state, verification and settlement checks must
also succeed.

## Confirmed local vault checks

- **Vault key:** `vault.rs:516–518`, `598–615` authenticates the vault key
  with the hinted vault bump through `create_program_address`; without hints
  it compares against the canonical vault derivation.
- **Token authority:** `vault.rs:519–524` requires
  `vault_state.authority == expected_authority`, where the hinted branch
  checked the authority key using the supplied authority bump (`565–580`).
- **Mint:** `vault.rs:463–467` binds the mint account to
  `identity.asset_mint`; `519–524` requires both token-account mints to equal it.
- **Account owner:** `vault.rs:476–477`, `206–214` requires vault and
  destination ownership by `LEGACY_SPL_TOKEN_PROGRAM_ID`, writable,
  non-executable and non-signer. The authority account must be System-owned,
  non-executable, non-signer, read-only and data-empty (`584–593`).
- **Initialized token account:** `vault.rs:172–203` requires the exact token
  account length and initialized state, and parses the recorded authority.
- **No close authority:** `vault.rs:525–531` rejects a vault with a close
  authority. It also rejects vault delegation, native state or nonzero
  delegated amount; native destinations are rejected.

These checks retain the premise identified in the brief: an initialized
non-canonical vault recording the corresponding authority must already exist
for that pair to pass these local checks. No such account is established here.

## Stop boundary and outstanding inventory

Per the explicit stop instruction, this is **not** an exhaustive signing-site
inventory. The initial text search also encountered generic forwarding and
test sites; those are not classified as independent production bump sources.
No conclusion about every other signing site is recorded.

The recorded deploy-log search identifies Pool id
`4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1` in
`evidence/aspis-freeze-20261112/devnet/deploy/deploy-pool.log:1,6,12`
at `ea976ef67b6`. This is an evidence locator only. Deployment versions,
source/ELF associations, earlier program-id differences and upgrade authority
status were not inventoried after the stop condition. They remain
**UNVERIFIED** by this round; no all-history canonical-signing claim or
upgrade-authority trust row is discharged. In particular, this round does not
claim the inspected source is linked to each deployed ELF.

## Validation and limits

Read `/Users/dominic/ZK/AGENTS.md` completely, including security sections 1–8.
Used local `git show`, `git grep`, `git diff` and numbered source reads.
The pin-to-current Pool subtree diff was empty (exit 0). No Lean, host access,
chain query, deploy, runtime test, key operation or build ran. No new theorem,
hypothesis, contract or axiom was introduced; compile/axioms/resource receipts
are not applicable. Only documentation changes.

Remaining blocker: the caller-supplied-bump stop finding and the uncompleted
historical deployment/source/ELF and upgrade-authority inventory. Next
concrete deliverable: lead disposition of this finding, then, if directed,
resume the remaining inventory with the initialized-account premise explicit.

Status: target not yet established.
