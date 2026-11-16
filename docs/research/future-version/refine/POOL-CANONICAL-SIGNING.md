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

## Round 15 — complete signing and recorded-deployment inventory

16 November 2026. This append supersedes Round 14's stop boundary, not its
caller-bump provenance finding. Source and recorded evidence only. The lead's
assessment is supported for the inspected source paths, subject to the runtime
and historical-state premises below; its all-deployed-version premise is not
established by the available records.

### Identities and scope

All unqualified Rust references in this round are at
`3df10bfced17a0b4a4ef65c638c03291e0d46cc5`, relative to
`programs/aspis-pool/src/`. The Pool subtree is identical at the later pin
`ea976ef67b607cd4895de3663cc24d4e05965f87` (the pin record now names that
revision); both subtree IDs are `cb171fd5478aab07ea9488c237265678ffc33daf`.
The historical deployed source inspected separately is
`3d700effcabe1dbf2d3ceaa3aaa469fcdfb955de`.

Source links: [requested pin](https://github.com/DJBarker87/aspisZK/tree/3df10bfced17a0b4a4ef65c638c03291e0d46cc5/programs/aspis-pool),
[recorded deployed source](https://github.com/DJBarker87/aspisZK/tree/3d700effcabe1dbf2d3ceaa3aaa469fcdfb955de/programs/aspis-pool).
The inventory covers the entire crate, including alternate feature paths and
test-only copies. A function accepting seed parameters is not an on-chain
API accepting arbitrary seeds: its production callers are enumerated below.

### Every production signing boundary

For the following table, `P` is the authenticated pool/master key, `V` the
vault token account, `A` its authority, `D` the destination, `M` the mint,
`Q` the payer, `X` the account being created, `N` its exact space, `L` the
required rent funding, and `O` its assigned program owner. Seed provenance
for each helper invocation follows in the next table. None of these CPIs
performs token initialization or SetAuthority. System Assign changes the
runtime account owner; it is distinct from the token account's recorded
authority field.

| Site | Exact instruction built / signed | Can create, allocate, assign? | Bump source and caller-selected non-canonical signer? |
| --- | --- | --- | --- |
| `processor.rs:624,626–636` | `system_instruction::create_account(Q,X,L,N,O)` | Create and assign | Helper's `signer_seeds`; only vault caller below; canonical. |
| `processor.rs:645–654` | `allocate(X,N)` at 645; `assign(X,O)` at 650 | Allocate; assign | Same seeds as preceding row. |
| `processor.rs:687,689–700` | `create_account(Q,X,L,N,O)` | Create and assign | Helper seeds from root-page/checkpoint callers; freshly canonical. |
| `processor.rs:709–719` | `allocate(X,N)` at 709; `assign(X,O)` at 714 | Allocate; assign | Same provenance. |
| `processor.rs:752,754–766` | `create_account(Q,X,L,N,O)` | Create and assign | Helper seeds from master/eight-lane initialization; freshly canonical. |
| `processor.rs:775–786` | `allocate(X,N)` at 775; `assign(X,O)` at 780 | Allocate; assign | Same provenance. |
| `processor.rs:824,826–839` | `create_account_with_seed(Q,X,P,seed,L,N,O)` | Create and assign derived marker | Signs the **base** master using stored authenticated `master.bump`; does not sign as `X`. Canonicality is an inductive state premise, not a fresh search here. |
| `processor.rs:848–864` | `allocate_with_seed(X,P,seed,N,O)` at 848; `assign_with_seed(X,P,seed,O)` at 859 | Allocate; assign derived marker | Same base seeds. `O` is fixed to Pool; marker seed is planned from nullifier. No caller-selected raw bump. |
| `pair_forest.rs:2696–2704` | Pool-built legacy SPL `TransferChecked(V,M,D,A; amount,decimals)` | No | Caller hint propagated as `plan.authority_bump`; a different valid PDA can pass the address primitive. Reaching this CPI also requires an initialized vault recording that authority. |
| `pair_processor.rs:551–562` | Same Pool-built `TransferChecked` | No | `withdrawal_plan.authority_bump` from planner with **None**, at 490–498; fresh canonical authority derivation, no caller bump. Alternate `pair-afterstate-evidence` dispatch, absent from recorded deployed recipe. |

The exact token instruction is built at `vault.rs:642–655`: program fixed
to `LEGACY_SPL_TOKEN_PROGRAM_ID`; bytes `12 || amount:u64-LE || decimals:u8`;
metas `[V writable non-signer, M readonly non-signer, D writable non-signer,
A readonly signer]`. It is not caller-provided instruction data or a
caller-selected CPI program. Production token-program authentication is
`processor.rs:868–878` (including executable/loader checks); terminal planning
calls it at `pair_forest.rs:2660`. The canonical pair path also validates the
token program in the withdrawal planner (`vault.rs:454–460`).

All forwarding/declaration sites are also accounted for:

| Site | Classification |
| --- | --- |
| `processor.rs:109–114,134–161` | Runtime trait declarations for signed invocation and three signed-copy methods; no CPI or bump selection. |
| `processor.rs:174–180` | Production `program::invoke_signed(instruction,account_infos,signer_seeds)` forwarding, unchanged instruction and seeds. Used by System intermediate/no-copy calls above. |
| `processor.rs:205–242` | Three production signed-copy forwarders at 205, 216, 234; forward to account-write boundaries, no new seed source. |
| `account_write.rs:111–117,133–140,159–166` | Three actual `program::invoke_signed` sites, respectively copy-one, copy-owner-and-account, copy-two. Their CPI and bump classification is exactly that of the caller rows above. |

### Every production seed constructor and helper caller

Seed constants are fixed byte strings; callers may select legitimate mint,
lane, sequence, or nullifier identities, but this does not allow selecting a
non-canonical bump for that identity. Distinct seed domains are assumed not
to collide under the address hash. In particular a master or marker creation
signature is not a vault creation signature.

| Constructor / consumer | Seeds and bump provenance | Result / canonicality |
| --- | --- | --- |
| `pair_forest.rs:1586–1602` | `[ROOT_HISTORY_PAGE_SEED,lane,0:u64-LE,bump]`; selected at 1512 using `pool_v1_root_page_address` | Genesis deposit root page; Pool-owned, fixed root-page space. Fresh canonical bump. |
| `pair_forest.rs:1633–1649` | Same domain, next page number; fresh canonical derivation at 1542–1554 | Rollover deposit root page; same owner/space. |
| `pair_forest.rs:2443–2458`; `processor.rs:1036–1060` | `[PAIR_FOREST_MASTER_SEED,master.identity.asset_mint,master.bump]`; decoded Pool-owned master authenticated at `pair_forest.rs:470–508` | Base signature for marker `create_with_seed` sequence. Stored bump; address check uses `create_program_address`, so canonicality rests on canonical initialization and preserved state. It does not independently rule out a forged historical master. |
| `pair_forest.rs:2696–2704` | `[VAULT_AUTHORITY_SEED,master.key,plan.authority_bump]`; hints decoded at 140–158, propagated through 2650–2669 and `vault.rs:565–580` | Caller-supplied authority bump; transfer only, contingent on recorded vault authority. The vault-address hint is checked but is **not** used as a signing seed here. |
| `pair_forest.rs:3104–3115` | `[PAIR_FOREST_MASTER_SEED,mint,bump]`; `plan.master_bump` from canonical derivation at 2977 | Master creation; Pool owner and fixed master space. |
| `pair_forest.rs:3194–3211` | `[PAIR_FOREST_LANE_SEED,expected_master,lane:u8,bump]`; each `plan.lane_bumps[lane]` from 3036 | Eight lane creations; Pool owner and fixed lane space. |
| `processor.rs:989–1001`, called at `pair_forest.rs:3152–3163` | `[VAULT_TOKEN_ACCOUNT_SEED,P,bump]`; fresh `pool_v1_vault_token_account_address(...).1` | Vault creation/allocation/assignment, exactly 165 bytes, assigned to legacy SPL Token. Canonical, no caller hint. |
| `pair_forest.rs:3482–3500` | `[PAIR_FOREST_CHECKPOINT_SEED,master,sequence:u64-LE,bump]`; decoded from **internally planned** checkpoint image | Fresh canonical bump at 912–929 passed into pure planner/image, not an image supplied by the caller. Pool owner and fixed checkpoint space. |
| `pair_processor.rs:551–562` | `[VAULT_AUTHORITY_SEED,pool,withdrawal_plan.authority_bump]` | Fresh canonical derivation via `None` branch of `vault.rs:582`. |

Canonical derivation definitions are `pair_forest.rs:315–351` (master,
lane, checkpoint), `history.rs:32–46` (page), and `vault.rs:47–56`
(authority/vault). Each uses `find_program_address`. Marker derivation is
different: `nullifier.rs:115–160` computes its packed hash seed and
`Pubkey::create_with_seed(master,seed,program_id)`; the target has no bump.
The System program re-derives this target with the fixed Pool owner. It
cannot be redirected to a Token-owned vault merely by choosing a nullifier.

### Non-production sites, including caller/fixture bumps

These are included to make the text-search inventory exhaustive, without
mistaking test runtimes or frozen reference copies for deployed entrypoints.

| Locations at the requested pin | Classification and instruction/bump source |
| --- | --- |
| `processor.rs:278–316` | Test-copy macro's signed methods (declarations 278,289,305; calls 285,300,316), exported only under `cfg(test)` at 324–325. Forward supplied fixture seeds/instructions; no production caller. |
| `processor.rs:1552–1559` | `cfg(test)` MockCpi implementation; ignores seeds and simulates effects. No chain signature. |
| `processor.rs:1645,1658,1660,1679,1684` | Frozen helper inside `cfg(test)` module at 1607: fixture-supplied seeds; System CreateAccount / Allocate / Assign. These operations can create/allocate/assign in the reference runtime, not in production. |
| `processor.rs:1703,1717,1719,1740,1751` | Same module: fixture base seeds; System CreateAccountWithSeed / AllocateWithSeed / AssignWithSeed. |
| `processor.rs:1795–1805,1825–1837,1922,2005` | Test wrapper seed parameter, frozen vault constructor with canonical vault bump, and synthetic test seeds `[b"seed",[7]]` / `[b"master",[7]]` for PDA / WithSeed helper tests. Frozen vault InitializeAccount3 at 1839–1854 is unsigned and writes the canonical authority. |
| `pair_forest.rs:3993,4235–4244,4267,4338` | Test runtime signed-method implementations: rejection/recording/effect simulation; one checks supplied fixture seeds with `create_program_address`. No production signer. |
| `pair_forest.rs:8416–8428,8481–8499` | `cfg(test)` frozen initialization comparison (module at 8395): planned canonical master and lane bumps; forwards to frozen CreateAccount/Allocate/Assign helper, Pool owner. |
| `pair_processor.rs:637–644` | Test signed-method implementation, no deployed signer. |
| `differential_pool_tests.rs:255,272,359,379–385` | Test runtime implementations; line 385 forwards `program::invoke_signed`, but entire file is behind `lib.rs:110–111`'s `cfg(test)`. Arbitrary reference-runtime inputs are not an entrypoint. |
| `differential_pool_tests.rs:477–539,565–620` | Frozen helper seed parameters/seed sets; signed calls at 514,533,538 (CreateAccount/Allocate/Assign), 581,602,613 (the WithSeed variants). Sources are frozen callers or fixtures. |
| `differential_pool_tests.rs:699–709,742–759,3924–3940,3962–3978,4540–4555,4611–4617,4877–4887,4891–4907,4983–4999` | Frozen vault canonical seed, marker base forwarding, two page canonical seeds, stored master marker-base seeds, **caller-hinted** authority bump for TransferChecked at 4617, and canonical master/lane/checkpoint creation seeds. Test copies only; same operation classes as production counterparts. |

`nullifier.rs:143,166` and other remaining search hits are explanatory
comments, not invocations. Searches covered `invoke_signed`, `signer_seeds`,
seed constructors and creation/initialization/authority operations across
the entire crate; no other production signing source was found. The
alternate full-ASF8 dispatch shares the terminal settlement signer above.
The deployed feature recipe enables forest instructions through
`r1-split-checkpoint` and the source invariant features; it does not enable
the alternate pair-afterstate dispatch (`processor.rs:1120–1240`,
`Cargo.toml:features`).

### Vault creation, initialization, and authority preservation

The sole production vault initialization caller is forest initialization.
`pair_forest.rs:2977–2985` derives the canonical master, authenticates its
fresh account, and plans the vault against that master.
`processor.rs:948–966` requires the **canonical vault key** before either
branch: System-owned/data-empty means create-and-initialize; otherwise the
existing account must already be an initialized, empty canonical vault with
the canonical authority (`880–911`). The latter branch does not accept an
arbitrary Token-owned image.

For creation, `processor.rs:989–1001` freshly derives the vault bump and
signs only the System sequence in the inventory. A prefunded address is
topped up by unsigned System Transfer and then **still requires** the vault
signature for Allocate and Assign. Lamport prefunding alone does not create
a 165-byte Token-owned account.

`processor.rs:1003–1019` then builds the unsigned **InitializeAccount3**:
program legacy SPL Token, bytes `18 || canonical_authority:32`, accounts
`[vault writable non-signer,mint readonly non-signer]`. The authority is
instruction data, not an authenticated authority account and not an
authority signature. Its canonicality follows from the explicit fresh
derivation at 1003, not from a nonexistent SPL initialization signature
requirement. After the CPI, `919–945` checks canonical vault key, token
program ownership, initialized token parse, mint, canonical recorded
authority, zero amount, no delegate, no native state, no delegated amount,
and no close authority. Creation and initialization occur in the same Pool
instruction and transaction; a later rejection rolls the creation back.

No production Pool path builds SetAuthority (legacy token discriminator 6),
Approve, CloseAccount, or a generic caller-supplied token instruction. The
other token instructions are fixed TransferChecked calls; deposits invoke
them without Pool signing seeds. A caller can initialize an ordinary token
account with an arbitrary authority, or SetAuthority an account they own,
but that does not change its address into the required vault PDA. Conversely,
an already initialized canonical vault cannot be initialized again to
replace its authority. Changing its token owner authority requires the
current owner authority's signature under SPL rules; being mint authority,
freeze authority, a transfer delegate, or a fee payer does not confer that
permission. The Pool exposes no such signed instruction. This is why
InitializeAccount3 and SetAuthority do not remove the account-creation
premise in the inspected paths.

The necessary terminal predicate is slightly broader than “both addresses
are non-canonical”: a hinted pair can contain a canonical vault whose
recorded authority has been changed to a non-canonical authority, or a
non-canonical vault recording a canonical authority, as well as two
non-canonical addresses. Every case needs an initialized Token-owned
account at a vault-seed PDA and its matching recorded authority. The
canonical creation plus authority-preservation argument excludes all these
cases for a clean history of the inspected implementation, under the
premises below. Caller-controlled destination accounts cannot substitute
for the source vault's key/owner/authority checks.

### Recorded deployed version and historical source audit

Evidence reviewed at `ea976ef67b607cd4895de3663cc24d4e05965f87`; the local
pin record was also read. This is a list of **recorded** versions, not a
claim that the records enumerate every on-chain upgrade.

| Deployment/version | Source / ELF connection | Authority / coverage |
| --- | --- | --- |
| Devnet, 12 November 2026, 05:12:31–05:12:50 UTC; program `4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1`; ProgramData `HQYymGASjX7GnpDZLmQ1qPdE2KWYB29St84UVqMPrsxH`; deployed slot **521353809** | Source `3d700effcabe1dbf2d3ceaa3aaa469fcdfb955de`; Pool ELF SHA-256 **0553a8bd5ef5c5ff93023b1923f96f9651a23f5aa4e50855baebe29109799cec**, 340,320 bytes. Deploy signature `5AkzpXgKugE4kWNuuCPRCGigP8UA5tygyboWV2iCjTniWTHwsdaoRef9PQvJb3Bnh6FS8vHg8rZmSJVTVLY1dKMv`. Recorded links below. | **Upgradeable**, authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`. README calls it a new program. No independently complete loader history in these records. |
| Post-deploy preflight of the same payload | `ASPIS_PREFLIGHT.json` pool row: payload hash and length equal preceding row, observation `slot:521354287`, `immutable:false`, same ProgramData and authority. | This is a payload observation, **not a second deployed version** or a second deployment slot. |
| Requested pin and later unchanged on-chain pin, 16 November | Pin record's built Pool ELF **ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e**, 347,424 bytes, built at `d634ff96a62` and candidate `ad4956469732`, carried to `3df10bfced17` and later pins by recorded equality. | Deployment at this program ID **UNVERIFIED**. Pin record explicitly describes an in-place Pool upgrade as a future owner decision. A deployable build is not a deployment receipt. |
| Any earlier/intervening/later unrecorded version at this same ID | Source **UNVERIFIED**; ELF **UNVERIFIED**; no additional same-ID deployment receipt found in the searched records. | Coverage **UNVERIFIED**; current authority/revocation after the recorded observations **UNVERIFIED**. |

Recorded source/ELF/deployment links (all read locally, not fetched):

- [Freeze record, source and build recipe](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/docs/research/future-version/ASPIS-FREEZE.md), section 1;
  [devnet deployment README](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/evidence/aspis-freeze-20261112/devnet/README.md).
- [Deploy log](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/evidence/aspis-freeze-20261112/devnet/deploy/deploy-pool.log), lines 1–25;
  [preflight payload/authority observation](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/evidence/aspis-freeze-20261112/devnet/deploy/ASPIS_PREFLIGHT.json), pool dependency row.
- Build receipts under `evidence/aspis-freeze-20261112/builds/`:
  `src-frz-a/FROZEN_COMMIT`, `out/PL-frz-{a,b}/{cmd.txt,source_files.sha256,so.sha256,so.size}`.
  [Build A ELF hash](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/evidence/aspis-freeze-20261112/builds/out/PL-frz-a/so.sha256)
  and [Build B ELF hash](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/evidence/aspis-freeze-20261112/builds/out/PL-frz-b/so.sha256).
  These are recorded reproducible-build and payload-match evidence, not a fresh ELF rebuild or chain read this round.
- Local [pin record](../ASPIS-PIN-RECORD.md), “Built programs”, for the later ELF and the explicit pending-deployment wording.

The older `evidence/future-version-20261111/devnet/deploy/deploy.log` is
verifier **CmxQHrAx4qno6WRPMpWdRVp7MbyQiG7PhcfsVhuJaW92**, not this Pool.
The 11 November run uses Pool **37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt**;
the freeze README explicitly says it was not touched. Local-validator
rehearsals and LiteSVM “deployed” fixtures are not additional devnet versions
of the target program. The immutable verifier/registry/upload authority
rows must not be attributed to the upgradeable Pool. The recorded Pool
deploy script deliberately passes `--upgrade-authority` with the payer
and does not revoke it.

The recorded deployed source was read directly, rather than inferred from
the later pin. At `3d700effcabe`, the complete production signed-call set is:

| Historical location | Classification |
| --- | --- |
| `processor.rs:71–76,91–97` | Runtime declaration and unchanged SDK forwarding. |
| `processor.rs:189–199,211–251` | Generic PDA helper seed parameters/forwarding; calls at 226,245,250 build System CreateAccount, Allocate, Assign. |
| `processor.rs:277–326` | WithSeed helper, base-seed parameter at 277, seed set at 291; calls 293,314,325 build CreateAccountWithSeed, AllocateWithSeed, AssignWithSeed. Pool-owned marker, stored authenticated master base. |
| `pair_forest.rs:1101–1115,1139–1153` | Canonical genesis/rollover page seeds and creation helper calls. |
| `pair_forest.rs:1715–1731` | Stored master-bump seeds and marker helper call. |
| `pair_forest.rs:1786–1793` | Caller-hinted authority seeds; only fixed TransferChecked at 1792. |
| `pair_forest.rs:2016–2037,2052–2082` | Fresh canonical master/lane derivations and creation seeds/calls. |
| `processor.rs:410–420`; caller `pair_forest.rs:2085–2095` | Fresh canonical vault bump; 165-byte account assigned to legacy Token. |
| `pair_forest.rs:2155–2174` | Internally planned canonical checkpoint bump and System creation helper call. |
| `pair_processor.rs:549–559` | Alternate pair withdrawal, canonical planner bump (`None`); fixed TransferChecked. |

Historical vault planning at `processor.rs:374–392` checks canonical vault;
`410–439` creates with canonical bump and invokes unsigned InitializeAccount3
with freshly derived canonical authority in data, then checks the initialized
empty vault. Historical `vault.rs:466–485` binds hinted vault and recorded
authority; `505–518` constructs only TransferChecked. No production
SetAuthority or caller-bump vault allocation/assignment was found there
either. Thus the one source version connected by the records has the same
relevant restriction; this does not fill a missing upgrade history.

### Runtime premises and disposition

This source argument retains, rather than proves, the following premises:

1. Solana PDA signature derivation uses the invoking Pool program ID;
   off-curve PDAs have no transaction signing key, and a different program
   cannot supply this Pool's signature. Signer privilege from a CPI does not
   persist into a sibling or later transaction instruction. Standard account
   ownership, writable privilege, CPI privilege checks, and transaction
   rollback hold. Pool execution/initialization cannot be interleaved by a
   separate transaction between its two CPIs.
2. System CreateAccount/Allocate/Assign require the target signature; the
   WithSeed variants require the base signature and re-derive the target
   with the instruction's seed and owner. Funding an address is insufficient.
   PDA and create-with-seed derivations in these distinct domains do not
   collide. No pre-existing externally injected/genesis token account at the
   relevant PDA bypasses normal account-creation rules.
3. The fixed legacy SPL Token program implements InitializeAccount3,
   TransferChecked and SetAuthority normally: initialization accepts owner
   from instruction data without that owner's signature but only for an
   uninitialized valid Token account; TransferChecked cannot initialize,
   allocate, assign or change owner authority; SetAuthority for account-owner
   authority requires the current owner signature. Pool cannot directly
   rewrite Token-owned account data. Token/runtime implementation integrity
   and their full deployed-history coverage are retained trust premises,
   not verified by this source-only round.
4. For an all-history conclusion, **every** version ever run under this
   Pool ID, and all initial state, must satisfy the creation and
   authority-preservation restrictions. Stored-bump master provenance also
   depends on this history. Either deployment must be immutable from the
   claimed cutoff, or the retained upgrade authority must be an explicit
   trusted party whose subsequent upgrades preserve these restrictions.

Under those premises and a history consisting only of the inspected source,
the argument is inductive: only canonical vault creation signatures exist;
initialization records only canonical authority atomically; no exposed CPI
changes that authority; the hinted transfer cannot create its own missing
precondition or export its signer privilege. This supports the lead's
local source assessment and disposes of the inference that a caller bump
alone establishes reachability. It does **not** discharge premise 4.

Missing evidence: complete same-ID deployment/upgrade chronology with
source-to-ELF links for every version, a cutoff-state or full provenance
argument excluding previously created alternate vault/authority state, and
authority status at that cutoff (or a named upgrade-authority trust
assumption). The recorded authority is retained, not revoked; no present-day
immutability or all-history canonical-signing claim follows from it.

### Validation and handoff

Read `/Users/dominic/ZK/AGENTS.md` completely. Used local Git source/evidence
reads, whole-crate text inventories, source-tree identity checks, and
recorded build/hash inspection. Both PL-frz source manifests were checked:
all 19 Pool files in each match Git source at `3d700effcabe` by SHA-256,
zero mismatches. Searched same-ID evidence at `ea976ef67b6`, `aspis-next`
and `research` (no same-ID hits on `research`), and reviewed the all-ref
history of the freeze deploy directory (one evidence-addition commit,
`9f8500f42a6`). These searches do not certify complete chain history.
No Lean, host access, chain query, deploy,
runtime test, source change, wallet/key operation, or fresh build ran.
Historical build/preflight receipts are reused as records, not rerun.
No theorem, hypothesis declaration, contract, or axiom was added;
compile/axioms/RSS/swap receipts are not applicable. Only this record changes.

Established: full pin signing-site classification, canonical vault creation
and recorded-authority assignment in the inspected pin and recorded deployed
source, absence of a Pool SetAuthority path in those sources, and the
recorded upgradeable deployment/source/ELF association. Remaining blocker:
historical coverage and upgrade-authority premise. Next deliverable: a
complete recorded loader-history/source/ELF and cutoff-authority dossier.

Status: target not yet established.

**UNDETERMINED**
