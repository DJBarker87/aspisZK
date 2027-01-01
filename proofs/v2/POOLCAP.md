# Pool deposit cap and deposit pause (POOLCAP)

POOLCAP adds three per-pool deposit controls to the V2 Pool program: a deposits-paused flag, a maximum single deposit and a maximum pool total. They act on `AS2D` (deposit) only. Private transfers, withdrawals, checkpoints and pool initialisation never read them, and the only party able to change them is the Pool program's current upgrade authority, which can already replace the program. The change is a source overlay, `poolcap/overlay_poolcap.py`, that touches four files of `programs/aspis-pool` and nothing in the Poseidon2 permutation or hashing helpers, so it applies unchanged on V2-PIN-9, on V2-PIN-9 with the full-swap overlay ([POOLSWAP.md](POOLSWAP.md)) and on V2-PIN-10; the two orders of application give identical trees. The release target is V2-PIN-9 with the full swap and POOLCAP.

## Design

### Where the limits live

The pinned Pool has no spare bytes that a deposit could read and that the layout proofs treat as free. The 384-byte pool master is the only per-pool account a deposit receives that is not rewritten by the deposit itself; its decoder rejects the master unless bytes 51 to 63 and 312 to 319 are zero, and the checkpoint instruction re-encodes the master with those bytes zeroed, so any value stored there would make every deposit, checkpoint and spend reject the master, and the next checkpoint would erase it. The lanes and root pages are per lane and are rewritten by every deposit, and the native-SOL vault must keep zero data length. Changing any of these layouts would change existing accounts on devnet and Edgenet.

The limits therefore live in a new account per pool, the `ASDL` account at the Pool PDA `["aspis-deposit-limits", master]`. The account need not exist: the uninitialised PDA (owned by the System program, no data, any lamports) means "no limits", which is exactly the PIN-9 behaviour, so existing pools need no migration transaction and nothing is created until the authority sets a limit.

| Bytes | Field |
|---|---|
| 0..4 | magic `ASDL` |
| 4 | version 1 |
| 5 | PDA bump |
| 6 | paused, 0 or 1 |
| 7 | reserved, 0 |
| 8..40 | pool master address |
| 40..48 | maximum single deposit, base units, u64 LE, 0 = no limit |
| 48..56 | maximum pool total, base units, u64 LE, 0 = no limit |
| 56..64 | reserved, 0 |

Base units are lamports for the native-SOL pool and the mint's base units for an SPL pool, so a limit means what the vault holds and does not depend on the 0.001-token value unit.

### The deposit account list

`AS2D` takes the limits PDA as one extra account, last in the list and read-only. The accounts before it are exactly the PIN-9 list in all six forms (SOL or SPL, genesis, same page or page rollover). This is the one change visible to clients: a PIN-9 wallet's deposit is rejected by the upgraded program (the PIN-9 exact account count fails on the shortened list), while every spend, checkpoint and initialisation transaction stays byte-for-byte valid. The deposit cannot bypass the limits (rule R5): omitting the account fails the exact count, and any other account in the last position fails the limits read, which accepts only the PDA derived from the master the deposit has already authenticated, either uninitialised or holding a well-formed image whose stored master and bump re-derive that address. An image copied to another address, an image of another pool, a System-owned account with data, a token or vault account, or a malformed image are all rejected with `InvalidDepositLimitsAccount`.

### What the pool total measures

The Pool does not account deposits minus withdrawals anywhere: the master, lanes and pages carry tree state and checkpoint sequences, not amounts. Adding such a counter would make withdrawals write it, which rule R1 forbids and which would change the spend path that every custody and privacy theorem is about. A lifetime deposit counter is not a good substitute: it never goes down, so honest use exhausts it, and an attacker can exhaust it cheaply by depositing and withdrawing the same funds repeatedly, losing only fees and marker rent.

The total is therefore the vault's spendable balance after the deposit: the token amount for an SPL pool and the lamports above the zero-data rent minimum (890,880 lamports) for the native-SOL pool. The deposit plan already holds this number (`vault_after`, from the vault account the deposit authenticates), so reading it costs nothing extra. Anyone can raise the vault balance by sending tokens or lamports straight to the vault, which can fill the cap and block deposits. Doing so costs the griever the full headroom, and the funds are lost to them: no note commits to a donation, so nobody can withdraw it. The authority can respond by raising the cap. Withdrawals are never blocked.

### Who can change the limits

`AS2L` (set deposit limits) writes the whole `ASDL` image, creating the account on first use. Its accounts are exactly: the pool master (read-only), the limits PDA (writable), the authority (signer, and writable when the account is created, because it pays the rent of about 0.0013 SOL), the Pool's ProgramData account (read-only) and the System program.

The authority check reads the upgradeable loader's ProgramData account of the Pool program: its address must be the loader PDA of the running program id, its owner the upgradeable loader, its state tag 3 (ProgramData), and its upgrade authority `Some(k)` with `k` equal to the signing authority. No new key is introduced (rule R2); whoever can upgrade the Pool can set limits, and nobody else can. When the program is made immutable (authority `None`), `AS2L` fails with `LimitsAuthorityRevoked` and the limits keep their last values for good. Before finalising the Pool, the authority should therefore clear the pause and lift or clear the caps, or accept that they are permanent. If the Pool were ever redeployed under loader v4, `AS2L` would fail closed in the same way.

The Pool's entrypoint rejects any instruction invoked through a CPI, so that the append-only trees advance only in top-level instructions that wallets scan. `AS2L` touches no tree, vault or marker, and it is the one instruction let through that gate, so that an upgrade authority held by a multisig program (which signs through a CPI) can pause deposits. Every other instruction is gated exactly as before.

### Instruction and error codes

`AS2L` data, 24 bytes: `AS2L`, version 1, paused (0 or 1), two zero bytes, maximum single deposit (u64 LE), maximum total (u64 LE). Setting both maxima to zero and paused to 0 restores PIN-9 behaviour.

| Code | Name | Raised by |
|---|---|---|
| `0x41532040` | `DepositsPaused` | `AS2D` while paused |
| `0x41532041` | `DepositAboveLimit` | `AS2D` with amount above the single limit |
| `0x41532042` | `PoolTotalAboveLimit` | `AS2D` that would take the vault's spendable balance above the cap |
| `0x41532043` | `InvalidDepositLimitsAccount` | wrong, substituted or malformed limits account (`AS2D`, `AS2L`) |
| `0x41532044` | `InvalidLimitsAuthority` | wrong ProgramData account, other signer, or authority not signing (`AS2L`) |
| `0x41532045` | `LimitsAuthorityRevoked` | `AS2L` on an immutable Pool |

The codes sit after the last PIN-9 code (`0x4153203B`) and are returned as `ProgramError::Custom`; the `PoolV1ProgramError` enum is not extended, which keeps the Pool's type translation unchanged.

### Order of checks in a deposit

The deposit runs the PIN-9 stages on the accounts before the limits PDA: decode and master, lane and page authentication, page mode, exact account count and uniqueness, and the transfer plan. The limits check follows the plan and precedes the first call (page creation and the token or System transfer), so a refused deposit changes no account. A limit is satisfied at equality: a deposit of exactly the maximum, or one that brings the total exactly to the cap, is accepted. The pause is checked first.

## Threat cases

**Griefing the cap.** Discussed above: a donation to the vault can fill the cap at the griever's full expense, and only deposits are affected. The limits account itself cannot be griefed: only the Pool can sign for its PDA, so nobody else can allocate or assign it, and lamports sent to the uninitialised PDA leave it "unset"; `AS2L` creates a prefunded PDA through the same allocate-and-assign path the Pool uses for its other accounts.

**Front-running a limits change.** A deposit sent just before the authority lowers a limit may land either side of it. If it lands after, it is rejected and the depositor loses only the transaction fee. Raising a limit cannot hurt anyone. No ordering of `AS2L` against spends matters, because spends never read the limits.

**Authority `None`.** Limits freeze at their last values; see above.

**SPL versus native SOL.** Both are covered by the same predicate. The SPL total is the vault token account's amount; the native total excludes the vault's rent reserve. An SPL vault can be topped up by anyone holding the token, exactly as the native vault can be by anyone holding SOL.

**Permissionless pool creation.** Anyone can open a width-24 pool for any legacy SPL mint. Such a pool starts with no limits, and its limits are controlled by the Pool upgrade authority, never by whoever opened it. The authority can therefore pause deposits to any pool under the program, which it could already do by upgrading the program. Wallets should keep accepting only the published master addresses.

**Upgrade path.** An in-place upgrade of a PIN-9 Pool keeps every account valid. Spends, checkpoints and initialisation need no client change. Deposits need the extra account. The upgrade itself must first extend the ProgramData account if it is smaller than the new ELF (`solana program extend`).

## Rule-by-rule summary

| Rule | How it is met |
|---|---|
| R1, deposits only | Only `AS2D` reads the limits. The spend, checkpoint and initialise handlers and every function they call have the same translated definitions as before (proved, below). |
| R2, no new key | `AS2L` requires the Pool's current upgrade authority from its ProgramData account; authority `None` freezes the limits. |
| R3, three controls | Paused, maximum single deposit, maximum total; zero means unset; the total is the vault's spendable balance, because the Pool keeps no deposits-minus-withdrawals amount. |
| R4, in-place upgrade | No existing layout changes; unset is the uninitialised PDA, so no migration transaction; the deposit account list gains one account at the end. |
| R5, no bypass | Omission fails the exact count; substitution fails the PDA and image checks. |

## Implementation

The Pool change is `poolcap/deposit_limits.rs` (new module) and `poolcap/overlay_poolcap.py`, which edits three pinned files by exact anchors: `lib.rs` (module declaration), `pair_forest_w24.rs` (the deposit entry splits off the last account and calls the old deposit body, renamed `process_pair_forest_deposit_limited_w24`, with `enforce_deposit_limits_24` inserted between the transfer plan and the first call) and `processor.rs` (the `AS2L` dispatch branch after every existing branch, and the CPI-gate exemption for `AS2L`). `overlay_poolcap.py TREE --check` verifies the anchors. On the release base (V2-PIN-9 with the full swap) the diff against the base tree is confined to those four files; applying it on V2-PIN-10 instead gives the same diff.

## Measurements

LiteSVM, sBPF v3, platform tools v1.57, release builds, signed transactions at a 1,299,999 CU limit, `REG=2`. Base: V2-PIN-9 with the full swap (Pool ELF `73ee0cbe`, 319,408 bytes). POOLCAP: base plus the overlay (Pool ELF `534890a9`, 326,968 bytes, +7,560). Deposits carry the uninitialised limits PDA, which is the cost every deposit pays until limits are set.

| Instruction (peak) | Base | POOLCAP | Change |
|---|---|---|---|
| SOL deposit | 322,281 | 324,367 | +2,086 |
| SPL deposit, bump 241 | 330,127 | 331,955 | +1,828 |
| SPL deposit, bump 254 | 325,629 | 330,457 | +4,828 |
| Checkpoint, bump 241 / 254 | 142,076 / 145,126 | 142,083 / 145,133 | +7 |
| Initialise, bump 241 | 129,555 | 129,559 | +4 |
| Terminal spend (transfer or withdrawal), bump 241 / 254 | 1,182,497 / 1,179,791 | 1,182,500 / 1,179,794 | +3 |

While the limits account is unset, `read_deposit_limits_v1` derives its address with `find_program_address`, whose cost depends on how many bump candidates that pool's limits PDA needs; this is why the SPL deposit's increase differs between the two test pools. The spend-path changes of 3 to 7 CU come from the longer entry and dispatch code, not from any limit read. Once the limits account exists (measured with cleared limits), the address check uses the stored bump: a SOL deposit then measured 322,755 CU and an SPL deposit 322,314 CU. `AS2L` costs 11,408 CU when it creates the account and 8,620 CU when it rewrites it.

The same overlay on V2-PIN-9 gives Pool ELF `5f6d4f73` (321,272 bytes, +7,560) and on V2-PIN-10 `d6aaec31` (320,336 bytes, +7,560).

## Tests

* Rust unit tests (`cargo test -p aspis-pool --release`, release features) on V2-PIN-10 with the overlay: 146 passed, 0 failed, including six `deposit_limits` tests (image round trip and rejection, the limit predicate at, under and over each limit, instruction decoding, the client pre-check). On the swap base the same command stops in `aspis-statement` (`f5w24_copy` not found) on the unmodified swap tree as well, so the unit tests are evidenced on the PIN-10 tree, whose `aspis-pool` sources differ from the swap tree's only in the permutation helpers.
* Negative suite `v2_poolcap_negative` (derived from the V2-PIN-6 negative suite by `poolcap/make_cap_negative.py`; every existing deposit gains the limits PDA) on the POOLCAP swap ELF: 249 of 249 passed, 212 negative and 37 positive, all signed. The new section 8 covers: unset limits on genesis and same-page deposits and with a prefunded PDA; single limit over and at; total over and at; pause and unpause; SPL single, total and pause; a deposit that omits the limits account, or puts in its place the System program, a copy of a valid image at another address, another pool's limits PDA, the vault, a trailing extra account, the limits account not last, or a malformed image; and the `AS2L` rejections (non-authority signer, authority not signing, wrong or Registry ProgramData, wrong limits address, another pool's limits account, wrong master, wrong System program, limits not writable, master writable, payer not writable on create, short, trailing and duplicate account lists, short or trailing data, wrong version, invalid paused flag, nonzero reserved bytes), authority `None` freezing the limits, and the previous authority rejected after an authority change while the new one succeeds. Each negative checks that no account changed.
* Lifecycle matrix `v2_poolcap_matrix` (derived from the V2-PIN-6 lifecycle matrix by `poolcap/make_cap_matrix.py`), SOL and SPL, bumps 241 and 254, exit 0 in all four runs:
  * `CAP_MODE=fresh`: the full genesis lifecycle (initialise, nine deposits, checkpoints, four transfers and withdrawals per asset with replay checks) on the POOLCAP ELF; the numbers above.
  * `CAP_MODE=upgrade`: the pools are created and filled by the V2-PIN-9 ELF, the program is then upgraded in place through the upgradeable loader (ExtendProgram, buffer, Upgrade, signed by the upgrade authority) to the POOLCAP ELF, and then: the PIN-9 deposit account list is rejected; three substitutions are rejected; an unset deposit succeeds; `AS2L` by a non-authority, with another ProgramData account and with authority `None` is rejected; single limit 5 units: 4 and 5 accepted, 6 rejected; total cap at the spendable balance plus 3 units: 4 rejected, 3 accepted, then 1 rejected; after a direct donation to the vault a deposit within the raised cap is rejected; paused deposits are rejected; then, with deposits paused and the pool over its cap, both checkpoints and every transfer and withdrawal run unchanged; finally the limits are cleared and a deposit succeeds.

Runs, logs and JSON results are under `poolcap/receipts/` (`logs/runs.tsv` has exit status, wall seconds, peak RSS in KiB and swaps for every step). The CPI path of `AS2L` (an authority that signs through a multisig program) has no test: LiteSVM here has no caller program for it.

## Translation and proofs

Recipe: `poolcap/host/emit_pool.sh capswap` (the swap job's Charon and Aeneas recipe, with `solmath_fields` included, on the swap tree plus the overlay; `poolcap/host/rebuild2.sh` records the order). Raw POOLCAP `Funs.lean` `5111141436d33568`; `Types.lean` and the extern template differ from the base emission only in declaration order and source line comments (checked block by block), so the POOLCAP functions are compiled on the base `Types`, staged as namespace `AspisV2Pool.Cap` (module `AspisV2PoolCap.Funs`, `425e4d5c`) by `poolcap/host/leancap.sh`.

`poolcap/gen_pool_parity_cap.py` compares the two translations function by function and refuses unless the changed functions are exactly three and every new function is a POOLCAP addition (`poolcap/changed-functions.tsv`):

* changed: `pair_forest_w24.process_pair_forest_deposit_w24`, `processor.dispatch_pool_instruction_v1`, `processor.process_instruction`;
* new (31): the `deposit_limits` module, `pair_forest_w24.enforce_deposit_limits_24`, `pair_forest_w24.process_pair_forest_deposit_limited_w24`, `processor.is_set_deposit_limits_gate_v1`;
* unchanged (603), each with a proved equality `Cap.f = f` in `poolcap/lean/PoolParityCap.lean`; no unchanged function calls a changed or new one.

`poolcap/lean/PoolCapSpec.lean` proves:

* (a) `PoolParityCap` covers every initialise, checkpoint and terminal-spend handler and everything they call, so the existing spend, custody and privacy theorems about those functions apply verbatim. `dispatch_base_shape` and `dispatch_cap_shape` show both dispatchers are one template, differing only in the deposit handler and in what happens to a magic that is none of AS2I, AS2D, AS2C, ASQ2 (base: `InvalidInstructionData`; POOLCAP: the `AS2L` test, then `InvalidInstructionData`), with the AS2I, AS2C and ASQ2 branches running the base handlers. `process_instruction_not_as2l`: for data that is not `AS2L` the entrypoint runs the base steps (CPI gate, length check, dispatch).
* (b) `deposit_ok_within_limits`: a deposit accepted by `process_pair_forest_deposit_limited_w24` read its limits account successfully and the transfer plan satisfies `LimitsHold` (not paused; amount at most the single limit; vault's spendable balance after the deposit at most the cap; zero meaning no limit). `deposit_entry`: the deposit entry passes the last account as the limits account.
* (c) `set_limits_ok`: `AS2L` succeeds only if `require_upgrade_authority_v1` accepted the ProgramData account `accounts[3]` and signer `accounts[2]`, and the limits account `accounts[1]` passed `plan_deposit_limits_account_v1` against the PDA of the authenticated master `accounts[0]`. `upgrade_authority_ok`: that check accepts only a signer whose key equals the key stored after option byte 1 in an upgradeable-loader-owned account at the Pool's ProgramData PDA. That the handler writes nothing else is read off its definition (its only `write_account_data_v1` call and its only CPI target `accounts[1]`); the model has no account-state frame in which to state it as a theorem.
* (d) `limited_ok_base_ok`: an accepted POOLCAP deposit is an accepted base deposit on the same accounts without the limits account, with the same final runtime; so every base deposit soundness and custody theorem applies to it. `limited_refusal`: a refused limits check returns before any CPI with the runtime unchanged.
* (e) Completeness now reads: a deposit that the base Pool accepts is accepted by the POOLCAP Pool only if the limits account is the pool's limits PDA, deposits are not paused, and the amount and resulting total are within the limits. The converse direction (that such a deposit is then accepted) is not proved here.

Compiles (capped scopes, one module each, fresh object directory): `AspisV2PoolCap.Funs` exit 0, 25.5 s, 2.10 GB peak; `PoolParityCap` (603 theorems) exit 0, 19.7 s, 2.94 GB; `PoolCapSpec` exit 0, 2.8 s, 2.79 GB; no swap; no `sorry`. `#print axioms` for every headline lists `propext`, `Classical.choice`, `Quot.sound` and opaque Pool externs only; every extern in the lists is already declared in the base Pool's `FunsExternal`/`TypesExternal`, so the overlay adds no axiom. The full axiom lists are in `receipts/logs/lean_poolcap.PoolCapSpec.log`.

## Clients

Every client that builds `AS2D` must append the limits PDA (read-only) as the last account, and should check the limits before sending:

* CLI wallet (`docs/v2-128/cli-wallet/src/main.rs`, `cmd_deposit`): `poolcap/make_cli_cap.py` adds the account and a pre-check through `deposit_limits_refusal_v1`, refusing with a plain message; not yet compiled against the POOLCAP crate.
* Browser wallet (`v2-browser-wallet/src/browser_flow_v2.rs`, `flow_deposit`) and the JS SDK: same account and pre-check.
* Relayer and SPL deposit cosigner (`hardenwire/service/src/bin/relayer_v2.rs`): the deposit account list and any account-count or account-set validation before co-signing.
* `aspis-pay` and any Rust SDK deposit builder; devnet and Edgenet helper scripts (`devnet5` to `devnet9`, `edgenetanon`, `v2_wallet_e2e.py`, `demo_server_v2.py`) and their tests; any scanner that checks the deposit account count.
* Operator tooling: a set-limits command (`AS2L`) in the setup tool, signed by the upgrade authority, and a read-only limits display.

Spends, checkpoints and initialisation need no client change.
