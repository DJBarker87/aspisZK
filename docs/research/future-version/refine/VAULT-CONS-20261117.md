# VAULT-CONS round 1 — conservation statement and mismatch list

Status: target not yet established.

ONE deliverable: a compiled **specification**, with the mismatch list below. **No conservation theorem is proved.** The only added Lean module is [AspisVaultConservationStatement1.lean](../lean/refine/AspisVaultConservationStatement1.lean). No old model, Rust, emission, library, contract or accepted theorem was changed. Out of scope: **proving conservation; the deployment observation; NULLIFIER and double-spend**. No deployment/key/wallet operation was performed.

Merged `origin/future-version` first: already current at `eaf1dc75faa7c457521011816931589f081d8bfe`. Read `/Users/dominic/ZK/AGENTS.md` completely, the local rules, [VAULT-CONFIG](VAULT-CONFIG-20261117.md), [ROUND13](VAULT-CONFIG-ROUND13.md), and the complete statements of `committed_sequence13`, `Transactions13`, `CommittedTrace13`, and `Root13`. The brief's X21 override applies: Pool emission **4d5140e0925**, source pin **25693841f3e**, rather than the superseded Pool hash/pin in the common instructions.

## Exact intended amount claim

For the selected canonical, clean, non-native legacy Token vault, at each root boundary, transaction boundary and whole committed interval:

```text
A_final + W = A_initial + D + U
```

All five quantities are mathematical natural numbers; there is no truncated subtraction or modular ledger sum. `A` decodes the eight little-endian bytes at `[64,72)` of an exactly 165-byte physical account. Its definition covers Initialized and Frozen. It returns `none` on any other length. This is an amount observation, not a replacement token-validity parser; the existing custody/live theorem supplies the other domain facts when its physical interpretation is instantiated. The raw decoder's equality to the source/SPL amount remains a proof obligation.

`D` counts successful, committed-effect Transfer/TransferChecked credits to the vault with a Pool invocation in their complete ancestry. `W` counts the corresponding debits from the vault. They must subsequently be proved to be the actual source deposit/withdrawal settlement transfers with the encoded requested amounts. This source attribution is **open**, not inferred from ancestry alone. `U` counts successful external Transfer/TransferChecked credits and **every MintTo/MintToChecked credit**, including a MintTo below a Pool ancestor. Self-transfers contribute zero in all three totals. Credits to other accounts and other program ids contribute zero. `U` is computed from explicit instruction occurrences; it is neither an arbitrary surplus nor the positive part of an endpoint residual. External debits, Burn/BurnChecked and other amount-changing instructions are not hidden in `U`: the proof must exclude them or account for a genuine source mismatch.

The exact legacy wire decoder handles tags 3, 12, 7 and 14, lengths 9/10, Transfer source/destination metas 0/1, TransferChecked 0/2, and MintTo destination meta 1. Successful execution must supply mint/decimals/authority validation. The decoder deliberately does not itself certify instruction success, the vault mint, account ownership, or observation completeness.

A receipt is **data only**: the actual instruction and ALL ancestor program ids. Lists retain occurrence order and duplicates. `Observations1` is indexed positionally by transaction, then root, then occurrence; equal roots occurring twice do not collapse into a function-map key. Every list must be the complete committed-effect trace for that occurrence. A successful child whose enclosing instruction/transaction rolls back contributes nothing. Root13's Pool constructors do not supply this receipt linkage. Constructing it from source logs and the adopted full SPL/runtime semantics is the first next-round obligation; no new `FaithfulConservation` hypothesis or contract is introduced here.

The compiled principal definition is `AspisRefine.Pool.VaultCons.VaultConservationStatement1` at **line 100**. It conjoins the unchanged round-13 domain evidence with `transactionBalances1` (line 85) and the whole-interval `Balance1` (line 75). The balance conjuncts are **goals**, never hypotheses of a theorem. This is a target predicate on an observed history, not a theorem universally asserting conservation for arbitrary supplied receipts. In particular, dropping the actual receipts from a real positive-credit history would make the amount clause false; compilation does not rule that out. The future refinement must construct the actual linked observations, identify D/W with source settlements, and prove the amount conjuncts from the retained domain evidence. Adding an assumed endpoint balance or a structure containing it is not an acceptable implementation.

The statement permits an arbitrary initial amount observed at the retained base. A faithful post-AS8I amount-zero observation specializes it to `A_initial = 0`; it is not assumed solely from `Initial11`, which carries no amount constraint. Empty transactions and the empty sequence have explicit list cases. At each transaction `before` and `after` are used; preprocessing is not silently identified with `entry`.

## Retained domain evidence and dependencies

The complete new definitions are reproduced below. No new theorem, axiom, or amount-effect contract was added, and no conservation fact occurs as a hypothesis. The principal predicate's operational conjuncts have precisely these justifications:

1. `pool, system, token, mint, pda, key`, the physical initial image, `ts`, endpoints and positional observations are data parameters. Occurrence identity and complete physical linkage remain application obligations. None is a budget, liability value or assumed token balance change.
2. `Initial11 token mint pda initial`: unchanged successful round-1 parser/configuration domain (Token program owner/id, mint, PDA authority, no delegate, allowance zero, no close authority, non-native). `Canonical11 pool pda`: the unchanged canonical PDA target fact. `token ≠ system`: the existing program-distinctness precondition. No word-width assumption is added.
3. `∀ t ∈ ts, CommittedTrace13 ... t`: unchanged committed-success evidence, instruction/root identity, entry-to-tentative threading, every `Root13`/`RootSuccess`, and raw RUNTIME-CUSTODY21 `preprocess13`. Every terminal/handler/non-Pool constructor is retained **without modifying its contracts**. Their full expansion is [ROUND13, Every hypothesis](VAULT-CONFIG-ROUND13.md#every-hypothesis-and-its-justification) and [Root13:20](../lean/refine/AspisVaultRootSequence13.lean#L20). This retains SDK/account-read/write/builder rows, primitive invoke interpretations, RuntimeFaithful31/RuntimeFaithfulPool6, SPL/runtime projections, **pending EntryOwner**, nested-source equations and non-Pool origin linkage. `Root13` is not renamed an amount theorem.
4. `Transactions13 ts before after` and `before key = initial`: unchanged actual transaction endpoint identities, including the empty sequence. These are trace/base preconditions, not conservation conclusions.
5. `committed_sequence13` at [TransactionSequence13:122](../lean/refine/AspisVaultTransactionSequence13.lean#L122) is reused as the custody/live foundation; it is not re-proved or misreported as conserving amount. Its `custodyConfigurationBytes` **excludes `[64,72)`**. The state-byte None specialization is unnecessary for this amount statement because the decoder supports Frozen.
6. Failed transactions are outside this committed-success statement. Their later extension must retain the separate **pending RuntimeAtomic6** (and distinguish physical fees from token amount). `failed_transaction13` proves only the custody/state projection. No rollback premise was silently adopted or discharged.

## Mismatch list

Classification: **excluded (conditional proved fact)** identifies an existing theorem and its retained contracts; **needs proof** is a next-round source/arithmetic/composition task; **real interface gap** identifies information absent from the currently imported packages. These classifications are not deployment measurements.

| Item | Classification and exact disposition |
|---|---|
| Custody implies conservation | **Real interface gap.** `committed_sequence13` and `PackedEffect11` deliberately omit amount values. `RuntimeCpi.poolTokenTransferChecked` allows arbitrary eight replacement bytes; `SPL_LEGACY_EXEC21.poolAmount12` likewise projects byte locations only. No implication from these weak projections to an exact debit/credit is established. Use the already adopted full SPL-LEGACY-EXEC21 semantics through a justified instruction-level arithmetic projection in the next round; do not assume the final balance. |
| Physical receipt completeness, success and ancestry | **Real interface gap.** `Root13.terminal`/`.handler` do not constrain their `events` argument; `Step11` has no instruction data/metas/encoded amount. The new raw `Receipt1` data must be linked to computed source logs and complete runtime instruction occurrences. A list length match alone is insufficient. Root/transaction ids, identical repeated roots, failed child rollback, all CPI descendants and matching Token image must be linked. |
| Deposit requested amount vs actual token credit | **Needs proof.** X21 `vault.rs:331–367` uses checked source subtraction, vault addition and an encoded u64 converted from u32; `validate_exact_deposit_delta_v1:719–748` checks refreshed values. `deposit_plan_safe` (AspisVaultTransferPlans:24) and `deposit_shape12` (AspisVaultPoolSource12:126) already establish source-derived safe instruction/log shape, **not its mathematical delta**. Prove encoded amount equality, no-wrap/range facts, read-back occurrence identity and exact physical credit. |
| Withdrawal amount, optional/private terminal path | **Needs proof.** `vault.rs:617–651,682–711` constructs checked deltas and validates read-back. `terminal_domain8` (AspisVaultTerminalToken8:117) proves actual TransferChecked source/destination shape and distinctness; `terminal_plan_safe` (TransferPlans:59) covers an optional plan, including no-transfer cases. Prove the requested amount equals W, and a private/no-plan terminal contributes zero rather than a synthetic withdrawal. |
| Source aliases/self-transfer | **Excluded in the relevant proved withdrawal domain; remaining accounting proof needed.** `identity_domain8` (TerminalToken8:86) and `terminal_domain8` derive `source.key ≠ dest.key` for successful withdrawal plans. General SPL self-transfer remains possible outside Pool and is zero in `contribution1`, matching the adopted SPL row's explicit self-transfer clause. Do not count its encoded amount as an actual credit or debit. Deposit alias/rejection and exact-delta behavior still need source proof; no distinctness is assumed from account position alone. |
| Direct incoming transfer/donation | **Needs proof, included in U.** Both unchecked tag 3 and checked tag 12 are decoded. It would be false to demand `A_final + W = A_initial + D` in the presence of such a credit. The incoming source need not have the Pool PDA authority. Mint equality and successful checked arithmetic come from the full SPL semantics, not this wire decoder. |
| MintTo/MintToChecked directly into vault | **Needs proof, included in U regardless of ancestry.** Tags 7/14 use destination meta 1; mint account meta 0 is not a token source. Clean vault configuration does not exclude a live mint authority. No initial mint-authority-None restriction is introduced. Mint authority validation, current mint identity, checked addition and physical bytes must be linked to the adopted SPL semantics. **Omitting MintTo from U would be a real statement error.** |
| External transfer-out and Burn/BurnChecked | **Partly excluded by proved signer provenance; arithmetic classification still needs proof.** `nonPool_signer_absent11` (AspisVaultNonPool11:13) proves no PDA signer under its canonical/origin/nested-call contracts. Clean custody excludes delegate/close authority. The adopted full SPL row states strict debits are Transfer/TransferChecked or Burn/BurnChecked and need authority/delegate validation. Compose these facts for absence of a non-Pool debit; the amount-free `custodySplit11` alone does not do it. Pool burns must separately be excluded from the complete computed logs (safe Token tags 12/18 for the covered source paths), not assumed away in U. |
| “Non-Pool root invokes Pool, which signs a debit” | **Excluded for this pinned dispatcher under retained contracts.** An external top-level program does not by itself exclude a Pool ancestor; use the full ancestor list, never just the root id. `nested_no_calls11` (AspisVaultNestedGate11:16) proves the nested Pool dispatcher rejects before CPI/WRITE; `nonPool_signer_absent11` composes it with origin linkage. Thus the proposed successful nested debit cannot occur in this source domain. If an observed transfer has Pool ancestry, the ledger attributes it to the Pool D/W bucket, never U merely because its outer root id differs. Such a successful nested trace would contradict the current source/runtime occurrence evidence and must be reported, not silently reclassified. |
| Delegate, authority replacement, close/reinitialize | **Excluded conditionally by existing custody theorem.** `committed_sequence13` preserves the initial custody bytes at roots/transactions/endpoints, with `Root13` runtime/source premises and pending EntryOwner. Round-1 validators enforce clean initialization. This prevents importing arbitrary delegate or close authority into the amount proof. It does not alone exclude an amount-only debit. |
| Fees, rent, nonce preprocessing, lamports | **Excluded from token amount by retained raw preprocessing contract; projection needs proof.** `preprocess13` preserves owner/data except System-owned nonce data. Token≠System and the custody-derived owner therefore give unchanged vault bytes from `before` to `entry`; `preprocessing_split13` proves only custody/state projections, so add the amount projection next. Lamport fees/rent/refunds are not SPL amounts. `is_native=false` excludes SyncNative/wrapped-native reserve semantics from the initial domain. No whole-lamport conservation claim is made. |
| Freeze/Thaw; parser rejects Frozen | **Real domain mismatch addressed in the statement; decoder proof needed.** `vault.rs:172–204` accepts only Initialized. `committed_sequence13` permits Frozen and gives a matching-mint-authorised Freeze/Thaw witness for changed state; its initial-None specialization needs an actual complete mint-authority history. The new raw amount decoder therefore does not call that parser. Prove SPL Freeze/Thaw leaves amount unchanged and raw decoding agrees with all successful source parses. Do not add initial freeze authority None merely to avoid this case. |
| Wrong mint, Token-2022, native token | **Excluded from the selected clean initial domain and preserved custody, conditionally.** `Initial11`, round-1 checked validators and `committed_sequence13` retain the legacy program owner and mint and non-native flags. Decoder receipt linkage must still identify actual successful instructions of this Token program and mint; arbitrary bytes with tag 12 are not evidence. Extensions/transfer fees are not silently treated as legacy arithmetic. |
| Pool AS8I/AS8C/AS8D/ASQ8 and other handlers | **Configuration coverage proved; amount coverage needs proof.** `Root13` covers terminal, other handler and non-Pool cases. `handler_custody_freeze12` (AspisVaultPoolHandlers12:25) and source-shape theorems cover the nonterminal writes. `poolAmount12` leaves amount bytes unconstrained. Initialization on an already initialized vault returns without a new creation (VAULT-CONFIG round 1); do not count an initialization CPI as a deposit or assume every AS8I resets amount. All handlers' exact amount effects must be derived. |
| Verifier/System/foreign writes | **Partial frame facts already proved/retained; needs amount fold proof.** Runtime foreign-owner frames and actual account WRITE exclusion used by rounds 8/12 retain complete data where applicable. A verifier CPI is not a Token settlement. Prove those exact fold occurrences preserve the amount bytes, using the same primitive interpretation parameters as the successful endpoint rows; do not infer this from the name “verifier”. |
| Overflow/underflow; total >u64; zero values | **Needs proof.** Token and planner checks reject overflow/underflow; u32→u64 conversion must be related to Nat and instruction bytes. Individual successful account values fit u64, but sums over arbitrarily long histories need not; ledger sums use Nat. Zero transfers contribute zero; withdrawal rejects amount zero at `vault.rs:451–453`. No width axiom or machine arithmetic simplification is introduced. |
| Returned Token error, outer abort/divergence, failed transaction | **Needs proof for failure extension; current successful domain explicit.** Retain computed returned-error records for runtime interpretation, exclude rolled-back effects from receipts. Successful-root endpoint rows do not prove failed-transaction rollback. Pending RuntimeAtomic6 is separate; do not use `failed_transaction13` as an amount theorem. Source rejection/abort cannot be assigned an invented successful token receipt. |
| Initial amount zero and deployment | **Deployment observation out of scope.** Round-1 checked AS8I observation includes amount zero, but `Initial11` omits it and the base may be a retained later funded slot. The statement carries the observed A_initial. Physical borrowed/copy linkage, actual vault address/bump, Token/runtime deployed image and history remain release inputs. No conservation result or deployment measurement is claimed here. |
| Liability, NULLIFIER, double-spend and security result | **Out of scope.** An amount ledger alone does not relate W to authorized note liabilities, establish NULLIFIER uniqueness, double-spend exclusion, deployment identity, or the composed security target. No such conclusion is hidden in D/W naming. |

## Full compiled definitions

The following is the complete new source (including its dependency-audit directives), not a proof script containing a placeholder. The unchanged operational package expansion is cited above and in the round-13 record.

```lean
import AspisVaultTransactionSequence13

/-! VAULT-CONS round 1: a specification, NOT a conservation theorem.
Receipts below are raw observations. Their complete physical/source linkage is
an open obligation; no contract or hypothesis asserting conservation is added.
The target is not asserted for arbitrary, invented receipt lists. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

/-- Mathematical little-endian decoding, with no machine-word arithmetic. -/
def littleEndian1 : List U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * littleEndian1 bs

/-- Amount is independent of Initialized/Frozen. Short/long images are outside
this observation's domain, rather than silently decoding a missing byte as 0. -/
def vaultAmount1 (a : account_write.AccountCopyV1) : Option Nat :=
  if a.copied_data.deref.val.length = 165 then
    some (littleEndian1 ((a.copied_data.deref.val.drop 64).take 8))
  else none

/-- Raw successful, committed-effect instruction observation: instruction and
ALL invoking ancestors. Occurrences are positional list entries (duplicates
are retained). Excluding rolled-back child effects needs runtime linkage. -/
abbrev Receipt1 := solana_instruction.Instruction × List solana_pubkey.Pubkey

/-- Raw AccountMeta lookup; not an AccountInfo name or a token authority. -/
def metaKey1 (ix : solana_instruction.Instruction) (n : Nat) : Option solana_pubkey.Pubkey :=
  (ix.accounts.slice.val[n]?).map (fun m => m.pubkey)

/-- Exact legacy Transfer (3), TransferChecked (12), MintTo (7), MintToChecked
(14) wire shape. MintTo's account 0 is the mint, not a debited token account.
Instruction success supplies mint/decimals/authority checks in later proofs. -/
def decodedFlow1 (r : Receipt1) : Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) := do
  let ix := r.1
  let tag ← ix.data.slice.val.head?
  let checked := tag = 12#u8 ∨ tag = 14#u8
  if ix.data.slice.val.length ≠ (if checked then 10 else 9) then none else do
    let amount := littleEndian1 ((ix.data.slice.val.drop 1).take 8)
    if tag = 3#u8 ∨ tag = 12#u8 then
      let source ← metaKey1 ix 0
      let destination ← metaKey1 ix (if tag = 12#u8 then 2 else 1)
      some (false, some source, destination, amount)
    else if tag = 7#u8 ∨ tag = 14#u8 then
      let destination ← metaKey1 ix 1
      some (true, none, destination, amount)
    else none

/-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
excluding them is a required conservation proof obligation. -/
def contribution1 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  if r.1.program_id ≠ token then (0,0,0) else
  match decodedFlow1 r with
  | none => (0,0,0)
  | some (minted,source,destination,amount) =>
    if minted then (0,0,if destination = key then amount else 0)
    else if source = some destination then (0,0,0)
    else if pool ∈ r.2 then
      (if destination = key then amount else 0,
       if source = some key then amount else 0,0)
    else (0,0,if destination = key then amount else 0)

def totals1 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  rs.foldl (fun a r => let b := contribution1 pool token key r
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)

/-- No truncated Nat subtraction and no wraparound. Existential amounts must
be exactly the two raw physical amount observations. -/
def Balance1 (pool token key : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
    b + (totals1 pool token key rs).2.1 =
      a + (totals1 pool token key rs).1 + (totals1 pool token key rs).2.2

/-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
identical observations cannot collapse into one map entry. -/
abbrev Observations1 := List (List (List Receipt1))

def transactionBalances1 (pool token key : solana_pubkey.Pubkey) :
    List ObservedTransaction13 → Observations1 → Prop
  | [], [] => True
  | t :: ts, rs :: rss =>
      rs.length = t.2.length ∧
      List.Forall₂ (fun r receipts => Balance1 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
      Balance1 pool token key t.1.before t.1.after rs.flatten ∧
      transactionBalances1 pool token key ts rss
  | _, _ => False

/-- ONE target predicate: the accepted round-13 operational domain, plus the
amount claim at every root, every transaction and the complete interval.
This definition does not prove the predicate inhabited. Raw receipt linkage,
D/W source attribution and amount semantics remain explicit record obligations.
No conservation conclusion is used as a premise or adopted runtime contract. -/
def VaultConservationStatement1 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  Transactions13 ts before after ∧ before key = initial ∧
  transactionBalances1 pool token key ts observations ∧
  Balance1 pool token key before after observations.flatten.flatten

set_option pp.fullNames true
set_option pp.piBinderNames true
#print VaultConservationStatement1
#print Balance1
#print axioms littleEndian1
#print axioms vaultAmount1
#print axioms decodedFlow1
#print axioms contribution1
#print axioms totals1
#print axioms Balance1
#print axioms transactionBalances1
#print axioms VaultConservationStatement1
end AspisRefine.Pool.VaultCons
end
```

## Validation and retained evidence

[COMPILES](VAULT-CONS-20261117-COMPILES.json) records both attempts, exact command, committed source revision/SHA256, expanded LEAN_PATH, complete stdout/stderr, exit, `/usr/bin/time -v`, cgroup peak/events/limits, admission and slot. [AXIOMS](VAULT-CONS-20261117-AXIOMS.json) contains all eight final definition audits and every external label's pinned declaration/trust-row provenance, reused from the round-13 map. There is **no new theorem** to audit. All final audits use only propext, Classical.choice, Quot.sound and 72 pinned emitted external labels; there is no final forbidden/unmapped axiom. Definition dependency audits certify elaboration dependencies, not conservation.

| Attempt | Exact module | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---|---:|---:|---:|---:|
| VAULT-CONS-r1-statement-01 | AspisVaultConservationStatement1 | f7a64d78a47 | 1 | 0:01.81 | 4696644 | 0 |
| VAULT-CONS-r1-statement-02 | AspisVaultConservationStatement1 | 94ff4691487 | 0 | 0:01.76 | 4707720 | 0 |

Draft 01 needed classical decidability for abstract public keys; draft error-recovery audits are retained as failure evidence only. Attempt 02 supplies the local classical instance and is the final compiled source. The first script exported the correct literal X21 path but printed an empty path line; the corrected final script prints the full actual path. No memory failure, cap increase or unchanged rerun occurred.

Final source SHA256: `064fd16b126bca86929774e4d303ff470e8208deebcca33b0d55e71ae36dbaac`.

Every compile used a separate `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180 bash W/p0/vcons/compile.sh` after an immediate HOLD-absent check; `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. Serial scopes only; the wrapper's recorded admission check controls aggregate reservation. The fresh lane is `W/p0/vcons`, overlay **W/p0/vcons/objs-x21**. Full path:

```text
W/p0/vcons/objs-x21:W/state-rekey/objs-x21:W/p0/rekey/objs-x21:W/p0/vault/objs-x21:$(cat W/x21env/env/lean_path_joint.txt)
```

All dependency overlays are read-only references; no object tree was copied and no file deleted. Source/script replacement used `.new` and rename. [REUSE](VAULT-CONS-20261117-REUSE.json) freshly checks all 1,118 round-13 dependency source hashes locally and 1,365 host fingerprints (resolved objects, available host sources, raw emissions and sealed X21 program artifacts) against the accepted round-13 records; all match. This reuses the accepted focused X21 closure and receipts, not a new full release replay. The direct imported module `AspisVaultTransactionSequence13` is included in those checked fingerprints. Raw Pool Funs/Types match `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`; verifier hashes match the brief. Lane footprint at evidence capture: 166,568 bytes. No package-wide replay, generated certificate, SBF/Rust rebuild, deployment observation or unrelated runtime suite was run.

Landing review: `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`, captured in [LANDING](VAULT-CONS-20261117-LANDING.json). X21 is the applicable Pool-dependent check; its legacy bind/X20 diagnostics do not override the cutover. Landing review is evidence consistency, not acceptance of conservation.

## Handoff

Established: the exact conservation target and amount/flow accounting definitions elaborate in X21, with D/W/U, self-transfer and MintTo treatment explicit and positional root/transaction occurrence lists. The mismatch list distinguishes existing conditional custody/source facts from missing amount semantics and actual observation linkage. **No conservation theorem or physical deployment instance is established.**

Assumptions retained: the unchanged round-13 source/runtime/SDK operational domain, canonical and clean initial-image facts, physical occurrence/decoder linkage, preprocessing interpretation and pending EntryOwner. Pending RuntimeAtomic6 belongs only to the future failed-transaction extension. No new axiom, word-width premise, preservation contract or conclusion-carrying hypothesis was added.

Validation run: one clean focused X21 statement compile and eight final definition dependency audits; one failed draft retained. Reused: freshly fingerprinted accepted round-13 dependency/axiom maps and sealed X21 environment. Remaining blocker: complete physical/source receipt linkage and exact primitive/planner amount effects; custody-only projections are insufficient. Next deliverable: prove raw amount/source decoding and source-attributed deposit/withdrawal effects against full adopted SPL semantics, then compose them over the existing root/transaction threading.

Status: target not yet established.

## Lead review of round 1 (zk-11, 17 November 2026)

Accepted. 1/1 clean in X21. The target is compiled as goals, not hypotheses: VaultConservationStatement1 (line 100), with D/W/U, the treatment of self-transfers and MintTo, and positional occurrence lists. The mismatch list is thorough. Each row is classified and cited, and it correctly places the parser's rejection of a Frozen vault, and MintTo, inside U.
The two REAL interface gaps are the agenda:
(G1) AMOUNT SEMANTICS. The adopted Token projections in use (poolTokenTransferChecked, poolAmount12) fix byte LOCATIONS only, not amount values. A projection of the adopted SPL-LEGACY-EXEC21 is needed for the amount effect of each legacy Token instruction on an Initialized account: Transfer/TransferChecked subtracts from the source and adds to the destination (checked); MintTo/MintToChecked adds; Burn/BurnChecked subtracts; every other instruction leaves the amount unchanged. This projects the row already adopted (legacy Token executes as its source), so it adds no new trust, provided it quotes the row and cites the pinned spl-token processor source.
(G2) RECEIPT COMPLETENESS. Root13's events are unconstrained. The link from the complete runtime trace to the complete list of instruction occurrences is the job of the ADOPTED RuntimeFaithful31 (an exhaustive endpoint fold of the combined log) and RuntimeFaithfulPool6. That is round 3.
Next, round 2, ONE deliverable: G1, the amount-effect projection with a satisfier and a violator, plus the per-instruction amount lemmas on the vault's account (contribution1 agrees with the projected effect). Arithmetic is in Nat with a u64 bound per account.
Status: target not yet established.


## Round 2 — source counterexamples to the requested universal claims

Status: target not yet established. G1 is **not closed**. No amount-effect contract or per-instruction theorem is claimed. Origin was fetched and merged first (fast-forward from `1de2268b18c` to `5b9da6b7bab`). The requested statement, read literally over Initialized legacy accounts, is false. Per the binding false-obligation rule and AGENTS.md security sections 2–4, work on that obligation stopped rather than introducing a false trust projection or silently changing its domain.

### Counterexample 1: Initialized does not imply non-native

The accepted Token source reference is `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, matching the round-10/11 source hashes. [process_sync_native, processor.rs:756–784](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L756) unpacks the account (770), accepts `is_native.is_some()` (772), computes `lamports.checked_sub(current_rent_reserve)` (773–776), assigns it to `amount` (778), and packs (783). An Initialized native Token-owned writable account with amount 0 and lamports `R+1`, where R is the current rent reserve, successfully becomes amount 1. All arithmetic fits u64; checked subtraction succeeds. This is an ordinary amount-byte change by an instruction outside the six named transfer/mint/burn variants.

[Account packing, state.rs:131–178](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/interface/src/state.rs#L131) places the little-endian amount in `[64,72)` (136,140,160,173). Initialized is the state variant at 189–191, independent of the native-option field. Thus the proposed unchanged-byte conclusion is false on its stated Initialized domain. This does **not** refute round 1's selected non-native vault target: `Initial11` already includes non-native. It refutes the broader requested projection. Recommendation: explicitly scope the projection to existing Initialized **non-native** accounts, or include the native SyncNative/close cases in its full-domain split. The adopted row itself explicitly says “existing, initialized, non-native token account”; its complete operative text remains quoted verbatim in `AspisVaultFreezeGap10.lean:11–25`.

### Counterexample 2: contribution1 deliberately omits debits outside W

Even on Initialized non-native accounts, unqualified equality between round 1's D/W/U contribution and every projected instruction delta is false. Take a clean account with amount 1, matching initialized mint with supply 1, and successful owner authorization for Burn amount 1. [process_burn, processor.rs:585–667](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L585) checks sufficient funds (607–609), validates authority (620–647), subtracts 1 from source and supply (655–662), and packs (664–665). The post amount is 0. BurnChecked has the same effect after its decimals check (614–618).

`decodedFlow1` (`AspisVaultConservationStatement1.lean:38`) handles only tags 3/12/7/14, so Burn/BurnChecked return `none`. `contribution1` (57) is `(0,0,0)` for either, independently of ancestry. A claimed single-occurrence balance equality would be `0 + 0 = 1 + 0 + 0`, false. An external distinct-source transfer-out similarly has zero D/W/U despite a strict debit. This omission is explicit in round 1's comments and mismatch list; it is an exclusion obligation, not a bug to repair by changing its accepted definitions. Recommendation: per-instruction lemmas should expose these unmatched debits, with equality stated for the accounted cases; a later source/runtime theorem must exclude those occurrences for the selected vault. No burn-exclusion assumption has been adopted here.

### Evidence, validation and scope

[ROUND2-FINDING](VAULT-CONS-ROUND2-FINDING.json) records exact reference hashes, line ranges, natural-number/byte witnesses and the false arithmetic equation. The two source files were freshly downloaded and SHA256-checked against `VAULT-CONFIG-ROUND11-SOURCES.json`: processor `400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1`; state `7b0b7bacf9610e0cb7b6182b70b9aa4b036a227c916d7a166e93ae666b5b8cf5`. A tiny Python check evaluated the amount bytes; this is source inspection plus arithmetic evidence, **not** a validator replay, emitted-code refinement or formal proof. The reference is not a measured deployed Tokenkeg image.

No Lean file, theorem, hypothesis, axiom or existing model definition was added or changed. No compile was launched, hence no new X21 compile receipt or axiom audit exists. Accepted round-1/13 receipts remain historical evidence only; they do not establish the requested G1 projection. No unchanged gate was rerun. An initial `review_landing.py --help` invocation was interpreted as revision arguments and returned `TRIAL MERGE CONFLICTS`; the actual requested revision check is recorded separately. No wallet/key or deployment operation occurred.

Out of scope: **G2 receipt completeness (round 3); the composed conservation proof; the deployment observation; NULLIFIER and double-spend**. Next deliverable requires resolving the two explicit statement issues above, then proving the corrected amount projection and per-instruction classification in X21. No security target or accepted round-1 definition was weakened.

Handoff: established source counterexamples to the literal universal unchanged-amount clause and universal D/W/U agreement clause; no G1 closure. No trust added. Validation run: fresh source hash checks and tiny byte arithmetic; existing compiles reused only as prior context. Remaining blocker: the requested statements are false on their stated domains. Recommended next deliverable: non-native amount contract and honest per-case classification, retaining unmatched-debit obligations for source exclusion. Status: target not yet established.

Landing review: [ROUND2-LANDING](VAULT-CONS-ROUND2-LANDING.json), exact requested command, exit 0 at `aedb6228e78`. It reports zero Lean files and zero X21 compiles; this supplies no Pool-dependent proof credit. The sole modified pre-existing file is this explicitly requested Round 2 append.

## Lead review of round 2 (zk-11, 17 November 2026)

Accepted as a correct STOP. Both counterexamples are against MY brief, not the source.
(1) SyncNative changes the amount of an Initialized NATIVE account, so "every other instruction leaves the amount unchanged" is false in general. The vault is non-native: is_native is None in round 1's Clean, and committed_sequence13 preserves it. So the projection is restricted to NON-NATIVE accounts.
(2) Burn decreases the amount while round 1's contribution1 gives zero, so universal contribution/delta equality is false. That is intended: a Burn of the vault is an UNMATCHED DEBIT, to be excluded by custody (a Burn needs the owner's or delegate's signature; the owner is the PDA, there is no delegate, and nonPool_signer_absent11 / Pool source shape mean no Burn is issued).
Round 3 (G1 restated, the lane's recommendation): the amount-effect projection for NON-NATIVE Initialized accounts, ENUMERATING every legacy instruction that can change bytes 64..72: Transfer(Checked), MintTo(Checked), Burn(Checked), plus any others found in the pinned processor, including CloseAccount's effect on data. Per-case lemmas give delta = contribution1 for the matched kinds, and expose the unmatched debits (Burn, any other) explicitly for the later custody exclusion.
Status: target not yet established.


## Round 3 — G1 non-native amount-effect projection

Status: target not yet established. **ONE deliverable: G1’s successful-instruction amount projection and explicit accounting classification.** This is a conditional projection of the adopted SPL-LEGACY-EXEC21 row, not a proof of the external Token processor, G2, a conservation composition, or a deployed instance. New Lean/evidence files only; the sole pre-existing-file change is this explicitly requested append. No old model, source, contract, emitted file or accepted round-1 definition changed.

Fetched and merged `origin/future-version` first, fast-forward `96a3b1617ed → 523676b9c38`. Read the complete binding AGENTS rules, round-2 lead review, VAULT-CONFIG record, ROUND13 and the actual `committed_sequence13`, `Transactions13`, `CommittedTrace13`, `Root13` statements. Round 13 remains the unchanged custody/live foundation, including pending EntryOwner and the separate pending RuntimeAtomic6 failed case. It supplies **no amount equation and no receipt linkage**; no new composition with it is claimed here. In particular, Frozen states permitted by round 13 still need a later amount-domain extension or explicit caller split; no initial freeze-authority-None assumption is introduced.

### Adopted row and exact projection

The keyed [contract](../lean/refine/contracts/SPL_LEGACY_EXEC21_amountEffect3.lean) quotes the adopted row verbatim:

```text
For the measured, deployed legacy Tokenkeg program, its successful instructions
have the SPL Token state-transition semantics. In particular, for an existing,
initialized, non-native token account whose token authority is the canonical
Pool PDA (not a multisig or the system/incinerator special owner), a strict
decrease in its amount at a token instruction is a Transfer/TransferChecked or
Burn/BurnChecked from that account. Authority validation succeeds for its
owner or its recorded delegate; for the delegate, the delegated allowance must
cover the amount. For this non-multisig authority, validation requires the
runtime signer privilege. Transfer to a distinct destination of the same mint
subtracts the encoded amount from source and adds it to destination, with
checked arithmetic; self-transfer does not create a strict debit. An error
rolls back that instruction's changes. Token data cannot be changed directly
by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
image must be linked to these semantics at release.
```

`AspisContracts.SPL_LEGACY_EXEC21.amountEffect3` is defined inside the `AspisX2` namespace section of [AspisVaultAmountEffect3.lean:132](../lean/refine/AspisVaultAmountEffect3.lean#L132). The keyed file imports/prints it, following the accepted facade pattern to avoid read-only X21 contracts-directory shadowing. It is a **Prop-valued contract hypothesis**, never an axiom. Its complete source and all local definitions are in [STATEMENTS](VAULT-CONS-ROUND3-STATEMENTS.md); the final printed contract is in [COMPILES](VAULT-CONS-ROUND3-COMPILES.json), `contract-02` stdout.

The interpretation parameter `exec : Instruction → PhysicalAccountState → Option PhysicalAccountState` returns `some after` only for the successful, committed-effect instruction occurrence represented by `r.1`. Actual signer, account-info/meta/borrow identity, runtime/CPI and receipt-occurrence linkage remain for G2/release instantiation. The contract quantifies **every receipt, before/after state and selected key** on its explicit domain; it does not accept a selected safe log or an endpoint balance.

`NonNative3 token account` requires physical owner=the selected legacy Token program, exact data length 165, state byte 108=Initialized, and the four-byte native-option tag at 109..113=0. Further validity, mint, decimals, authority and range checks are supplied by successful Token execution, not postulated as a new amount theorem. No clean-authority, PDA, delegate absence, no-burn, distinct-source, no-close, or Pool-ancestry restriction is used. No PlatformWord64 premise is added.

`instructionOp3` extends round 1’s exact `decodedFlow1` with source-prefix decoding, without altering it. Raw `movement3` gives a (credit,debit) pair in Nat. `RawEffect3` retains the exact raw amount observations, per-account `< 2^64` bounds and the instruction-level checked equation; zero/irrelevant movements also retain the actual eight amount bytes. This is the authorized primitive semantics projection, **not a D/W/U equation**. The close-source alternative instead requires pre-amount zero and post-data `[]`; `vaultAmount1 after = none` follows, rather than being relabeled `some 0`. `ledgerValue3` uses numeric zero for that deletion solely in the augmented arithmetic equation; the principal theorem also returns `RawEffect3` so destruction remains visible. It cannot be used to infer a surviving account.

### Complete source case enumeration

Reference is the same accepted Token source revision `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, not a measured deployment. Processor SHA256 is `400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1`; account packing `state.rs:131–178` is `7b0b7bacf9610e0cb7b6182b70b9aa4b036a227c916d7a166e93ae666b5b8cf5`. Both freshly match the accepted round-11/2 source receipts. Packing places the eight little-endian amount bytes at [64,72). All source hashes, resolved registry decoder and the concrete suffix example are in [SOURCES](VAULT-CONS-ROUND3-SOURCES.json).

| Wire tags | Legacy instructions | Pinned processor lines | Successful effect on this existing non-native Initialized account |
|---|---|---|---|
| 0,20 | InitializeMint / InitializeMint2 | [27–80](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L27) | The write target must pack as an 82-byte Mint, so cannot be this existing 165-byte token account. Other positions do not write its amount. |
| 1,16,18 | InitializeAccount / InitializeAccount2 / InitializeAccount3 | [83–171](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L83) | An already Initialized target rejects at 108–111; on any other account, this amount is unchanged. Initializing an uninitialized account is outside the stated domain. |
| 2,19 | InitializeMultisig / InitializeMultisig2 | [173–224](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L173) | The write target packs as a 355-byte Multisig; it cannot be this 165-byte token account. |
| 3,12 | Transfer / TransferChecked | [227–341](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L227) | Distinct source loses encoded n, destination gains n, checked subtraction/addition 313–320; self-transfer returns at 307–310. Mint, decimals, signer and delegate checks remain source success requirements. Other accounts unchanged. |
| 4,13 | Approve / ApproveChecked | [344–391](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L344) | Only delegate/allowance fields change, then the same amount is packed. |
| 5 | Revoke | [395–419](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L395) | Clears delegate/allowance; packs the same amount. |
| 6 | SetAuthority | [423–517](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L423) | Token owner/close authority or mint authorities change; token amount is packed unchanged. |
| 7,14 | MintTo / MintToChecked | [521–582](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L521) | Checked addition to destination amount 566–580, and mint supply; other token amounts unchanged. Destination native/frozen and authority/decimals checks are retained by successful execution. |
| 8,15 | Burn / BurnChecked | [586–667](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L586) | Checked subtraction from source amount and mint supply 655–665. EXPLICIT UNMATCHED DEBIT, independent of Pool ancestry; no burn exclusion is assumed. |
| 9 | CloseAccount | [671–709](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L671) | Selected non-native source must have amount ZERO (682–684). Moves lamports, then deletes account data: on-chain resize(0), 1041–1045; host-test branch zero-fills and retains length, 1030–1038. Selected destination gains lamports only. Data deletion is retained separately; it is not a surviving zero token account. |
| 10,11 | FreezeAccount / ThawAccount | [713–753](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L713) | Only state byte is changed before packing the same amount. With an Initialized selected target, Thaw rejects; either may succeed on a different target. Frozen inputs are outside this round’s principal domain. |
| 17 | SyncNative | [757–784](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L757) | Selected non-native target rejects at 779–781; success on another native account leaves this amount unchanged. Round-2 native 0→1 witness remains the guard counterexample. |
| 21 | GetAccountDataSize | [789–801](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L789) | Reads mint and writes return data; no account amount write. |
| 22 | InitializeImmutableOwner | [805–813](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L805) | Selected initialized target rejects; otherwise only a log, no amount write. |
| 23 | AmountToUiAmount | [818–833](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L818) | Reads mint and writes return data; no amount write. |
| 24 | UiAmountToAmount | [837–852](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L837) | Reads mint and writes return data; no amount write. |

The dispatch at processor.rs:855–972 and its actual decoder exhaust tags 0..24. Unknown tags reject. An important source-resolution check: the pinned `program/src/instruction.rs` re-exports **registry spl-token-interface 2.0.0**, selected by that program’s Cargo.toml and Cargo.lock. The checked crate checksum is `8c564ac05a7c8d8b12e988a37d82695b5ba4db376d07ea98bc4882c81f96c7f3`; its instruction.rs SHA256 is `7f6f247b549e11d07c83059bad918bb2d0a78824867f961a10b239a9880a1a15`. The repository’s workspace interface is 3.0.0 and includes additional variants 38/45/255; it is **not this processor’s dependency**, so those are not silently counted as successful legacy cases. Registry 2.0.0’s state.rs is byte-for-byte the accepted packing reference. No crate build or deployment replay was needed for this source inspection.

These cases find no other successful positive amount writer on the requested domain. Initialization can reset an *uninitialized* target but rejects this existing initialized target. Close deletes data but can only remove numeric zero in the non-native domain. The host-only close test branch differs from the requested on-chain data effect and is explicitly not the contract’s target.

### Amount classification, source-domain split and witnesses

The principal theorem [amount_projection3](../lean/refine/AspisVaultAmountAccounting3.lean#L61), on a successful same-Token occurrence in the above domain, establishes:

```text
∃ op, instructionOp3 receipt = some op ∧ RawEffect3 op key before after ∧
  value_after + W_receipt + UNMATCHED_DEBIT
    = value_before + D_receipt + U_receipt + UNMATCHED_CREDIT
```

Here D/W/U are **literally** `contribution1`’s projections, not new receipt definitions. `unmatched3` is a nonnegative pair computed from the explicit instruction occurrence, never an endpoint residual. Self-transfers have zero movement. For canonical Transfer/TransferChecked, Pool ancestry matches D/W exactly, and otherwise an outgoing debit is explicit unmatched debit while an incoming credit is U. `transfer_amount3` gives that per-case equation with the external-debit expression written out; for Pool ancestry that expression reduces to zero. Canonical MintTo/MintToChecked match U for **every** ancestry; `mint_amount3` has no unmatched term. Burn/BurnChecked always expose their source debit through `burn_amount3`, `burn_case3`; no burn or signer exclusion is assumed. `close_case3` exposes deletion and a zero numeric debit. `unchanged_case3` proves equality of actual amount bytes as well as decoded observations for all unchanged cases.

**Additional emitted-domain split, retained rather than silently narrowing successful Token input:** registry decoder instruction.rs:497–513 reads the first eight amount bytes for unchecked transfer/mint/burn; 527–542 uses `unpack_amount_decimals` and ignores its returned suffix for checked variants. Successful legacy payloads can therefore have trailing bytes. Round 1’s `decodedFlow1` requires exact length 9/10, so those successful payloads have `(D,W,U)=(0,0,0)`. The fallback includes the same mathematical amount from the source prefix, and `unrecognized_case3` plus `amount_projection3` exposes **all** of that movement as unmatched credit/debit. The source-only example `[3,1,0,0,0,0,0,0,0,99]`, matching distinct source/destination and successful owner authorization, credits one but contributes zero to round-1 U. This is a domain difference, handled by the binding whole-domain case-split ruling; the exact decoder’s own domain agrees as proved. **Custody cannot exclude this valid incoming unmatched credit.** Later conservation needs source-complete decoding (or a justified normalization/extended ledger), rather than a blanket assertion that all unmatched terms vanish. The accepted round-1 target is left untouched; no end-to-end claim is made about it.

[Witness3](../lean/refine/AspisVaultAmountWitness3.lean) proves `amountEffect_satisfier3`: a fully quantified abstract interpreter with successful read-only tag-23 identity effects satisfies the **same** contract. `satisfier_success3` explicitly proves those successes, so this is not an all-error vacuity witness. It models the amount projection only, not source validation or return data, and is not offered as the real Token/runtime instance. `amountEffect_violator3` proves that an identity interpreter admitting a decoded one-token MintTo into the selected non-native Initialized account violates that contract, with no false endpoint premise. `mint_raw_satisfier3` separately gives the 0→1 raw mint effect; its explicit raw observation premises classify it as a local arithmetic witness. `burn_violates_unaugmented3` proves why the positive Burn case requires an unmatched debit. The round-2 native SyncNative 0→1 counterexample is reused as the non-native guard; its source/byte receipt is unchanged, not rerun.

### Every theorem and hypothesis

[THEOREMS](VAULT-CONS-ROUND3-THEOREMS.json) records each complete theorem statement, file and line. [STATEMENTS](VAULT-CONS-ROUND3-STATEMENTS.md) includes every numbered final source and definition, including the full contract, to expose what the following summaries mean.

| Theorem | File:line | Classification / exact limit |
|---|---|---|
| `effect_ledger3` | Accounting3:22 | Local arithmetic projection of RawEffect3; no external source execution proved. |
| `movement_accounting3` | Accounting3:41 | Local decoder accounting identity vs contribution1 plus both unmatched terms; no execution premise. |
| `amount_projection3` | Accounting3:61 | Principal conditional adopted-contract projection for ONE successful physical occurrence; no receipt completeness or fold. |
| `transfer_case3` | Accounting3:81 | Exact decoder Transfer/Checked classification, all aliases/ancestries. |
| `mint_case3` | Accounting3:90 | Exact decoder MintTo/Checked classification, no ancestry restriction. |
| `unrecognized_case3` | Accounting3:99 | Absent round-1 flow has zero contribution and full raw unmatched movement. |
| `burn_case3` | Accounting3:106 | Burn/Checked source debit classified explicitly as unmatched. |
| `close_case3` | Accounting3:114 | Raw-effect consequence: zero pre-amount, deleted post-data, missing raw observation. |
| `unchanged_case3` | Accounting3:125 | Raw-effect consequence: unchanged eight bytes and observation. |
| `burn_violates_unaugmented3` | Accounting3:134 | Local 1→0 arithmetic counterexample with zero D/W/U. |
| `transfer_amount3` | Accounting3:141 | Conditional same-contract successful Transfer/Checked amount vs contribution1, external debit explicit. |
| `mint_amount3` | Accounting3:161 | Conditional same-contract successful MintTo/Checked amount vs contribution1 exactly. |
| `burn_amount3` | Accounting3:180 | Conditional same-contract successful Burn/Checked amount, explicit source debit, no exclusion. |
| `littleEndian_bound3` | Witness3:12 | Generic mathematical bound, induction on list length, no machine-width assumption. |
| `observed_bound3` | Witness3:22 | Exact 165-byte image gives raw amount <2^64; no caller range hypothesis. |
| `readOnly_op3` | Witness3:37 | Raw tag-23/length-9 decoder case. |
| `amountEffect_satisfier3` | Witness3:44 | Full quantified abstract contract satisfier, not deployed-source refinement. |
| `satisfier_success3` | Witness3:58 | Explicit tag-23 successes of that same satisfier. |
| `amountEffect_violator3` | Witness3:65 | Identity-on-positive-mint violates contract on its requested non-native domain. |
| `mint_raw_satisfier3` | Witness3:79 | Local 0→1 physical-observation raw-effect satisfier; no source call is manufactured. |

Every hypothesis is exposed in those full statements:

1. `exec`, instruction/receipt, public keys, physical states, amount and byte lists are quantified data/interpretation parameters. They do not carry an invariant. The raw decoder equations in the per-case lemmas select the instruction case named by this brief. The single-receipt list retains ancestry; it is not asserted complete or sourced here.
2. `spl : amountEffect3 exec token` is exactly the authorized SPL-LEGACY-EXEC21 primitive contract projection quoted above, retained as a hypothesis. It supplies instruction arithmetic/packing but mentions neither contribution1 nor custody, a trace invariant or a final balance. It is not discharged by the abstract satisfier.
3. `program`, `NonNative3` and `success` are the brief’s same-legacy-program, existing non-native Initialized and successful-occurrence preconditions. Source/runtime instances must justify them at the same occurrence. No burn/close exclusion, non-Pool signer absence, clean-domain strengthening or arbitrary extra caller restriction is smuggled in.
4. Local helpers taking `RawEffect3` transform the principal contract’s raw one-step result; they are labeled **local arithmetic**, not independent source-refinement results. Decoder absence/identity, byte length and tag equations select cases or raw-observation domain. `mint_raw_satisfier3` and `burn_violates_unaugmented3` explicitly take raw 0/1 observations and are only arithmetic witnesses. The full contract satisfier itself has no amount-effect premise.
5. The `<2^64` account bound is checked raw packing semantics; `observed_bound3` also derives it generically from length. Nat totals are unbounded, with no saturating subtraction, modular ledger sum or word-width axiom. Successful checked arithmetic remains a retained Token-row fact, not a new proof about Rust wrapping sites.
6. No Root13/Transactions13/CommittedTrace13 invariant is added as an amount assumption. The imported accepted round-13 conditions remain as recorded, with EntryOwner pending and RuntimeAtomic6 pending only for its separate failed case. No failed-transaction amount theorem is asserted here.

### Exact X21 validation and reuse

[COMPILES](VAULT-CONS-ROUND3-COMPILES.json) contains all seven attempts: exact target, committed source revision/SHA256, full expanded LEAN_PATH, command, exit, wall, peak RSS, swaps, cgroup limits/events/admission and complete stdout/stderr (including every final axiom print). Four exact final new modules are clean in X21, including the keyed facade. The raw contract module was compiled first, then its accounting consumer, then witnesses; the final facade prints the adopted contract and audits its dependencies. No package or frozen-manifest replay was warranted for this focused deliverable.

| Attempt (`VAULT-CONS-r3-`) | Target | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---|---:|---:|---:|---:|
| effect-01 | AspisVaultAmountEffect3 | `b42de3639d6` | 0 | 0:01.87 | 4710164 | 0 |
| effect-02 | AspisVaultAmountEffect3 | `ee895174fd4` | 0 | 0:01.76 | 4719444 | 0 |
| accounting-01 | AspisVaultAmountAccounting3 | `ee895174fd4` | 1 | 0:02.11 | 4712244 | 0 |
| accounting-02 | AspisVaultAmountAccounting3 | `79c484e6a27` | 0 | 0:02.31 | 4731520 | 0 |
| witness-01 | AspisVaultAmountWitness3 | `26af86da17e` | 0 | 0:01.90 | 4715820 | 0 |
| contract-01 | SPL_LEGACY_EXEC21_amountEffect3 | `26af86da17e` | 0 | 0:01.68 | 4693704 | 0 |
| contract-02 | SPL_LEGACY_EXEC21_amountEffect3 | `96dc9746552` | 0 | 0:01.79 | 4690816 | 0 |

Effect-01 compiled the initial draft; effect-02 added an explicit totalization of the unreachable `(false,none,...)` decoder shape so the generic accounting case analysis remains total. Accounting-01 left one contradictory branch after `simp_all`; accounting-02 closes it with `aesop` and adds the direct same-contract per-case amount corollaries. Its failed recovery audits are retained as failure evidence only. Contract-02 adds the requested verbatim row and per-case source citations to the keyed facade, so it receives a new exact-source receipt. There was no OOM, cap increase, limit increase, unchanged gate rerun or source-independent regression.

Every launch checked `W/p0/HOLD` absent immediately before `FV_CAP_G=8 bash W/fv_slot.sh`; each used `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. One serial scope at a time; admission evidence records aggregate reservation. Only `W/p0/vcons` was written; replacement used staged `.new` and rename. No file/key was deleted. The lane overlay is the fresh X21 overlay retained from round 1, with new objects only. As specifically ordered in this brief, read-only dependency overlays precede it:

```text
W/state-rekey/objs-x21:W/p0/rekey/objs-x21:W/p0/vault/objs-x21:
W/p0/vcons/objs-x21:$(cat W/x21env/env/lean_path_joint.txt)
```

[REUSE](VAULT-CONS-ROUND3-REUSE.json) freshly checks all **1,118** round-13 local dependency sources and **1,366** host fingerprints against the accepted round-1/13 records (plus round 1’s exact-source conservation-statement receipt). All match. Final new object fingerprints and the exact compile script are retained. The Pool raw hashes match X21 emission **4d5140e0925**, pin **25693841f3e**; verifier hashes match the accepted pin, and sealed X21 objects match prior evidence. Footprint is **1,251,228 bytes** before committing evidence, below 3 GB. This is hash-checked reuse of accepted compiled roots, not a cold/full release rebuild.

[AXIOMS](VAULT-CONS-ROUND3-AXIOMS.json) contains **21 final audits** (20 theorems plus the contract definition). They contain only propext, Classical.choice, Quot.sound and pinned `solana_pubkey.Pubkey`. The latter is the shared X21 TypesExternal declaration, row **SdkTypeModels (HM-A)**, Pool trust-map line 73 / verifier line 45; exact declaration/trust rows are copied from the accepted verified map. No final sorryAx, unmapped external, ofReduceBool, new axiom, unsafe mechanism or width axiom appears. Importing the full Pool custody library does not mean those larger dependencies were used by these amount theorems.

Landing review is captured in [ROUND3-LANDING](VAULT-CONS-ROUND3-LANDING.json), exact command `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`. Pool-dependent proof credit is **X21**, not retired X20/bind diagnostics. This review checks landing/evidence consistency, not owner acceptance or the security target. No wallet/key operation, deployment observation, runtime/adversarial suite, Rust/SBF rebuild or unrelated gate was run.

**Out of scope: G2 receipt completeness (round 3 agenda); the composed conservation proof; the deployment observation; NULLIFIER and double-spend.** No false claim of matching source deposits/withdrawals, full physical history, Frozen-input coverage, burn/custody exclusion or end-to-end balance is made.

### Handoff

Established: the requested non-native Initialized successful legacy Token one-instruction projection, with all 25 legacy instruction tags audited, CloseAccount deletion retained, source-prefix suffix cases covered, and per-case contribution1 agreement plus explicit unmatched credit/debit terms. Full quantified nonvacuous abstract contract satisfier and same-domain violator compile. No external Token implementation or physical observation is proved.

Retained assumptions: the adopted SPL-LEGACY-EXEC21 raw projection on the same successful legacy occurrence and requested domain. Later runtime/source occurrence and deployed image/decoder linkage remain open. Existing round-13 EntryOwner/RuntimeAtomic6 status is unchanged. Incoming suffix credits cannot be excluded by custody and need complete accounting before conservation.

Validation run: four exact final focused X21 modules, 21 final audits; seven attempts retained, one failed arithmetic draft. Reused: freshly checked accepted X21 dependency/axiom/source evidence and round-2 native guard. Remaining blocker: complete physical/source receipt linkage, source settlement attribution, unmatched-effect disposition, and whole-history composition. Next deliverable: G2’s complete occurrence-to-runtime/source fold link, retaining the suffix-accounting and Frozen-domain obligations.

Status: target not yet established.

## Lead review of round 3 (zk-11, 17 November 2026)

Accepted. G1 is DELIVERED. 4/4 clean in X21.
- The non-native amount-effect projection contracts/SPL_LEGACY_EXEC21_amountEffect3 covers every legacy case, including CloseAccount deletion.
- Unmatched effects are explicit.
- There is a non-vacuous satisfier (successful identity effects, not all-error) and a violator.
A further finding, correctly retained rather than narrowed: the legacy decoder (instruction.rs:497-513 and 527-542) reads the amount from a PREFIX and ignores trailing bytes, so a successful Transfer can carry extra bytes. Round 1's decodedFlow1 demanded the exact length 9/10, so such a transfer INTO the vault moved tokens but counted for nothing in U. Custody cannot exclude it, and it is legitimate.
The fix is to OUR statement, not the source: round 1's decoder must decode exactly as the pinned processor does. This is a correction of the target's accounting definition, made explicit. Before: exact-length decode. After: processor-prefix decode. It is not a narrowing: the same events now count, in the right term.
Next, round 4, ONE deliverable:
(a) VaultConservationStatement4, with decodedFlow4 following instruction.rs's prefix decoding (cite lines), round 1's statement kept as superseded;
(b) a CLASSIFICATION theorem: under decodedFlow4 and amountEffect3, every non-native vault amount change in a successful instruction is EXACTLY one of D (Pool-ancestry incoming transfer), W (Pool-ancestry outgoing transfer), U (non-Pool incoming transfer or MintTo), or an UNMATCHED DEBIT (Burn, non-Pool outgoing transfer, CloseAccount). The unmatched-debit class is exactly what custody must exclude next.
G2 (receipt completeness via RuntimeFaithful31/Pool6) moves to round 5.
Status: target not yet established.


## Round 4 — processor-prefix accounting and amount-change classification

Status: target not yet established. **ONE deliverable**, comprising the corrected target specification and its one-instruction classification. The round-1 **accounting statement is SUPERSEDED** by `VaultConservationStatement4`. Round 1 remains verbatim in its old file and above as historical evidence. This corrects our accounting definition to match the already pinned processor; it changes neither source nor the security target. The same valid events now count in the appropriate D/W/U term. No adopted contract, Rust, emitted Lean, old model or accepted theorem is changed. All added files are new; this explicitly requested append is the sole pre-existing-file change.

Fetched and merged `origin/future-version` first, fast-forward `800a0dddbab → d2649834651`. Read the binding AGENTS rules, round-3 lead review, VAULT-CONFIG record/ROUND13, and the complete `committed_sequence13`, `Transactions13`, `CommittedTrace13`, `Root13` statements. Round 13 remains the custody/live foundation, **not an amount theorem or receipt-linkage theorem**. Its pending EntryOwner and separate pending RuntimeAtomic6 failed case remain unchanged. This landing does not compose classification with that sequence theorem.

### Before / after definitions (explicit correction)

**Before — superseded accounting decoder:** exact payload length 9/10, so a valid suffix-bearing credit disappeared from D/W/U.

```lean
def decodedFlow1 (r : Receipt1) : Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) := do
  let ix := r.1
  let tag ← ix.data.slice.val.head?
  let checked := tag = 12#u8 ∨ tag = 14#u8
  if ix.data.slice.val.length ≠ (if checked then 10 else 9) then none else do
    let amount := littleEndian1 ((ix.data.slice.val.drop 1).take 8)
    if tag = 3#u8 ∨ tag = 12#u8 then
      let source ← metaKey1 ix 0
      let destination ← metaKey1 ix (if tag = 12#u8 then 2 else 1)
      some (false, some source, destination, amount)
    else if tag = 7#u8 ∨ tag = 14#u8 then
      let destination ← metaKey1 ix 1
      some (true, none, destination, amount)
    else none
```

**After — processor-prefix decoder:** reuse the accepted `instructionOp3`'s complete prefix decoding, retaining exactly its Transfer/TransferChecked and MintTo/MintToChecked cases. Its exact-length fast path is `decodedFlow1`; all remaining inputs go through `fallbackOp3`, which checks **minimum** lengths 9/10, decodes `(data.drop 1).take 8`, reads the same account positions and ignores suffixes. Burn and Close remain instruction operations for classification and produce no incoming flow. There is no restriction to canonical-length successful inputs.

```lean
def decodedFlow4 (r : Receipt1) :
    Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) :=
  match instructionOp3 r with
  | some (.transfer source dest n) => some (false, some source, dest, n)
  | some (.mint dest n) => some (true, none, dest, n)
  | _ => none
```

The processor dependency is **registry spl-token-interface 2.0.0** `instruction.rs:497–513` (unchecked amount prefix) and **527–542** (checked amount/decimals, discarded remaining suffix), selected by the pinned Token source's Cargo.lock, not the repository workspace's 3.0.0 interface. Accepted exact source/checksum receipts are reused in [ROUND3-SOURCES](VAULT-CONS-ROUND3-SOURCES.json): instruction.rs SHA256 `7f6f247b549e11d07c83059bad918bb2d0a78824867f961a10b239a9880a1a15`; crate checksum `8c564ac05a7c8d8b12e988a37d82695b5ba4db376d07ea98bc4882c81f96c7f3`; Token reference `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`. See [the exact crate](https://static.crates.io/crates/spl-token-interface/spl-token-interface-2.0.0.crate) and [pinned processor dispatch](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L855). This is source inspection/contract projection, not an external Rust-to-Lean decoder refinement or a deployed-image measurement.

Four generic compiled prefix theorems cover tags 3,12,7,14, every payload of at least the corresponding length, arbitrary suffixes and the actual resolved source/destination metas. The checked cases require the decimals byte's presence; actual decimals, authority and mint validation remain successful-execution requirements. Transfer source/destination are metas 0/1 (unchecked) or 0/2 (checked); MintTo destination is meta 1. Short amount/decimals payloads and missing required metas produce no flow through the same decoder definitions; other legacy operations produce no Transfer/MintTo flow. The positive prefix theorems are local decoder lemmas, not claims of source execution success.

For example, the retained round-3 source-only `[3,1,0,0,0,0,0,0,0,99]` example, with distinct source/destination and vault destination, now counts amount 1 in D if the complete ancestry contains Pool, and in U otherwise. This follows from `transfer_prefix4` and `contribution4`; custody is not asked to exclude that valid incoming credit. No validator replay is claimed.

The principal predicates before/after are:

```lean
def VaultConservationStatement1 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  Transactions13 ts before after ∧ before key = initial ∧
  transactionBalances1 pool token key ts observations ∧
  Balance1 pool token key before after observations.flatten.flatten
```

```lean
def VaultConservationStatement4 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  Transactions13 ts before after ∧ before key = initial ∧
  transactionBalances4 pool token key ts observations ∧
  Balance4 pool token key before after observations.flatten.flatten
```

Only the accounting family changes: `contribution1/totals1/Balance1/transactionBalances1` becomes `contribution4/totals4/Balance4/transactionBalances4`, using `decodedFlow4`. Definitions are otherwise identical: Nat amounts and sums, self-transfer zero, D/W for Pool-ancestry transfers, U for non-Pool incoming transfers and **every MintTo regardless of ancestry**, root/transaction/whole-interval balances, positional duplicate-preserving `Observations1`, actual before/after endpoints, empty-list cases, and all retained round-13 operational conjuncts. Every quantifier/carrier is retained. Amount observations still cover Initialized and Frozen images; no freeze-authority-None assumption is added. The specification is a **goal predicate**, not a proved conservation theorem and never a hypothesis of the classification theorem.

### Classification actually established

[amount_change_classification4](../lean/refine/AspisVaultAmountClassification4.lean#L170), under the **unchanged** [contracts/SPL_LEGACY_EXEC21_amountEffect3](../lean/refine/contracts/SPL_LEGACY_EXEC21_amountEffect3.lean), proves for one successful same-Token occurrence in its explicit `NonNative3` domain whose raw amount observation changes:

```text
∃ op, instructionOp3 r = some op ∧ RawEffect3 op key before after ∧
  ClassLedger4 (classOf4 pool key r op) D W U X ∧
  (classOf4 ... = unmatchedDebit → 0 < X ∨ op = close key) ∧
  (∃! c, ClassLedger4 c D W U X) ∧
  value_after + W + X = value_before + D + U
```

Here D/W/U are literally `contribution4`'s projections and X is `unmatchedDebit4`, computed from the decoded instruction, **never an endpoint residual**. `movement_accounting4` proves that there is **no unmatched credit**. `classOf4` identifies the source kind and ancestry, independently of endpoints; `ClassLedger4` gives disjoint numeric meanings:

| Class | Source case on an actual change | Proved ledger shape |
|---|---|---|
| D | Positive distinct incoming transfer, full ancestry contains Pool | D>0; W=U=X=0 |
| W | Positive distinct outgoing transfer, full ancestry contains Pool | W>0; D=U=X=0 |
| U | Positive non-Pool incoming transfer, or MintTo at **any** ancestry | U>0; D=W=X=0 |
| UNMATCHED DEBIT | Burn/BurnChecked, non-Pool outgoing transfer, CloseAccount, or remaining operation | D=W=U=0; on a changed observation X>0 or the selected key is closed |

The fourth class is **retained, not excluded**. `unmatchedDebit4` is the burn amount for a selected Burn source, or a distinct non-Pool transfer-out amount; it is zero for Close. CloseAccount is still an unmatched **effect**: on this non-native domain it requires pre-amount zero and deletes data, giving `vaultAmount1 after = none`, not a surviving `some 0`. `RawEffect3` retains that deletion and all raw observations/ranges. Reused `close_case3` exposes it directly. `ledgerValue3` assigns numerical zero to deletion solely for the augmented equation; this is not account-survival evidence.

The class function sends zero/self/irrelevant operations to the harmless default fourth branch. `unmatched_changed4` uses actual raw-effect arithmetic and the changed-observation hypothesis to show that such a branch cannot hide an unchanged observation: it must be a positive unmatched debit or selected Close. `zero_movement_observation4` proves the needed preservation except for selected Close. Thus the principal theorem's uniqueness is a proved disjoint ledger classification, not merely uniqueness of an enumerated function value. It does not assume all unmatched debits absent.

### Statements, theorem locations and every hypothesis

[ROUND4-STATEMENTS](VAULT-CONS-ROUND4-STATEMENTS.md) gives the complete numbered old/new definitions, imported primitive contract and all proofs. [ROUND4-THEOREMS](VAULT-CONS-ROUND4-THEOREMS.json) records each **full** theorem statement and file:line.

| Theorem (Classification4.lean) | Line | Classification / limit |
|---|---:|---|
| transfer_prefix4 | 13 | Local exact prefix decoding, unchecked transfer, arbitrary suffix |
| transferChecked_prefix4 | 27 | Local exact prefix decoding, checked transfer, arbitrary suffix |
| mint_prefix4 | 41 | Local exact prefix decoding, unchecked mint, arbitrary suffix |
| mintChecked_prefix4 | 54 | Local exact prefix decoding, checked mint, arbitrary suffix |
| movement_accounting4 | 74 | Local decoder/accounting identity; no unmatched credit |
| class_ledger4 | 110 | Source-defined class has its stated ledger shape |
| class_unique4 | 120 | The four ledger predicates are disjoint, with a unique inhabited class |
| zero_movement_observation4 | 128 | Local RawEffect3 consequence, excluding only the selected-Close branch of this helper |
| unmatched_changed4 | 146 | Local raw-effect/classification consequence: positive debit or selected Close |
| amount_change_classification4 | 170 | Principal conditional adopted-contract one-instruction projection; not history/source/deployment composition |

`VaultConservationStatement4` is at Statement4:73; `decodedFlow4` at :19. Every hypothesis is exposed:

1. `exec`, keys, receipt, physical states, instruction operations, amounts and raw bytes are data/interpretation parameters. The receipt contains actual instruction plus all ancestors, but **G2 physical/source completeness is not asserted** by this carrier.
2. `spl : amountEffect3 exec token` is exactly the previously accepted Prop-valued projection of adopted SPL-LEGACY-EXEC21; no contract is strengthened or introduced. Its full definition and verbatim row are retained in STATEMENTS/AmountEffect3. It supplies raw one-instruction effects, not D/W/U, custody, source-log completeness or an endpoint balance.
3. `program` identifies the selected legacy Token program; `success` identifies the same successful committed-effect occurrence of `exec`; `domain : NonNative3 token (before key)` requires Token physical owner, length 165, **Initialized** state and non-native option bytes. These are the unchanged round-3 contract's named domain requirements, not a new restriction hidden in a wrapper. **Frozen-input coverage remains an explicit later domain/caller split**, since round 13 permits Frozen and this primitive contract does not cover Frozen inputs. The statement's amount observer supports Frozen; this one-instruction theorem is not silently promoted to that whole history.
4. `changed` is the requested event (unequal Option amount observations), including deletion. It is used in `unmatched_changed4`. No clean-authority/PDA, signer-absence, no-burn, no-close, distinct-account or ancestry-exclusion premise is added. No PlatformWord64 is used.
5. Prefix helper tag/minimum-length/meta equations select the exact source case and required account positions. They are caller decoding data, not asserted arithmetic effects. `decoded` selects an instruction operation. Helpers using `RawEffect3` are local consequences of the principal contract's result, not independent external-source proofs. `notClose` is only the explicit branch condition of `zero_movement_observation4`; selected Close is handled separately, not excluded from the principal theorem. `ClassLedger4` hypotheses in the uniqueness helper are local logical inputs, discharged by `class_ledger4` in the principal theorem.
6. The new target predicate retains exactly round 1's round-13 domain evidence, expanded in [ROUND13](VAULT-CONFIG-ROUND13.md#every-hypothesis-and-its-justification). Its balance conjuncts remain goals. No structure/hypothesis carries the classification or conservation conclusion.

### Validation and receipts

[ROUND4-COMPILES](VAULT-CONS-ROUND4-COMPILES.json) retains **all six attempts**, exact commands, source SHA256/base revision, expanded LEAN_PATH, exit, wall, peak RSS, swap, admission/cgroup limits and full stdout/stderr. The final two exact-source modules are clean in **X21**, Pool emission **4d5140e0925**, pin **25693841f3e**. Each launch checked HOLD absent immediately before the serial `FV_CAP_G=8 fv_slot.sh` scope, using `lean -j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. No package/manifest/runtime gate or unchanged full regression ran.

| Attempt (`VAULT-CONS-r4-`) | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| statement-01 | 1 | 0:01.73 | 4695056 | 0 |
| statement-02 (final) | 0 | 0:01.82 | 4705320 | 0 |
| classification-01 | 1 | 0:04.30 | 4733024 | 0 |
| classification-02 | 0 | 0:04.27 | 4750916 | 0 |
| classification-03 | 1 | 0:04.18 | 4734296 | 0 |
| classification-04 (final) | 0 | 0:04.34 | 4748780 | 0 |

Statement-01 duplicated an inherited observation alias; statement-02 reuses it. Classification-01 needed elementary Nat positivity; classification-02 adds that and proves the changed-unmatched consequence. Classification-03 was a failed tactic cleanup; classification-04 restores correct per-goal sequencing. Failed draft axiom output is retained only as failure evidence. The final classification has two nonsemantic tactic-style linter warnings; no unsolved goals. No OOM, cap increase or swap occurred.

The path order is `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`. The first three roots remained read-only. The vcons overlay was freshly established for X21 in the accepted previous rounds; this round adds only new module objects and reuses its unchanged accepted X21 dependencies by reference. No retired overlay or copied object tree is used. The sealed path file SHA256 is `f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d`. Footprint is about 2.5 MiB, below 3 GB. Host source replacement used `.new` then rename.

[ROUND4-AXIOMS](VAULT-CONS-ROUND4-AXIOMS.json) contains all ten theorem audits plus the target-definition dependency audit. All theorem audits use only propext, Classical.choice, Quot.sound and pinned `solana_pubkey.Pubkey` (SdkTypeModels/HM-A, Pool map row 73 / verifier row 45). The definition's unchanged operational-domain external dependencies are each mapped to their pinned declaration and trust row in that file, reused from the accepted round-1 audit; no new discharge is claimed. No forbidden/unmapped axiom occurs in either final compile.

[ROUND4-REUSE](VAULT-CONS-ROUND4-REUSE.json) freshly rehashes 1,372 host paths (sealed programs, dependency sources/objects and direct round-3 lane sources/objects); all previously fingerprinted entries match. It also compares 191 available local source files with their host copies, with zero mismatches. Accepted round-3 G1/satisfier/violator/native-guard and round-13 evidence is reused, not rerun. The exact final hashes are in COMPILES and match the committed new files. [ROUND4-LANDING](VAULT-CONS-ROUND4-LANDING.json) records the single `review_landing.py HEAD origin/future-version` result after the source/evidence commit; it is an evidence-consistency review, not proof of the overall security target.

**Out of scope: G2 receipt completeness (round 5); custody exclusion of unmatched debits; the composed conservation proof; the deployment observation; NULLIFIER and double-spend.** D/W source settlement attribution and the Frozen-domain/caller split also remain open. No deployment query, transaction, key or wallet operation occurred.

### Handoff

Established: corrected processor-prefix accounting target, superseding round 1 explicitly; four arbitrary-suffix decoder lemmas; under unchanged amountEffect3 on its Initialized non-native successful occurrence domain, a unique D/W/U/unmatched-debit classification, no unmatched credit, exact augmented one-step amount equation, and positive unmatched debit or selected Close on any changed unmatched observation.

Retained assumptions: adopted SPL raw amount semantics and actual same-Token successful occurrence/domain; source/runtime receipt and deployed decoder/image linkage remain uninstantiated. Round-13 EntryOwner/RuntimeAtomic6 status is unchanged. No unmatched debit is excluded and no conservation predicate is proved.

Validation run: two exact final focused X21 modules, ten theorem audits and one definition audit; six attempts retained. Reused: freshly hash-checked prior G1 and round-13 dependencies/receipts. Remaining blocker: complete occurrence-to-source/runtime linkage, Frozen-domain split, custody disposition and history composition. Next deliverable: G2 receipt completeness via RuntimeFaithful31/RuntimeFaithfulPool6 (round 5).

Status: target not yet established.

## Lead review of round 4 (zk-11, 17 November 2026)

Accepted. 2/2 clean in X21.
- VaultConservationStatement4 decodes as the pinned processor does (prefix amount). Round 1 is recorded as superseded, with before/after.
- The UNIQUE classification D / W / U / UNMATCHED DEBIT is proved under the unchanged amountEffect3, with CloseAccount deletion retained.
Remaining for conservation:
- G2, receipt completeness (round 5);
- custody exclusion of the unmatched-debit class (round 6);
- coverage of a Frozen input (Token refuses Transfer from a Frozen account; the Pool's parser rejects Frozen);
- composition, and the deployment observation.
Next, round 5, ONE deliverable: G2. From the ADOPTED RuntimeFaithful31 (exhaustive endpoint fold of the combined log) and RuntimeFaithfulPool6, prove that the list of instruction occurrences used by VaultConservationStatement4 is COMPLETE for every committed transaction: every successful instruction that touches the vault account appears exactly once, in order, with its Pool-ancestry flag. That supplies Root13's events, which are currently unconstrained.
Status: target not yet established.

## Round 5 — G2 statement audit and counterexample

Status: target not yet established. **G2 cannot be derived from the adopted endpoint rows as stated.** Per the binding false-obligation rule, the completeness proof is stopped and the counterexample is retained. This is a statement/interface finding, not a counterexample to actual validator behavior. No replacement completeness hypothesis, strengthened runtime row, conservation proof, or changed model is introduced.

Merged `origin/future-version` first, fast-forward `2cb93b5790c → 24fef2d4a13`. Read the round-4 lead review, VAULT-CONFIG and ROUND13 records and the definitions of `committed_sequence13`, `Transactions13`, `CommittedTrace13`, `Root13`, `VaultConservationStatement4`, and both adopted runtime rows. RuntimeFaithful31 is treated as **adopted**, notwithstanding its stale proposal comment. The other lead's RuntimeFaithfulPool6 is cited unchanged at [AspisStateRuntime6:28](../lean/refine/AspisStateRuntime6.lean#L28), through its existing facade; it is not redefined.

### Exact obstruction

[RuntimeFaithful31:68](../lean/refine/contracts/RuntimeFaithful31.lean#L68) and RuntimeFaithfulPool6 assert `root.post = Faithful31.fold unsigned signed verifier writePost root.pre log` for their computed successful logs. This is exhaustive over endpoint account keys and fields. It does **not** assert equality of instruction-occurrence trees. `Execution21.pre`, `.post`, and `.RootSuccess` ignore the body of a root call. Both endpoint rows consequently ignore that entire body too. Their primitive effect functions take an instruction, infos, optional seeds and physical state; they return a physical state, not an ordered descendant log. Their endpoint equality cannot recover order, multiplicity or ancestor program ids from that state.

The combined source log records Pool runtime calls, the verifier-host invocation and direct WRITE entries. It does not recursively instrument arbitrary invoked programs' CPI descendants. A root invocation itself is not a combined-log entry. A WRITE is an account effect, not an instruction receipt. Thus projecting the log's invocation entries to Receipt1 would neither enumerate all instruction occurrences at every depth nor by itself cover every amount-affecting primitive. Defining receipts by traversing an arbitrary supplied Execution21 tree would enumerate that tree, but these rows do not link that tree to the computed log or its primitive effects. Such a traversal would not establish the requested physical/source linkage.

The existing `RuntimeCpi.children28Combined30` at [children30:59](../lean/refine/contracts/RuntimeCpi_children30.lean#L59) is a **separate, unadopted** immediate-child correspondence proposal. Importing its file via RuntimeFaithful31 does not assume its proposition. Even that proposal would require recursive child/effect/success linkage and positional frame identity to supply the all-depth result. It is not silently adopted here.

### Formal counterexample evidence

New module [AspisVaultReceiptGap5.lean](../lean/refine/AspisVaultReceiptGap5.lean) proves only the following local logical diagnostics. Every full elaborated statement is in [ROUND5-STATEMENTS](VAULT-CONS-ROUND5-STATEMENTS.txt), with the complete source statements at the cited lines:

- `body_irrelevant`, **line 16**: for arbitrary log predicate, the SAME four primitive interpretations, SAME root instruction/infos/signers, SAME before/after and success=true, `FaithfulLogs6 ... (call ... a) ↔ FaithfulLogs6 ... (call ... b)` for **every** pair of bodies. No proposition premise. It applies directly to RuntimeFaithfulPool6 and to RuntimeFaithful31 via the other lead's unchanged `terminal_instance_eq31` (StateRuntime6:49).
- `zero_or_two`, **line 37**: an atom body has zero immediate child calls; a body containing two successful, threaded child calls has two. Both have the same shared endpoint predicate, root endpoints, and body endpoints. The intermediate state and the two instructions are arbitrary data. It can therefore represent intermediate vault amount changes with a fixed final endpoint. No proposition premise. This is not a claim that the synthetic bodies satisfy a concrete validator's invocation semantics.
- `pool_log_all_bodies`, **line 56**: for any **actual supplied computed successful processor log**, RuntimeFaithfulPool6 holds for the root with its exact fold endpoint and **every** body. The only proposition premise is `processTrace5 program accounts data [] = .ok (.Ok (),log)`, the named source-success precondition. This uses the other lead's existing `pool_satisfier` unchanged; no fabricated successful source computation or claim of joint primitive-contract instantiation is made.

All other parameters are data or the same interpretation functions already quantified by the adopted rows; no new trust, authority, balance, preservation, completeness or ancestry assumption is added. These diagnostics show that even immediate-child cardinality is undetermined by the endpoint formula; all-depth exactly-once ordering and Pool ancestry cannot follow from it alone. They do not weaken G2 or prove it false for the real implementation. Additional concrete runtime/source occurrence correspondence is missing.

Root13's terminal and handler constructors quantify `events` without relating them to the computed log or Execution21 body. CommittedTrace13 threads root endpoints and identifies the top-level list, but supplies no recursive event linkage or `Execution21.Valid` premise. The non-Pool constructor has Step11/event contracts and endpoint threading, rather than the requested complete instruction/ancestor receipts. `committed_sequence13:122` remains the accepted custody/live theorem; it does not discharge this gap. Therefore no receipt list is claimed to supply Root13's events, and no VaultConservationStatement4 completeness or amount-fold theorem is claimed.

### Effect class outside the source log

**Validator transaction preprocessing: fee charging and durable-nonce advance, BEFORE → ENTRY**, is outside the root combined log. It is explicitly covered by the retained raw [RUNTIME_CUSTODY21.preprocess13](../lean/refine/AspisVaultTransactionSequence13.lean#L16): ownership is retained; data is retained unless the BEFORE owner is System. For the selected Token-owned vault with Token≠System, the raw vault data and hence its decoded amount are unchanged by this preprocessing. This is a direct consequence of that separately retained contract, not of either successful-root row. Physical preprocessing instantiation remains required; no new preprocessing theorem is claimed in this round. Lamports are not token amounts.

**EntryOwner and RuntimeAtomic6 remain named and pending.** Failed-transaction rollback is not obtained from endpoint faithfulness or this counterexample. Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend.** Source settlement attribution remains open. No wallet/key operation, on-chain query, Rust/emission/model edit or runtime gate occurred.

### Validation and receipts

[ROUND5-COMPILES](VAULT-CONS-ROUND5-COMPILES.json) records the sole compile, `VAULT-CONS-r5-gap-01`, target `AspisVaultReceiptGap5.lean`, exact source SHA256 `161483eb68b6d13e3f0418f3867ecc66db6f6c9cb6787f1cc6e06e0a1778c3d8`, source base revision, command, expanded LEAN_PATH, complete stdout/stderr and cgroup/admission receipts. **Exit 0; wall 0:01.71; peak RSS 4,679,776 KiB; swaps 0.** HOLD was checked absent immediately before launch. `FV_CAP_G=8 bash W/fv_slot.sh ... 180` supplied MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0; Lean used `-j1 -M7000 -DElab.async=false`. Only one lane scope ran.

The accepted fresh X21 lane overlay `W/p0/vcons/objs-x21` is retained; no retired overlay or copied object tree is used. Exact order: `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`. The three preceding overlays are read-only. Pool emission **4d5140e0925**, pin **25693841f3e**; raw Funs/Types still hash to `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.

[ROUND5-AXIOMS](VAULT-CONS-ROUND5-AXIOMS.json) contains all three exact audits: only propext, Classical.choice, Quot.sound and **72 pinned emitted externals**, each with the accepted declaration/trust-row mapping. No unmapped or forbidden axiom. [ROUND5-REUSE](VAULT-CONS-ROUND5-REUSE.json) freshly hashes **1,374** host source/object/program paths: all 1,372 previously fingerprinted paths match round 4, and the new source/object are fingerprinted. Accepted round-4 and ROUND13 evidence is reused; no unchanged gate, package replay or final manifest replay was run. [ROUND5-LANDING](VAULT-CONS-ROUND5-LANDING.json) records `review_landing.py HEAD origin/future-version`; its X21 check is the applicable Pool-dependent evidence check, not G2 acceptance.

### Handoff

Established: the adopted endpoint formula is invariant under arbitrary child-body replacement; zero and two successful immediate children are indistinguishable to it; any supplied computed successful processor log admits every synthetic body under RuntimeFaithfulPool6. These are local interface diagnostics, not runtime refinements. G2 is **not established**. Retained assumptions: adopted endpoint/primitive boundaries for their existing purposes, pending EntryOwner/RuntimeAtomic6, physical preprocessing and trace linkage. Validation run: one focused X21 compile and three audits; accepted dependency receipts reused with fresh matching hashes. Remaining blocker and next deliverable: establish an ordered, positional, recursively complete successful committed-effect instruction correspondence, with actual primitive effects and ancestry, against runtime/source execution. It cannot be introduced as a premise asserting G2 or inferred solely from endpoint equality.

Status: target not yet established.

## Lead review of round 5 (zk-11, 17 November 2026)

Accepted as a correct STOP; the error was in MY brief. 1/1 clean in X21. AspisVaultReceiptGap5 shows that RuntimeFaithful31's ENDPOINT predicates are identical with zero or with two successful child occurrences. Completeness, order and ancestry therefore cannot come from that row: it folds endpoints and does not describe child bodies.
The right row is one already adopted and already used in rounds 11 and 13. RUNTIME-CUSTODY21's complete-trace paragraph, quoted verbatim in AspisVaultFreezeGap10.lean:40-47, reads: "The ordered instruction/CPI/write trace is complete and faithful to validator execution, including every writable-account effect and success/failure result. Nested failed calls roll back to their entry states." That is exactly G2's content, recursive and positional.
Next, round 6, ONE deliverable: G2 via a projection of that paragraph (contracts/RUNTIME_CUSTODY21_traceComplete6.lean). Quote it verbatim and give a satisfier and a violator; round 5's two-children witness should be a violator. Then prove completeness, order and Pool-ancestry of the vault-touching occurrence list consumed by VaultConservationStatement4, with the endpoint amount equal to the fold of those occurrences' amountEffect3 effects. Nested failed calls contribute nothing (rollback). EntryOwner and RuntimeAtomic6 stay named and pending.
No new trust: this paragraph is part of a row the owner adopted.
Status: target not yet established.

## Round 6 — adopted complete-trace projection and scoped amount reconstruction

Status: target not yet established.

The round-5 lead ruling is applied: G2 uses the **already adopted RUNTIME-CUSTODY21 complete-trace paragraph**, not an inference from RuntimeFaithful31/RuntimeFaithfulPool6 endpoints. The keyed contract is [RUNTIME_CUSTODY21_traceComplete6.lean](../lean/refine/contracts/RUNTIME_CUSTODY21_traceComplete6.lean); the full paragraph is quoted verbatim there and in [AspisVaultTraceComplete6.lean](../lean/refine/AspisVaultTraceComplete6.lean). The definition lives in the latter top-level module to avoid X21's read-only contracts-directory shadowing, following rounds 3/11–13. All additions are new files except this expressly requested record append. No accepted source, model, emission, Rust or contract was edited.

Merged `origin/future-version` first, fast-forward `207684d58b5` to `13bb0f7de84`. Read `/Users/dominic/ZK/AGENTS.md` completely, the round-5 lead review, VAULT-CONFIG/ROUND13 and the actual definitions of `committed_sequence13:122`, `Transactions13`, `CommittedTrace13` and `Root13`. The accepted configuration composition remains unchanged. **EntryOwner and RuntimeAtomic6 stay named and pending.**

### Contract and exact claims

`AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed` is a Prop-valued **raw execution contract**: `observed = validator ∧ Raw6 writes exec validator`. `Raw6` is the existing recursive `Execution21.Valid`, with the same raw WRITE relation and a successful-call equation `exec ix before = some tentative`. Failed calls impose no invented successful effect; their outcome and entire tentative child tree are still retained in raw tree equality. `Execution21.post` restores the call's entry state on failure. Recursive validity threads all child and sequence endpoints. This boundary mentions neither receipts, amount observations, classification, conservation, nor Pool ancestry. Equality includes every ordered atom, complete nested body, instruction, infos, signer list, endpoint and outcome. It is the raw positional trace projection authorized in the lead review, not new trust or a theorem that an arbitrary supplied tree is a validator execution.

**Instantiation obligation:** `validator` must be the actual complete validator tree, `writes` its raw write semantics, and `exec` the matching successful-instruction physical interpretation, shared literally with the SPL contract. Naming a synthetic tree `validator` does not establish that obligation. This is a conditional runtime projection, not a deployment observation or source-to-ELF instance. The old endpoint rows still do not imply this contract.

[ROUND6-STATEMENTS](VAULT-CONS-ROUND6-STATEMENTS.md) contains **every full theorem statement**, complete numbered sources, final elaborated principal statements and all final audits. All theorem names below are in `AspisRefine.Pool.VaultCons.Trace6`; line numbers refer to AspisVaultTraceComplete6:

| Theorem | Line | Exact scope |
|---|---:|---|
| `complete_ordered6` | 86 | Equality of the entire filtered ordered occurrence list with the validator-tree traversal, and equality of its Receipt1 projection. This is positional list equality, preserving multiplicity, rather than set equality. |
| `pool_ancestry6` | 96 | Each emitted flag is true iff Pool is in that receipt's full outermost-first ancestor list. The current program is not erroneously included as its own ancestor. |
| `failed_subtree6` | 103 | A failed call contributes the empty committed-effect occurrence list, including all its descendants. Its raw tentative tree remains in the contract. |
| `occurrence_exec6` | 110 | Every committed occurrence's exact instruction/pre/post satisfies the SAME successful physical `exec` equation. |
| `occurrence_amountEffect6` | 131 | Every selected successful Token occurrence on the existing G1 domain gets a decoded operation and `RawEffect3` from unchanged `amountEffect3`. |
| `endpoint_fold6` | 155 | The complete raw tree's scoped physical WRITE/child fold connects its actual pre/post. Failed calls return entry, not their tentative endpoint. |
| `endpoint_amount_fold6` | 173 | The amount observation of that raw endpoint fold equals the actual endpoint amount observation, including `none`. This helper is endpoint reconstruction, not an arithmetic conservation claim. |
| `amount_effect_fold6` | 211 | The endpoint's Option amount equals the **scoped effect fold**: successful Token scopes use `instructionOp3`/`RawEffect3` supplied by G1; non-Token scopes expand their ordered child/write effects; failed scopes are identity. |
| `observations_shape6` | 244 | `observations6` has exactly one list per transaction and one receipt list per observed root, including empty lists. |
| `transaction_receipts6` | 255 | Under unchanged CommittedTrace13 and a positional complete-trace contract for every actual root, Statement4's root receipt lists equal the validator roots' lists in order. It uses the existing actual-root identity, not Root13's unconstrained events argument. |
| `g2_6` | 277 | Combined root-level receipt equality, full Pool-ancestry flags and endpoint scoped amount-effect fold. |
| `satisfier6` | 292 | An unchanged atom satisfies the raw contract with equality as its write relation, without any source-success/amount/custody premise. This is a logical satisfier, not a physical validator instance. |
| `two_children_violator6` | 298 | Round 5's exact `ReceiptGap5.twoChildren` replacement violates full-tree equality even though the adopted endpoint rows cannot distinguish it. Neither synthetic tree is claimed to be actual. |

`occurrences6` visits calls in entry order and assigns structural paths (sequence edges 0/1, body edge 0); it appends each caller program before descending. It neither sorts nor deduplicates. Vault touching means the key occurs in the instruction's account metas, including read-only occurrences. Filtering retains traversal order. `receipts6` maps to the unchanged `Receipt1` carrier; `observations6` maps positionally by transaction and root to the unchanged `Observations1` consumed by `VaultConservationStatement4`. Identical repeated roots remain separate list positions. Direct WRITE atoms remain explicit in the raw trace and effect fold; they are not fabricated instruction receipts.

**G2 is not fully closed:** the requested fold using only the vault receipt list's `amountEffect3` effects has not been proved. The theorem below retains raw WRITE steps, so it must not be reported as that stronger receipt-only endpoint result. The remaining raw-WRITE-to-occurrence/effect reduction must be established before claiming the whole requested G2 deliverable.

**Precise amount-fold scope:** `AmountFold6` is a relational, scoped fold over this complete trace. A successful Token invocation contributes its inclusive G1 effect **once**; non-Token scopes expand their ordered raw writes/children. Descendant instructions still appear in the complete receipt list and get their own applicable G1 theorem. Adding a parent's inclusive amount delta to its children's inclusive deltas would double count; that is not the claimed fold. Raw WRITE effects remain explicit. This round does **not** prove a flat D/W/U sum solely from Receipt1 bytes, does not discharge foreign-write/custody arithmetic classification, and does not prove `Balance4` or `VaultConservationStatement4`. These distinctions are material: the formal result is trace completeness plus scoped reconstruction, not the later composed conservation theorem.

### Every hypothesis

1. `writes`, `exec`, keys/program ids, raw validator/observed trees, physical copies, lists, paths and ancestors are data/interpretation parameters. The complete-trace contract identifies the actual physical recursive execution under the adopted row. `Raw6` hypotheses in induction helpers are precisely its raw recursive-validity component, not an independently added preservation or amount assumption.
2. `complete` is the **explicit adopted RUNTIME-CUSTODY21 projection** above; a per-root `List.Forall₂` is its positional application to actual transaction roots. No RuntimeFaithful31/RuntimeFaithfulPool6 premise is strengthened, and no child-correspondence proposal is silently adopted.
3. `spl` is unchanged `AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token`, with exactly the same successful-instruction interpretation. It supplies raw one-instruction effects; it asserts no D/W/U balance or receipt completeness.
4. `program` and `domain : NonNative3 token (o.before key)` are the existing G1 program/domain inputs. `AmountDomain6 token key e` applies that same domain to every successful Token scope whose G1 effect is used: physical Token owner, 165 bytes, **Initialized**, non-native. It is a caller/domain condition, not an effect or balance conclusion. Failed scopes impose no such domain because their committed contribution is identity. **Frozen-input coverage is pending**; this is not promoted to an unconditional full round-13 history theorem.
5. Membership, decoded scope, flag and path arguments select actual occurrence positions; they carry no amount or exclusion fact. The satisfier and violator have no proposition premise.
6. `transaction_receipts6` retains `CommittedTrace13` unchanged, including its complete Root13 package, preprocessing and pending EntryOwner. Only its actual root identity is needed by this bridge. Every inherited operational hypothesis is expanded in [ROUND13](VAULT-CONFIG-ROUND13.md#every-hypothesis-and-its-justification); `Transactions13` and `committed_sequence13` are reused configuration results, not receipt-completeness hypotheses or amount conclusions. No PlatformWord64 is introduced. RuntimeAtomic6 is not used to infer nested-call behavior and remains pending for failed transactions.

### Validation and reused evidence

[ROUND6-COMPILES](VAULT-CONS-ROUND6-COMPILES.json) records all six serial focused attempts with source SHA256, source revision `13bb0f7de84`, exact command and expanded LEAN_PATH, full stdout/stderr, exit, timing, RSS, swap, admission and cgroup receipts. HOLD was absent immediately before every launch. Every compile used `FV_CAP_G=8 bash W/fv_slot.sh`, `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. Only one lane scope ran at once.

| Attempt (`VAULT-CONS-r6-`) | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| trace-01 | 0 | 0:01.85 | 4,726,780 | 0 |
| trace-02 | 1 | 0:01.97 | 4,715,156 | 0 |
| trace-03 | 0 | 0:01.97 | 4,729,704 | 0 |
| trace-04 | 1 | 0:02.00 | 4,716,896 | 0 |
| trace-05 (final) | 0 | 0:02.07 | 4,727,448 | 0 |
| contract-01 (final) | 0 | 0:01.90 | 4,691,596 | 0 |

Trace-01 checked the raw projection/receipt helpers first. Trace-02 added the G1 amount fold and needed an explicit conditional reduction/map-length arguments; trace-03 fixed those. Trace-04 added the transaction bridge and needed generalization before list induction; trace-05 fixed it. Failed elaborations' printed placeholder dependencies are retained only as failure evidence; no final audit contains them. No memory kill, cap increase, package replay, manifest replay or unchanged gate rerun occurred. The final trace has one nonsemantic deprecated-tactic-name warning; all goals close.

Final exact source hashes: `AspisVaultTraceComplete6.lean` **0c9b1f1af586e1ed1219fc28889968d093b50d5d07ef39e54bc2d96fccc5dc6e**; keyed contract **dad576962861bc4092a191ed7363143807407d54235e65423d023a2cde555ad9**. [ROUND6-AXIOMS](VAULT-CONS-ROUND6-AXIOMS.json) records all 13 theorem audits plus the contract definition audit. The transaction bridge inherits the unchanged operational statement's 72 pinned externals; every external is mapped to its accepted pinned declaration/trust row. The remaining audits need only Pubkey, Rc and RefCell plus the printed logical axioms. No new, forbidden or unmapped axiom appears in a final audit.

Path order: `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`. The three preceding overlays stayed read-only. The fresh X21 lane overlay established in accepted earlier rounds was reused by reference and received only these new module objects; no object tree was copied and no retired overlay was used. Pool emission **4d5140e0925**, pin **25693841f3e**. [ROUND6-REUSE](VAULT-CONS-ROUND6-REUSE.json) freshly hashes 1,378 host paths: all 1,374 accepted round-5 paths match, with four new source/object fingerprints added. Pool raw Funs/Types retain `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. Accepted G1, round-5 and round-13 receipts are reused without rerunning their gates. Host writes used `.new` then rename, exclusively under `W/p0/vcons`; footprint remains below 3 GB.

[ROUND6-LANDING](VAULT-CONS-ROUND6-LANDING.json) records the single `review_landing.py HEAD origin/future-version` invocation after the source/evidence commit. Pool-dependent credit requires the final X21 receipts above; the review checks evidence consistency, not the physical runtime instance or the security target.

**Out of scope (retained by name): custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend.** Source settlement attribution and the flat accounting composition remain open. No on-chain/deployment query, transaction, wallet/key operation or cleanup occurred.

### Handoff

Established conditionally: adopted raw complete-tree projection, satisfier and round-5 two-children violator; canonical ordered/multiplicity-preserving vault receipt traversal with full Pool ancestors; matching successful physical effects for all committed occurrences; applicable G1 RawEffect3 at each selected Token occurrence; endpoint scoped physical/amount-effect folds with nested failed scopes contributing identity; positional transaction/root observations for unchanged Statement4.

Retained assumptions: the adopted runtime projection must be instantiated with actual validator execution and raw write/successful-instruction interpretations; the unchanged SPL contract and its Initialized/non-native domain; unchanged operational configuration package and pending EntryOwner/RuntimeAtomic6. No physical deployment instance, flat D/W/U equation or conservation predicate is established. Validation run: two exact final focused X21 modules, 13 theorem audits and one definition audit; six attempts retained. Reused: hash-matching accepted G1/round-5/round-13 dependencies and receipts. Remaining blocker: physical instantiation, Frozen-domain coverage, custody exclusion/classification, source settlement attribution and later accounting composition. Next deliverable: finish the raw-WRITE-to-occurrence/effect reduction for the requested receipt-only endpoint fold; custody exclusion of unmatched debits stays out of this round. The scoped reconstruction above is not substituted for that outstanding G2 obligation.

Status: target not yet established.

## Lead review of round 6 (zk-11, 17 November 2026)

Accepted. G2 is mostly done. 2/2 clean in X21. Proved, conditionally on the verbatim projection contracts/RUNTIME_CUSTODY21_traceComplete6, which has a satisfier and the two-children violator:
- ordered vault receipts with Pool ancestry;
- nested rollback;
- amount reconstruction over the raw trace.
Open: the amount fold still runs over raw WRITE steps. It is not yet reduced to the receipts' amountEffect3 instruction effects.
Next, round 7, ONE deliverable: that reduction. Each raw WRITE to the vault's amount bytes inside a successful Token instruction is that instruction's amountEffect3 effect. Any WRITE to the vault outside a Token-program instruction is impossible: the vault is Token-owned, and poolForeign12 / the adopted rule says only the owner program writes its data. So the endpoint amount equals the fold of the receipts' effects.
Status: target not yet established.

## Round 7 — combined Token writes; receipt-only reduction remains unproved

Status: target not yet established.

**The ONE requested deliverable is not established.** Part (i), the combined raw-write/child endpoint effect of a successful Token scope, is proved. Part (ii), elimination of all foreign raw WRITE contributions using ownership at those exact writes, and the per-committed-transaction receipt-only endpoint fold remain unproved. This landing records the precise interface obstruction rather than adding a prefix-ownership or receipt-balance hypothesis. It does **not** assert that the requested property is false for real SPL/validator execution, or that a new trust row is needed.

Merged `origin/future-version` first, fast-forward from `b72b5e7c3d3` to `81ef4fece7e`. Read `/Users/dominic/ZK/AGENTS.md` completely, the round-6 lead review, VAULT-CONFIG and ROUND13, and the actual `committed_sequence13`, `Transactions13`, `CommittedTrace13`, `Root13`, raw tree validity, G1 and round-6 scoped fold statements. Only [AspisVaultWriteReduction7.lean](../lean/refine/AspisVaultWriteReduction7.lean) is added to Lean. No existing model, contract, emission, source or proof was changed. This record append is the requested exception to new-files-only.

### Exact established claims and obstruction

All new theorem names below are in `AspisRefine.Pool.VaultCons.Write7`. [ROUND7-STATEMENTS](VAULT-CONS-ROUND7-STATEMENTS.md) gives every full statement, the complete numbered source, final elaborated statements and exact axioms output.

| Theorem | Line | Claim and limit |
|---|---:|---|
| `combined_token_writes7` | 27 | The successful Token call body's `EffectFold6` connects the call's actual before/after states, and unchanged `amountEffect3`, on its existing Initialized/non-native domain and literally the same `exec`, supplies `instructionOp3` and `RawEffect3` at those same endpoints. This is the combined inclusive instruction effect, not the false assertion that every constituent WRITE individually has the whole instruction delta. |
| `foreign_write_amount7` | 58 | An immediate foreign writer preserves the amount observation when the owner-only-data rule and **Token ownership at that WRITE's predecessor** hold. It does not derive that predecessor ownership from boundary ownership. |
| `ownerExec_amountEffect7` | 82 | A fully quantified synthetic G1 satisfier may replace every account's program owner while leaving its data unchanged on read-only tag 23. All other Token tags fail. Non-Token calls return the supplied endpoint. This is expressly not an interpreter of real Token execution. |
| `boundary_owner_not_prefix7` | 100 | Equal Token ownership at entry and exit is compatible, as data, with a foreign-owned intermediate image. No claim of physical realizability. |
| `ownership_gap_valid7` | 123 | The explicit synthetic tree satisfies the exact raw `traceComplete6` predicate with permissive raw atom relation and the SAME `ownerExec7`, and also the immediate-program owner-only-data condition at every atom. The first Token body changes owners only; the subsequent foreign caller's raw WRITE starts with foreign-owned accounts. This does not model runtime owner-assignment restrictions or full SPL semantics. |
| `ownership_gap_domain7` | 147 | The only Token scope satisfies exactly `AmountDomain6` if the initial selected account is `NonNative3`. This is not a Frozen-domain witness. |
| `rawEffect_owner_blind7` | 158 | Replacing the post-owner by ANY key leaves `RawEffect3` logically unchanged, for EVERY operation. This is a definitional fact about the unchanged projection. |
| `unchanged_step7` | 181 | A G1 step for an unchanged decoded operation, or a non-Token identity receipt, preserves the Option amount. |
| `readonly_fold7` | 196 | Any ordered list of those receipt steps has identity amount effect. |
| `gap_receipts_readonly7` | 209 | The exact unchanged `receipts6` vault-meta filter/traversal of the synthetic tree consists only of such identity-effect receipts. No sorting, deduplication or set replacement. |
| `gap_not_receipt_fold7` | 235 | For any supplied distinct endpoint amount observations, this synthetic tree's actual receipt list cannot relate them by `ReceiptFold7`. Combined with the full quantified G1 satisfier, raw-tree validity and Initialized-domain results above, this tests the proposed inference from the CURRENT projections; it is not a counterexample to the full adopted semantics. |
| `root_body_irrelevant7` | 255 | ALL unchanged `Root13` constructors and their complete operational premises transport to an arbitrary replacement raw child body with the same call fields/endpoints. The proof retains source/runtime premises; it neither constructs a successful source call nor asserts that the replacement body is physical. |

`ReceiptStep7`/`ReceiptFold7` are an explicit receipt-only relational target with no raw-WRITE alternative. A Token receipt contributes exactly its decoded `RawEffect3`, using copies whose amount observations match the fold input/output. Non-Token receipts contribute identity. Deletion remains `none`. The definition stores neither a final balance nor a claim of physical linkage. The synthetic tree's Token call is read-only, so inclusive-parent/child double counting is not needed for this obstruction.

**Why the proposed boundary argument does not close (ii):** `committed_sequence13:122` establishes Token custody at root and transaction boundaries. `Root13`'s raw child-body parameter is not tied to its source folds/events by those boundary contracts (`root_body_irrelevant7`). The new complete-tree projection establishes recursive validity for its supplied `writes` and `exec`, but its G1 projection leaves post-owner entirely unconstrained (`rawEffect_owner_blind7`). Therefore one cannot substitute boundary ownership for ownership at an arbitrary raw WRITE predecessor. The synthetic Token call replaces ownership without changing amount; the later foreign-owned raw WRITE may change amount and restore the endpoint owner. Both receipt effects remain identity. This behavior is excluded by the real full SPL processor's semantics, which have not yet been projected and joined to these exact raw occurrence states by this lane. Merely naming a synthetic tree `validator` still does not establish physical instantiation.

**Row used:** the immediate-write rule is the RUNTIME-CUSTODY21 trace/ownership paragraph, quoted verbatim in the new source and in `AspisVaultFreezeGap10:28–47`: "For every instruction and nested invocation in the transaction, account data writes are permitted only to the account's owning program and through runtime writable privileges. CPI privileges cannot be escalated." `OwnerOnlyData7` is only its necessary local DATA-write condition, used for a diagnostic and the conditional local lemma; it is not a new adopted contract or full runtime instance. It intentionally does not claim ownership reassignment semantics or writable privilege checking. `poolForeign12` is not silently applied to an `Execution21.atom`: its parameters are invocation post-functions, not the raw contextual write relation. No new trust, post-owner frame, prefix custody invariant, source/event equality, no-CPI premise or amount equation is adopted here.

### Every hypothesis and unchanged assumptions

1. `writes`, `exec`, instructions, infos, signers, ancestors, keys/program ids, physical copies and endpoints are data/interpretation parameters. `raw` is precisely the existing recursive-validity component of the adopted complete-trace projection, with its actual endpoint threading. `spl` is unchanged `amountEffect3` with the SAME `exec`. `program` and `NonNative3` are G1's named program and Initialized/non-native preconditions. No amount-balance conclusion is assumed by `combined_token_writes7`.
2. The local foreign-write lemma's `rule` is the necessary immediate owner-only DATA-write condition of the adopted paragraph; `owner` selects the actual raw predecessor's Token ownership and `foreign` selects a foreign program. This is explicitly a conditional helper, not the requested discharge of those premises from `CommittedTrace13`.
3. Diagnostic program equalities, foreign/Token distinctness, exact tag-23 head and length 9 select the explicit synthetic execution. No emitted function is claimed to produce it. `domain` selects the same existing G1 Initialized/non-native input. Boundary owner equalities are the **kind** of boundary fact supplied by the accepted configuration result; the diagnostics do not assume actual source existence for arbitrary endpoints. `changed` is a selection of distinct observed endpoint data for the countermodel, not a balance assumption in a positive endpoint theorem.
4. `kind`/`readonly`/`step`/`fold` in the list induction helpers are the ordinary inductive inputs of a theorem ABOUT the new target relation; no operational theorem assumes that relation for actual execution. Receipt membership selects the actual syntactic traversal. `rawEffect_owner_blind7` has no proposition premise.
5. `root_body_irrelevant7` retains the entire unchanged `Root13` operational package. Its full hypotheses remain expanded in [ROUND13](VAULT-CONFIG-ROUND13.md#every-hypothesis-and-its-justification), including the pending EntryOwner and matching source/runtime interpretations. This is body-insensitivity of a predicate, not an instantiated committed history. No new `CommittedTrace13`/`Transactions13` theorem or transaction amount conclusion is claimed. RuntimeAtomic6 remains pending for failed transactions. No PlatformWord64 is added.

### Validation and receipts

[ROUND7-COMPILES](VAULT-CONS-ROUND7-COMPILES.json) retains every focused attempt, exact source hash/revision, expanded LEAN_PATH, command, exit, complete output and timing/RSS/swap/cgroup receipts. Source base revision **81ef4fece7e**. Final source SHA256 **2bdf4fdbfd1a143172724594343809e6ae3e1465194e164014f93d5b0d2ce64f** (final compile source revision `4055e3b2a63`; earlier attempts at `81ef4fece7e`).

| Attempt (`VAULT-CONS-r7-`) | Exit | Wall | Peak RSS KiB | Swap |
|---|---:|---:|---:|---:|
| write-01 | 1 | 0:02.01 | 4,706,084 | 0 |
| write-02 | 0 | 0:01.79 | 4,717,108 | 0 |
| write-03 | 0 | 0:01.89 | 4,719,472 | 0 |
| write-04 | 0 | 0:01.99 | 4,721,964 | 0 |
| write-05 (final) | 0 | 0:01.94 | 4,721,656 | 0 |

Write-01 needed the existing `AspisVaultAmountWitness3` import for its byte-derived u64-bound lemma. Write-02 fixed the import. Write-03 added the exact receipt-fold obstruction. Write-04 added the complete Root13 body-insensitivity audit. The first landing review flagged the ordinary English word `admit` in a comment; write-05 compiles the comment-only replacement `permit`, with unchanged theorem content. No unchanged gate was rerun; there was no memory kill, cap change, package replay or full manifest replay. Final output has four nonsemantic tactic/linter warnings. Every compile checked HOLD immediately before launch and used a serial FV_CAP_G=8 `fv_slot.sh` scope, `lean -j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.

X21 path order: `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`. The preceding overlays stayed read-only; only the new source/object were written in the lane's fresh-X21 overlay established in earlier accepted rounds. No retired overlay or object-tree copying. Pool emission **4d5140e0925**, pin **25693841f3e**; raw Funs/Types still hash to `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` / `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. [ROUND7-REUSE](VAULT-CONS-ROUND7-REUSE.json) freshly fingerprints 1,380 host paths: all 1,378 accepted round-6 fingerprints match, with the new source/object added. Accepted G1, raw-trace and configuration evidence is reused by reference. Host source replacements used `.new` then rename, exclusively under `W/p0/vcons`.

[ROUND7-AXIOMS](VAULT-CONS-ROUND7-AXIOMS.json) records all 12 final audits. Only propext, Classical.choice, Quot.sound and accepted pinned emitted externals appear. The Root13 predicate audit inherits its existing 72 pinned externals; each is mapped to its accepted trust row. No new/forbidden/unmapped final dependency. The failed first elaboration output is retained as failure evidence only. [ROUND7-LANDING](VAULT-CONS-ROUND7-LANDING.json) records the two post-commit `review_landing.py HEAD origin/future-version` invocations: the first flagged the comment word above; the second follows that exact source change; X21 exact-source receipts are required for Pool-dependent credit. Review is evidence checking, not acceptance of the missing endpoint theorem.

**Out of scope: custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend.** No deployment, transaction, wallet/key operation or cleanup was performed.

### Handoff

Established: successful Token scope's combined raw fold and G1 effect share endpoints; immediate foreign-write amount preservation conditional on ownership at that write; an exact current-projection obstruction, including a fully quantified G1 satisfier, raw-tree validity, owner-only DATA-write condition, Initialized input domain, actual vault receipt traversal, and failed receipt-only fold; Root13 raw-body insensitivity.

Retained assumptions: adopted G1/raw trace contracts and their physical instantiation obligations; unchanged operational configuration package; pending EntryOwner/RuntimeAtomic6. No new trust or positive amount-balance premise. Validation run: five focused X21 attempts, one exact final source compile and 12 final audits; unchanged dependency evidence reused with matching fingerprints. Remaining blocker: derive and physically link Token ownership at the actual raw write predecessors using the already adopted full SPL/runtime semantics and source provenance. The requested per-committed-transaction receipt-only fold remains open. Next deliverable: that ownership/source-to-raw-prefix link and the remaining receipt-fold induction, without assuming prefix preservation as a field. This diagnostic is not substituted for the ONE requested reduction.

Status: target not yet established.

## Lead review of round 7 (zk-11, 17 November 2026)

Accepted as partial. 1/1 clean in X21.
- Proved: the combined effect of a Token instruction's writes is its amountEffect3 effect.
- Interface countermodel: ownership at the transaction BOUNDARY, together with the current projections, does not give ownership at EACH intermediate WRITE. That is right: committed_sequence13 fixes the program owner at root boundaries only.
Next, round 8, ONE deliverable: a PER-WRITE ownership invariant, by induction over the complete trace (traceComplete6). The vault's program owner is legacy Token immediately before every WRITE to it. Ingredients:
(i) the runtime rule that an account's owner can be changed only by its current owner program, and only when its data is zeroed;
(ii) legacy Token never changes an account's program owner (the SPL-LEGACY-EXEC21 projection; CloseAccount zeroes data and lamports but does not reassign within the transaction).
Cite the ADOPTED text for (i): RUNTIME-CUSTODY21, or the runtime trust rows of the 4 November and 10 November decisions. If no adopted row states (i), STOP and quote the closest text; do not assume it.
Then finish the reduction: the vault endpoint amount equals the fold of the receipts' amountEffect3 effects.
Status: target not yet established.

## Round 8 — STOP at the required adopted runtime text

Status: target not yet established.

The ONE deliverable remains unproved: per-WRITE legacy Token ownership and the
per-committed-transaction receipt-only amount fold. Applied the brief and round-7
lead review's explicit STOP: no adopted row stating the current-owner/zero-data
owner-reassignment rule was located. The closest adopted RUNTIME-CUSTODY21 text
is: “For every instruction and nested invocation in the transaction, account data
writes are permitted only to the account's owning program and through runtime
writable privileges. CPI privileges cannot be escalated.” This does not state
program-owner reassignment semantics.

[ROUND8-STOP](VAULT-CONS-ROUND8-STOP.md) gives exact quotations, the 4/10 November
decision and trust-inventory audit, and two closer historical source observations
that are not adopted rows. [ROUND8-INPUTS](VAULT-CONS-ROUND8-INPUTS.json) pins the
inspected source revisions/hashes. Fetched and merged origin/future-version first
to f689af8c5f8. No new Lean, contract, hypothesis or axioms; no compile or unchanged
gate rerun. Existing round-7 X21 receipts are cited as unchanged historical evidence,
not new Pool-dependent proof credit. [ROUND8-LANDING](VAULT-CONS-ROUND8-LANDING.json)
records review_landing.py. The requested new SPL owner projection is not claimed
after the prerequisite STOP.

Remaining blocker: locate the adopted rule or resolve its explicit recording and
adoption with the lead. Then prove the source-cited SPL owner projection, complete
trace ownership induction and receipt fold. Earlier EntryOwner/RuntimeAtomic6 and
physical runtime/source linkage obligations remain unchanged.

Out of scope: custody exclusion of unmatched debits (round 6); Frozen-input coverage;
composition; the composed conservation proof; the deployment observation; NULLIFIER
and double-spend. No deployment, wallet/key operation or cleanup occurred.

Status: target not yet established.

## Lead review of round 8 and ruling: RuntimeOwnerChange8, named and pending (zk-11, 17 November 2026)

Accepted as a correct STOP. The audit is right: the adopted RUNTIME-CUSTODY21 limits DATA writes to the owning program, but no adopted row limits reassignment of the PROGRAM OWNER.
This is a standard Solana runtime rule. The runtime's account-change checks allow an owner change only by the current owner program, only on a writable non-executable account, and only when the data is zero-initialized. It is a runtime assumption of the class covered by the 4 November standing delegation ("must still be recorded as trust rows and reported"). Recent runtime rows (RuntimeAtomic6, the System funding-owner) went to the owner for explicit adoption, so for consistency:
Ruling: define RuntimeOwnerChange8 as a NAMED PENDING runtime trust row, like EntryOwner and RuntimeAtomic6. Quote the rule from the pinned validator source (cite the agave file and lines for the owner-change check at the toolchain/runtime version of record). Give a satisfier and a violator. Carry it as a hypothesis, NOT adopted, and send it to the owner through the other lead's batch. The proofs proceed conditionally on it.
Next, round 9, ONE deliverable: with RuntimeOwnerChange8 as a named pending hypothesis, the per-WRITE Token-owner invariant and the receipt fold (vault endpoint amount = fold of the receipts' amountEffect3 effects).
Status: target not yet established.

## Round 9 — STOP: pinned CloseAccount reassigns the program owner

Status: target not yet established.

The ONE deliverable remains unproved. Source inspection found a genuine
counterexample to the requested universal ingredient “Token never reassigns
owner”: the lane's exact pinned reference Token processor
3d53b934b90d5b5d5716553fbcbf63aa20a07c70 calls delete_account on successful
CloseAccount (:706). Its on-chain helper assigns System (:1043), then resizes
data to zero (:1044). This applies to an initialized, non-native, zero-amount
account with a valid signing token authority and refund destination; it is not
a malformed-input objection. It does not construct a close of the selected
canonical vault under Root13 or refute the narrower receipt-fold conclusion.
The binding false-obligation STOP applies; no false SPL projection is assumed.

[ROUND9-STOP](VAULT-CONS-ROUND9-STOP.md) gives the exact call path, counterexample,
immutable sources/lines and next deliverable. [ROUND9-INPUTS](VAULT-CONS-ROUND9-INPUTS.json)
fingerprints the inputs and downloaded sources. The recorded runtime is
solana-transaction-context 4.2.1 / Agave c4b48df969a9e4f121e14a389bd7bec34c752507;
its instruction_accounts.rs:91–110 checks current owner, writability and
zero/empty data. It has no executable check in set_owner. That extra clause
needs separate version/feature justification. RuntimeOwnerChange8 is reported
as a named pending proposal, NOT adopted or instantiated. No weaker contract
is silently installed; no new Lean, hypothesis or theorem is added.

Merged origin/future-version first to 546fefa383a. Ran a source/hash audit and
[ROUND9-LANDING](VAULT-CONS-ROUND9-LANDING.json). No compile or unchanged gate
ran; no new Pool-dependent proof credit is claimed. Accepted round-7 and
round-13 X21 receipts are reused by reference only. EntryOwner and
RuntimeAtomic6 remain pending. The per-WRITE induction and receipt-only
per-committed-transaction endpoint fold remain open.

Next: correct the SPL projection to cover CloseAccount's System-owner/empty-data
outcome, resolve the runtime wording, and prove which owner-changing branches
are unreachable for the selected vault from existing source/custody evidence
at raw occurrence positions. No no-close or prefix-ownership premise is added.

Out of scope: custody exclusion of unmatched debits (round 6); Frozen-input
coverage; composition; the composed conservation proof; the deployment
observation; NULLIFIER and double-spend. No deployment, transaction, wallet/key
operation or cleanup occurred.

Status: target not yet established.

## Lead review of round 9 and corrected ruling (zk-11, 17 November 2026)

Accepted as a correct STOP. Both errors are MINE:
(1) "legacy Token never reassigns owner" is FALSE: CloseAccount assigns System ownership (processor.rs:1043-1044);
(2) the recorded Agave set_owner check (transaction-context/src/instruction_accounts.rs:91-110 at c4b48df969a) has no executable clause.
Corrected ruling:
- RuntimeOwnerChange8 is EXACTLY the three source-backed checks of set_owner: the current program is the old owner; the account is writable; the data is empty or all-zero. Quote them verbatim, with that satisfier and that violator. It remains a NAMED PENDING runtime row for the owner batch, in this corrected form.
- Token clause: legacy Token changes an account's program owner ONLY in CloseAccount (cite processor.rs:1043-1044), as an SPL-LEGACY-EXEC21 projection.
- Invariant: the vault's owner is legacy Token immediately before every WRITE to it that PRECEDES the first CloseAccount of the vault in the trace.
- Fold: up to that point the receipt fold holds. A CloseAccount of the vault is already in the UNMATCHED class (round 4); excluding it is the custody step. It needs the owner's or close authority's signature; the close authority is None and the owner is the PDA.
Round 10 ONE deliverable: the corrected RuntimeOwnerChange8 contract, the CloseAccount-only Token owner clause, the prefix invariant, and the receipt fold up to the first vault CloseAccount.
Status: target not yet established.

## Round 10 — corrected owner-change row, CloseAccount prefix and receipt fold

Status: target not yet established.

The ONE conditional reduction is now proved in
[AspisVaultClosePrefix10](../lean/refine/AspisVaultClosePrefix10.lean): Token
ownership at every retained raw mutation predecessor before the first successful,
committed-effect CloseAccount of the selected vault, and a **receipt-only** fold
of the unchanged `amountEffect3` effects to that prefix endpoint. The selected
CloseAccount itself and its body are excluded from this prefix; they remain in
the unchanged round-4 **unmatched** class. No custody exclusion is asserted.
The theorem concerns committed effects: a failed invocation's entire tentative
subtree contributes neither writes nor receipts. It does not assert ownership
at tentative writes in a discarded failed subtree or an amount theorem for a
failed transaction.

Merged `origin/future-version` first, fast-forward `2b7f2562e41` to
`4dd7674a9de`. Read the complete repository AGENTS.md, the round-9 lead review
and CORRECTED ruling, VAULT-CONFIG/ROUND13, and the full `Transactions13`,
`CommittedTrace13`, `Root13`, `committed_sequence13` statements. No existing
Lean/model/Rust/emission/library file was changed. The only existing file
modified is this expressly requested append-only record. No wallet/key,
transaction, deployment or cleanup operation was performed.

### Corrected runtime row and SPL projection

[contracts/RuntimeOwnerChange8.lean:28](../lean/refine/contracts/RuntimeOwnerChange8.lean#L28)
defines `AspisContracts.RuntimeOwnerChange8` as exactly:

```lean
program = oldOwner ∧ writable = true ∧ ∀ b ∈ data, b = 0#u8
```

It is a **NAMED PENDING runtime row, NOT adopted**. Its source comment quotes
all three rejection checks verbatim from Agave
`c4b48df969a9e4f121e14a389bd7bec34c752507`,
`transaction-context/src/instruction_accounts.rs:91–110`. Empty data satisfies
the universal byte condition. There is no executable condition. The satisfier
(:32) uses current program = old owner, writable=true, empty data; the violator
(:36) uses a foreign current program with the other checks satisfied. These
are logical row examples, not executed owner assignments. For any distinct
requested replacement owner they respectively pass/fail these three checks;
no sufficiency claim about allocation, reachability or other runtime operations
is made. `Runtime8` applies this row only when an individual atom changes owner.

[contracts/SPL_LEGACY_EXEC21_ownerChange8.lean:34](../lean/refine/contracts/SPL_LEGACY_EXEC21_ownerChange8.lean#L34)
defines the new source-backed **projection of the adopted SPL-LEGACY-EXEC21
semantics**, not a new adoption or a verification of the external processor.
`TokenWrites8 ix body` retains every direct mutation and sequence; any program
owner change of **any key** requires `instructionOp3 (ix,[]) = some (.close key)`.
It explicitly retains the processor's no-CPI property (a call child is False),
so no inclusive Token scope is added to descendant Token receipts. The reference
processor `3d53b934b90d5b5d5716553fbcbf63aa20a07c70` calls `delete_account` only
from CloseAccount (:706); its on-chain helper assigns System (:1043), then
resizes data to zero (:1044). SetAuthority changes encoded token authority,
not program ownership. The dispatcher and processor contain no CPI invocation.
[ROUND10-SOURCES](VAULT-CONS-ROUND10-SOURCES.json) freshly verifies the exact
source hashes and records the owner-assignment/call-site audit and excerpts.
Physical decoder/program-image/body/mutation linkage remains an instance duty.

### Exact theorem ledger and scope

[ROUND10-STATEMENTS](VAULT-CONS-ROUND10-STATEMENTS.md) reproduces every new
theorem's **full statement** and file:line; the referenced sources contain the
full definitions, including every contract. All results are conditional local
trace/source-projection reductions, not a composed conservation theorem or a
physical deployment instance.

| Theorem in `AspisVaultClosePrefix10.lean` | Line | Established / limit |
|---|---:|---|
| `direct_owner8` | 74 | A direct Token body's owner remains Token and every internal mutation has a Token-owned predecessor, unless its instruction closes the selected key; uses the source projection and raw threading, not assumed prefix ownership. |
| `end_unstopped8` | 91 | Without a selected close, the computed prefix endpoint is the actual raw post-state. This is a helper implication, not a no-close assumption of the principal reduction. |
| `receipt_append8` | 110 | Composition of two already related receipt-list folds; a list lemma, not transaction composition. |
| `close_prefix10` | 123 | From the explicit raw/runtime/SPL/domain inputs and one entry-owner fact, derives prefix endpoint Token ownership, `PrefixOwners8` at **every** retained atom predecessor, and `ReceiptFold7` from the actual entry amount observation to the actual prefix-end amount observation. No raw-WRITE alternative remains in the amount fold. |
| `all_occurrences10` | 194 | `allReceipts10` equals the receipt map of the unchanged `occurrences6` for every positional path and ancestor list. |
| `direct_receipts10` | 209 | The source-projected direct Token body has no child invocation receipts. |
| `receipt_prefix10` | 220 | The prefix receipts are an exact ordered list prefix of that complete traversal; if no selected close occurs they are the whole list. No sorting, deduplication or ancestry erasure. |
| `committed_root_prefix10` | 266 | For any selected root occurrence of any committed transaction in the accepted round-13 sequence package, **derives** its entry-owner fact from `committed_sequence13`, then applies the same reduction to the complete raw tree. No raw-prefix-owner premise is added to Root13. |

`stops8`, `prefixEnd8`, `prefixReceipts8` and `PrefixOwners8` use the same
recursive stopping rule: atoms in order; sequences stop after the first stopped
child; a successful foreign invocation expands its body; a successful Token
CloseAccount of this key stops **at entry, before any mutation**; another Token
instruction contributes its one inclusive G1 receipt and all its direct
mutations to the owner audit. Failed invocation scopes have no committed effect.
The endpoint is an actual threaded raw state, not a synthetic endpoint residual.
Deletion stays `none` in the unchanged amount observation; it is not turned into
a surviving zero account.

The receipt list is explicitly **unfiltered**: it retains every successful
invocation occurrence, including foreign/other-account calls, rather than
claiming it equals the existing vault-meta-filtered `receipts6`. Each foreign
receipt is identity under the unchanged `ReceiptStep7`; each Token receipt uses
G1 on this selected account, including irrelevant-account cases. This retains
all actual receipts and is compatible with round-4's raw receipt carrier; it
does not invent an instruction or infer vault relevance from ancestry. The
complete ordered-prefix link is proved against `occurrences6` itself. Every
ancestor id and duplicate occurrence is retained. The fold is relational in
`Option Nat`, exactly `ReceiptFold7`/`RawEffect3`, not yet a D/W/U sum or source
attribution result. No unproved amount equation is a premise.

### Every hypothesis and its justification

1. Keys/program ids, physical states, instruction trees, `writes`, `exec`,
   writable interpretation and ancestor list are data/interpretation parameters.
   `Raw6 writes exec e` is the unchanged complete raw validity/threading relation;
   the final root bridge obtains it from the adopted
   `RUNTIME_CUSTODY21.traceComplete6` with the **same exec and writes** and actual
   observed/validator identity. It is not inferred from Root13's boundary result.
2. `Runtime8 writable program e` threads the immediate executing program at every
   atom. It contains only the existing owner-only DATA rule
   (`OwnerOnlyData7`, quoted in round 7) and the **pending RuntimeOwnerChange8**
   necessary checks for an actual owner mutation. It contains no Token-prefix
   invariant, receipt equation, amount fact or no-close premise. Actual runtime
   atom granularity/current-program/writability/data linkage remains required.
   Its writable predicate is an interpretation parameter for the per-mutation
   rule, not an adopted concrete validator instance.
3. `SPL_LEGACY_EXEC21.ownerChange8 token e` is the source-justified contextual
   owner-mutation/no-CPI projection described above. It is global in accounts,
   permits the real CloseAccount owner assignment, and contains no vault owner
   invariant or amount-balance equation. It is conditional on instantiating the
   adopted full Token semantics with the exact supplied tree. No false universal
   owner-preservation hypothesis is retained from the round-7 ruling.
4. `SPL_LEGACY_EXEC21.amountEffect3 exec token` is unchanged G1, using that same
   `exec`. `AmountDomain6 token key e` is exactly its existing Initialized,
   165-byte, non-native call-input domain, not Frozen coverage or an amount
   equation. No new arithmetic, no-wrap or PlatformWord64 premise is introduced.
5. The generic induction starts with a single entry-owner equality and a foreign
   outer context. These are induction inputs, not per-write facts. The root
   bridge **discharges the entry-owner equality** from `committed_sequence13`'s
   actual root-boundary custody result and `Initial11`; Token≠System supplies
   the outer context. A root is a call, so the artificial enclosing context does
   not govern any root-body atom: the root instruction id replaces it.
6. The root bridge retains the entire unchanged round-13 package: Initial11,
   Canonical11, token≠system, `∀ t ∈ ts, CommittedTrace13 ... t`, ordered
   `Transactions13`, the physical base `before key = initial`, and positional
   transaction/root membership. Every Root13/source/SDK/primitive/fidelity/
   preprocessing hypothesis remains expanded in
   [ROUND13](VAULT-CONFIG-ROUND13.md#every-hypothesis-and-its-justification).
   **EntryOwner remains named and pending inside Root13**. It is not replaced
   by a new endpoint or prefix assertion. **RuntimeAtomic6 remains named and
   pending for failed transactions**; it is neither used nor discharged by this
   committed-root theorem. No claim that fees or nonce rollback equal original
   physical endpoints is added.
7. Helpers ABOUT folds/source shapes take those inductive relations as ordinary
   theorem inputs. The actual reduction constructs its receipt fold; it never
   assumes that fold or an endpoint amount equation for actual execution.

### Validation and receipts

[ROUND10-COMPILES](VAULT-CONS-ROUND10-COMPILES.json) retains every attempt's
exact target, expanded command/LEAN_PATH, source SHA256, source revision, exit,
wall time, peak RSS, swaps, stdout (including complete axiom output), stderr,
cgroup admission and limits. [ROUND10-INPUTS](VAULT-CONS-ROUND10-INPUTS.json)
identifies the final exact source hashes. All sources were committed before
host compilation. Final source revision: `a1a0cc36dd6`.

| Attempt (`VAULT-CONS-r10-`) | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| runtime-01 | 0 | 0:01.78 | 4,702,108 | 0 |
| spl-01 | 1 | 0:00.08 | 202,600 | 0 |
| runtime-flat-01 (final runtime) | 0 | 0:01.79 | 4,701,840 | 0 |
| spl-flat-01 (final SPL) | 0 | 0:01.71 | 4,699,984 | 0 |
| prefix-01 | 1 | 0:01.98 | 4,711,604 | 0 |
| prefix-02 | 0 | 0:01.97 | 4,720,484 | 0 |
| prefix-03 | 1 | 0:02.13 | 4,717,696 | 0 |
| prefix-04 | 1 | 0:02.28 | 4,716,144 | 0 |
| prefix-05 (final reduction/bridge/audit) | 0 | 0:02.15 | 4,728,480 | 0 |

The first SPL attempt exposed Lean's first-directory resolution for `contracts`:
the read-only rekey overlay shadows new contract submodules in the lane overlay.
The corrected command compiles the two contract files with their own directory
as module root, yielding flat module imports/objects entirely in vcons. Their
required keyed source filenames and Prop names are retained; no read-only overlay
was written, reordered, or copied. Recompiling the runtime file under the flat
module root was required environment/module-identity evidence, not an unchanged
gate rerun. Prefix-01/02 fixed endpoint definitional simplifications; prefix-03
added the new occurrence-prefix audit and committed-sequence bridge; prefix-04/05
fixed explicit positional list rewrites and removed a redundant final tactic.
Failed elaboration axiom output is failure evidence only. The final audits are
clean. There was no memory failure, cap increase, swap or full manifest replay.

Every launch checked HOLD immediately beforehand and used a serial
`FV_CAP_G=8 fv_slot.sh` scope, timeout 180 s, Lean
`-j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB,
MemorySwapMax 0, with admission/reservation receipts. The fresh-X21 lane overlay
is `W/p0/vcons/objs-x21`. Path order remains exactly:
`W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`.
The preceding overlays stayed read-only. The X21 joint root is before its pinned
library roots; no retired lane overlay appears.

[ROUND10-REUSE](VAULT-CONS-ROUND10-REUSE.json) freshly hashes all **1,380**
accepted round-7 host fingerprints: **all match**, including the complete
round-13 dependency objects, unchanged G1/raw trace modules, sealed program
roots and raw emissions. Six new source/flat-object fingerprints are added. The measured lane footprint
is 3,745,225 bytes (below 3 GB).
Pool emission remains **4d5140e0925**, pin **25693841f3e**. Raw Pool Funs/Types
hashes remain `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`
and `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.
The unchanged round-7 and VAULT-CONFIG round-13 receipts are reused by reference;
no unchanged gate is rerun. Host replacements used `.new` then rename within
the lane directory only; no deletion or object-tree copying.

[ROUND10-AXIOMS](VAULT-CONS-ROUND10-AXIOMS.json) records **10 final theorem
audits**. Only propext, Classical.choice, Quot.sound and pinned emitted externals
appear; every emitted external is mapped to its exact accepted trust row and
declaration provenance, reused from ROUND7-AXIOMS. The committed-root bridge
inherits the unchanged source/configuration package's externals. No new axiom,
forbidden or unmapped dependency appears. These are focused X21 checks with
hash-verified reuse, not a complete release replay.

[ROUND10-LANDING](VAULT-CONS-ROUND10-LANDING.json) records
`review_landing.py HEAD origin/future-version`; Pool-dependent credit uses the
new exact-source **X21** receipts. Review checks landing/evidence consistency,
not adoption or physical release instantiation.

**Out of scope: custody exclusion of unmatched debits (round 6); Frozen-input
coverage; composition; the composed conservation proof; the deployment
observation; NULLIFIER and double-spend.**

### Handoff

Established: the corrected named pending runtime checks with satisfier/violator;
a source-backed CloseAccount-only Token program-owner projection; induction of
Token ownership at every committed-effect raw mutation predecessor before the
first selected close; the receipt-only amountEffect3 prefix fold; exact complete
ordered-occurrence prefix linkage; and the root-entry bridge from the unchanged
committed_sequence13 package. The selected close remains unmatched, not excluded.

Assumptions retained: full operational round-13/source/SDK/runtime packages,
G1's Initialized/non-native domain, complete raw trace and physical decoder/body/
mutation linkage. RuntimeOwnerChange8, EntryOwner and RuntimeAtomic6 are named
pending; no adoption or deployment instance is claimed. Validation run: focused
X21 attempts and ten clean final audits. Reused: all 1,380 accepted fingerprints
match; unchanged gates were not rerun. Remaining blocker: exclude unmatched
vault debits/CloseAccount using the existing custody/source/signer facts, then
handle Frozen inputs and later amount composition. Next deliverable: the custody
exclusion step, retaining CloseAccount's actual System-owner/deletion behavior.

Status: target not yet established.

## Lead review of round 10 (zk-11, 17 November 2026)

Accepted. 3/3 clean in X21. Proved, conditionally:
- the corrected RuntimeOwnerChange8 (Agave set_owner's three checks), NAMED PENDING, with a satisfier and a violator;
- the projection that legacy Token reassigns an account's owner only in CloseAccount;
- per-write Token ownership before the first CloseAccount of the vault;
- the receipt-only prefix fold, bridged to committed_sequence13.
Pending owner: RuntimeOwnerChange8, EntryOwner, RuntimeAtomic6.
Next, round 11, ONE deliverable: CUSTODY EXCLUSION of the unmatched-debit class (round 4). In every committed transaction, no successful Burn/BurnChecked of the vault, no non-Pool outgoing Transfer/TransferChecked from it, and no CloseAccount of it. Each needs the vault owner's or delegate's signature (CloseAccount: owner or close authority). The owner is the Pool PDA; the delegate and close authority are None (custody constancy, committed_sequence13). nonPool_signer_absent11 gives no PDA signer under non-Pool roots, and the Pool's own source issues only the planned deposit and withdrawal transfers (the shape theorems of VAULT-CONFIG rounds 8 and 12). Cite the spl-token processor's authority checks for each instruction. With that, the prefix fold covers the whole transaction, since no CloseAccount ever happens.
Status: target not yet established.

## Round 11 — custody-exclusion interface audit; exclusion not established

Status: target not yet established. **The requested custody exclusion is not
proved, and round 10's prefix fold is not promoted to a whole-transaction fold.**
The obstacle is an absent source-log-to-raw-call-tree bridge, not a missing
custody field and not Frozen-input behaviour. This round records a focused
structural audit of that obstacle. It is not a counterexample to deployed
execution, a change to the target, or a claim that any actual committed
transaction contains the synthetic call used by the audit.

Merged `origin/future-version` first, fast-forward `b285ee9ab8f` to
`3e0bbd8aaec`. Read `/Users/dominic/ZK/AGENTS.md`, the round-10 lead review,
VAULT-CONFIG/ROUND13, the complete `Root13`, `CommittedTrace13`,
`Transactions13`, `committed_sequence13`, non-Pool signer theorem and Pool
source-shape interfaces. The accepted VAULT-CONFIG lane remains COMPLETE as
its conditional custody/state endpoint composition. It is not retracted or
strengthened here. New Lean file only:
[AspisVaultCustodyExclusionGap11](../lean/refine/AspisVaultCustodyExclusionGap11.lean).
This requested record append is the sole modification to an existing file.

### Exact obstruction and statement audit

`Root13.terminal` uses `RuntimeFaithful31`, whose conclusion is
`root.post = fold unsigned signed verifier writePost root.pre log` for the
computed successful source log. `Root13.handler` uses
`RuntimeFaithfulPool6` with the same endpoint formula. The Pool source-shape
proofs in rounds 8/12 constrain that **computed log**. These statements do not
identify its calls with the internal calls in `root`'s raw body.
`Root13.nonPool` likewise threads its supplied `Step11` observations without
identifying them with `occurrences6` of the raw body. `traceComplete6` separately
identifies two raw trees and proves `Raw6`; it contains no equation to the
Pool source log or to that `Step11` list. These are different carriers, not
interchangeable uses of the word trace.

The new checked theorem `root13_body_unconstrained11` replaces a call root's
body by **any** other `Execution21`, retaining the same root instruction,
infos, signers, before/tentative endpoints, success bit, event list and every
existing `Root13` premise. `committed_trace_body_unconstrained11` shows that
this persists through the exact `CommittedTrace13` package (including raw
preprocessing); `transactions_body_unconstrained11` shows the exact ordered
`Transactions13` relation also survives. Before/after states and the round-1
base are unchanged. Thus adding `committed_sequence13` does not identify the
internal raw occurrences: its custody conclusion is valid on the unchanged
endpoints of both trees.

`insert11` supplies a specific test: append a successful identity-endpoint
call to a successful root body. `inserted_occurrence11` proves it occurs in
the unchanged complete receipt traversal with the exact ancestor list
`[rootIx.program_id]`. `inserted_burn11` specializes to a supplied instruction
decoding as `.burn key 0`. This is a conditional structural witness, not a
constructed physical Burn execution: **it takes the decoder equality as an
input and does not prove Token success, program identity or deployment
satisfiability**. Its purpose is to expose the universal body freedom, which
`root13_body_unconstrained11` proves without any Burn premise.

The auxiliary tests make their limits explicit. `raw_insertion11` retains raw
validity only when the same `exec` allows that identity call and `writes a a`
is supplied. It does not establish either fact for a concrete validator.
`runtime_insertion11` and `token_source_insertion11` preserve round 10's raw
owner/data/no-CPI projections for the inserted identity atom; no owner mutation
or Token child call is introduced. `zero_burn_effect11` proves only that the
existing G1 `RawEffect3` formula permits an identity zero Burn when the amount
observation and u64 bound hold. It does not establish authority validation.
Consequently these tests are not a joint model of every adopted contract or
an on-chain counterexample. In particular they must not be used to claim the
physical custody target false.

The closest existing source-to-child-list definition is
`RuntimeCpi.children28Combined30`, in
[contracts/RuntimeCpi_children30](../lean/refine/contracts/RuntimeCpi_children30.lean).
It is explicitly an unadopted proposal, is absent from `Root13`, and even its
direct-child equation would still require callee-body/positional linkage for
all nested occurrences. It was neither assumed nor adopted in this round.
Installing a callback saying every raw Token occurrence is a safe source call,
or assuming no Burn/no Close/no unmatched debit, would carry the requested
conclusion; no such hypothesis was added.

### Token authority checks and the valid intended route

The pinned Token processor was freshly fetched for source inspection; SHA256
`400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1`
matches accepted [ROUND3-SOURCES](VAULT-CONS-ROUND3-SOURCES.json).
[ROUND11-SOURCES](VAULT-CONS-ROUND11-SOURCES.json) records the check.
At token reference `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`:

- [Transfer/TransferChecked, processor.rs:272–298](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L272):
  validate the matching delegate and allowance, otherwise the token owner.
  Self-transfer and zero amount reach this validation before returning.
- [Burn/BurnChecked, :620–648](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L620):
  validate the matching delegate and allowance, otherwise the owner, except
  the explicit System/incinerator special-owner branch. Zero amount still
  reaches that check.
- [CloseAccount, :687–699](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L687):
  choose the close authority if present, otherwise the owner; validate it
  except the special-owner branch, which constrains the destination.
- [validate_owner, :989–1024](https://github.com/solana-program/token/blob/3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs#L989):
  require authority-key equality; the ordinary branch requires signer
  privilege. The Token-owned multisig branch instead counts distinct
  configured members, so authority-account signer absence alone is insufficient
  unless the existing ordinary-authority domain observation is linked.

These checks support the intended SPL authorization projection, with the
existing ordinary/non-special-owner domain retained. `Initial11` plus custody
constancy supplies Pool-PDA authority, no delegate and no close authority at
its proved boundaries. `nonPool_signer_absent11` supplies signer absence on
its supplied non-Pool observations. Pool source shapes supply the source-log
whitelist. **What is still needed is a proved/adopted raw operational link
identifying those observations and source calls with every selected raw
occurrence, at its actual predecessor state.** Boundary custody must not be
silently promoted to per-occurrence custody inside a Pool root.

The requested no successful Burn (including zero), no non-Pool-ancestry
outgoing transfer, no CloseAccount, and no other changed unmatched class are
all left open here. A single missing Burn exclusion already prevents credit
for their conjunction. No no-close conclusion is supplied to `stops8`,
`end_unstopped8` or `receipt_prefix10`.

### Full statements, classification and every hypothesis

[ROUND11-STATEMENTS](VAULT-CONS-ROUND11-STATEMENTS.md) contains the full numbered
source (every quantifier, definition and proof), final printed principal
statements and all thirteen final axiom audits. Names are in
`AspisRefine.Pool.VaultCons.Gap11`. Every theorem is a **local structural
interface/helper theorem**, not a source-to-model exclusion refinement.

| Theorem | File line | Exact claim/limit |
|---|---:|---|
| `root13_body_unconstrained11` | 18 | Existing Root13 evidence survives arbitrary body replacement; no physical validity conclusion. |
| `inserted_occurrence11` | 44 | The inserted successful call is in the complete raw receipt traversal. |
| `root13_insertion11` | 57 | Same Root13 evidence for the specific inserted-call tree. |
| `raw_insertion11` | 75 | Raw validity retained under explicit instruction-result and identity-write inputs. |
| `runtime_insertion11` | 89 | Per-atom runtime owner/data rules retained for the identity insertion. |
| `token_source_insertion11` | 104 | Token direct-body owner/no-CPI rule retained, for a foreign enclosing root. |
| `zero_burn_effect11` | 123 | Existing RawEffect3 formula accepts identity zero burn with amount/u64 bound inputs. |
| `inserted_burn11` | 131 | Conditional source-package/occurrence witness for a supplied zero-burn decoder equation. |
| `changed_pre11` / `changed_post11` | 160 / 163 | Body change preserves physical root endpoints. |
| `changed_thread11` | 166 | Root-list Thread21 retained under the same body map. |
| `committed_trace_body_unconstrained11` | 178 | Exact committed operational package retained; no raw-source-link conclusion. |
| `transactions_body_unconstrained11` | 202 | Exact transaction threading retained, including empty lists. |

All keys, instructions, infos, signer lists, physical states, bodies, event
lists, `f`, writes/exec and writable interpretation are arbitrary **test data**.
The Root13/CommittedTrace13/Transactions13/Thread21 inputs are the unchanged
relations being audited, not additional release hypotheses. All their
source/SDK/primitive/initial-domain/canonical/preprocessing obligations remain
as expanded in [VAULT-CONFIG-ROUND13](VAULT-CONFIG-ROUND13.md). The raw-insertion
test's two extra inputs are explicitly hypothetical interpretation outcomes;
the decoder test's equality is explicitly an instruction-class test input;
the raw-effect test's amount and bound are its existing formula domain.
None is promoted to an assumption of a new exclusion theorem. No theorem in
this round asserts that all these inputs are jointly physically satisfiable.
No PlatformWord64, arithmetic no-wrap assumption, new contract, axiom, or
conclusion-carrying structure was introduced.

**Named pending obligations remain RuntimeOwnerChange8 and EntryOwner;
RuntimeAtomic6 remains named and pending for the separate failed-transaction
case.** No adoption, discharge or failed-transaction extension is claimed.

### Validation and receipts

The only changed Lean target was compiled first and serially in X21, from
committed sources. [ROUND11-COMPILES](VAULT-CONS-ROUND11-COMPILES.json) preserves
both attempts with exact target/command, committed source revision/hash,
expanded LEAN_PATH, exit, wall time, peak RSS, swap, complete stdout/stderr and
cgroup admission/limits. Final source revision `bf13df68f1c`.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| `VAULT-CONS-r11-gap-01` | 1 | 0:01.79 | 4,705,512 | 0 |
| `VAULT-CONS-r11-gap-02` | 0 | 0:01.91 | 4,718,468 | 0 |

Gap-01 exposed the shape of `OwnerOnlyData7` in an auxiliary proof: it takes
both key and foreign-program arguments. Gap-02 corrects that lambda and adds
the committed-package audit. Failed output is retained as failure evidence;
only gap-02 is final. [ROUND11-AXIOMS](VAULT-CONS-ROUND11-AXIOMS.json) maps all
72 external labels in the thirteen final audits to their exact pinned
TypesExternal/FunsExternal declarations and trust rows, reusing the accepted
ROUND13 map. Only those externals and propext/Classical.choice/Quot.sound
appear; no forbidden or unmapped final axiom appears.

Every launch checked `W/p0/HOLD` absent immediately before the capped command.
Each scope used `MemoryHigh=6 GiB`, `MemoryMax=8 GiB`, `MemorySwapMax=0`, and
`lean -j1 -M7000 -DElab.async=false`. The path was:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)
```

The first three overlays stayed read-only. The lane overlay is the fresh X21
overlay established in earlier accepted rounds, before `x21env/joint/out`;
no object tree was copied. The sealed path's `x20/aeneas-objs` is the X21
library root. [ROUND11-REUSE](VAULT-CONS-ROUND11-REUSE.json) freshly rechecks
all **1,386** preceding source/object fingerprints, all matching, including
Pool emission `4d5140e0925`, pin `25693841f3e`, and verifier raw hashes. New
source/object fingerprints are retained separately. Unchanged gates rerun: 0.
No frozen manifest replay, package build, runtime suite, deployment query,
wallet/key operation or on-chain transaction ran. The receipt collector is
[ROUND11-COLLECT](VAULT-CONS-ROUND11-COLLECT.py); it launches no builds.

Out of scope remains **custody exclusion of unmatched debits (round 6)** as
listed in the brief's out-of-scope line; that phrase overlaps this round's
explicit requested target. This record follows the round-10 lead review's
more specific direction as the target and does not use the overlapping phrase
to excuse or claim closure. Also out of scope: **Frozen-input coverage;
composition; the composed conservation proof; the deployment observation;
NULLIFIER and double-spend**. None is newly claimed.

Landing review: [ROUND11-LANDING](VAULT-CONS-ROUND11-LANDING.json), run on
`004e0e5d037` against `3e0bbd8aaec`, reports **1/1 clean X21 compile**, no
missing source hashes, no unsound constructs, no raised limits, and no changes
outside the allowed directories. Its X20/bind diagnostics are retired here.
The review checks evidence consistency, not custody-target acceptance.

### Handoff

Established: a checked structural obstruction to inferring raw instruction
exclusion from the unchanged Pool source-log/endpoint and committed-sequence
packages; exact Token authority-check citations. The requested custody
exclusion and whole-transaction prefix coverage remain unestablished.

Retained: every accepted custody/source/SDK/runtime boundary; pending
RuntimeOwnerChange8, EntryOwner and the separate RuntimeAtomic6. No new trust
or exclusion assumption was installed. Validation run: one final focused X21
compile, thirteen clean final axiom audits; one failed draft retained. Reused:
1,386 freshly matching fingerprints and accepted dependency/axiom receipts;
no unchanged gate rerun.

Remaining blocker and next deliverable: establish an ordered operational
source-log/Step11-to-raw-occurrence bridge, including nested callee bodies and
actual predecessor/signature observations, under the existing adopted full
runtime/SPL semantics; then derive the requested exclusion from that bridge,
custody, signer origins and the source shapes. An endpoint equality cannot
serve as that bridge. No broader physical claim was weakened.

Status: target not yet established.

## Lead review of round 11 (zk-11, 17 November 2026)

Accepted as partial. 1/1 clean in X21.
- The spl-token authority citations are recorded.
- The audit shows that VAULT-CONFIG's packages (Root13, CommittedTrace13, Transactions13) and round 6's raw complete trace are NOT yet tied together: a root's internal call body can be replaced while its evidence is preserved. So custody facts proved about Root13 observations do not yet constrain the raw occurrences being folded. That is an interface finding.
Next, round 12, ONE deliverable: the operational BRIDGE. Split round 6's raw complete trace (contracts/RUNTIME_CUSTODY21_traceComplete6) into per-root segments, in order, and prove that each segment IS the occurrence content Root13 talks about:
- for Pool roots, via the computed source log (processTrace5_simulation, the round-9 source-log environment) under RuntimeFaithfulPool6;
- for non-Pool roots, via RUNTIME_CUSTODY21.nonPoolOrigins11's complete-trace clause.
The bridge must make a body replacement impossible: the segment is determined by the trace, not supplied alongside it. Then the custody exclusion (Burn, non-Pool transfer out, CloseAccount) is round 13.
Status: target not yet established.

## Round 12 — STOP: the stipulated complete-trace clause is absent

**The requested operational bridge is not established.** The current interfaces
admit a raw-complete successful non-Pool root with a successful child while
`Root13` uses an empty `Step11` list. This is now a checked simultaneous
countermodel to the proposed inference, including `traceComplete6`, rather
than only round 11's evidence-preserving body substitution. Per the binding
false-obligation rule, this round stops the bridge claim, records the exact
counterexample, and does not add a hypothesis carrying occurrence completeness.
It is an interface counterexample, **not a physical validator counterexample**.

Merged `origin/future-version` first, fast-forward `ad755a4aebd` to
`00795a8dba0`. Read the round-11 lead review, VAULT-CONFIG's record and round-13
composition, and the definitions behind `committed_sequence13`, `Transactions13`,
`CommittedTrace13`, and all three `Root13` constructors. No preceding file's
formal definitions, emitted Lean, Rust, library, or model were changed.

### Exact obstruction to the one requested deliverable

The requested non-Pool premise, **“nonPoolOrigins11's complete-trace clause,”
does not exist in the merged source**. Its whole definition is
[AspisVaultOriginProjection11.lean:46](../lean/refine/AspisVaultOriginProjection11.lean#L46):

```lean
Canonical11 pool pda → root ≠ pool →
∀ e ∈ events, pda ∈ e.signers → ∃ origin : PoolOrigin11,
  AspisContracts.RuntimeStackHeight.nested11 origin ∧
  processTrace5 pool origin.accounts origin.data [] = .ok (origin.answer,origin.log) ∧
  origin.log ≠ []
```

It neither takes a raw tree nor enumerates occurrences. Empty `events` satisfies
it. The other two non-Pool semantic projections universally quantify the same
supplied events; both also hold for `[]`. `Thread11 [] before after` requires
only `before = after`. The `.nonPool` constructor therefore genuinely accepts
the empty list for an identity-endpoint root containing successful children.
The root program in the test is the actual outer instruction's program id,
with that id distinct from Pool; the finding does not exploit a mismatched id.

On the Pool side, `processTrace5_simulation` (DispatcherLogs5:161) is an erasure
`Projects Prod.fst` to emitted `processor.process_instruction`; it has no raw
`Execution21` parameter. The round-9 source-log chain and combined-log environment
remain reusable source evidence. `RuntimeFaithfulPool6` (StateRuntime6:28)
expands to `FaithfulLogs6`, universally relating each successful computed log
to `Endpoint ... log root`. That is `root.post = fold ... root.pre log`;
it has no child-body occurrence equation. The terminal `RuntimeFaithful31`
clause has the same endpoint limitation. No source erasure theorem recursively
instruments arbitrary callees. Round 11's body replacement therefore remains
possible at these interfaces. A raw tree traversal alone cannot discharge this
source/observation linkage.

`traceComplete6 writes exec validator observed` **does** determine the raw tree:
it is `observed = validator ∧ Raw6 writes exec validator`. A fixed validator
cannot admit two different observed trees; `fixed_validator_unique12` proves
that exact fact. This must not be confused with linking the fixed tree to an
independent source log or `Step11` list. The counterexample uses one and the
same tree for both validator and observed, so it satisfies this stronger raw
identity rather than evading it. Changing the validator would change the
physical input; no theorem here licenses that replacement for a fixed run.

### Checked counterexample and complete statements

All new theorem names are in `AspisRefine.Pool.VaultCons.BridgeStop12`, file
[AspisVaultOperationalBridgeStop12.lean](../lean/refine/AspisVaultOperationalBridgeStop12.lean).
[ROUND12-STATEMENTS](VAULT-CONS-ROUND12-STATEMENTS.md) contains the full numbered
source, complete printed statements and final axiom outputs, with no elided
constructor or premise.

The test interpretations and raw tree are explicit:

```lean
identityExec12 := fun _ s => some s
-- writes is Eq
 testRoot12 ix child infos state :=
  .call ix infos [] state state true
    (.call child infos [] state state true (.atom state state))
```

The principal full statement (`no_operational_bridge12`, line 59) is:

```lean
theorem no_operational_bridge12
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ix child : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (state : PhysicalAccountState)
    (different : ix.program_id ≠ pool) :
    ∃ root : Execution21,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq identityExec12 root root ∧
      Root13 pool token mint pda key initial root [] ∧ root.RootSuccess ∧
      (occurrences6 [] [] root).length = 2
```

| Theorem | Line | Exact established claim and limit |
|---|---:|---|
| `empty_nonPool_evidence12` | 25 | Constructs `.nonPool` evidence for `testRoot12` and `[]`, proving every original contract field; no assumed Root13 satisfier. |
| `complete_testRoot12` | 42 | The same test tree satisfies raw completeness under Eq writes and the explicit identity interpretation; recursive child validity and endpoint threading are proved. |
| `missing_child12` | 49 | Exact round-6 traversal has one child occurrence and two including the root. Thus omitting the top-level call from a segment does not repair the empty observation list. |
| `no_operational_bridge12` | 59 | Combines complete raw trace, constructed Root13 evidence, success and nonempty occurrences in one witness. It refutes occurrence-completeness of these interfaces, not the full runtime semantics. |
| `selected_vault_counterexample12` | 76 | The same complete Root13-empty counterexample has nonempty `vaultOccurrences6 key root` if the chosen child instruction mentions the vault key. |
| `fixed_validator_unique12` | 103 | Two complete observations of one fixed validator are equal. It supplies no source-log/Step11 correspondence. |

The selected-vault variant additionally takes
`touch : ∃ m ∈ child.accounts.val, m.pubkey = key`, an explicit choice of test
instruction metadata; it is not a new release premise. The constructed child
is at path `[0]` with ancestry `[ix.program_id]` and before/after `state`. Its
filter membership is proved from that metadata.

Every hypothesis is exposed: keys, initial account copy, instructions, infos
and physical state are arbitrary **test data**; `different` is exactly the
non-Pool case distinction. `identityExec12` and Eq writes are explicit test
interpretations, not new deployment assumptions. `fixed_validator_unique12`
has arbitrary existing writes/exec/trees and two original traceComplete6
premises. No additional canonicality, initialization, source success,
PlatformWord64, exclusion, decoder, preservation, or completeness premise was
introduced. No theorem claims these interpretations instantiate a validator
or SPL image. This STOP does not change the accepted custody conclusions or
their domain; it identifies an absent observation-link premise.

**RuntimeOwnerChange8 and EntryOwner remain named and pending;
RuntimeAtomic6 remains named and pending for the separate failed-transaction
case.** None is adopted, discharged or replaced. Even discharging endpoint
facts would not prove the missing occurrence identity.

### Validation and receipts

The smallest and only changed Lean module was compiled serially in X21 from
committed sources. [ROUND12-COMPILES](VAULT-CONS-ROUND12-COMPILES.json) retains
all five attempts with exact command, source revision/hash, expanded LEAN_PATH,
exit, wall time, peak RSS, swap, cgroup admission/limits and complete stdout
and stderr. Final source revision `b97b39695e8`.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
|---|---:|---:|---:|---:|
| `VAULT-CONS-r12-stop-01` | 1 | 0:01.76 | 4,699,328 | 0 |
| `VAULT-CONS-r12-stop-02` | 0 | 0:01.78 | 4,709,452 | 0 |
| `VAULT-CONS-r12-stop-03` | 1 | 0:01.83 | 4,699,740 | 0 |
| `VAULT-CONS-r12-stop-04` | 1 | 0:01.80 | 4,698,924 | 0 |
| `VAULT-CONS-r12-stop-05` | 0 | 0:01.85 | 4,710,084 | 0 |

Stop-01 had an incorrectly nested conjunction constructor for recursive raw
validity. Stop-02 spells out the child conjunction and checks the unfiltered
counterexample. Stop-03 adds the selected-vault variant and fails on the
Boolean predicate required by List.filter; stop-04 exposes that simplification
did not convert that Boolean proof. Stop-05 uses `decide_eq_true touch` and
is the final clean source. All failed drafts are retained solely as failure
evidence, including Lean's error-recovery axiom output; they supply no accepted
proof. These are changed-source focused attempts, not unchanged gate replays.
[ROUND12-AXIOMS](VAULT-CONS-ROUND12-AXIOMS.json) contains six final audits and
maps every one of the 72 emitted external labels to pinned declarations and
trust rows via the accepted VAULT-CONFIG ROUND13 mapping. Final audits contain
only these externals and propext/Classical.choice/Quot.sound; no forbidden or
unmapped final axiom occurs. No external behavior contract is used to justify
a physical interpretation in these structural tests.

Every compile checked `W/p0/HOLD` absent immediately before its launch through
`FV_CAP_G=8 bash W/fv_slot.sh`, with MemoryHigh=6 GiB, MemoryMax=8 GiB,
MemorySwapMax=0 and `lean -j1 -M7000 -DElab.async=false`. Expanded path:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)
```

The first three overlays were read-only. The lane overlay is the fresh X21
overlay established in accepted earlier rounds, ahead of `x21env/joint/out`;
only a new module object was added. No old environment overlay or copied
object tree was introduced. [ROUND12-REUSE](VAULT-CONS-ROUND12-REUSE.json)
rechecks all 1,388 preceding fingerprints, all matching both before compilation
and during receipt collection. This includes Pool emission **4d5140e0925**,
pin **25693841f3e**, raw Pool Funs/Types SHA256
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` /
`1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`,
and the accepted verifier raw hashes. New source/object fingerprints are
retained separately. Lane footprint: 4,131,820 bytes, below 3 GB.
[ROUND12-COLLECT](VAULT-CONS-ROUND12-COLLECT.py) launches no builds.
Unchanged gates rerun: **0**. No manifest/package replay, runtime/adversarial
suite, deployment observation, wallet/key operation or transaction ran.

Landing evidence is [ROUND12-LANDING](VAULT-CONS-ROUND12-LANDING.json), from
`python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`.
It checks landing/evidence consistency, not acceptance of the operational target.

Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input
coverage; composition; the composed conservation proof; the deployment
observation; NULLIFIER and double-spend**. Custody exclusion is deferred to
the next round and is not proved here.

### Handoff

Established: a raw-complete, successful non-Pool interface counterexample to
the proposed Root13 occurrence bridge, with an explicitly constructed empty
observation list and one successful child, including after the selected-vault
filter when the child names that key; fixed-validator raw-tree uniqueness.
The requested operational bridge is **not** established and the round-11 body
replacement obstruction is not discharged.

Retained: all prior source/SDK/runtime contracts and named pending
RuntimeOwnerChange8, EntryOwner, RuntimeAtomic6. No new trust or bridge premise.
Validation run: one final focused X21 compile and six final axiom audits;
three failed drafts and the superseded clean draft retained. Reused: 1,388 freshly matching fingerprints and
accepted dependency/axiom receipts; no unchanged gate replay.

Blocker: nonPoolOrigins11 lacks the stipulated complete-trace clause;
RuntimeFaithfulPool6 supplies only endpoints. Next deliverable: a source/runtime
operational semantics connecting the exact raw call body, computed Pool
primitive log, recursive callee execution, and complete decoded Step11
observations. Derive occurrence identity from that semantics before excluding
body replacement. Installing the desired equality as a hypothesis would not
prove this deliverable. No physical security contract was weakened.

Status: target not yet established.

## Lead review of round 12, and a CHANGE OF APPROACH (zk-11, 17 November 2026)

Accepted as a correct STOP. 1/1 clean in X21. nonPoolOrigins11 has no complete-trace clause, and RuntimeFaithfulPool6 constrains endpoints only. A checked counterexample satisfies the raw completeness and Root13 [] while keeping a vault child occurrence.
Shared obstruction (AGENTS.md section 7). Rounds 5, 7, 8, 9, 11 and 12 have all stopped at the same kind of seam: facts stated over DIFFERENT carriers (Root13 observations, endpoint folds, source logs, the raw trace) that nothing ties together. Adding a bridge per seam is not converging.
New approach. Work on ONE carrier only: round 6's RAW COMPLETE TRACE (contracts/RUNTIME_CUSTODY21_traceComplete6). The conservation fold (rounds 6-10) already lives there. Restate the custody exclusion there too, without Root13:
- any successful vault Burn, Transfer out, or CloseAccount in the raw trace needs, by spl-token's authority checks, the vault owner (the Pool PDA) as signer, because the delegate and close authority are None;
- a PDA signer in the raw trace originates only from the Pool's own invoke_signed (RUNTIME-CUSTODY21's signer-origin text, stated over the raw trace);
- that Pool frame's CPI instruction is the one the Pool SOURCE computed (the CPI faithfulness rows: RuntimeCpi / RuntimeFaithful31);
- the Pool source issues only the planned transfers (VAULT-CONFIG rounds 8 and 12 source shape), so a debit with Pool ancestry is a W, never a Burn or Close.
Custody constancy (delegate None, close None, owner the PDA) is needed AT each occurrence. Derive it on the raw trace from the same per-write facts as round 10, not from Root13.
Round 13, ONE deliverable, a DESIGN round: write the exclusion theorem's statement over the raw trace only, and list EXACTLY which row-projection facts it consumes, each stated over the raw trace. For each, say whether the adopted text supports it (quote it) or it is missing. Prove whatever follows directly. For anything missing, STOP with the list. No new carrier and no bridge to Root13.
Status: target not yet established.


## Round 13 — raw-trace custody-exclusion design; STOP at missing projections

Status: target not yet established. This is the requested **DESIGN** deliverable, not a proved custody-exclusion theorem. Merged `origin/future-version` first (already current); inspected revision `24e333e466b08d5fb6bc0456cf3dd828330fcf9b`. Read `/Users/dominic/ZK/AGENTS.md` completely. This explicitly requested append is the sole existing-file change; the landing receipt is new. No Lean source, carrier, bridge, contract, model, emission or Rust is added or changed.

### Exact intended statement, on the existing raw tree only

Fix `writes : Writes6`, `exec : Exec6`, `validator observed : Execution21`, and physical keys `pool token mint pda key`. Retain exactly `AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed`, with the actual validator interpretation of writes, instruction execution, runtime privileges and canonical Pool PDA. Start at an existing clean legacy non-native vault image at `observed.pre key`: Token program owner, selected mint, token owner = canonical Pool PDA, no delegate, zero delegated allowance, no close authority. This is a base observation/precondition, not an assumed invariant at later occurrences. Retain the unchanged `SPL_LEGACY_EXEC21.amountEffect3 exec token` projection with this same `exec`, and its existing G1 Initialized-input domain for the selected Token calls; Frozen-input coverage is outside this design.

The theorem to be established is:

```text
For every o in vaultOccurrences6 key observed,
  if o.receipt.1.program_id = token and
     vaultAmount1 (o.after key) != vaultAmount1 (o.before key),
  then for every op with instructionOp3 o.receipt = some op,
     classOf4 pool key o.receipt op != AmountClass4.unmatchedDebit.
```

In addition, explicitly exclude every committed successful raw Token `Burn/BurnChecked` whose source is `key` and every `CloseAccount` whose account is `key`, even if burn amount is zero or closing a zero-amount account. A selected distinct transfer-out must have Pool ancestry and its exact instruction must be the source-computed planned settlement. This last source attribution is stronger than round 4's ancestry-only W classification; requested-amount arithmetic remains separate. Do not assert that `classOf4` is never unmatched on *unchanged* zero/self/irrelevant instructions: the definition deliberately uses that default.

Here `o` is only the existing positional projection of the raw tree, never an independent observation input. Its `receipt`, predecessor and successor are computed by `occurrences6`; duplicates and ordered ancestor ids remain intact. Runtime signer privileges, account infos and signed-call origin must be read at the corresponding `.call ix infos signers b a true body` node of **that same tree**, by its positional path. `Occurrence6` does not retain signers or infos, so neither may be invented from `Receipt1`. Failed enclosing calls suppress the entire subtree from this committed-effect statement; their tentative writes still belong to raw validation. No `Root13`, `CommittedTrace13`, transaction observation package, `Step11` list or source-log carrier is a premise of the proposed theorem.

The following are **exactly five required projections**, expressed as obligations on this raw execution. They are an audit list, not newly adopted hypotheses or a structure assumed by a theorem. The intended theorem cannot yet be asserted under only the supported adopted facts.

### (i) Raw Token authority validation — supported semantics, not instantiated

At every successful selected Token node of the raw tree, decode the actual pre-image and actual instruction/metas. Transfer/Burn validates the matching delegate with sufficient allowance, otherwise owner. Close validates close authority when present, otherwise owner. On the named canonical, non-multisig, non-special-owner domain, validation requires that authority in this node's runtime signer privileges. This includes zero transfers/burns and zero-amount close; it is not merely a strict-decrease implication.

Adopted SPL-LEGACY-EXEC21 text, quoted in [AspisVaultFreezeGap10.lean:11](../lean/refine/AspisVaultFreezeGap10.lean#L11):

> its successful instructions have the SPL Token state-transition semantics.

> Authority validation succeeds for its owner or its recorded delegate; for the delegate, the delegated allowance must cover the amount. For this non-multisig authority, validation requires the runtime signer privilege.

The broader full-semantics sentence supports the Close selection, whose exact branch is source-checked in accepted [ROUND11-SOURCES](VAULT-CONS-ROUND11-SOURCES.json): Token reference `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, processor Transfer :272–298, Burn :620–648, Close :687–699, validate_owner :989–1024. Close's owner/close-authority branch is not literally spelled out in the strict-decrease paragraph; support is the full-semantics adoption plus these source excerpts. The System/incinerator exceptions and multisig path cannot be discarded for arbitrary accounts; the named canonical-PDA domain excludes them. Decoder, runtime privilege and measured deployed-image linkage remain instance obligations. `amountEffect3` alone does not establish this signer conclusion because its `Exec6` argument does not even take signers.

### (ii) Custody at every raw occurrence — required DERIVATION MISSING

Required conclusion of a raw induction: at every reached selected instruction predecessor, and each intermediate actual write predecessor while the vault survives, program owner = Token, length = 165, mint unchanged, token owner = PDA, delegate = None, delegated allowance = 0, close authority = None, non-native. No per-occurrence custody equality is admitted as a theorem hypothesis. Live state must be tracked separately; it is not the amount bytes.

Supporting adopted RUNTIME-CUSTODY21 text ([FreezeGap10:27](../lean/refine/AspisVaultFreezeGap10.lean#L27)):

> For every instruction and nested invocation in the transaction, account data writes are permitted only to the account's owning program and through runtime writable privileges. CPI privileges cannot be escalated.

Supporting SPL text:

> Token data cannot be changed directly by a different program (RUNTIME-CUSTODY21).

These support the foreign-program data frame, **not** constancy of Token-owned data under Token. A raw proof must classify Token mutations: amount/state packing retains custody; Approve/Revoke/SetAuthority and Close/reinitialization must be rejected or require PDA privilege and be excluded using (iii)–(v). Freeze/Thaw does not authorize an owner/delegate replacement. Source WRITEs must use the same actual node and metadata; round-10-style owner/data atom facts must apply to each mutation, including an attempted owner reassignment. [RuntimeOwnerChange8](../lean/refine/contracts/RuntimeOwnerChange8.lean#L28) is still **named pending, not adopted**. Round 10 proves owner preservation only up to first Close using its explicit pending row; it does not prove encoded authority constancy or exclude that first Close. Its root-boundary initialization is not reused here.

Thus adopted owner-only *data* wording does not by itself discharge this induction. Missing: the raw per-Token custody-mutation projection and its induction using source-identified calls; actual write/metadata linkage and the pending owner-change justification must remain visible. This is not a new trust request for “custody is constant.” It is an unproved consequence to derive, dependent on the missing (iv) linkage below. No round-13 sequence result is used as a substitute.

### (iii) Raw PDA signer origin — supported text, not an immediate-caller rule

For every raw call whose signer list contains `pda`, there must be an ancestor Pool invocation originating that privilege through its own `invoke_signed` with seeds deriving this canonical address under the **Pool calling program id**. Forwarding through later descendants is allowed. Origin and node identity must refer to this raw path, not a separate origin-event list.

Adopted RUNTIME-CUSTODY21 text ([FreezeGap10:31](../lean/refine/AspisVaultFreezeGap10.lean#L31)):

> For any canonical Pool PDA carrying signer privilege in a callee, that privilege originates at an ancestor Pool invocation's invoke_signed: the runtime derives that address from the supplied seeds and the **calling program id**. A caller cannot originate another program's PDA signature. Signer privilege can be inherited and forwarded by descendant CPIs; it need not be originated by the immediate caller of the Token instruction. Off-curve PDAs cannot acquire ordinary transaction-signature privilege.

The same paragraph explicitly retains seed-family separation and authenticated canonical address/history facts. They remain required release inputs, not new discharge claims. Full raw ancestry includes the originating Pool frame even when the outer root program is foreign. `Invoke6` ignores signers: `Raw6`/tree equality alone does not prove this projection; it comes from the separately adopted signer-origin semantics applied to the actual validator tree.

### (iv) Raw Pool CPI equals the source-computed instruction — MISSING exact clause

Required raw statement: for each Pool frame and each child CPI actually issued by that frame, its exact instruction (program id, ordered metas, flags and data), account infos, signed/unsigned mode and seeds equal the corresponding operation computed by the pinned Pool source on that frame's actual inputs/runtime state. Include every operation in order, returned errors, wrappers and forwarding boundaries; no extra signed call may be inserted. For other callees that could forward privilege, the same execution semantics must justify their descendants. Endpoint equality or a chosen safe instruction is insufficient.

Adopted RuntimeCpi wording ([poolTokenTransferChecked facade](../lean/refine/contracts/RuntimeCpi_poolTokenTransferChecked.lean)):

> Contract after a successful invoke/invoke_signed: for each account passed in account_infos that is writable and not executable, lamports, owner, data length and data bytes equal the callee's post-state

This supplies callee effect/read-back once the invocation is identified; it does not identify a raw child with a source call. The adopted complete-trace paragraph says:

> The ordered instruction/CPI/write trace is complete and faithful to validator execution, including every writable-account effect and success/failure result.

That identifies the observation with actual validator execution, not a separately supplied emitted Pool computation. `traceComplete6` is exactly `observed = validator ∧ Raw6 writes exec validator`; `Invoke6` checks successful `exec ix b = some a`, with no source computation, seeds or privilege premise. It cannot establish the requested equation by unfolding.

The unchanged [RuntimeFaithful31](../lean/refine/contracts/RuntimeFaithful31.lean) definition yields `root.post = fold unsigned signed verifier writePost root.pre log` for a successful computed log. It is an **endpoint** assertion, not equality of raw child occurrences. The accepted adoption recorded by VAULT-CONFIG round 8 does not strengthen that statement. The round-12 [checked counterexample and receipts](VAULT-CONS-ROUND12-COMPILES.json) are retained evidence for precisely this distinction, not rerun. **MISSING:** adopted explicit occurrence/source-instruction identity at these raw nodes (or a proof from a stronger already adopted operational statement with its exact quotation). No new carrier, bridge, source-faithfulness axiom or assumption of safe raw children is supplied.

### (v) Only source-planned transfers — source fact supported; raw instance blocked by (iv)

Required raw specialization: every Token call the Pool actually issues on the selected existing-vault domain is the precise source-computed TransferChecked settlement or the permitted initialization call that cannot reinitialize the existing vault; never Burn, Close, Approve, Revoke or SetAuthority. System calls are builder-identified and distinct from Token; the verifier receives the source-computed readonly metas. Consequently no other child may originate/forward PDA authority to create a selected unplanned Token debit. Keep error propagation and nested Pool rejection, rather than assuming every Pool frame succeeded as a top-level handler.

This is **source computation**, not a behavioral runtime adoption. The supporting adopted SPL phrase is “its successful instructions have the SPL Token state-transition semantics”; that alone says nothing about which calls Pool computes. Exact source-shape evidence is [VAULT-CONFIG round 8](VAULT-CONFIG-ROUND8.md) (terminal preparation, readonly verifier and planned settlement) and [round 12](VAULT-CONFIG-ROUND12.md), whose checked source result says:

> Thus any Token CPI in the selected handlers has tag 12 (TransferChecked) or 18 (InitializeAccount3).

`GoodEntries12` and `initialize_shape12`, `checkpoint_shape12`, `deposit_shape12` in [AspisVaultPoolSource12.lean](../lean/refine/AspisVaultPoolSource12.lean), plus terminal round-8/transfer-plan results, establish computed-log shape under their explicitly listed SDK/source preconditions. Tag shape alone does not establish exact metas, requested amount or equality to a raw node; retain the actual planner equations. The source results do not independently quantify over arbitrary validator-tree calls. The raw specialization is **not established**, because (iv) is missing. No conclusion is inferred from “Pool ancestry” alone: inherited signer privilege may traverse descendants, and each relevant source-computed boundary must be accounted for.

### What follows directly, and where the argument stops

A direct logical consequence of supported (i) and (iii), **at a raw node whose clean custody is independently known**, is: successful selected Transfer/Burn/Close requires PDA signer privilege; hence its raw ancestor path contains a Pool signer-origin invocation. Proof: delegate None removes Transfer/Burn's delegate branch; close authority None selects owner for Close; owner=PDA and the non-special/non-multisig domain give the runtime signer requirement. Apply the quoted origin rule to that very signer privilege. Therefore no such operation can succeed at a clean node with no Pool ancestor. This is a conditional semantic deduction, not a newly compiled theorem or a claim that clean custody holds at every node.

For a changed selected transfer-out, that ancestry gives W by the existing `classOf4` definition; Burn/Close remain unmatched despite Pool ancestry. Incoming transfers/MintTo remain D/U under round 4. Zero/self/irrelevant instructions do not falsify the statement because it guards on changed observation. If (ii), (iv) and the raw specialization of (v) were proved, the remaining Burn/Close cases would be impossible and the intended changed-observation exclusion would follow by round 4's exhaustive classification. **That last implication describes the proof design, not an exclusion result.** In particular, it would be circular to assume (ii) or safe raw children to close this round.

STOP list: (a) exact adopted raw Pool-CPI/source-computation identity in (iv); (b) the raw per-write/per-Token custody induction in (ii), including pending owner-change and physical metadata justification; (c) application of existing source shape to those identical raw nodes in (v), including forwarded privilege. Items (a)–(c) are not discharged by `traceComplete6`, endpoint folds, source tag shape or boundary custody. No additional carrier or bridge is proposed.

### Validation, receipts and handoff

Design-only inspection ran; **no compile, axiom audit or unchanged gate was rerun**, and no new Pool-dependent proof credit is claimed. Compilation target/command/source hash/exit/wall/RSS/swap and new `#print axioms`: not applicable, because no Lean declaration changed. Reused exact X21 evidence: [CONS round 4 compiles](VAULT-CONS-ROUND4-COMPILES.json), [round 6 compiles](VAULT-CONS-ROUND6-COMPILES.json), [round 10 compiles](VAULT-CONS-ROUND10-COMPILES.json), [round 12 compiles](VAULT-CONS-ROUND12-COMPILES.json), [CONFIG round 8 compiles](VAULT-CONFIG-ROUND8-COMPILES.json), [CONFIG round 12 compiles](VAULT-CONFIG-ROUND12-COMPILES.json) and their paired axiom/reuse records. These record the X21 Pool emission `4d5140e0925`, pin `25693841f3e`; this design does not attribute them to a new theorem or fresh dependency replay. A future compile must use the read-only `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21`, then fresh `W/p0/vcons/objs-x21`, before `x21env/joint/out` via the sealed `env/x21/lean_path_*.txt`; no host job or overlay mutation was needed here. The existing accepted facade imports remain unchanged.

Landing review: new [ROUND13-LANDING](VAULT-CONS-ROUND13-LANDING.txt), produced by `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`. It checks record/branch consistency, not the mathematical target.

Established: an exact raw-only design statement, five audited projections, and the conditional clean-node authority-to-Pool-ancestry deduction above. No invariant or exclusion is newly established in Lean. Retained assumptions: actual clean base/canonical history, full deployed Token/runtime semantics and physical decoder/privilege/write/source identity obligations; no new hypothesis or trust row is adopted. Remaining blocker: missing raw CPI/source identity and dependent custody induction. Next deliverable: resolve the exact missing operational text/proof before attempting raw exclusion.

Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend**. The exclusion is specified here, not proved. No wallet/key/deployment action occurred.

Status: target not yet established.

## Lead review of round 13 and ruling: RuntimeCpiExact13, named and pending (zk-11, 17 November 2026)

Accepted. The design round did its job. Raw-trace-only target. Five projections audited with quotations:
- (i) Token authority checks: SUPPORTED.
- (ii) custody at each raw occurrence: a DERIVATION still to do.
- (iii) PDA-signer origin: SUPPORTED (an ancestor Pool invoke_signed; forwarding allowed).
- (iv) raw Pool CPI equals the source-computed instruction: MISSING. RuntimeFaithful31 is an endpoint assertion.
- (v) source-planned transfers only: SUPPORTED at source level, blocked by (iv).
The conditional deduction "clean node + Transfer/Burn/Close ⇒ Pool signer-origin ancestor" is proved on paper.
The single missing TRUST item is (iv). It is a basic CPI semantics rule: the child invocation the runtime executes for a program's invoke or invoke_signed has exactly the program id, account metas and data the caller passed. No adopted row states it at the raw-occurrence level. RuntimeCpiAccountView (10 November) covers account views, and RuntimeFaithful31 covers endpoints.
Ruling: define RuntimeCpiExact13 as a NAMED PENDING runtime row. Quote the Agave CPI path at the recorded runtime pin (c4b48df969a: the cpi / invoke_context translation of the instruction), with a satisfier and a violator. Send it to the owner through the other lead's batch, alongside RuntimeOwnerChange8. It may instead belong as a strengthening of the other lead's RuntimeFaithfulPool6; I am asking them.
Round 14, ONE deliverable, conditional on RuntimeCpiExact13 (named pending):
- (ii) the per-Token custody induction on the raw trace;
- the application of (v) to the identical raw nodes, including forwarded privilege;
- then the custody exclusion of round 4's unmatched-debit class.
Status: target not yet established.


## Round 14 — pending CPI translation row; raw custody/exclusion remains incomplete

Status: target not yet established. **The requested custody induction and exclusion are not established in this landing.** The completed part is the named pending `RuntimeCpiExact13` row with exact-pin source citations, satisfier, violators and focused X21 receipts. A new raw-only interface test records the remaining source/occurrence derivation. This does not replace the requested target with that test. No new custody, no-Burn, no-Close, safe-child or source-faithfulness hypothesis is installed.

Merged `origin/future-version` first, fast-forward to `35afc704834`; source commit for all four focused compiles is `ead85e147ba`. Read `/Users/dominic/ZK/AGENTS.md`, the round-13 review/ruling, the COMPLETE CONFIG record and ROUND13, and the actual `committed_sequence13`, `Transactions13`, `CommittedTrace13` and `Root13` statements. `committed_sequence13` remains a boundary theorem; it is not used to supply raw predecessor custody. No `Root13` bridge is used by either new proof. Existing sources, model, emission and runtime contracts remain unchanged. The explicitly requested record append is the sole existing-file edit.

### Named pending runtime row

[contracts/RuntimeCpiExact13.lean:28](../lean/refine/contracts/RuntimeCpiExact13.lean#L28) defines, in an AspisX2 namespace section:

```lean
AspisContracts.RuntimeCpiExact13
    (passed executed : solana_instruction.Instruction) : Prop :=
  executed.program_id = passed.program_id ∧
  executed.accounts = passed.accounts ∧ executed.data = passed.data
```

`passed` must be the actual caller argument at this very invoke/invoke_signed boundary, and `executed` the corresponding translated child Instruction. Ordered account-meta vector equality retains pubkeys, both flags and duplicates. This is a necessary condition when the runtime executes a child; it does not assert that a rejected CPI executes one. It does not identify account_infos, signer seeds or effective privileges, or assert that a source-safe selected instruction was actually passed. **NAMED PENDING, NOT adopted**, kept separate from the unchanged adopted `RuntimeFaithfulPool6`, as the landing ruling requires. No owner adoption or delivery to an owner batch is claimed.

Exact runtime reference: Agave **c4b48df969a9e4f121e14a389bd7bec34c752507**. In [program-runtime/src/cpi.rs:538–600](https://github.com/anza-xyz/agave/blob/c4b48df969a9e4f121e14a389bd7bec34c752507/program-runtime/src/cpi.rs#L538-L600), the Rust translation reads the caller's StableInstruction, reads the ordered metas and bytes, validates Boolean representations, and constructs the Instruction. The defining fragments, verbatim, at lines 593 and 598–599 are:

```rust
accounts.push(account_meta.clone());
data: data.to_vec(),
program_id: ix.program_id,
```

The C translation is :676–742. The common path :796–808 translates the instruction and passes it to `prepare_next_cpi_instruction`; :839–842 executes the callee. [invoke_context.rs:346–489](https://github.com/anza-xyz/agave/blob/c4b48df969a9e4f121e14a389bd7bec34c752507/program-runtime/src/invoke_context.rs#L346-L489) resolves the account/program indices and installs the instruction bytes and caller index. [ROUND14-SOURCES](VAULT-CONS-ROUND14-SOURCES.json) retains immutable URLs, exact file hashes, sizes and audited line ranges. This is a source audit supporting a pending contract, not a formal replay of Agave or a deployment observation.

**Requested meta flags and effective privileges are distinct.** `invoke_context.rs:380–424` unions signer/writable flags for repeated account keys, then :440–453 checks privilege escalation against the caller or derived signers. Thus the requested-meta equality above must not be instantiated with a reconstructed list of effective AccountInfo flags. For duplicate metas with different flags those effective flags differ from individual requested flags. This is an explicit interpretation boundary, not a restriction to unique accounts and not a counterexample to exact instruction translation. Inherited/forwarded signer privilege is still permitted by the adopted origin rule; no immediate-caller-is-Pool shortcut is introduced.

The row has these **local logical results**, not source-to-model or custody results:

| Theorem | File:line | Full claim and hypotheses |
|---|---|---|
| `RuntimeCpiExact13_satisfier` | RuntimeCpiExact13:37 | For every Instruction `ix`, `RuntimeCpiExact13 ix ix`; no assertion premise. |
| `RuntimeCpiExact13_eq` | :40 | For Instructions `passed executed`, `RuntimeCpiExact13 passed executed → executed = passed`; the only premise is the named pending row. |
| `RuntimeCpiExact13_program_violator` | :48 | For Instructions `passed executed`, `executed.program_id ≠ passed.program_id → ¬ RuntimeCpiExact13 passed executed`. |
| `RuntimeCpiExact13_metas_violator` | :53 | For Instructions `passed executed`, `executed.accounts ≠ passed.accounts → ¬ RuntimeCpiExact13 passed executed`. |
| `RuntimeCpiExact13_data_violator` | :58 | For Instructions `passed executed`, `executed.data ≠ passed.data → ¬ RuntimeCpiExact13 passed executed`. |

The violators' mismatch premises specify the tested input changes; they are not preservation or exclusion hypotheses. The satisfier proves the contract is logically inhabited, not that its actual runtime instance has been established. All complete numbered declarations and final audits are in [ROUND14-STATEMENTS](VAULT-CONS-ROUND14-STATEMENTS.md).

### Remaining derivation: caller computation to the same raw boundary

The narrow pending row equates **an actual caller argument** and **its actual translated child**. To apply `deposit_shape12`, `initialize_shape12`, `checkpoint_shape12` and the terminal source lemmas at a raw node, one still needs a derivation that the corresponding actual caller argument is that occurrence of the **computed source operation**. This is the source-execution/occurrence proof in round-13 item (iv), not another owner-adoption request. It is not contained in the new row's three equalities. The accepted log-erasure theorems compute source logs; the accepted endpoint rows quantify over those successful logs but do not identify their occurrences with the body of an `Execution21`. `traceComplete6` identifies observed with validator and checks `Raw6`; it contains no source operation argument. Instantiating `RuntimeCpiExact13` with a chosen computed safe instruction without proving that it was passed would assume precisely that missing link.

This distinction is made explicit by [AspisVaultCpiExactBoundary14.lean](../lean/refine/AspisVaultCpiExactBoundary14.lean):

* `burnZero14`, :17, is a concrete legacy Burn(0) wire instruction, with vault, mint and signing-authority metas. It is data only.
* `burn_decode14`, :25, proves for every `token key mint pda` and arbitrary ancestor list that `instructionOp3 (burnZero14 token key mint pda, ancestors) = some (.burn key 0)`. There is no assertion hypothesis.
* `raw_exact_burn14`, :36, proves for every root Instruction, infos, state, Token/vault/mint/PDA key data: the tree consisting of a successful root and a successful Burn(0) child is `traceComplete6 Eq (fun _ s => some s) e e`; the child satisfies `RuntimeCpiExact13 child child`; and an actual positional member of `vaultOccurrences6 key e` has that exact instruction, the root program in its complete ancestry, a decoded Burn(0), and round-4 `classOf4 = unmatchedDebit`. The child's runtime signer list contains the PDA. No assertion premise and no independent receipt list is supplied.

This is a **structural countermodel to inference from raw completeness plus exact translation alone**. It is not asserted to be the pinned Pool's execution, an SPL interpreter, or a model satisfying every adopted semantic projection. In particular, the arbitrary identity interpreter is explicitly not offered as the physical Token instance. Burn(0) does not meet the changed-amount guard in the principal round-4 class statement; it instead tests the additional explicitly requested exclusion of every vault Burn, including zero Burn. The test therefore neither refutes that guarded statement nor establishes failure of the actual custody target. It shows why exact translation alone cannot supply source provenance. Prior endpoint/body countermodels remain reused evidence, not rerun gates.

Consequently **(ii) raw custody induction, application of (v) to all identical raw nodes including forwarded privilege, and the final round-4 custody exclusion remain unproved**. No per-occurrence invariant or assumed safe-raw-child field is used to close them. There is no claim that the actual pinned-source obligation is false. The next concrete derivation is an operational source-call occurrence theorem: on an actual successful Pool frame, connect every issued runtime boundary in order to its computed source operation, retaining returned errors and forwarding boundaries; then use the pending exact-translation row to identify the raw child. That proof must be supplied, not folded silently into RuntimeCpiExact13 or RuntimeFaithfulPool6. The raw per-Token mutation/authority induction can then consume those identical operations together with the already supported authority/origin projections and pending owner-change justification.

### Validation, hypotheses, and reuse

[ROUND14-COMPILES](VAULT-CONS-ROUND14-COMPILES.json) records the exact targets, source revision/hashes, commands, expanded LEAN_PATH, complete stdout/stderr, wall/RSS/swap, cgroup limits, admission evidence and all final axiom output:

| Attempt | Target | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| VAULT-CONS-r14-exact-01 | contracts/RuntimeCpiExact13.lean | 0 | 0:01.07 | 2714808 | 0 |
| VAULT-CONS-r14-boundary-01 | AspisVaultCpiExactBoundary14.lean | 0 | 0:02.19 | 4724760 | 0 |
| VAULT-CONS-r14-exact-fresh-01 | contracts/RuntimeCpiExact13.lean | 0 | 0:01.10 | 2710712 | 0 |
| VAULT-CONS-r14-boundary-fresh-01 | AspisVaultCpiExactBoundary14.lean | 0 | 0:02.23 | 4724840 | 0 |

Each serial launch checked `p0/HOLD` absent immediately before `FV_CAP_G=8 bash W/fv_slot.sh`, with `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. The smallest changed module compiled first. One unused simp-argument warning in the byte decoder is retained in its clean receipt. The first pair checked the new sources in the accepted existing X21 overlay. To satisfy the brief’s fresh-overlay requirement literally, the second pair checked them after replacing that overlay with a fresh directory and references to accepted objects. This is the identified environment/artifact change justifying the second pair; no unchanged full regression was repeated. No failure, OOM, increased cap, package-wide build or full manifest occurred.

X21 path: `W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)`. The first three overlays stayed read-only. The prior lane X21 overlay was retained at `W/p0/vcons/quarantine/objs-x21-before-r14-ead85e147ba`; `W/p0/vcons/objs-x21` is now a fresh directory with 17 individual symlink references to accepted X21 artifacts and freshly compiled objects for the two new sources. The full reference/resolution inventory is in ROUND14-REUSE. No retired overlay or copied object tree was introduced. The identical sealed X21 path and unchanged dependency content were reused by reference. [ROUND14-REUSE](VAULT-CONS-ROUND14-REUSE.json) freshly hashes all **1,390** paths in the round-12 reuse record; every source/object/emission fingerprint matches, including Pool emission **4d5140e0925**, pin **25693841f3e**, raw Funs `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc`, Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The lane footprint remains below 3 GB. These are focused compiles with checked cache reuse, not a fresh coherent release replay.

[ROUND14-AXIOMS](VAULT-CONS-ROUND14-AXIOMS.json) records all seven audits. They use only propext, Classical.choice, Quot.sound and three pinned external type declarations: `solana_pubkey.Pubkey` (SdkTypeModels/HM-A), `AspisX2.alloc.rc.Rc` and `AspisX2.core.cell.RefCell` (S2TrustedSdkBorrow), with exact inherited trust-map/declaration mappings. No forbidden or unmapped axiom appears.

Every new theorem hypothesis is enumerated above. No new top theorem assumes clean custody at later nodes. The intended future induction retains the clean initialized base/canonical address facts, actual raw complete-tree interpretation, SPL/runtime authority/origin/mutation projections and existing named pending owner-change/entry boundaries; this landing does not assert their concrete physical instance. Failed transactions would additionally retain pending RuntimeAtomic6; no failed-transaction theorem is added here.

Landing review: [ROUND14-LANDING](VAULT-CONS-ROUND14-LANDING.txt), `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`; it checks evidence/landing consistency, not the custody result. No wallet/key, deployment or messaging operation was performed.

Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend**. The requested round-4 custody exclusion remains the unchanged, uncompleted target.

Handoff: established the named pending exact CPI-translation row and its logical witnesses, with a raw-only test locating the residual source/actual-caller occurrence derivation. No custody induction, source-to-raw global specialization or exclusion result is claimed. Validation run: two focused X21 source compiles, their two fresh-overlay checks and seven distinct final axiom audits; reused: hash-checked accepted dependencies and prior interface evidence. Remaining blocker: the source-call/actual-boundary occurrence proof, followed by the raw Token custody induction. Next deliverable: that operational occurrence derivation and then the still-requested induction/exclusion, without strengthening the adopted endpoint row or assuming the target.

Status: target not yet established.

## Lead review of round 14 and ruling: a hybrid route minimising new trust (zk-11, 17 November 2026)

Accepted as partial. 2/2 clean in X21. RuntimeCpiExact13 is defined (NAMED PENDING), with pinned Agave citations, a satisfier, a violator and a raw-interface test.
Missing: that a raw Pool invocation node's CPI arguments ARE the operations the Pool SOURCE computes for that input. No proof derives this; it is the boundary between "the runtime runs the deployed Pool" and "the deployed Pool is the emitted source". The adopted RuntimeFaithful31 gives it only at ENDPOINTS: post = fold(computed log, pre).
Ruling, a HYBRID route that minimises new trust:
(A) TOP-LEVEL Pool roots: use the ADOPTED endpoint form directly. RuntimeFaithful31 gives vault post = fold of the computed log over vault pre. The computed log contains only the planned deposit/withdrawal transfers (source shape, VAULT-CONFIG rounds 8 and 12). So the root's vault change is exactly its D/W terms. No raw children and no new row.
(B) NON-POOL roots: on the raw trace. A vault Burn, transfer-out or Close needs a PDA signer, hence (by (iii)) an ancestor Pool invocation that ran invoke_signed. Under a non-Pool root, any Pool invocation is NESTED, and the emitted dispatcher's nested gate makes NO calls (nested_no_calls11). The one missing link is that a nested raw Pool invocation makes no raw CPI. State it as a NARROW named pending row, RuntimePoolNestedNoCpi14: "a raw invocation of the Pool program at a non-top stack height has no child invocations". Quote the source of nested_no_calls11 as its motivation; it is a runtime-execution-of-deployed-code fact. Satisfier and violator.
This needs no general raw-occurrence form of RuntimeFaithful31, only the narrow nested case.
Round 15, ONE deliverable: (A) and (B), giving the custody exclusion and conservation per root, then composed over a committed transaction. Pending, named: RuntimeOwnerChange8, RuntimeCpiExact13 (if still needed; say whether (A)/(B) avoid it), RuntimePoolNestedNoCpi14, EntryOwner, RuntimeAtomic6.
Status: target not yet established.

## Amendment to the round-14 ruling, part (B) (zk-11, 17 November 2026, after the other lead's review)

The first round-15 run was stopped before writing anything, so nothing was committed. Part (B) is amended. "A nested Pool invocation makes no CPI" is a fact about OUR code, so it must be PROVED, not assumed. Route:
- the emitted nested gate (nested_no_calls11), with the stack height delivered by the ADOPTED RuntimeStackHeight (Pool trust-map row 66) and SdkConstant (row 30), gives an EMPTY computed log at a non-top stack height;
- the ADOPTED RuntimeFaithful31 endpoint form at that nested Pool invocation then gives post = fold(empty, pre) = pre, so the Pool subtree changes nothing net;
- by the PDA-signer origin (iii), any PDA-authorised effect lies INSIDE such a Pool subtree, including forwarded descendants. So no PDA-authorised net vault debit occurs under a non-Pool root.
A trust row is a FALLBACK only, and only naming the exact uncovered path. That applies if the gate does not cover every path, if the stack height is not delivered by an adopted row, or if RuntimeFaithful31 does not apply to nested invocations.
Status: target not yet established.

## Round 15 — nested gate proved; successful-only endpoint scope requires the permitted narrow fallback

Status: target not yet established. **The one requested hybrid per-root/per-transaction conservation deliverable is incomplete.** This landing proves the source part of (B), audits the exact failed implication in the amended endpoint route, defines the permitted narrowly scoped pending outcome row, and proves effective identity/receipt suppression for a nested frame conditional on that row. It does **not** claim (A), the complete non-Pool-root nonnegative amount equation, or committed-transaction conservation. No final balance, raw-child safety, per-occurrence custody invariant or preservation callback is assumed to claim those results.

Merged `origin/future-version` first (merge/source baseline `38527fc3dcb58e2803521c8ac1483474c8e76f70`). Read `/Users/dominic/ZK/AGENTS.md`, round 14's review and its full HYBRID amendment, COMPLETE CONFIG and ROUND13, and audited `committed_sequence13`, `Transactions13`, `CommittedTrace13` and every `Root13` constructor. Their accepted custody statements remain unchanged. All new Lean/evidence files are additions. This explicitly requested Round 15 append is the only existing-file edit. No Rust, model, emission, library or adopted contract was changed.

### Exact failure of the amended endpoint step

The source and stack-height steps work. [AspisVaultNestedResult15.lean:12](../lean/refine/AspisVaultNestedResult15.lean#L12), `nested_not_success15`, proves, for arbitrary program, accounts and instruction bytes:

```text
runtime_stack_height_v1 = ok height →
TRANSACTION_LEVEL_STACK_HEIGHT = ok top → height ≠ top →
process_instruction program accounts data ≠ ok (Ok ())
```

The hypotheses are precisely RuntimeStackHeight (Pool row 66), SdkConstant (Pool row 30), and the brief's nested-height observation. There is no word-width or successful-source assumption. This includes malformed/short input: the gate precedes the length test and every dispatch path. The proof does not assume external return-data clearing succeeds; an outer Aeneas failure cannot equal the stated successful result.

`nested_no_success_log15`, :28, transports that result through the accepted instrumentation simulation. `nested_computed15`, :46, combines it with the unchanged `nested_no_calls11`: whenever the instrumented process returns `ok (answer, log)` at non-top height, **log = [] and answer is Err**. Thus the log is proved empty, not postulated. For an outer Aeneas abort there is no returned log equation; no successful log can arise there either. Return-data history is not an account effect and is not declared unchanged.

The next proposed step cannot use the adopted endpoint formula at this returned error. [RuntimeFaithful31:68](../lean/refine/contracts/RuntimeFaithful31.lean#L68) is the terminal-handler formula, with source premise `run ... = ok ((Ok (), after), log)` and raw `RootSuccess`. Its all-processor form [AspisStateRuntime6:28](../lean/refine/AspisStateRuntime6.lean#L28), `RuntimeFaithfulPool6`, has source premise `processTrace5 ... [] = ok (Ok (), log)`, via `FaithfulLogs6` at :18. The owner-adoption wording is also explicitly **“After a committed successful root”** ([OWNER-DECISIONS item 7](../OWNER-DECISIONS-20261117.md)). None of these successful premises is the gate's `Err` result. A successful enclosing non-Pool root does not make a caught, rejected Pool child successful.

This scope issue is proved, not inferred from comments: `nested_faithful_vacuous15`, :66, proves `RuntimeFaithfulPool6` for **every** supplied raw node and all four supplied primitive interpretations on that nested source domain, because there is no successful computed source log. `nested_endpoint_gap15`, :81, specializes this to a synthetic raw-successful call with distinct supplied before/after states: the adopted processor endpoint clause still holds, while `node.post ≠ node.pre`. This is an **interface countermodel to that clause alone**, not a claim that the synthetic successful nested call is actual execution or satisfies source-outcome linkage, all runtime semantics, or every adopted projection. The instruction metadata can be chosen to match program/data; the theorem makes no reliance on mismatching metadata. It does not refute the actual intended source property. It rules out the proposed deduction from this successful-only endpoint row at a rejected invocation.

### Permitted fallback: only the nested raw/source outcome path

The amendment explicitly permits a narrow NAMED PENDING row if RuntimeFaithful31 does not cover the nested invocation. [contracts/RuntimePoolNestedOutcome15.lean:24](../lean/refine/contracts/RuntimePoolNestedOutcome15.lean#L24) defines **AspisContracts.RuntimePoolNestedOutcome15**, NOT adopted. Its complete definition, in an AspisX2 namespace section, is:

```lean
(pool : Pubkey) (height top : Usize) (node : Execution21) : Prop :=
  match node with
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = pool →
      processor.runtime_stack_height_v1 = .ok height →
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
      height ≠ top → success = true →
      processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ())
  | _ => True
```

This names exactly the uncovered path: a purported successful raw Pool invocation at a non-top stack height must have the successful emitted processor result on **that call's actual accounts and instruction bytes**. It asserts neither absence of raw children nor any account equality. It does not require an arbitrary rejected-prefix execution/log correspondence. The row is justified as a *pending runtime/source outcome interpretation*, not as an adopted fact, cryptographic assumption or new source theorem. Actual occurrence identity, deployed-source identity and per-invocation height observations must be delivered by the physical instance. No adoption or owner-batch delivery is claimed.

Pinned source motivation is local, immutable Rust at **25693841f3e**, `programs/aspis-pool/src/processor.rs:1087–1100,1248–1265`: the dispatcher calls `require_transaction_level_invocation_v1(runtime_stack_height_v1())?` before parsing/dispatch; the predicate returns `CpiInvocationForbidden` on non-top height. On the Solana target the wrapper calls `get_stack_height`; the host fallback returning the transaction-level constant is explicitly not used as deployed evidence. X21 emitted Funs has the gate at :29652 and processor at :29770. The accepted RuntimeStackHeight/SdkConstant contracts are retained, not replaced with numerical or host-fallback assumptions.

The new row has a satisfier and a violator, both compiled:

* `nested_outcome_satisfier15`, :41: for arbitrary Pool/height/top/ix/accounts/signers/states/body, the raw **false** call satisfies the row; its tentative body and state are unrestricted. Logical inhabitation is not physical instantiation.
* `nested_outcome_violator15`, :53: under the two adopted height equations, non-top height and `ix.program_id = pool`, every raw **true** call violates the row, even if tentative equals before. It uses the proved source rejection, not a post-state mismatch.
* `nested_effective_identity15`, :70: for the same arbitrary frame data, the named pending row plus the two height equations, non-top height and Pool program identity imply `success = false`, effective `node.post = before`, and `occurrences6 path ancestors node = []` for arbitrary occurrence path and complete ancestor list. This is a conditional **single-frame** result. It works for arbitrary raw bodies and forwarded descendants. It does not assume that body is empty or that a failed body's tentative endpoint equals before. Effective rollback and subtree receipt suppression use the existing definitions `Execution21.post` and `occurrences6`; they are not a new whole-transaction atomicity claim.

Every theorem's complete statement and numbered source is [ROUND15-STATEMENTS](VAULT-CONS-ROUND15-STATEMENTS.md). Classification: `nested_not_success15`, `nested_no_success_log15`, and `nested_computed15` are local emitted-source results; the vacuity/countermodel and satisfier/violator are logical interface results; `nested_effective_identity15` is a conditional raw-frame result. None is a physical release instantiation, non-Pool-root amount theorem, or composed security theorem.

### (A), complete (B), transaction composition, and RuntimeCpiExact13

**(A) is not established in this landing.** The adopted successful endpoint row remains the correct route for actual top-level Pool roots; it needs no raw children or new runtime row. Source shapes from CONFIG rounds 8/12 are reused. Exact arithmetic must still be applied to the *same primitive interpretations* in that fold and its computed planned transfers. `SafeIx`/`GoodEntries12` constrain builder/tag provenance, not encoded-amount arithmetic; `poolTokenTransferChecked` and `poolAmount12` intentionally leave replacement amount bytes unspecified. Round 3's full adopted `SPL_LEGACY_EXEC21.amountEffect3`/`transfer_amount3` gives the one-instruction arithmetic projection on its Initialized non-native domain, but the successful source-log/fold specialization for all Pool handlers has not been constructed here. No claim that the full adopted SPL row is insufficient or needs new adoption is made. This is remaining proof work, not the pending outcome-row request.

**Complete (B) is not established.** The result above closes only a selected nested frame under the explicitly pending outcome link. With the supported PDA-signer-origin rule (including forwarding), it permits replacing a correctly identified nested Pool subtree by its effective identity, suppressing its whole committed-effect receipt subtree. The remaining non-Pool-root proof must supply that application at each relevant raw ancestor and derive the unsigned Token/foreign-write amount accounting from the retained custody/authority semantics. Neither the boundary-only `committed_sequence13` nor the new single-frame theorem silently provides that raw cut/amount induction. In particular `U` is not defined as a positive endpoint residual; the actual external transfer/MintTo credits still require explicit accounting.

**RuntimeCpiExact13 is not needed by the intended endpoint (A)/nested-effective-identity (B) route, and is not imported or assumed by either new module.** It remains NAMED PENDING from round 14 for the separate raw instruction-translation work, but equating passed/executed instruction bytes does not imply the missing rejected-source/raw-success outcome link. No `RuntimePoolNestedNoCpi14` row is installed: this round proves empty source logs and uses the narrower outcome fallback, without assuming empty raw children.

**No per-committed-transaction amount theorem is claimed.** The exact requested equation remains `A_post + W = A_pre + D + U`, using explicit D/W/U occurrences and no truncated subtraction. Per-transaction composition cannot be advertised before both per-root amount cases are proved. The accepted CONFIG `Root13`/`CommittedTrace13`/`Transactions13` packages and `committed_sequence13` continue to supply their original boundary custody/live conclusions, with their original named contracts. EntryOwner, RuntimeOwnerChange8 and RuntimeAtomic6 keep their prior named-pending status; none is discharged, re-adopted, or used by the new single-frame source/outcome results. RuntimeAtomic6 concerns failed **transactions**, not the already represented effective endpoint of a false nested call.

### Validation and receipts

[ROUND15-COMPILES](VAULT-CONS-ROUND15-COMPILES.json) records all six serial attempts, source snapshot baseline and exact source hashes, commands, expanded LEAN_PATH, complete stdout/stderr, status, wall, RSS, swap, admission and cgroup evidence. Exact final results:

| Attempt | Target | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| VAULT-CONS-r15-nested-04 | AspisVaultNestedResult15.lean | 0 | 0:01.78 | 4689472 | 0 |
| VAULT-CONS-r15-outcome-02 | contracts/RuntimePoolNestedOutcome15.lean | 0 | 0:01.70 | 4703680 | 0 |

Nested-01 failed on treating `Projects` as an already simplified source equality; nested-02 then exposed the equality orientation. Nested-03 was clean. Nested-04 added the returned-error/empty-log theorem, and the dependent outcome-02 replay follows that dependency change (outcome-01 was already clean). Earlier failed sources/audits are retained as failed evidence only. All final source hashes match the committed source content. No unchanged regression/manifest, runtime gate or adversarial suite was rerun; no memory kill, raised cap or swap occurred.

Every launch checked `W/p0/HOLD` absent immediately before `FV_CAP_G=8 bash W/fv_slot.sh`, with `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. Smallest source module first, dependent row next, at most one lane scope at a time. A fresh `W/p0/vcons/objs-x21` was created; the prior overlay was retained at `quarantine/objs-x21-before-r15-38527fc3dcb`, and accepted committed dependencies were referenced by individual resolved symlinks, not copied as an object tree. The first three read-only overlays stayed before ours:

```text
W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 : W/p0/vcons/objs-x21 : $(cat W/x21env/env/lean_path_joint.txt)
```

[ROUND15-REUSE](VAULT-CONS-ROUND15-REUSE.json) freshly hashes all **1,390** paths in ROUND14-REUSE: all match their accepted fingerprints. This includes the custody transaction/root objects and sealed program/library roots, Pool emission **4d5140e0925**, pin **25693841f3e**, raw Pool Funs `610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` and Types `1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`. The record includes the overlay references/resolutions, environment-file hash and lane footprint below 3 GB. This is focused X21 compilation with checked accepted-cache reuse, not a coherent full release replay.

[ROUND15-AXIOMS](VAULT-CONS-ROUND15-AXIOMS.json) contains all **eight final theorem audits**, with mappings for **72 pinned emitted external declarations** to their inherited trust rows/declaration locations. Only these externals and propext/Classical.choice/Quot.sound occur. No forbidden or unmapped final axiom appears. Their actual behavior is used only through the enumerated named height/constant contracts; the source proof preserves arbitrary external failures rather than assuming them away.

Landing review: [ROUND15-LANDING](VAULT-CONS-ROUND15-LANDING.txt), `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py HEAD origin/future-version`. It checks landing/evidence consistency, not establishment of the hybrid target.

Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend**. The explicitly requested per-transaction amount composition is separately marked incomplete above, not confused with the broader out-of-scope composition. No wallet/key/deployment or messaging operation occurred.

Handoff: proved the emitted non-top gate cannot succeed and any returned nested log is empty with an error result. Audited the successful-only adopted endpoint domain; defined the permitted **NAMED PENDING RuntimePoolNestedOutcome15** for exactly the rejected-source/raw-success path, with satisfier/violator; proved effective nested-frame identity and suppression of all committed-effect descendants conditional on it. No per-root or per-transaction conservation established. Validation: two final exact-source focused X21 compiles/eight audits, all six attempts retained; reused 1,390 hash-matching dependency artifacts, no unchanged gates. Remaining: instantiate/discharge the narrow nested outcome link, derive complete non-Pool-root nonnegative amount accounting, and specialize full SPL arithmetic to computed top-level Pool folds. Next deliverable remains the same requested hybrid per-root equations and committed-transaction composition, without raw CPI exactness or a new amount-preservation premise.

Status: target not yet established.

## Lead review of round 15 (zk-11, 17 November 2026)

Accepted as partial. 2/2 clean in X21.
- The source part of (B) is PROVED: the nested gate rejects before every handler, and the returned log is empty (processor.rs:1087-1100 and 1248-1265, with heights from RuntimeStackHeight row 66 and SdkConstant row 30).
- The adopted endpoint row covers SUCCESSFUL calls only, so it does not tie a source rejection to the raw call's failure. The lane defined the narrowest possible fallback: RuntimePoolNestedOutcome15, NAMED PENDING. "Raw success at a nested Pool frame implies emitted processor success." Given it, nested_effective_identity15 gives success = false, post = before, and no occurrences.
- RuntimeCpiExact13 is UNNECESSARY on the hybrid route. I am asking the other lead to withdraw it from the owner batch. The row file stays as a record, marked unused.
Note on RuntimePoolNestedOutcome15: it says the deployed Pool's success matches its emitted code at that boundary. That is an instance of the deployed-program-equals-emission trust (compiler and translation rows, 10 November trust boundary), not a new kind of trust. Whether an adopted row already covers it is for the other lead's records to answer.
Next, round 16, ONE deliverable:
(A) top-level Pool root amount accounting via the adopted RuntimeFaithful31 endpoint plus source shape;
(B) full non-Pool root accounting (vault change = U ≥ 0, using nested_effective_identity15);
then per-committed-transaction conservation A_post + W = A_pre + D + U.
Status: target not yet established.

## Classification of RuntimePoolNestedOutcome15 (zk-11, 17 November 2026, with the other lead)

RuntimePoolNestedOutcome15 ("raw success at a nested Pool frame implies emitted processor success") is an INSTANCE of the adopted compiler/translation class: the deployed ELF realises the emitted source (owner, 10 November: "compiler/runtime are trust rows"). Its named rows are AllocatorABICompilerSourceToELF plus the emission-fidelity evidence of the pin record ("Fidelity of the emission", F1/F2). It is measured by F2 for the Pool ELF.
It stays a NAMED Prop hypothesis, as every Pool-side theorem relying on that class does. It is not a new trust request and not an owner-batch item. RuntimeCpiExact13 is WITHDRAWN: the file remains as a record and is unused.
The landed .lean docstring is not edited in place (no in-place edits to landed files). This record entry is the citation, and later theorems cite it here.
Status: target not yet established.


## Round 16 — hybrid root accounting and per-committed-transaction amounts

The requested conditional hybrid deliverable is proved on the explicitly retained Initialized/non-native G1 and ordinary-authority domains. **(A)** `pool_root_accounting16` derives the Pool root's D/W equation from its actual computed source log, full round-3 SPL arithmetic on the SAME primitive interpretations, and ADOPTED RuntimeFaithful31 / RuntimeFaithfulPool6. **(B)** `nonPool_physical_amount16` derives physical `b = a + U`, nonnegative explicit external credits and zero unmatched numeric debit, using the raw authority/origin projections, custody induction and `nested_effective_identity15` under **NAMED PENDING RuntimePoolNestedOutcome15**. **`per_committed_transaction16`**, AspisVaultTransactionAccounting16.lean:260, composes physical root amounts through actual preprocessing/threading into **A_post + W = A_pre + D + U** at every committed transaction of the accepted CONFIG sequence. Both endpoint amounts are genuine `vaultAmount1 = some ...` observations; no truncated subtraction, endpoint residual, preservation callback or RuntimeCpiExact13 is used.

[ROUND16-RECORD](VAULT-CONS-ROUND16-RECORD.md) gives the exact principal statement, every hypothesis/contract/domain, theorem ledger, source justification, pending rows and limitations. [ROUND16-STATEMENTS](VAULT-CONS-ROUND16-STATEMENTS.md) contains all full statements/definitions and final audits. **RuntimeOwnerChange8 remains NAMED PENDING and is explicitly USED at raw owner-changing atoms**, separate from adopted owner-only DATA semantics. EntryOwner remains named pending; RuntimeAtomic6 remains pending only in the inherited separate failed-transaction case. RuntimeCpiExact13 remains unused, with the prior withdrawal request unchanged. The accounting receipts are explicitly hybrid/scoped; global all-raw custody exclusion is not claimed.

Validation: [ROUND16-COMPILES](VAULT-CONS-ROUND16-COMPILES.json), 15 final sources clean in X21, all 44 attempts preserved; [ROUND16-AXIOMS](VAULT-CONS-ROUND16-AXIOMS.json), 62 final audits and 72 mapped pinned externals, no forbidden/unmapped final axiom; [ROUND16-REUSE](VAULT-CONS-ROUND16-REUSE.json), all 1,390 inherited fingerprints match. Fresh lane overlay follows the three mandated read-only overlays and precedes x21env/joint/out; Pool emission 4d5140e0925 / pin 25693841f3e. No unchanged gates were rerun. [ROUND16-LANDING](VAULT-CONS-ROUND16-LANDING.txt) records review_landing.py with Pool-dependent X21 receipts.

Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend**. The explicitly requested per-transaction arithmetic composition is proved; the broader composed security/release target and physical instance remain open.

Handoff: established conditional hybrid per-root and per-committed-transaction physical amount accounting. Assumptions are exactly expanded in ROUND16-RECORD, including the ordinary/G1 domain and USED pending owner/outcome rows. Validated 15 X21 modules/62 audits; reused fingerprint-matching accepted dependencies. Remaining: pending/runtime/deployed-image/decoder observations and named out-of-scope coverage/composition. Next: lead review and physical interpretation of those rows. Status: target not yet established.

## Lead review of round 16: per-transaction conservation PROVED, conditionally (zk-11, 18 November 2026)

Accepted. 15/15 clean in X21; 62 axiom audits.
per_committed_transaction16 (namespace Hybrid16) proves, for each committed transaction in the accepted finite CONFIG sequence domain:
  A_post + W = A_pre + D + U
- (A) Pool roots: the amount change is the computed planned-transfer D/W terms (pool_root_accounting16).
- (B) Non-Pool roots: only nonnegative U credits, with zero unmatched numeric debit (nonPool_accounting16, AspisVaultNonPoolAccounting16.lean:148).
RuntimeCpiExact13 is UNUSED.
I read two of the eight new contract facades.
- SPL_LEGACY_EXEC21.rawCustody16: a successful Token instruction on a clean live account either only packs amount/state, or has the PDA as signer.
- SPL_LEGACY_EXEC21.rawAuthority16: a positive encoded debit needs the PDA signer.
Both are projections of the adopted SPL row's authority semantics, and neither carries the conclusion: debit exclusion is derived from them together with the raw origin projection. The others (rawForeignWrite16, rawOrigin16, unsignedCopySuccess16, readonly16, existingInit16, poolArithmetic16) project rows already in force.
Named and pending: RuntimePoolNestedOutcome15 (an instance of the adopted compiler/translation class), RuntimeOwnerChange8 (owner batch), EntryOwner and RuntimeAtomic6 (owner batch). The ordinary-authority domain is retained.
Next, round 17, ONE deliverable:
- compose per_committed_transaction16 over ANY finite committed sequence from the round-1 base, giving A_end + ΣW = A_base + ΣD + ΣU;
- the SOLVENCY corollary A_end ≥ A_base + ΣD − ΣW, in Nat-safe form;
- failed transactions through the pending RuntimeAtomic6 only.
The lane is then conditionally complete. Deployment instantiation stays a deployment item.
Status: target not yet established.


## Round 17 — finite-sequence conservation and Nat-safe solvency

The one requested deliverable is proved conditionally on the **unchanged round-16 operational hypotheses**. `Sequence17.committed_sequence_conservation17`, [AspisVaultSequenceSolvency17.lean:57](../lean/refine/AspisVaultSequenceSolvency17.lean#L57), composes **per_committed_transaction16** over every finite `Transactions13` committed sequence from the round-1 base, including the empty sequence, giving **A_end + ΣW = A_base + ΣD + ΣU**. Both endpoint amounts are genuine physical `vaultAmount1 = some ...` observations. The result retains CONFIG's transaction results and the positional root/transaction `Balance4` statements, so every contribution retains its transaction/root/receipt index. D/W/U are unchanged round-16 hybrid source/raw receipt sums, never endpoint residuals.

`committed_sequence_solvency17`, :85, derives **A_base + ΣD ≤ A_end + ΣW**, the requested Nat-safe solvency form, from that equality and nonnegative explicit U. `failed_transaction_amount17`, :105, separately preserves the physical amount option and gives zero-effective-flow accounting on an observed amount **only through NAMED PENDING RuntimeAtomic6**, including outer aborts without returned logs. No successful-root row is used for rollback.

[ROUND17-RECORD](VAULT-CONS-ROUND17-RECORD.md) lists every hypothesis and its justification, package contents, full claim/limit ledger, and remaining physical instance obligations. [ROUND17-STATEMENTS](VAULT-CONS-ROUND17-STATEMENTS.md) contains the complete new statements and imported package source. **EntryOwner and RuntimeOwnerChange8 remain USED and NAMED PENDING; RuntimeAtomic6 remains NAMED PENDING in the separate failure theorem only. RuntimePoolNestedOutcome15 is retained as a named Prop hypothesis and cited as an instance of the adopted compiler/translation class**, per the authoritative classification above: AllocatorABICompilerSourceToELF plus pin-record F1/F2, measured by F2 for the Pool ELF. This supersedes stale pending wording in immutable round-15/16 records; its concrete physical instance is still required. RuntimeCpiExact13 is withdrawn and unused. No new execution premise or trust row is introduced.

Validation: [ROUND17-COMPILES](VAULT-CONS-ROUND17-COMPILES.json), one exact-source X21 compile, `VAULT-CONS-r17-sequence-01`, exit 0, wall 0:01.77, peak RSS 4,723,896 KiB, swaps 0; [ROUND17-AXIOMS](VAULT-CONS-ROUND17-AXIOMS.json), four final audits, 72 mapped pinned externals, no forbidden/unmapped axiom; [ROUND17-REUSE](VAULT-CONS-ROUND17-REUSE.json), all 1,424 inherited fingerprints match. Fresh lane overlay follows the three mandated read-only overlays and precedes x21env/joint/out; Pool emission **4d5140e0925**, pin **25693841f3e**. HOLD checked, 8 GiB capped serial scope, swap disabled; no unchanged gates rerun. [ROUND17-LANDING](VAULT-CONS-ROUND17-LANDING.txt) records review_landing.py with Pool-dependent X21 receipts.

Out of scope: **custody exclusion of unmatched debits (round 6); Frozen-input coverage; composition; the composed conservation proof; the deployment observation; NULLIFIER and double-spend**. The explicitly requested finite-sequence arithmetic composition is proved; broader protocol/security composition remains outside the deliverable.

Handoff: established conditional finite-sequence conservation with physical endpoints and positional attribution, Nat-safe solvency, and a separate pending-RuntimeAtomic6 failed amount theorem. No assumptions added to round 16's committed interface. Validation run: one focused X21 compile/four axiom audits and landing review; reused 1,424 verified inherited paths, no unchanged gates. Remaining: pending/runtime/compiler/decoder/deployment base and history instantiation plus named out-of-scope obligations. Next deliverable: lead acceptance of the conditionally complete lane; deployment instantiation stays a deployment item. No key/wallet/deployment operation occurred.

Status: target not yet established.

## Lead review of round 17: VAULT-CONS complete, conditionally (zk-11, 18 November 2026)

Accepted. 1/1 clean in X21. Proved, conditionally (AspisVaultSequenceSolvency17.lean):
- finite-sequence conservation from round 1's base, keeping transaction/root attribution:
  A_end + ΣW = A_base + ΣD + ΣU;
- Nat-safe SOLVENCY: A_base + ΣD ≤ A_end + ΣW. The vault always holds at least the base plus deposits minus withdrawals, i.e. what the Pool owes;
- failed transactions accounted separately, under the named pending RuntimeAtomic6 only.
Retained, all named:
- adopted rows by projection: SPL-LEGACY-EXEC21, RUNTIME-CUSTODY21, RuntimeCpi/S2TrustedSdkBorrow, RuntimeStackHeight, SdkConstant, RuntimeFaithful31, RuntimeFaithfulPool6;
- RuntimePoolNestedOutcome15, an instance of the adopted compiler/translation class (measured by F2);
- PENDING owner decision: RuntimeOwnerChange8, EntryOwner, RuntimeAtomic6;
- the ordinary-authority domain;
- deployment items: the round-1 physical link and the deployed-vault observation (each pool mint's freeze authority included).
This is a conditional source/runtime theorem about the pinned Pool, not a deployment instance. The lane took rounds 1-17 and is COMPLETE and PAUSED. The consumer is the other lead's STATE composition (NULLIFIER / double-spend).
Status: target not yet established.

## Owner decision, 18 November 2026: pending rows ADOPTED (zk-11)

The owner said "agree with you on all" (OWNER-DECISIONS-20261118.md, recorded by the other lead). As a result, RuntimeAtomic6, EntryOwner, the System funding-owner row and RuntimeOwnerChange8 (corrected: Agave set_owner's three checks) are ADOPTED runtime rows, no longer pending. The mint freeze authority is ADOPTED as a named AVAILABILITY trust, recorded per pool.
This lane's results therefore hold under adopted rows only. They still depend on the deployment observations: the round-1 physical link, and the per-pool vault and mint-freeze checks, which the other lead is running with the in-place devnet Pool upgrade. This is a records relabel; no .lean file changes.
Status: target not yet established.

## Deployment observation, 18 November 2026 (cited with its scope; zk-11)

The other lead's read-only check, at future-version fdd926c5b76 (lead-pin-checks/devnet-vault-check-20261118/), slot 523544868, records the raw bytes and their decoding. All three devnet pool vaults of the FROZEN Pool 4hxEyoU8 match the custody configuration this lane proves invariant:
- owned by Tokenkeg;
- the expected mint;
- authority = the canonical vault-authority PDA;
- no delegate, delegated_amount 0;
- no close authority;
- not native.
NO mint has a freeze authority, so the availability trust is not exercised on devnet.
Scope limits:
(i) these are CURRENT states, not the post-AS8I initialisation image, so round 1's physical link at initialisation is still owed;
(ii) the devnet pools run the frozen-tree Pool, not pin 25693841f3e, so this observes the deployed configuration and does not instantiate the pinned theorems.
Status: target not yet established.

## Evidence scope of the compiler/translation-class instances (zk-11, 18 November 2026, with the other lead)

RuntimePoolOutcome3, at every frame height, and RuntimePoolNestedOutcome15, its nested case, are instances of the owner-adopted compiler/translation class (10 November). The other lead confirmed this and recorded it in the round-3 merge message.
Their MEASURED evidence is the Pool-ELF fidelity measurement of lane F2: 327/327 agreement. F2 ran on the d634ff96a62 Pool, NOT on the R3A Pool at pin 25693841f3e (ELF 9bfa408a…). The Pool-ELF fidelity measurement for 9bfa408a… is therefore OWED. It is queued by the other lead as a deployment item: a small re-run on the changed bytes.
Until it lands, every theorem using these Props states that its compiler-class evidence is the d634ff96a62 measurement, with the R3A re-measurement owed.
Status: target not yet established.

## Compiler-class evidence: R3A measurement LANDED (zk-11, 18 November 2026)

This replaces "owed" above. The Pool-ELF fidelity measurement on the R3A Pool (pin 25693841f3e, ELF 9bfa408a…) is lane F2-R3A, landed on future-version after 9299129f036: 354/354 agreement between emission and ELF, with no disagreement. The inputs were:
- the 327 head80 inputs;
- 9 checkpoints at 0-8 lanes;
- 18 withdrawals with canonical, wrong or zero caller hints.
That is the measured evidence for RuntimePoolOutcome3 and RuntimePoolNestedOutcome15, as instances of the adopted compiler/translation class.
Note from the measurement: the Pool REJECTS a wrong caller hint (InvalidVaultAuthority) and signs only with the canonical bump. Our theorems are about the emitted R3A source, which takes exactly that reject path, so no statement here assumes a wrong hint is ignored.
Status: target not yet established.
