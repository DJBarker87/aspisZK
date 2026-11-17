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
