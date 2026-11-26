# Owner decisions, 18 November 2026

Status: target not yet established. Decision record by the one-transaction lead (zk-73). Nothing here is a proof.

The owner answered directly in the lead's session, verbatim: "agree with you on all". The open questions were put just
before, each with a recommendation; the answers are the recommendations.

## 1. Mint freeze authority (availability)

ADOPTED as a named availability trust. VAULT-CONFIG round 10 found that a direct Token FreezeAccount, signed by the
mint's freeze authority, can freeze the canonical vault and lock every deposit of that mint until it is thawed. No
funds move.
- Every pool records its mint's freeze authority at deployment.
- A non-None authority is a named availability trust in that party, stated plainly.
- Mints without a freeze authority are preferred.
- The proof splits into custody configuration and a separate freeze statement (VAULT-CONFIG rounds 10-11, 13).

## 2. Devnet Pool: option A, upgrade in place

The devnet Pool (4hxEyoU8...) is upgraded in place to the on-chain pin 25693841f3e (Pool ELF 9bfa408a...), using the
held upgrade authority. With it, the lead runs a read-only check of each devnet pool's vault and mint:
- canonical master, vault and authority addresses and bumps;
- vault owner equal to the legacy Token program;
- authority equal to the vault PDA;
- no delegate and no close authority;
- is_native None;
- the mint's freeze authority.
The RPC URL is never written to any file. Mainnet is not approved.

## 3. Four runtime trust rows, ADOPTED

> CORRECTED on 18 November by item 10 below: the sentence "a failed transaction changes no account" is superseded (a failed transaction still pays its fee and still advances a durable nonce). Read item 10 for the wording in force.

The runtime class of 4 and 10 November; each is an instance of standard Solana runtime behaviour:
1. RuntimeAtomic6: a failed transaction changes no account.
2. EntryOwner (P1-ACC round 34): at entry, the owner field a program sees for each account is that account's actual
   owner.
3. System funding owner (STATE round 10): the System program debits lamports only from accounts it owns.
4. RuntimeOwnerChange8, as corrected in VAULT-CONS round 9: an account's owner changes only when the current owner
   program reassigns it, the account is writable, and its data is empty or all zero.

Not asked, recorded: RuntimeCpiExact13 was withdrawn (unused). RuntimePoolNestedOutcome15 is an instance of the adopted
compiler/translation class (10 November).

## Consequences

- VAULT-CONFIG and VAULT-CONS hold with these rows adopted, subject to the deployment observations in item 2.
- P1-ACC's entry-owner dependency and STATE's double-spend composition can resume.

## Correction to item 2 (lead, 18 November, before any transaction)

The upgrade-in-place plan rested on a wrong premise and was not carried out. A read-only devnet check showed:
- the devnet verifier 8EEVxFAX... is the frozen-tree verifier (ELF 6f53dc5a...) with upgrade authority none;
- the devnet Pool is the frozen-tree Pool (ELF 0553a8bd...);
- the pin's Pool needs the pin's verifier (the round-2i return-data link), so a Pool-only upgrade would break every
  devnet payment, and the verifier cannot be upgraded in place.
The devnet question is back with the owner, with options: a fresh deployment of the pin's verifier and Pool at new
addresses (recommended); an in-place Pool upgrade plus a newly registered verifier; or no devnet change for now. The
read-only vault and freeze checks of the existing pools go ahead regardless. No devnet transaction has been sent.

## 4. Devnet: option A, fresh deployment (owner, 18 November)

Verbatim: "a". This answers the corrected item 2. The pin's verifier and Pool go to devnet at NEW addresses:
- the verifier is made immutable and registered in the registry;
- a new pool is initialised;
- the upload and registry programs are reused, since their ELFs equal the pin's;
- the old devnet pools are left untouched;
- the read-only vault and freeze checks are repeated on the new pool.
The RPC URL is never written to a file. Mainnet is not approved.

## 5. Devnet: option A2 (owner, 18 November)

Verbatim: "a2". The fresh-address option A was replaced before any transaction was sent, because the verifier embeds
the Pool and registry program ids at compile time (programs/r1-cost-probe/src/r1_pool_adapter.rs 81-85). A Pool at a
new address would need a rebuilt verifier that is not byte-identical to the pinned ELF. A2:
- upgrade the Pool program in place at 4hxEyoU8... to the pinned Pool ELF 9bfa408a..., using the held upgrade
  authority;
- deploy the pinned deployable verifier ELF ef97ff9e... unchanged at a new address and make it immutable;
- register it, and initialise a new pool with a new test mint;
- devnet then runs the pinned programs byte-for-byte.
Accepted consequence: the three old test pools stop working for spends, because their registry entries point at the
old verifier, whose result format the new Pool rejects. Their test-token balances (2,000, 1,750 and 2,000 units of
the deploy payer's own mints) become unspendable. Nothing is closed.

### Item 5 correction (lead, 18 November, before any devnet transaction)

The consequence stated above ("the three old test pools stop working for spends") is SUPERSEDED. It was an inference
from source inspection, not a test. Lane DEVNET-A2's local rehearsal (wallet branch aspis/wallet-20261117 89acc3003bb,
evidence/aspis-extraction-20261112/devnet-a2/OLD-SPEND.md) set up an old-ELF pool with the frozen verifier 6f53dc5a...,
upgraded the Pool in place to 9bfa408a..., and re-simulated a valid old transfer. It still succeeded (1,230,987 CU
before, 1,229,904 CU after). So after the upgrade, old pools are expected to keep working, now as a combination of the
pinned Pool and the old frozen verifier. That combination is NOT the pin and is outside every theorem. It holds only the
deploy payer's test tokens. This changes reporting, not the protocol or the decision. The new pool alone runs the pinned
Pool, verifier, registry and upload programs byte for byte.

## 6. D4 work unit: SHA-256 is counted in compression calls (lead, 18 November; reported, not a decision)

D4 (OWNER-DECISIONS-20261117 item 4) defines t as "the attacker's hash (random-oracle) invocations plus one step for
each proof it submits". That wording did not say how a hash call on a long input is counted. RR-LEAN round 131 showed
it matters. A single SHA-256 query on a long input can carry many guesses of an unseen honest label, one per 32-byte
window. So the hidden-label term, at most W_H·B/2^256 with W_H ≤ 64·C_H, grows with the bytes hashed, not with the
number of queries. Counted per query, one huge query would cost one unit while making arbitrarily many guesses, and no
per-query bound would exist.

Before: t = (hash invocations) + k.
After: t = (SHA-256 compression-function calls) + (Poseidon2 permutation calls) + k, k the number of submissions.

Why this is a clarification and not a weakening:
- A compression call is the smallest real unit of SHA-256 work, and the cost unit used in hash cryptanalysis. It is
  not a new, expensive "attempt" unit (AGENTS.md section 2).
- Every query costs at least one compression call. So every existing bound stated in queries Q still holds with Q
  replaced by the compression count, and no existing figure, including rhs_per_query (rhs Q ≤ (Q+1)/2^100), changes.
- The target stays 100 bits, and no grinding credit is used.
Starknet's "hash invocations" are fixed-size Merkle hashes, where the two counts agree. The owner may restate D4 with a
different unit; until then, campaign theorems use this one.

Addendum (RR-LEAN round 132, conservative event change, reported). The hidden-label event now also counts guesses made
through the VERIFIER's own SHA-256 reads of submitted bytes, since a submitted proof can place a guessed label where
the verifier will hash it. The window budget becomes 64·(C_H + k·C_V), where C_V is the SHA-256 compression count of
one verification: a fixed constant of the verifier, to be bounded from its code, not assumed. This is a larger charged
event, so it can only enlarge the bound. The work unit t is unchanged, since verifier work is charged per submission.

## 7. EntryData and EntryLamports ADOPTED (owner, 18 November)

Verbatim: "eadopt" (read as "adopt"), answering the lead's request: "adopt 'EntryData' as a trust item? ... the
account data the program sees at the start of an instruction is the account's actual current data on chain. Same for
SOL balances ('EntryLamports'). My recommendation: adopt both."

Adopted runtime rows, runtime class (the same class as RuntimeAtomic6 and EntryOwner):
- EntryData: for each account handed to a program at the start of an instruction, the data the program sees is that
  account's actual data at that moment.
- EntryLamports: the same, for the account's lamport balance.
They are the data-field and lamport-field twins of the adopted EntryOwner. They repair the 18 November borrow
vacuity (FINDING-20261118-BORROW-VACUITY.md; refine/BORROW-STATE-AUDIT-20261118.md), together with the corrected
per-occurrence SDK encoding PoolBorrowCarried, which needs no new trust. The suspended sequence-level STATE,
VAULT-CONFIG and VAULT-CONS theorems remain suspended until they are re-established on the corrected contracts, and a
joint real satisfier with changing data is exhibited.

## 8. Form of the sequence-level fund-safety claim: option 1, the layered form (owner, 18 November, about 16:10 UTC)

Given in the soundness lead's session and relayed to the landing lead by the soundness lead; the landing lead did not
hear it directly. Verbatim: "option 1".

What was put to the owner, as the soundness lead reports it. Option 1: prove what one run of the program does to the
accounts; separately prove that if every run behaves like that, the vault stays solvent and nobody double-spends; in
between, write down in plain words that every real run of the program behaves the way the translated code says.
Stated for it: no code change, no re-translation, nothing already proved is discarded, it matches how the program
really runs. Stated against it: the final result is not one computer-checked chain from the code to "the vault is
safe"; one sentence in the middle is trusted, not checked; it is the same kind of trust already accepted for the
compiler and the Solana runtime, but it is stated openly as part of the claim. Option 2: rebuild the translation so
that it can describe many runs at once; no trusted sentence in the middle, at the cost of a translator change, a
re-translation and every proof redone. The soundness lead recommended option 1 and said option 2 can still be done
later as a strengthening.

What the decision adopts:
- the SINGLE-THEOREM form of the sequence-level results (solvency, no double spend, vault configuration as one Lean
  theorem from contract hypotheses about the emitted code) is WITHDRAWN. Its hypotheses were contradictory for real
  sequences (FINDING-20261118-BORROW-VACUITY.md and refine/BORROW-FIX-20261118.md, round 3);
- every sequence-level result is to be stated as three parts: a Layer 1 theorem about the emitted handler for one
  execution, concluding a physical statement about that execution's own pre and post state; a Layer 2 theorem over a
  sequence of occurrences whose premises are physical occurrence statements only; and the JOIN, a written, named
  trust-boundary statement that each real execution, in its own environment, is an instance of the emitted code. The
  join lies in the already adopted compiler, translation and runtime class, applied once per execution.
No new behaviour row is adopted by this decision. The release target is unchanged. Option 2 is not excluded later.

Refinements agreed between the soundness lead and the landing lead. These are the leads' reading of how to carry out
the adopted option; they were NOT separately put to the owner:
- the join statement divides the externals of the emitted code into two kinds. Environment-reading externals (clock,
  stack height, borrows, invocation results and copies, return data, entry data) are taken once per execution.
  Argument-determined externals (program address derivation, SHA-256, Poseidon2, field arithmetic) are one
  mathematical function at every execution, and a Layer 1 conclusion names their results as explicit terms so that two
  executions yield comparable Layer 2 premises. An external counts as argument-determined only if its adopted trust
  row says so; looking pure in the emission is not enough;
- "one execution" means one invocation of the Pool code with its own environment. A nested attempt inside another
  program's transaction is its own execution; "per execution" is not "per transaction".
The join statement itself is still to be drafted (soundness lead) and reviewed before it enters any record.

## 9. RuntimeErrorAborts ADOPTED (owner, 18 November, about 16:20 UTC)

Given in the soundness lead's session and relayed to the landing lead by the soundness lead; the landing lead did not
hear it directly. Verbatim: "yes".

What was put to the owner: "When a program that was called fails, the whole transaction fails and nothing it did is
kept; the calling program never gets the chance to carry on." Source given: the Solana SDK's documentation for
invoke: "If the callee completes and returns a ProgramError, then the transaction will immediately fail. Control will
not return to the caller." Why it is needed: "a failed transaction changes no account" is already adopted
(RuntimeAtomic6); this is the missing link that lets the claim say a rejected Pool call, for example one nested
inside another program, leaves no trace. If refused: that statement could not be made, and the double-spend and
solvency arguments would need another way to exclude effects from rejected calls. Both leads recommended adopting it.

Adopted runtime row, runtime class (standard Solana behaviour; the same class as RuntimeAtomic6 and EntryOwner):
- RuntimeErrorAborts: if an invoked program ends in an error, the transaction fails; control does not return to the
  calling program.
Independent check by the landing lead, 18 November: the Solana documentation's CPI pages state the same ("if any
program in the CPI chain fails, the entire transaction aborts, and all state changes revert"; invoke "does not return
on anything but success").

Consequences, recorded as the two leads' reading and NOT as owner text:
1. When control returns to a caller from invoke or invoke_signed, the callee succeeded. The copy boundaries' clause
   "the call's error is returned unchanged" therefore covers only invoke's own pre-call check (a borrow conflict in the
   caller's account cells), not an error of the invoked program.
2. No real committed transaction contains a failed call inside a successful one. Premises of the Nested4 kind (a
   nested Pool call is unsuccessful) hold for real traces through this row together with the Pool's own rejection of
   nested invocation, and a real-shaped satisfier uses a transaction that fails as a whole. The tree model used in the
   Lean admits a failed call under a successful parent; theorems over that larger class remain valid, but such a tree
   is not a real-shaped example. The RuntimeStackHeight row's wording is unchanged: no rejection fact is drawn from the
   emission at the transaction-level check.

## 10. Correction of item 3: the atomicity row's wording (owner, 18 November, about 16:35 UTC)

Given in the soundness lead's session and relayed to the landing lead by the soundness lead; the landing lead did not
hear it directly. Verbatim: "yes".

What was put to the owner. The current wording of the row adopted in item 3: "a failed transaction changes no
account." The proposed replacement:

  "A failed transaction changes nothing, except that the fee is still taken from the account that pays it, and, if the
  transaction used a durable nonce, that nonce account is advanced. No other account changes, and no account changes
  owner. (The fee payer and a nonce account are always System-owned accounts.)"

Why: the current wording is false on Solana; a failed transaction still pays its fee and a durable nonce still
advances (Solana documentation, transaction pipeline and durable nonces; checked by both leads). Why this exact wording
and not a looser one: "accounts not owned by the System program are unchanged" would leave every System-owned account
free in the model, including a marker address before its creation. If refused: every result about what survives a
failed transaction stays suspended with no rule to rebuild it on. The owner was told that 22 results in 12 files rely
on the old wording (FINDING-20261118-BORROW-VACUITY.md, third extension) and that sequences with no failed transaction
are unaffected. Both leads recommended it as a correction to match real behaviour, not a new assumption.

Effect on the record:
- item 3's sentence "a failed transaction changes no account" is SUPERSEDED by the sentence above. It is a correction
  of an adopted runtime row, the same class as before; no new behaviour row is adopted;
- the Lean definition AspisContracts.RuntimeAtomic6 (lean/refine/AspisStateRuntime6.lean 37-42, whole-account equality
  after = before) is SUPERSEDED where it stands and must not be restated or used at a failed transaction;
- the results listed in the finding's third extension stay suspended until restated on the corrected row.

The leads' encoding, NOT owner text: a relation between the state before a failed transaction and its rolled-back
state with four clauses: (i) every account other than the fee payer and the nonce account is equal; (ii) the fee
payer differs only by a decrease of lamports; (iii) the nonce account differs only in its data; (iv) every account's
owner is equal; together with the fact in the owner's parenthesis, that the fee payer and a nonce account are
System-owned at the start of the transaction. Consumers use (i); for a Pool-owned or Token-owned account they obtain
equality because such an account can be neither. A real-shaped satisfier of any premise set that uses the corrected
row contains a failed transaction whose fee payer's lamports decrease.

## 11. Slice chunks iterator at the field-word type, with totality, ADOPTED (owner, 18 November, about 22:00 UTC)

Question put to the owner (by the soundness lead in its session and the landing lead in his): adopt, as a Rust core
library row, "Splitting a list into fixed-size chunks (with a chunk size above zero) and stepping through the chunks
one at a time never fails." Recommendation: adopt. Owner's answer, in both sessions: "agree with rec".

Lean form: AspisContracts.CoreSliceIteratorModel.poolChunksM31_12
(lean/refine/contracts/CoreSliceIteratorModel_poolChunksM31_12.lean, on this branch since 073b1d958f3): the
adopted projection CoreSliceIteratorModel.poolChunks10 at the field-word element type, PLUS totality of
core.slice.Slice.chunks for a positive chunk size and of the Chunks iterator's next on a positive-size iterator.
Class: Rust core library, member of CoreSliceIteratorModel (slice Chunks).

Scope: this one row only. It does not adopt totality for any other standard-library row (slice and array
comparison, indexing, the codecs); that is a separate question, to be put once for the class with each row's
precondition listed. Consequence: HashFieldsGoal12 and NoteCommitmentGoal12 are statements under an adopted row.

## 12 to 15. Four standard-library, SDK and runtime rows ADOPTED (owner, 19 November)

Put to the owner as one list with the recommendation to adopt each; he ticked all four in the landing lead's session.

12. SDK type model (candidate A): "Turning an account address into its 32 bytes never fails." Lean form:
    PubkeyBytesTotality14 (Pubkey.to_bytes returns 32 bytes for every key). Used by the deposit and withdrawal joint
    witnesses.
13. Runtime row (candidate B): "Each distinct account address handed to a program has its own data and its own
    borrow state; two different addresses never share them." Lets dataHandlesDistinct14 and refGuardsDistinct14 follow
    from the distinct keys the Layer 1 statements already assume; it says nothing about one address listed twice.
14. Rust core library row (candidate C): "Comparing two optional whole numbers for equality never fails and gives the
    right answer." Lean form: contracts/CoreOptionResultCombinators_poolOptionU64Eq18.lean (a return equation for
    Option U64 equality), precondition none.
15. Rust core library row (candidate D, from 18 November): "Reversing the bits of a 32-bit number returns the reversed
    number." Lean form: StdU32ReverseBits (core.num.U32.reverse_bits x = ok (reverseWord x)). Used only by the scoped
    domain helper domain.fibre_point; the table-backed helpers the guards use need no row.

Scope: these four only. The class question (totality for the other standard-library rows that are stated as
projections) remains to be put once, with each row's precondition listed.

## 16. The privacy lane's drafted standard-library rows ADOPTED (owner, 19 November, about 06:45 UTC; given in the privacy lead's session, relayed)

Owner's answer in the privacy lead's session: "yes to all". All are argument-determined (pure functions of their
arguments, one universal statement each), adopted with the contract texts as drafted. In Lean they remain explicit
hypotheses, never axioms; results that use them read "conditional on adopted std rows <names>".

From the validity externals inventory (evidence/pv-i2-20261118/EXTERNALS-INVENTORY.md on codex/pv-ccomplete-20261117):
StdVecReserveContents (a successful reserve returns the same elements in the same order; failure is allowed),
StdArrayMapIdentityM31, StdRangeContains (lo <= x < hi), StdRangeInclusiveContains (a fresh, un-iterated range:
lo <= x <= hi), StdOptionResidual, StdOptionBranch, StdChunks, StdChunksNext, StdIterAll, StdIterAny.
From the degree work (Lean files on codex/pv-i3b-20261118): StdArrayMapExtensionLimbs19, StdArrayMapAddSum19,
StdArrayMapInternal19, StdArrayMapPrepareThree19, StdArrayMapValueSelectors19, StdRangeCloneUsize19.

NOT adopted by this answer: StdVecReserveRows72Success (an allocation-success claim, rejected by the privacy lead; the
registry existence uses a per-execution antecedent and a named exclusion), and any row drafted after it, which needs its
own answer unless proved from these.

Form of the item 16 rows (privacy lead's check against the drafted text): all sixteen are projections conditioned on a successful return; none asserts totality (contrast item 11). In the privacy proofs, the success of each call comes from the execution's same-entry successful-return antecedent, not from these rows.

## 17. VAULT-CONS lifted for the ExistingSamePage one-deposit transaction ONLY (owner; answered in the landing lead's session after the round-23 landing of 19 November, recorded 21 November)

Question put: "The proof that a deposit into an existing, not-full page keeps the vault solvent is now complete, for a
transaction containing only that one deposit, using only rules you have adopted, plus plain domain conditions. Do you
lift the vault-solvency suspension for exactly that case?" Answer: lift for that case (the recommendation).

COVERS: the ExistingSamePage deposit execution kind (a deposit into the lane's current page when it is not full) at
pin 25693841f3e, by deposit_layer1_17m (Statement17m) with the joint satisfier relative_whole_and_consistent23; and its
one-transaction consequence deposit_layer2_plug17m: one committed transaction whose sole root instruction is this
deposit, with exactly one Pool invocation in the full call tree, given the named transaction facts (System and Token
distinct, preprocessing, committed, complete root enumeration, singleton root, threading, receipt assembly),
concluding: initial vault amount plus counted deposits is at most final vault amount plus counted debits.
RESTS ON: adopted rows only (Fixed10; items 11, 12 and 13; the RuntimeCpi clause over the instruction's metas; the
round-10 entry, borrow, copy, amount, write and stack-height rows), the stated domain conditions, and the primitive
observation boundary (finite-consistent; its existence for a deployed execution rests on the adopted join, not on a
theorem).
STAYS SUSPENDED: fresh-page deposit, rollover, withdrawal, transfer; any transaction with other root instructions;
sequences of several transactions; P1-ACC, STATE-RAW, VAULT-CONFIG; anything relying on the corrected failed-transaction
relation, which is not yet installed. The 100-bit target is not affected and is not yet established.

## 18. Rust core library row (candidate E) ADOPTED (owner, 21 November, in the landing lead's session)

"Turning a true/false value into an optional value never fails." Lean form:
contracts/CoreOptionResultCombinators_poolThenSomeUsize24.lean, a return equation for bool::then_some at usize
(core.bool.Bool.then_some b value = ok (if b then some value else none)), precondition none. Same class as item 14.
Used by the withdrawal Layer 1 theorem (withdraw_layer1_24, withdraw_layer1_25). Scope: this row only; it lifts no
suspension.

## 19. VAULT-CONS lifted for the one-withdrawal transaction ONLY (owner, 21 November, in the landing lead's session)

Question put: the withdrawal's vault-accounting proof is complete on adopted rows (item 18 the last); it shows a
one-withdrawal transaction moves exactly the counted amount out of the vault and leaves every other account it does not
name unchanged; it does NOT show the withdrawal was entitled, which is the soundness proof and is still open. Answer:
lift for that case (the recommendation).

COVERS exactly the scope stated in BORROW-FIX round 25's record (refine/BORROW-FIX-ROUND25-20261118.md, answer (3)):
the withdrawal execution kind (the terminal handler, ASQ8 route) at pin 25693841f3e, withdraw_layer1_25 : Statement25
with its six physical clauses and source-determined values (both registry authentication branches), and ONE committed
transaction whose sole root is this withdrawal with exactly one Pool invocation, under the named transaction facts;
concluding the solvency inequality and a positive debit equal to the counted debits. RESTS ON adopted rows only
(Fixed10; items 11 to 15 and 18; the RuntimeCpi metas clause; the earlier entry, borrow, copy, amount, write and
stack-height rows), the 17-account domain conditions, the accepted depth observation and runtime identification, and
the finite-consistent observation boundary. NOT COVERED: entitlement (the verifier's acceptance reasons, soundness);
transactions with other root instructions; other execution kinds; sequences; P1-ACC, STATE-RAW, VAULT-CONFIG.
At the time of the answer the joint witness exercised the V1 registry mode; a V2-mode witness was added later
(BORROW-FIX round 37).

## 20. Runtime row (candidate S, SystemBodies26) ADOPTED (owner, 21 November, in the landing lead's session)

"A call to the System program changes only the accounts named in that call, and the program makes no further calls."
Class: Solana runtime (the native System program). Needed by the deposits whose page is created through the System
program (BORROW-FIX rounds 26 to 40). Scope: this row only; it lifts no suspension by itself.

## 21. SPL Token row (candidate F) ADOPTED; items 18 and 20 confirmed (owner, 23 November, in the soundness lead's session, relayed)

Owner's answer, verbatim "yes to all 3", given directly after a list stating three candidate rows word for word:
row E ("Turning a true/false value into an optional value never fails.", already item 18), row S ("A call to the
System program changes only the accounts named in that call, and the program makes no further calls.", already
item 20), and row F, adopted here as item 21:

"The Token program refuses any transfer, burn or close that involves a frozen token account." Class: SPL Token
(standard Token program behaviour). No Lean contract yet; BORROW-FIX writes it. Consequence: the not-frozen assumption
can be removed from the vault solvency claim; the owner's earlier decision that the freeze authority is availability
trust is unchanged. Scope: this row only; it lifts no suspension.

## 22. VAULT-CONS lifted for all six one-instruction transaction kinds (owner, 23 November, in the soundness lead's session, relayed)

Question wording: "Lifting a kind means a one-instruction transaction of that kind joins the plain deposit (already
lifted) under the solvency theorem; nothing else changes." The owner ticked all three options:
1. Pool-owned new or rollover page: deposits to a new first page or a rollover page that the Pool already owns and has
   zeroed (BORROW-FIX rounds 29 and 34; no System call).
2. System-created pages: deposits whose new first page or rollover page is created through the System program, on all
   three creation paths (BORROW-FIX round 40; uses item 20).
3. Withdrawal: the one-instruction withdrawal, registry modes V1 and V2 (rounds 25 and 37; uses item 18). This
   confirms item 19.
With item 17 (the existing-page deposit), all six one-instruction kinds are lifted (layer2_all_kinds41, transaction
witnesses tx_witness42_*).

SCOPE: one Pool instruction per transaction. NOT multi-instruction transactions; NOT other Pool instructions (transfer
among them); NOT a claim about real sequences or histories (the sequence theorem still has open witnesses); NOT
entitlement or verifier soundness; P1-ACC, STATE-RAW and VAULT-CONFIG unchanged. The 100-bit target is not affected
and is not yet established.

## 23. Item 14 covers every width (owner, 23 November, in the landing lead's session)

Question put: item 14's Lean form was written at 64-bit; the privacy lane needs the same statement at 32-bit; does
item 14 cover 32-bit as well? Answer: yes, any width (the recommendation). Item 14 ("Comparing two optional whole
numbers for equality never fails and gives the right answer.") therefore also covers StdOptionEqU32
(evidence/pv-i3-20261118/lean/CompilerRowValueEntry22.lean on codex/pv-i3b-20261118: Option U32 equality returns
ok (decide (a = b)) for every pair), a return equation like item 14's, precondition none. No other row is changed.

## Note on contract-file labels (landing lead, 23 November)

contracts/RuntimeOwnerChange8.lean still opens with "NAMED PENDING runtime row; NOT adopted." That label is out of
date: the row is ADOPTED in its corrected form (this file, the 18 November decisions, entry 4). The contract file's
sha256 is recorded in compile receipts, so the file is left byte-identical and this note is the correction. The same
applies to the remark in contracts/RUNTIME_CUSTODY21_rawForeignWrite16.lean that names it pending.

Contract files that are projections of an adopted row, not new rows (BORROW-FIX round 33):
contracts/SdkInstructionBuilders_systemMetas33.lean and contracts/SdkInstructionBuilders_systemMetasExist33.lean, both
projections of the adopted SdkInstructionBuilders row ("bytes and metas"), quoting solana-system-interface 1.0.0
src/instruction.rs.

## 24. The production wallet pinned at its current version, with one extraction root (owner, 23 November, in the landing lead's session)

Question put: the privacy proof needs to show that the wallet passes the right public statement to the prover; today
that is an assumption, because the wallet code is not part of the pinned, extracted code. Proposal: pin the wallet as it
is now (the version that passed devnet run 5; the only difference from the pinned client is the wallet crate itself)
and extract the one wallet path that builds the statement and calls the prover, so that the assumption becomes a proved
fact; any later wallet change would need a pin move. Answer: pin and extract (the recommendation).

Pinned: branch aspis/wallet-20261117 at 5ab5e512c1f. Between client pin aee17fea8c4 and that commit, only
crates/aspis-wallet differs. Extraction root to add: the wallet's spend path (crates/aspis-wallet/src/spend.rs, the
prove function, which rebuilds the public statement from the stored request and compilation and calls
prove_for_publication_os; its caller session.rs). No program or client-library code changes; nothing is deployed. Open
wallet items (the re-proof second signature, the paired timing gate) will need a pin move if they change the wallet.

## 25. SPL Token row (candidate G) ADOPTED (owner, 23 November, in the soundness lead's session, relayed)

"Freezing or thawing a token account changes only whether it is frozen." Class: SPL Token. Context given to the
owner: item 21 covers a frozen vault for the Pool's own transactions but not a history in which someone freezes and
later thaws the vault (BORROW-FIX round 48, frozen_amount_gap48); only the mint's freeze authority can make these
calls, which is already availability trust (17 November decisions, item 1); this row concerns only what the calls
change. Consequence: the vault solvency claim can drop its not-frozen assumption entirely. Scope: this row only; it
lifts no suspension.

## 21, RESTATED (owner, 23 November, in the soundness lead's session, relayed). The earlier wording of item 21 is SUPERSEDED.

Superseded wording: "The Token program refuses any transfer, burn or close that involves a frozen token account."
Why: BORROW-FIX round 49 read the pinned SPL Token processor.rs: transfer (lines 249-251) and burn (601-603) refuse a
frozen account, but process_close_account (671-709) has no frozen check (it requires only a zero non-native balance).
The adopted wording was therefore false about close. The owner chose to restate it. Item 21 now reads:
"The Token program refuses any transfer or burn that involves a frozen token account."
No proof used the close part. Contract: frozenRefuses49; frozenRefuses48 is superseded. The row was put to the owner
before it was checked against the source; it is corrected here.

## 26. Small client and wallet pin move to make the wallet's statement binding provable (owner, 23 November, in the landing lead's session)

Question put: the wallet extraction approved in item 24 cannot translate the wallet line that builds the public
statement (spend.rs, the match forming Public::Transfer / Public::Withdrawal from the stored request and
compiled.public_statement), so nothing about it can be proved as the code stands. Fix: move that one step into a small
new function in the pinned client library and have the wallet call it; existing functions untouched, the extraction
keeps all current names, the step becomes provable; a small pin move on both the client and the wallet; the devnet run
to be repeated. Answer: approve (the recommendation).
Conditions carried with it: every declaration of the PIN3 union emission must be unchanged (added declarations only);
release-build tests and a devnet rerun pass before the new pin is used; no program (on-chain) code changes.

## 27. SPL Token row (candidate H) ADOPTED (owner, 23 November, in the soundness lead's session, relayed)

"The Token program changes a frozen token account only by thawing it or closing it." Context given: with items 21
(restated) and 25 it removes the last not-frozen assumption, for histories containing third-party Token transactions;
a non-empty vault cannot be closed. Scope: this row only; it lifts no suspension.

## 28. Browser prover speed: profile, build settings, and proving during approval (owner, 23 November, in the privacy lead's session, relayed)

Asked for ways to speed up the prover "without losing the formal work", the owner answered "yes do the profile and 1
and 2" to:
(0) a profile: one run with the prover's built-in stage timers, native and in the browser;
(1) build settings only, no source change: WebAssembly simd128 and bulk-memory, opt-level 3, LTO, codegen-units 1;
gate: the fixed-entropy browser proof stays byte-identical to the native one and passes the pinned native verifier;
(2) hiding the wait in the flow: start proving once the amount and recipient are fixed, while the user reads the
confirmation and approves; a wallet change (order of steps), hence a wallet pin move; the prover and its proofs are
untouched. Conditions from the privacy lead: a proof started before approval reserves a nonce, and a cancelled
reservation is burned, never released or reused; the output-lane check before proving stays as it is.
Not approved (listed only): faster function rewrites under the byte-identity gate; threads.

## 26, carried out (landing lead, 23 November)

The item-26 conditions are met: every declaration of the PIN3 union emission unchanged after normalisation (added
declarations only: the new function and one type); release tests pass; devnet run 6 passed (lead-pin-checks
devnet-a4-run6-20261123). The wallet and client source of record is now codex/wallet-bind-20261123 at 881b95545d0
(evidence commit d1541b731b0); it replaces item 24's 5ab5e512c1f. On-chain programs unchanged (Aspis pin 25693841f3e).

## 29. Separate the Merkle node hashing from the transcript framing (owner, 23 November, in the soundness lead's session, relayed)

Question put (shortened): the verifier's Merkle node input (0x12 || left || right) can be decoded by the soundness
proof's decoder as a transcript frame, so in the accounting a submitted proof is worth about 2.6 attacker queries; the
contract's campaign figure then holds only for attackers making about 1.7 or more queries per submitted proof (about
1.4 bits short for attackers who only submit); this is not an attack. Options: (1) separate node hashing; (2) count a
proof as 3 steps in the contract; (3) keep proving. Answer: (1), separate node hashing (the recommendation), with the
consequences stated to the owner: a verifier code change, a new extraction of the verifier, a new pin, a devnet
redeploy; the contract unchanged.
Scope: the change is made in BOTH the prover's and the verifier's Merkle node hashing (the prover builds the trees).
The new node format is validated first at model level (the proof's decoder must reject every node input) before any
code changes. The 100-bit target and the contract are unchanged.

## 30. Rust core library row StdOptionEqQM31 ADOPTED (owner, 23 November, in the privacy lead's session, relayed)

Question put: approve the standard-library row StdOptionEqQM31 (recommended yes). Answer, verbatim: "yes".
The row, in projection form (argument-determined; no totality claim): whenever the emitted Option<QM31> equality (core
Option PartialEq at aspis_core::field::QM31) returns a value, that value is the decision of equality of the two
options. Lean form (evidence/pv-i3-20261118/lean/CompilerRowOptEq35d.lean on codex/pv-cref-poseidon-20261121):
  for all a b : Option QM31 and r : Bool, Option.PartialEq.eq QM31.PartialEq a b = ok r -> r = decide (a = b).
Why it needed its own answer: items 14 and 23 cover Option equality at integer widths; QM31 is a four-limb struct.
One call site: the b1 helper-sum test of build_with_helper_mode (o != Some(ZERO)). It covers no other struct type and
does not assert that the call returns.

## 31. CORRECTION of items 19 and 22 (3): the withdrawal kind's VAULT-CONS lift is SUSPENDED again (owner, 23 November, in the landing lead's session)

Question put: the withdrawal's vault-solvency lift was given because its proof had a worked example that looked like
a real run; that example reads a checkpoint no real checkpoint run could have written (a never-checkpointed pool
paired with a checkpoint of sequence 1 and an all-zero root); the theorem itself still holds, what is missing is
evidence that a real state satisfies it; re-suspend until a corrected example exists? Answer: re-suspend until fixed
(the recommendation).
What is affected (soundness lead, BORROW-FIX round 59): the satisfiability evidence for withdraw_layer1_25, i.e. the
joint witnesses of rounds 25 (V1) and 37 (V2), which read CheckpointValue19 (sequence 1, global root ZeroDigest11, all
lane sequences 1) with a master with has_checkpoint = false; tx_witness42 for V1 and V2; the withdrawal parts of
layer2_all_kinds41; the withdrawal class witnesses of rounds 46 and 51 to 56; history54, history55 and history56. The
theorem withdraw_layer1_25 itself is unaffected (a for-all statement). The deposit witnesses are NOT affected (a
master with has_checkpoint = false and next sequence 0 is the real state before any checkpoint). The other five
one-instruction kinds of item 22 keep their lift.
Restoration: when a joint witness over master and checkpoint images written by a real checkpoint run compiles
(BORROW-FIX round 60 or later), the landing lead puts the restoration to the owner. Both the soundness lead's reviews
of rounds 25 and 37 and the landing lead's landings missed which instruction writes the images the witness reads.

## 32. Runtime row R ADOPTED (owner, 23 November, in the landing lead's session)

"A program makes no calls except the ones its own code asks the runtime to make." Class: Solana runtime. Why: the
link from a program's code to the calls the runtime performs; BORROW-FIX round 59 (occurrence_not_forced59) showed it
cannot be derived from adopted rows. Used to derive the deposit premise AtSuccessfulSites26 and the checkpoint premise
AtSitesCk59 from the logged calls. Scope: this row only; it lifts no suspension.

## 33. Two Rust core library rows ADOPTED (owner, 23 November, in the landing lead's session)

"Array::each_ref returns a reference to each element of the array, in order." and "Array::map applies the function to
each element of the array, in order, and returns the results in the same order." Argument-determined, of the same
kind as item 16. Needed for a concrete checkpoint run (Pool constants). Scope: these two rows only.

## 29, figure corrected (landing lead, 23 November; no decision required)

The figure given to the owner with item 29 (a submitted proof worth about 2.6 attacker queries with the present node
hashing, about 1.4 bits short) was a target for a better proof, never proved: a reporting error, not a protocol or
proof error. The proved figure is about 25.9 per submitted proof, about 4.7 bits short for an attacker who only submits
proofs (RR-LEAN round 227: proved_pass_window, pass_ratio). With the separate node hashing chosen in item 29 the proved
figure is about 0.15 per submitted proof, inside the target. Item 29's decision is unaffected.

## 29, qualifier to the figure correction (landing lead, 24 November; no decision required)

The figure of about 0.15 per submitted proof under separate node hashing, given in the correction above, is
CONDITIONAL: it comes from campaign_D4_sep, whose node-separation premise is stated about the model's node input, and
the model still uses the old input 0x12 || l || r, for which that premise is false. It becomes a theorem once the proof
is moved onto a model with the new node format (RR-KS round 14). The figure of about 25.9 for the current format is
unaffected. Item 29's decision is unaffected.

## 29, carried out (landing lead, 24 November)

The item-29 change is in place: source codex/node-tag-20261123 (c88da9f6fbd, examples 3f7ef8d44b9); client extraction
6e52deafce8 and on-chain re-extraction caeba5ecb92 (only the node-hash declarations changed; Pool unchanged); the
four-child node hash is absent from the extraction (c00a8de6d66); test fixtures regenerated (5284c553a12); verifier
packaged for the soundness lane's X20 environment (14bd4af052e); new immutable devnet verifier
Fo6NnPKyNY1Kp6Sv1ix8p9icRD4frwqVXkxFiXUk9Qpv; devnet run 7 passed. This is now the wallet, client and verifier source
of record (replacing 881b95545d0 for the client and wallet). The soundness proofs about the deployed verifier's node
calls are still owed; nothing is claimed for them yet.

## 34. An observed honest spend counts as one unit of attacker work (owner, 25 November, in the privacy lead's session, relayed)

Question put to the owner as one ruling for both proof lanes (privacy and redirect resistance): how should an honest
spend that the attacker observes be counted? Option 1, as one unit of attacker work; option 2, as a separate budget.
The privacy lead recommended option 1 and the soundness lead agreed. The owner answered "1".

Decision: in the security contract's accounting, each honest spend the attacker observes counts as one unit of attacker
work, alongside each hash query and each submitted proof. The contract itself (D4) is unchanged.

Why it was asked: each observed honest spend gives the attacker a fixed charge that does not depend on the attacker's
own work. In the one-call privacy bound that charge is 2^-108, which is 0.0039 in units of 2^-100. For redirect
resistance there is no number yet. Without the ruling, a many-spend figure would hold only up to a bounded number of
observed spends.

Limits:
- It is an accounting rule, not a credit. The per-call charges still have to be proved, with their numbers.
- A charge above one unit per call fails the 100-bit line and returns to the owner.
- No many-spend privacy theorem exists yet.

## 35. The security contract stays as written, and the campaign theorem has priority (owner, 25 November, in the privacy lead's session, relayed)

Put to the owner: a comparison of two contracts, contract 1 being the contract as written (D4: a submitted proof
counts as one unit of attacker work). Owner: "contract 1 seems sensible". Then: "ok lets prioritise this canmpaign,
give it more resources". Decision: D4 is unchanged; the campaign theorem under D4 is the first call on workers and
on the build host. A statement under the hash-work metric may be compiled only as a separately labelled interim
result.

## 36. Bar for putting this version on main (owner, 25 November, in the privacy lead's session, relayed)

Owner: "how close are we to be able to put this version to main? to do so i want everything apart from the rust to
lean done, so happy for everything to be proved in theory". Decision: the bar for main is that the theory is
complete at the model level; the Rust-to-Lean links may remain open and are stated as open. Model theorems are
labelled as model theorems.

## 37. Repository organisation and visibility (owner, 25 November, in the privacy lead's session, relayed)

Owner: "once teh repo is reorganised so we';re all singing from the same hymnsheet you cna manke ot public again".
To the privacy lead's recommended method (the published branches are main and one integration branch holding the
files the research artefact needs; other branches are removed from the repository only after a complete, verified
private archive exists; no history is rewritten and nothing is force-pushed): "go with your recommenadtion". On
where the archive lives: "i mean cant we have a forked private repo on github and just clean up the current one".
Decision: conditional. Visibility changes only after the integration branch holds the unified module selection, the
leads' rebuild checks pass, and one build from a fresh clone passes. No branch is removed before the owner has seen
the exact list.

## 38. The paper's author contact line stays as written (owner, 25 November, in the privacy lead's session, relayed)

To the question whether the contact address in paper/aspis-formalization/aspis-formalization.tex stays: "gmail is
fione". Scope: that one line in that file.

## 39. The self-check term must be proved zero in the model (owner, 25 November, in the privacy lead's session, relayed)

Question: must the self-check term be proved zero inside the model before privacy counts as done in theory? The
privacy lead recommended yes. Owner: "yes".

## 40. One bounded investigation of the expensive public self-check (owner, 25 November, in the privacy lead's session, relayed)

To the offer of one bounded investigation of whether the two cheap guards imply the expensive public self-check:
"yes definitely worth it". Scope: the investigation only. Removing the check is not authorised by this item.

## 41. Stronger model allowed for the four campaign links (owner, 25 November, in the privacy lead's session, relayed)

Covered by the same answer as the method in item 37, "go with your recommenadtion": the stronger worker model may
be used for the four links of the campaign chain.

## 42. Remove the legacy prover from the live tree and rename the misnamed crate (owner, 25 November, in the soundness lead's session, relayed)

Owner: "remove and rename, put it into archive if its the v5". Context: at the pinned source the earlier grinding
prover (crates/aspis-prover: state_only_spend.rs, state_only_good_spend.rs, pow.rs) sits next to the code the wallet
spend runs, which lives in the crate named aspis-r1-cost-probe.

Not yet carried out. Facts read from the pinned source by the landing lead:
- crates/aspis-prover holds several generations (modules named v5, v6, v7, v8, r0, r11 to r17, and the state-only
  family). The grinding prover is the state-only line, not the modules named v5, so the condition "if its the v5"
  is put back to the owner as a question: archive every generation that is off the spend path.
- The crate aspis-r1-cost-probe is in the on-chain verifier's build. A rename may change the deployed verifier's
  bytes; that is to be measured before it is scheduled.
- It is a source change, so a new pin. Gates for the archive step: the spend path builds and its tests pass; the
  client and on-chain emissions are byte-identical; the deployable verifier and Pool builds are byte-identical to
  the pin record.

## 43. Legacy prover: archive every generation that is off the spend path (owner, 25 November, in the landing lead's session)

Follows item 42. Question: archive every prover generation in crates/aspis-prover that the current spend path does
not use, not only the modules named v5? Owner: "1 yes". Decision: every off-path generation moves out of the Cargo
workspace into an archive directory. Gates before the result is adopted as a pin: the spend path builds and its
tests pass; the client and on-chain emissions are byte-identical; the deployable verifier and Pool builds are
byte-identical to the pin record. Basis so far (codex/prover-archive-20261125 at eeee165b986, compile experiments,
nothing moved): of 112 files, 98 are off the spend build's compile path, 13 on it, 1 undecided.

## 44. Crate rename only after a measured build (owner, 25 November, in the landing lead's session)

Follows item 42. Question: rename the crate aspis-r1-cost-probe to aspis-r1 and the verifier program package to
aspis-r1-verifier, but only after one build shows whether the deployed verifier's bytes change? Owner: "2 yes".
Decision: one measured build with the new names first. If the verifier's bytes are unchanged the rename goes ahead;
if they change, the rename waits for the next pin move that changes the verifier.

## 45. Source-location comment of one contract file rewritten (owner, 25 November, in the landing lead's session)

Question: in lean/refine/contracts/SdkAddressDerivation_poolFindCreate.lean, leave the source-location line of the
header comment as it is, or change it? The soundness lead recommended changing it; the privacy lead and the landing
lead recommended leaving it. Owner: "3 change". Decision: the line is rewritten to a path relative to the cargo
home directory. Comment only; no declaration or statement changes; the line count is unchanged. This is a byte
change to the file of an adopted row (SdkAddressDerivation): sha256 before
5baa1a370f7e1fcae75f6c7b063098ff03108d186c45e09dc362eb3b34360a79, after
4cdfd297663274429c6ed6b658dfa8631800ee7f970f2004ed3d59e6960ea893. Coupled updates owed: the row of this module in the soundness
manifest x21-fund, the selection row, and one recompile of the module.

## 44, measured (landing lead, 25 November; no decision required)

The measured build of item 44 was run on the build host at the pinned source (record:
evidence/rename-measure-20261125/MEASURE.md). Control, unmodified source: the deployable verifier's sha256 is
97faf0cda9c7b798db862ba6226a677ab253c607e988f7f77d83fdc37ecc5678, the recorded one. Three rename variants, each a
full offline locked build under the recorded caps: package name only (79,601 differing bytes, executable code
included); package name and directory (104 bytes smaller); the full rename including the program package and the
crate paths in source (same bytes as the previous variant). None leaves the verifier's bytes unchanged.

By the owner's condition the rename therefore waits for the next pin move that changes the verifier.

A second cost, read from the committed emissions and not part of the owner's condition: in the on-chain verifier's
Lean emission the crate name is the namespace prefix of the emitted declarations (2,656 occurrences outside comments
in AspisX1/Funs.lean and 163 in Types.lean at the item-29 emission), so a rename also renames the declarations that
the verifier refinement proofs cite (555 Lean files under lean/ name the crate, by the soundness lead's text count).
In the client emission the name occurs only in comments. The leads recommend that a rename, if still wanted, is done
together with a re-extraction that is happening anyway.

## 46. Batched insertion goes on the list for a later protocol version (owner, 25 November, in the privacy lead's session, relayed)

Owner: "ultimately this is a problem for later, but i wonder, is there a way of batching? so eg proofs are uploaded,
and the pool iteslef batches a bunmvh together", and after the privacy lead's answer: "ok put it on future version
list". Decision: batched insertion of output notes is recorded as entry 1 of FUTURE-VERSION-LIST.md (a new file kept
next to this record). It is not designed and not scheduled, and no pin is affected. The same file lists, as
undecided, sixteen lanes and the wallet-side steps against lane staleness, and the deferred items of this record
(43 second stage, 44).

## 47. The early-proving wallet flow and the first archive stage go into ONE pin move at the next extraction (owner, 25 November, in the landing lead's session)

Earlier the same day the owner had said "yes to early wallet flow" (privacy lead's session, relayed), the second half
of item 28. Question then put by the landing lead: move the wallet pin now for the early-proving flow, or keep the
flow on its branch and make one pin move at the next extraction together with the first stage of the legacy prover
archive (item 43)? Recommendation: one pin move. Owner: "bundle".

Decision: no pin move now. The early-proving flow stays on codex/wallet-early-20261125 and the archive's first stage
on codex/prover-archive-20261125. Both are adopted in one pin move at the next extraction, when the client and
on-chain emissions are measured against the pin.

State of the two at this decision:
- Early proving: one file changed (crates/aspis-wallet/src/session.rs); spend.rs, keeper.rs, ledger.rs and upload.rs
  have the pin's sha256; eight tests pass, five with the real prover; two devnet runs completed (after approval the
  first transaction went out in about 3.4 s against 83 to 91 s in the present flow); the privacy lead has read the
  code and accepts it. Not measured: the emission after the change; the browser build.
- Archive, first stage: 18 files moved byte-identical; the deployable verifier built from that tree is the recorded
  one, byte for byte; Cargo.lock unchanged. Not measured: the emissions.

## 48. Post-quantum note encryption goes on the later-version list (owner, 26 November, privacy lead's session, relayed)

The owner asked the privacy lead's view on a viewing-key proposal; the privacy lead recommended putting hybrid
post-quantum note encryption on the later-version list. Owner: "add it". Entry 8 of FUTURE-VERSION-LIST.md.
Nothing changes in this version.

## 49. Bar for main restated: all theorems proved, and a wallet flow in Solflare that can be filmed (owner, 26 November, privacy lead's session, relayed)

Question put by the privacy lead: "are we nearly ready to pull aspis into main", with a list of what is open.
Owner: "I think we go to main once all theorems are proved, we have a working wallet ux we can film a demo of in
solflare. rust to lean can be done later".

Reading (the leads', not the owner's words): two conditions, both needed. (1) Soundness, privacy and redirect
resistance proved at model level, as on 25 November; the Rust-to-Lean link is not a condition. (2) New as an
explicit condition: a working wallet flow in Solflare good enough to film. The 23 November direction for the demo
stands (flow: connect Solflare, deposit, one private payment to a second wallet, the recipient withdraws, on devnet;
the prover runs in the browser).

State of condition (2) at this decision: not met. What exists: the wallet library with the one-approval session and
the early-proving flow (native, measured on devnet, on its branch); a measurement of the pinned prover compiled for
the browser (about 75 s per proof); a test page for whether Solflare signs a version-1 transaction, result not yet
recorded. What does not exist: the browser page itself, the browser build of the wallet with its storage rules for
the device ledger, and a run of the whole flow inside Solflare.

## 50. Redirect resistance and salt hiding are not conditions for the first release; they are conditions for real funds (owner, 26 November, privacy lead's session, relayed; amends item 49)

Owner: "is redirect resistance so important for the demo release? i feel the math on proivacy and soundness is more
vital and would result in large egg on face if proved wron". The privacy lead recommended taking redirect resistance
and salt hiding off the bar for main and the demo release on three conditions: (1) the claims page states explicitly
that redirect resistance and salt hiding are not established and that the soundness theorem's attacker is not given
honest proofs; (2) both remain conditions for use with real funds; (3) privacy for many spends stays on the bar.
Owner: "agreed."

The bar for main as it now stands: soundness (the campaign theorem), privacy for one spend, privacy for many spends,
and a working wallet flow in Solflare that can be filmed. Later: the Rust-to-Lean link; redirect resistance and salt
hiding, both required before real funds. The 100-bit release target of the security contract is unchanged; this item
changes what must be finished before main, not what is claimed. Kept documents and any README on main carry
condition (1) in plain words; the sentence is in REDIRECT-RESISTANCE-STATUS-20261126.md.
