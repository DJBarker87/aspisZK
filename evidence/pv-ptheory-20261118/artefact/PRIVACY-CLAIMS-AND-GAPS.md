# Aspis privacy: what is proved

26 November 2026, last revised 3 December 2026. This page describes the privacy results for the one-transaction version of Aspis at the pinned source revision 141b8f6681f. Sections 1 to 3 are about one payment, and section 4 is about many. The theorems are about a Lean model of the prover, and section 5 describes the work that connects the model to the Rust prover.

## 1. The statement

A spend publishes a proof and a small amount of bookkeeping. The privacy question is whether those published bytes tell an observer anything about the note being spent, the amounts, or the owner's keys, beyond what the public statement already says.

The theorem answers it by simulation. Lean constructs a simulation that produces output of the same form as a real spend. The simulation is computed from the spend's public statement and the wallet's own bookkeeping (which attempts it has already used, and the hash answers seen so far), and from nothing about the note, the amounts, the recipient or the keys. An observer who makes Q1 hash queries before the spend is published and Q2 afterwards can tell the real output from the simulated output with advantage at most

    Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 56/2^190

The first two terms are the observer's chance of guessing a hidden value by hashing. The next two are the chances that the prover's challenges land on a degenerate point and that two unrelated hash inputs collide. The last is the chance that two of the wallet's eight per-attempt keys coincide.

The bound is about 2^-108 for an observer who makes no hash queries and at most (Q1 + Q2 + 1)/2^100 for every Q1 and Q2 (`privacy_one_spend_eps_100`). The setting is the random-oracle model, and the observer sees everything the spend publishes.

The statement is for one spend and is the theorem `privacy_one_spend_final_eps`. Its conditions have been checked in Lean against a real payment of the pinned prover (`privacy_one_spend_inhabited`, `real_payment_privacy`, `real_payment_privacy_100`), as section 5 describes. Section 3 lists what the theorem assumes.

## 2. What is machine-checked

All of the following compile from the sources on this branch in the unified build (`artefact/build/unified/RESULT.md`), in Lean 4.36.0-rc2. The build was first run on 26 November; the check against a real payment was added to it on 30 November and the simulation results on 1 December, and the build record lists each addition with its date. All of them depend on Lean's three standard axioms only, except the code-attached results, which also name the standard-library functions they take as given.

| Result | What it says | Theorem |
|---|---|---|
| Real against comparison output | The real spend's output is within a stated distance of the comparison law, for any test the observer applies | `compose_finalW` |
| The comparison law is a simulation | The comparison law of the one-spend theorem equals a simulation computed from the public view alone: the public input, the payment variant and the wallet's local state (nonce availability, store, history) | `V1Close.baseline_public` |
| Simulator and two-spend forms | The bound of section 1 against that simulation; two spends with the same public view are indistinguishable with advantage at most twice the bound, so at most 2(Q1 + Q2 + 1)/2^100 | `V1Close.privacy_one_spend_simulated`, `V1Close.privacy_one_spend_two_witness`, `V1Close.privacy_one_spend_two_witness_100` |
| The real payment against the simulation | The bound for the real payment of section 5, for its full publication, against the simulation on its public view | `V1Close.PinnedPayment.real_payment_full_simulated` |
| The one-spend theorem | The bound of section 1 for the model of the real prover call, under the assumptions of section 3, and its arithmetic consequence | `privacy_one_spend_final_eps`, `privacy_one_spend_eps_100` |
| The theorem at a real payment | Every condition of the theorem holds for the data of a real payment of the pinned prover, so the theorem applies to that payment as the model describes it | `privacy_one_spend_inhabited`, `real_payment_privacy`, `real_payment_privacy_100` |
| The same theorem with the self-check term kept as a symbol | The form from which the one above is derived | `privacy_native_wallet69_charged`, `privacy_native_final69_distinct` |
| Its three constructions | An observer's hash queries rarely land on a value the prover kept hidden: the hidden values are covered, they are stable between the two compared runs, and the comparison output is the same at both | `cover_distinct69`, `stableGood69`, `native_cellOutputGood70`, assembled in `interface69` |
| The bound on the privacy game | The same bound on the model's own probability space, from which the one-spend theorem is derived, with the arithmetic of its constants | `privacy_final62`, `privacy_final62_distinct`, `wallet_numeric_charged67` |
| Self-check term | The prover's arithmetic self-checks never reject a witness that satisfies its constraints at every non-degenerate challenge; at a degenerate challenge the attempt is abandoned before those checks, which the bound's third term already counts | `checked_cut_mass_zero`, used in `privacy_one_spend_final_eps` |
| Degenerate challenges | The chance of stopping at a degenerate challenge is at most about 2^-112 per attempt, and the same bound holds for every witness | `total_numeric46` |
| The prover's exits | The model has nine refusals, twenty terminal errors and one publishing exit, and its thirty kinds of hash input are pairwise distinct at their actual lengths | `class_count21`, `different_kinds35` |
| What is published | The publication and all 1,437 entries an observer can recompute from it are explicit functions of the successful attempt's own values | `replayLogX_member` |
| The real fields | The arithmetic is instantiated at the four fields the Rust code uses | `instW` |
| From the Rust client | For the Lean translation of the client's entry point on a compiled payment: the build equations hold, the sum check passes, and no checked failure site fires | `entry_sumcheck_corollary38`, `checks_never_fire38`, `bind_entry32`, `hpre_join39`, `validCov_join49_literal`, `composeFinalV_degree42` |
| Guard conditions | The prover's two cheap guards are statements about the rank of explicit matrices | `chart_rank`, `searchColumns_rank_eq`, `lane_accept_iff_rank_eq` |

The build compiles the privacy modules together with the soundness and fund-safety sources, one source per module, and re-derives the privacy headline statements with their axiom lists.

## 3. What the statement assumes

| Assumption | Kind |
|---|---|
| The hash functions behave as a random oracle | model |
| The wallet's randomness for a spend is 264 independent values, independent of the witness and of the hash function: for each of the eight attempts one key with at least 190 bits of min-entropy and thirty-two uniform 256-bit values (sixteen roots and sixteen salt seeds in the model's coin record) | wallet key and entropy generation |
| The private input is the successful compilation of the payment together with a witness for it | definition of an honest spend |
| The witness is valid: nodes distinct, helper columns balanced, material of the stated degree, its constraints satisfied at every non-degenerate challenge, padding as specified | validity of the spend; proved for the real payment of section 5 |
| The public input has length divisible by four and a first byte of 0 or 1 | input validity |
| The model's public record is the record the code issues | link to the issuing code |
| Memory allocation does not fail | excluded from the model by name |
| A 64-bit platform, and the adopted behaviour of the standard-library functions the translated client calls | platform and library, stated as explicit hypotheses and never as axioms |

## 4. Many payments

A wallet makes many payments, and an observer may choose which ones to provoke. The theorem `ManySpend.MfFix.privacy_many_payments` covers this. It takes a list of honest payments with their secrets, fixed before the attack begins, in which no two payments have the same public data. The list may have any finite length. The attacker sees the proof of one payment and then decides which payment on the list is proved next, and it may ask for another proof of the same payment. It may also compute hashes, submit proofs to the verifier, and have proofs made for payments of its own. Lean constructs a simulation that receives the public data of the honest payments and no secrets. If the attacker makes q hash queries, submits k proofs, sees n honest proofs, with n between 1 and 2^20, and asks for p proofs of its own payments, then it distinguishes the prover from the simulation with advantage at most

    (q + k + n + p) / 2^100

The bound holds for a wallet that has used at most 2^80 keys before the attack. A second form, `privacy_many_payments_unbounded`, has no such limit and adds the term 96·n·s/2^190, where s is the number of keys already used.

The prover checks its own work before it publishes a proof. In the theorem above the last of these checks evaluates the whole constraint system again, which takes most of the proving time. The prover in use replaces that check by a short test of two challenges, after its other checks have passed. `ManySpend.Quick.privacy_many_payments_quick_real` proves the same bound for the model of that prover, because its other checks already imply the result of the long one. Lean applies this theorem to two concrete payments with a relayer's fee, a withdrawal and a transfer (`ManySpend.QuickSat.privacy_two_exhibited_payments_quick_real`), so its conditions can be met.

The assumptions are those of section 3, with a few more documented functions of Rust's standard library. The wallet draws new random values for every attempt of every payment. The attacker's own proofs are made by the model with the long check, whichever of the two it is watching.

The theorem covers payments whose contents are fixed before the attack. Public data of a payment, such as the amount and recipient of a withdrawal, the fee and the time, are visible to everyone and are given to the simulation as well.

## 5. The model, the code and a real payment

**Model and code.** The Rust prover has been translated into Lean. The way it draws its random numbers, the number of random masks it uses, its sumcheck and its checks on its own work have been proved to match the model. The theorem that joins all stages of one payment attempt is in progress, and the code-attached results of section 2 supply several of its premises. Until it is proved, the privacy theorems are statements about the model.

**A real payment.** Every condition of the theorem has been checked in Lean for one real payment, which was made on devnet through the relayer and includes the relayer's fee. Its public input, its witness and the prover's 57,607-byte output are recorded by checksum. The publication step repacks that output into the 55,815-byte proof that the chain accepts. The check covers all 1,024 rows of the payment's trace and every hash computation inside it, and concludes with the bound for that payment. It takes three things as given: that the machine has 64-bit words, and that two functions of Rust's standard library which the prover calls, one counting trailing zero bits and one testing whether a number lies in a range, behave as documented (`PlatformWord64`, `StdU16TrailingZerosAdopted16Nov`, `StdRangeInclusiveContains`). Two limits apply. The payment's data was exported from the Rust prover and is tied to it by checksum, not by a proof that the prover computes it; and the facts are checked on a Lean value holding that data. Closing the first is part of the link between model and code described above.

## 6. Outside the theorem

A relayer submits the transactions of a payment and pays their fees, and it is repaid from inside the payment. The fee and the account it is paid to are part of the payment's public statement. The user's own Solana account therefore does not appear on the payment. The relayer sees when a payment is made and the network address it comes from.

The theorem covers the proof and what is published with it. Each output note is also delivered to its recipient as a ciphertext in the same transaction, encrypted with X25519 and ChaCha20-Poly1305, and its secrecy rests on that scheme. Timing, local error output, the wallet's nonce folder and other transactions the wallet sends are measured side channels and are not part of the model.

## 7. Corrections on record

3 December. Two supporting statements about the Rust client, `I3.checks_never_fire38` and `I3.entry_sumcheck_corollary38`, changed form when the prover's sumcheck was rewritten to run in linear time, because they describe its loop. They now speak of every table that the new code builds. The companion theorems `I3.checks_never_fire38_exists` and `I3.entry_sumcheck_corollary38_exists` prove that the table is always built, under the same conditions. The published one-payment theorems did not change.

Resolved, 1 December. The statement that the 30 November review found missing is now proved. `V1Close.baseline_public` shows that the comparison law of the one-spend theorem equals a simulation computed from the public view alone, with the protocol's guard and publication functions fixed. The simulator form, the two-spend form and its 100-bit corollary follow, and the real payment's check has been redone against the simulation for the full publication. The two constructions from the review, a guard and a publication function that encode a secret, are rejected by the new statements, because such a function differs between two spends with the same public view (compiled as controls). The bound of section 1 is therefore a simulation statement.

Correction, 30 November (review of the published statements). Earlier versions of this page and of the README said that the theorem compares a real spend with a simulator that is given only the public statement. The theorem `privacy_one_spend_final_eps` does not state that. Its comparison law `baselineInput62` takes the whole record of the call, and the theorem is quantified over arbitrary guard functions and an arbitrary publication function, which appear on both sides of the comparison; a guard or publication function that encoded a secret would satisfy every hypothesis (compiled as `headline_accepts_secret_guard` and `headline_accepts_leak` in the review). In the Aspis instance the guards are fixed functions of public challenges, the publication function is fixed, and the comparison law's sampler has no secret input, so no leak is shown; what is not yet proved is that the comparison law, including its bookkeeping of which hash inputs an attempt uses, is the same for any two spends with the same public statement. Until that is compiled the bound of section 1 is a bound against the comparison law and is not yet a simulation statement. The closing theorems, for the instance with its protocol functions fixed, are in progress: the comparison law as a function of the public view, and the indistinguishability of two spends with the same public statement. The same review corrected four wordings: the theorem covers the model of the prover's call, with the real payment entering as exported data; the wallet assumption is a product law on all 264 random values of a spend and not only on the eight keys; the degenerate-challenge bound is the same for every witness, which is weaker than independence of the witness; and the bound is on distinguishing advantage. The change is in reporting; no theorem was withdrawn.


Correction, 28 November. The simplified theorem `privacy_one_spend_final` replaced ε by zero using `compose_finalW_self_check_zero_witness`, whose conditions include an arithmetic identity required for every value of the prover's challenges. Checked in Lean against a real payment of the pinned code, that identity is incompatible, at a degenerate value of one challenge, with the adopted behaviour of a standard-library function the prover calls (`material_cube_incompatible_with_trailing`). The simplified theorem is correct as stated, but its hypotheses do not hold for that payment, so the bound with ε is the one that applies. The self-checks are expected to reject only at degenerate challenges; restricting the condition to the other challenges and bounding ε at the degenerate ones is the next step.

Resolved, 30 November. The condition has been restated to hold at non-degenerate challenges only, where it is true of the real payment; the self-checks are then proved never to reject, because at a degenerate challenge the attempt is abandoned before they run and that case is already counted in the bound. `privacy_one_spend_final_eps` is the theorem in this form, and it has been checked against the real payment.
Earlier statements of the bound omitted the 56/2^190 term for the wallet's real key law; it has been included since 25 November. A form of the bound published on 24 November, `(Q1 + Q2 + 1,256)/2^158 + 2^-108 + 8·epsChk + 2^-200`, is superseded by the one above; the change is in the proof and its reporting. The term 8·epsChk, the probability that a valid spend fails the prover's own arithmetic self-checks, was carried as a symbol until 26 November and is now proved to be zero. Five modelling errors were found and repaired on 23 and 24 November: a fixed dependent row, a nonce treated as secret, prover inputs that were not linked, an abstract field in place of the real ones, and a validity condition that was false at degenerate challenges. Several proof routes were refuted along the way and their counterexamples are kept, among them `common_inventory_impossible66` in this build. Until 26 November the bound was conditional on a hypothesis about the real prover call; that hypothesis is now proved. Until 25 November all statements described the previous Merkle node layout; they were recompiled at the current one with no headline statement changed.

## Where this comes from

Sources: this branch, `lean/` and `evidence/`, selected by `artefact/selection/SELECTION.tsv`. Build and audit record: `artefact/build/unified/RESULT.md`. Expected headline statements: `evidence/unify-20261125/HEADLINES-AFTER.tsv`, `HEADLINES-AFTER-cert.tsv` and `evidence/epschk66-20261126/AUDIT-66.tsv`. The previous revision of this page, with branch and commit references for each item, is in this file's history.
