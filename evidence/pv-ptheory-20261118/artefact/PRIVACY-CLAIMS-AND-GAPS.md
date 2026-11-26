# Aspis privacy: what is proved

26 November 2026. This page describes the privacy results for the one-transaction version of Aspis at the pinned source revision c88da9f6fbd. The theorems are about a Lean model of the prover; connecting that model to the Rust prover line by line is later work and is described in section 4.

## 1. The statement

A spend publishes a proof and a small amount of bookkeeping. The privacy question is whether those published bytes tell an observer anything about the note being spent, the amounts, or the owner's keys, beyond what the public statement already says.

The theorem answers it by simulation. There is a procedure that is given only the public statement and produces output of the same form as a real spend. An observer who makes Q1 hash queries before the spend is published and Q2 afterwards can tell the real output from the simulated one with advantage at most

    Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 56/2^190 + 8·epsChk

The first two terms are the observer's chance of guessing a hidden value by hashing. The next two are the chances that the prover's challenges land on a degenerate point and that two unrelated hash inputs collide. The fifth is the chance that two of the wallet's eight per-attempt keys coincide. The last term, epsChk, is the probability that a valid spend fails one of the prover's own arithmetic self-checks. Under the validity and allocation conditions of section 3 it is zero (`compose_finalW_self_check_zero_witness`); that is a separate theorem about the same model, and the final statement still carries the term by name.

With epsChk at zero the bound is about 2^-108 for an observer who makes no hash queries, and it stays below (Q1 + Q2 + 1)/2^100 for every Q1 and Q2. The setting is the random-oracle model, and the observer sees everything the spend publishes.

The statement is for one spend. Section 4 says where the last step of its proof stands and what has been done for many spends.

## 2. What is machine-checked

All of the following compile from the sources on this branch in the unified build of 26 November (`artefact/build/unified/RESULT.md`), in Lean 4.36.0-rc2, and depend on Lean's three standard axioms only, except the code-attached results, which also name the standard-library functions they take as given.

| Result | What it says | Theorem |
|---|---|---|
| Real against simulated output | The real spend's output is within a stated distance of a law that depends on the public statement only, for any test the observer applies | `compose_finalW` |
| The bound on the privacy game | The bound of section 1 on the model's own probability space, given the hit bound discussed in section 4, with the arithmetic of its constants | `privacy_final62`, `privacy_final62_distinct`, `wallet_numeric_charged67` |
| Self-check term | For a valid witness the prover's arithmetic self-checks never reject | `compose_finalW_self_check_zero_witness` |
| Degenerate challenges | The chance of stopping at a degenerate challenge is at most about 2^-112 per attempt and does not depend on the witness | `total_numeric46` |
| The prover's exits | The model has nine refusals, twenty terminal errors and one publishing exit, and its thirty kinds of hash input are pairwise distinct at their actual lengths | `class_count21`, `different_kinds35` |
| What is published | The publication and all 1,437 entries an observer can recompute from it are explicit functions of the successful attempt's own values | `replayLogX_member` |
| The real fields | The arithmetic is instantiated at the four fields the Rust code uses | `instW` |
| From the Rust client | For the Lean translation of the client's entry point on a compiled payment: the build equations hold, the sum check passes, and no checked failure site fires | `entry_sumcheck_corollary38`, `checks_never_fire38`, `bind_entry32`, `hpre_join39`, `validCov_join49_literal`, `composeFinalV_degree42` |
| Guard conditions | The prover's two cheap guards are statements about the rank of explicit matrices | `chart_rank`, `searchColumns_rank_eq`, `lane_accept_iff_rank_eq` |

The build compiles 1,989 privacy-only modules together with the soundness and fund-safety sources, one source per module, and re-derives 34 privacy headline statements with their axiom lists.

## 3. What the statement assumes

| Assumption | Kind |
|---|---|
| The hash functions behave as a random oracle | model |
| The wallet's eight per-attempt keys are independent of the witness and of one another, and each unpublished key has at least 190 bits of min-entropy | wallet key generation |
| The private input is the successful compilation of the payment together with a witness for it | definition of an honest spend |
| The witness is valid: nodes distinct, helper columns balanced, material of the stated degree, padding as specified | validity of the spend; these are the conditions under which epsChk is zero |
| The public input has length divisible by four and a first byte of 0 or 1 | input validity |
| The model's public record is the record the code issues | link to the issuing code |
| Memory allocation does not fail | excluded from the model by name |
| A 64-bit platform, and the adopted behaviour of the standard-library functions the translated client calls | platform and library, stated as explicit hypotheses and never as axioms |

## 4. What is still to do

**The hit bound for the real call.** The bound of section 1 is proved from one remaining hypothesis about the real prover, that an observer's hash queries rarely land on a value the prover kept hidden. That hypothesis has been reduced to three constructions. The first is proved. For the second, the two compared runs are now proved to agree at every one of the 115 positions of the published transcript, including after rejected attempts; what remains is to assemble that into equality of the simulator's output, and then to prove the third construction, which depends on it. This work is on a development branch and is not part of this artefact, so the statement of section 1 should be read as conditional on it.

**Many spends.** A wallet makes many spends, and an observer may choose which ones to provoke. The general step from one spend to many is proved: if one honest spend can be replaced by a simulated one in the middle of an arbitrary interaction, then n spends are private with a loss equal to the sum of the n individual losses plus two terms for hash values reused across spends. Showing that the Aspis prover meets that one-spend condition, with earlier spends having left state behind, is in progress. An observed honest spend counts as one unit of the observer's work.

**Model and code.** The model's attempt is not yet proved equal to the Rust prover's attempt. The code-attached results of section 2 establish several of the model's premises from the translated client, and the remaining link is part of the Rust-to-Lean work that follows this release.

**A full example.** The only complete instantiation of every premise at once is a degenerate one. A satisfying example built from a real payment record depends on the link above.

## 5. Outside the theorem

The theorem covers the proof and what is published with it. Each output note is also delivered to its recipient as a ciphertext in the same transaction, encrypted with X25519 and ChaCha20-Poly1305, and its secrecy rests on that scheme. Timing, local error output, the wallet's nonce folder and other transactions the wallet sends are measured side channels and are not part of the model.

## 6. Corrections on record

Earlier statements of the bound omitted the 56/2^190 term for the wallet's real key law; it has been included since 25 November. A form of the bound published on 24 November, `(Q1 + Q2 + 1,256)/2^158 + 2^-108 + 8·epsChk + 2^-200`, is superseded by the one above; the change is in the proof and its reporting. Five modelling errors were found and repaired on 23 and 24 November: a fixed dependent row, a nonce treated as secret, prover inputs that were not linked, an abstract field in place of the real ones, and a validity condition that was false at degenerate challenges. Several proof routes were refuted along the way and their counterexamples are kept, among them `common_inventory_impossible66` in this build. Until 25 November all statements described the previous Merkle node layout; they were recompiled at the current one with no headline statement changed.

## Where this comes from

Sources: this branch, `lean/` and `evidence/`, selected by `artefact/selection/SELECTION.tsv`. Build and audit record: `artefact/build/unified/RESULT.md`. Expected headline statements: `evidence/unify-20261125/HEADLINES-AFTER.tsv`, `HEADLINES-AFTER-cert.tsv` and `evidence/epschk66-20261126/AUDIT-66.tsv`. The previous revision of this page, with branch and commit references for each item, is in this file's history.
