# Redirect resistance: the game, the property and the proof plan (draft for review; nothing proved)

Status: planning record. Redirect resistance of observed proofs: not established. Target not yet established.
Owner decision (16 November 2026, OWNER-DECISIONS-20261116.md section 1): redirect resistance is a separate named
property in the contract. The 100-bit target is unchanged. zk-11 plans the game and the proof; zk-72 is consulted on
the simulator. No lane starts until zk-73 and zk-72 have reviewed this text.

## 1. What the existing game does not cover

The one-transaction game (ONE-TRANSACTION-GAME.md 1.2) gives the adversary a digest oracle and nothing else. Its top
theorems are knowledge soundness without simulation. An observer of an honest withdrawal proof (from the mempool, a
failed transaction, or an earlier attempt) is outside that game. The attack to exclude: take an honest user's
accepted proof for statement x, whose public part fixes pool, deployment domain, destination and amount (R-BIND), and
produce an accepted proof for some x* ≠ x, for example the same spend paying another destination, without knowing a
witness for x*.

## 2. The game RR (statement; not compiled)

Oracles, on ONE shared lazily sampled table T (the digest oracle of the soundness game; answers are never overwritten):
- Hash(a): the table's answer at a, sampled uniformly at a fresh a.
- Prove(x, w): if R(x, w) fails, return ⊥. Otherwise run the honest Aspis prover for (x, w) with digest calls
  answered from T, and return everything a network observer sees: the proof bytes, plus any visible retry or abort.
  The adversary chooses (x, w) adaptively. Supplying the witness only strengthens the adversary: knowing w for x_j
  lets it legitimately prove any x* that w satisfies, and then extraction succeeds, so that is not a win. This is the
  standard "weak simulation-extractability" oracle.
Output: (x*, π*).
Win event WinRR: the model verifier accepts (x*, π*) under T, x* ∉ {x_1, …, x_{Q_P}} (the Prove queries), and the
extractor Ext, applied to the adversary's digest log together with the Prove oracle's digest entries, fails to
output w* with R(x*, w*).
Ext is the extractor of the soundness theorem (the same Ext, run on the combined log); no new extractor is defined.

Property (RR-weak): Pr[WinRR] ≤ εRR(Q_H, Q_P), with the 100-bit target applied to εRR under the security contract's
metric.

### Scope decisions stated with the property
- Weak (new statement), not strong (new proof of an already-proved statement). A redirect is always a new statement,
  because destination, amount, pool and deployment domain are public statement fields since R-BIND. A different proof
  of the same x pays the same destination and amount, and the nullifier stops double spending, so strong
  simulation-extractability is not claimed and not needed for redirect resistance. That scope is recorded here, not
  hidden.
- Prove queries are counted separately as Q_P, never folded into an "attempt" unit. In the bound, every digest call
  an honest proof makes counts against the same table, so the soundness term is evaluated at Q_H + Q_P·c_P, where c_P
  is the honest prover's maximum digest calls per proof (to be measured from the source and proved, not estimated).
- Statements x_j are adaptive and may repeat; several Prove calls on one x are allowed.
- Multi-target: one forgery output. Campaign accounting follows the soundness contract's open owner decision (D4/S3)
  and is not decided here.

## 3. Bound shape (target form; every term must be derived, none assumed)

εRR ≤ εKS(Q_H + Q_P·(c_P + c_S)) + Σ_{j≤Q_P} εSim_j + εProg(Q_H, Q_P)

- εKS(Q): the landed Rust-level knowledge-soundness bound, bound40P at Q, with its hypotheses (hsem, the library
  contracts, the SHA-256 random-oracle row).
- εSim_j: zk-72's per-call simulation distance for call j, stated on an ARBITRARY reachable prior table, not a fresh
  oracle (see section 5, item S1).
- εProg: the programmed-point terms: conflicts when a programmed address was already set, plus the probability that
  the forged proof's accepted transcript depends on a programmed point in a way the extractor cannot read (section 4,
  lemma L2).
Whether the sum stays below the 100-bit target at the contract's Q is a calculation to do after the terms exist. No
headroom is claimed now.

## 4. Proof plan

H0: the real game. H1…H_{Q_P}: replace Prove call j by zk-72's simulator S(x_j), one call at a time, on the shared
table (hybrid, per-call distance εSim_j). S programs only fresh commitment-label and salted-leaf addresses and
programs no challenge point (SIMULATOR.md, "No challenge is programmed at a fixed point"). After the last hybrid, A
together with S is one witness-free algorithm on one table in which some addresses carry programmed answers.

- L1 (challenge freshness for x*). Every Fiat-Shamir challenge address in x*'s transcript has the absorbed corrected
  public statement as a prefix (R-BIND), so it differs from every address S touched while proving x_j ≠ x*. The
  challenges of x* are therefore uniform table answers, as in the soundness game. To prove: from the transcript
  layout (P0-DIG's readers) and the R-BIND public absorption.
- L2 (programmed commitments do not help). The forger may reuse a commitment root or an opened leaf that S
  programmed. S records the leaf values it binds, and a programmed answer is set once and never changed. So the
  soundness extractor, run on the combined log including S's records, reads committed values exactly as for an
  honest commitment, except on a charged conflict or collision event. To prove: the extractor's read-back lemma
  (DigFact_queryIdentity and R-COLL's AspisCollisionConsistency) holds when the log contains programmed entries
  recorded by S.
- L3 (reduction). With L1 and L2, a WinRR forger yields a soundness-game adversary with Q_H + Q_P·(c_P + c_S)
  queries whose accepted output defeats Ext. Apply rust_failure_bound_oca_six (once hsem is closed).
- L4 (composition). Sum the hybrids. All failure events are charged; none is excluded by assumption.
Existing literature proves results of this kind for BCS/Micali-style hash-based arguments with hiding (salted)
commitments. This plan does NOT rely on any such external theorem. Whether Aspis meets the hypotheses those papers
need is not checked here. If a lane uses one, it must state the exact hypotheses and check each against the source.

## 5. What the game needs from the simulator beyond a per-call statement (for zk-72)

S1. Per-call simulation on an ARBITRARY reachable prior table T (adversarially influenced entries, earlier simulated
    calls), with the conflict event charged as a function of |T|. A theorem stated only on a fresh oracle does not
    compose.
S2. The exact list of addresses S programs in one call, with their shape (commitment labels, salted leaves, seed or
    expansion derivations), and the law of each programmed answer.
S3. That S makes no challenge-point assignment other than a uniform fresh sample (already stated; needed as a lemma).
S4. S's digest-call count c_S per call, and the visible retry/abort behaviour of the honest prover that S must
    reproduce. Retries are part of the observable output of Prove.
S5. The per-call statement quantified over all valid (x, w), with S given only x.
(a) multi-call composition and (b) simulation-extractability are soundness-side obligations. They are owned here and
are not privacy figures; privacy records stay per proof (owner rule).

## 6. Order of work (no lane before review)

1. Review of this statement by zk-73 and zk-72.
2. A model-level Lean statement of RR-weak and the hybrid skeleton, with S as a parameter satisfying S1-S5.
3. L1 from the transcript layout (focused).
4. L2 from the landed extractor read-back lemmas, generalised to logs with recorded programmed entries.
5. L3, after hsem lands (the Rust-level bound then depends only on the library contracts and trust rows).
6. Instantiate S with zk-72's simulator when its open obligations close (PublicChartConstruction, PublicNormalForm,
   PublicScheduleLaw, and the remaining limbs).
Until all of that is done: "redirect resistance of observed proofs: not established".
