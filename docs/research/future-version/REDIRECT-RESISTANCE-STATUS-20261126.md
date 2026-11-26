# Redirect resistance: what can be said today (soundness lead, 26 November 2026)

Redirect resistance means: someone who sees an honest user's spend proof (on chain, or in a failed attempt) cannot turn
it into an accepted proof of a DIFFERENT spend of the same note, for example the same note paid to another
destination. It is a named property of the security contract (ONE-TRANSACTION-GAME.md section 12) and it is
NOT ESTABLISHED. Everything below is about the Lean model of the verifier, not the deployed program.

## (a) Proved, with scope

All compiled at the current (item-29) format with axioms `propext, Classical.choice, Quot.sound` only.

1. `campaign_D4_final` (lean/refine/AspisRRKSC5Final.lean): soundness with extraction against an attacker who makes
   hash reads and submits k proofs, bound (Q + k)/2^100. Scope: this attacker is given NO honest proofs. It says
   nothing about redirect resistance.
2. `RR_end_NK`, `RR_end_NK_work` (lean/refine/AspisRR325End.lean, lane branch aspis/rr-lean-20261116): the attacker
   may also watch n honest prover calls. The probability that the verifier accepts a submission from which NO
   witness can be extracted is at most (Q_H + k + n)/2^100 + choose(n,2)/2^256, averaged over the honest seeds, with
   the read budget as the only premise. Scope: every honest call proves ONE FIXED EMPTY public input, a transcript
   fixture and not a spend; the attacker cannot influence what the honest prover proves. Meaning: at that scope,
   watching honest proofs does not help to forge an unextractable proof. It is not redirect resistance, which is
   about accepted proofs that DO come with honest material.
3. Supporting facts on the way to the real statement, same scope (rounds 326 to 337 of that lane): reuse of an
   honest call's roots is charged to events already in the bound (no new term); the verifier decision's acceptance
   implies a parsed transcript, at every node format (`decision_receiptAligned`, `decision_parserAligned`); at the
   current format the collision event forces a child to be read before its parent
   (`retained_collision_left_order`); the count of read positions that the scanning argument multiplies by is the
   existing total read bound, at a size below 2^-120 per position; the timing argument is reduced to one remaining
   case (`selected_residual_chronological_reduction`), and that case is shown to lie inside one named event: a read,
   by anyone, of an honest leaf's address before the owning call's sampler has started (round 338; the event, the
   interval argument and the prediction kernels compile).
4. The lane's proofs since round 329 are stated for an arbitrary honest sampler with named conditions that hold for
   every public input, so they are meant to carry over to real spends by instantiation; that carry-over is not done.

## (b) Design arguments I stand behind, which are NOT theorems

1. Statement binding. Destination, amount, pool and domain are fields of the public statement, and the statement is
   absorbed into the transcript from which every verifier challenge is derived. A proof replayed under a different
   statement meets different challenges. In the model this is how the verifier is defined; that the deployed
   verifier does the same is Rust-to-Lean and not claimed.
2. Why reused openings should not help. An honest proof opens a bounded set of leaf positions (at most 264 in the
   model's inventory) out of 262,144; a different statement draws 22 fresh query positions; all 22 would have to
   fall inside what was opened: choose(264,22)/choose(262144,22), about 2^-219 per try. This is the number the
   unproved theorems are expected to deliver, per unit of attacker work. It is an expectation, not a result.
3. The same statement proved twice pays the same place, and the Pool's nullifier check blocks a second spend.
   That is the fund-safety layer's statement, not this lane's.
4. Evidence that is not proof: about 340 proof rounds found no attack on the property. The counterexamples they did
   compile were to intermediate proof steps or to the previous node format, and are kept in the records.

## (c) Not established, and what a failure would look like

Not established: the redirect-resistance statement itself (five terminal theorems, none ported to the current
format); the probability bound on the one remaining event under the model's actual law (the CANDIDATE bound is
(n * 262145 * Q + choose(n,2)) / 2^256, where Q is the total read bound: in units of 2^-100 about 2^-118 at one
submission and one honest call, and about 2^-77 at 2^40 hash reads with 2^20 submissions and 2^20 honest calls, so
negligible if proved; the step from the actual event to the salt-prediction test is not proved, and the term is
not admitted into any bound); any statement about REAL honest spends (different notes; public inputs the attacker influences, such as
the anchor and the output-lane snapshot; several proofs of one note, which an outside party can force by moving the
lane during the upload); salt hiding (parked; no figure); the deployed program.

A failure, concretely: an observer takes an honest user's published spend proof, or the proof of an attempt that
went stale, and gets the verifier to accept a proof for another statement with the same nullifier, for instance the
same note with the attacker's destination, before or instead of the user's own. That is theft of the note being
spent, by anyone watching the chain. A salt-hiding failure would let an observer test guesses about hidden leaf
contents from what the proof opens. Neither is known to be possible; neither is proved impossible.

Words for a claims page: "Redirect resistance of observed proofs and hiding of leaf salts are not established. The
soundness theorem's attacker is not given honest proofs. Both are conditions for use with real funds."
