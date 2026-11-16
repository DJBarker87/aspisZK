# Owner decisions, 16 November 2026

Status: target not yet established. Decision record by the one-transaction lead (zk-73). Nothing here is a proof.

The owner answered three questions directly in the lead's session, verbatim: "1 yes 2 a 3 we missed the breakpoint
deadline so it doesnt matter". The questions were put in plain terms just before.

## 1. Redirect resistance: added to the contract as a named property to prove

The security game (ONE-TRANSACTION-GAME.md, sections 1.1-1.2) gives the adversary no honest proofs. So the top
theorems are knowledge soundness without simulation, and they say nothing about an observer who takes an honest
user's withdrawal proof and turns it into one paying another destination. WD's adopted form, PayoutBound (section
1.2a), binds the payout to the statement, not the statement to the honest user's intent.

Decision: redirect resistance, meaning non-malleability or simulation-extractability of observed withdrawal proofs,
is added to the contract as a separate named property.
- It gets its own game, in which the adversary obtains honest proofs from a prover oracle.
- It is new proof work, including a zero-knowledge simulator for the Fiat-Shamir transcript, which privacy route B
  does not provide.
- The 100-bit soundness target is unchanged.
- Until the property is proved, every soundness report states "redirect resistance of observed proofs: not
  established".

Owners: the soundness lead (zk-11) plans the game and the proof. The privacy lead (zk-72) is consulted on the
simulator.

## 2. Joint import of the verifier and Pool emissions: option A

The two emissions cannot be imported into one Lean environment. The pinned Aeneas Lean library's `@[discriminant]`
attribute generates its Discriminant instances anonymously, with global names, and the same short names occur in both
programs (16 collisions; lane X19-PKG, `evidence/aspis-extraction-20261112/x19-pkg/LEAD-REVIEW.md`).

Decision: option A, a one-line change to the Aeneas Lean library, naming each generated instance after its
declaration.
- The emitted Lean stays byte-identical. Only generated instance names change, and instance resolution does not use
  names.
- Gates: the library diff is exactly that line; every module re-elaborates with exit 0; each program's declaration
  inventory equals the unpatched one up to the renamed instances; the axioms audits are unchanged; and a joint-import
  smoke test passes.
- It is built first in a separate library copy, then switched over with the soundness lead's lanes at an agreed
  point, together with the gated external packaging of X19-PKG.

This permits one kernel-checked payment-level theorem across both programs, in place of a composition argued outside
Lean (option B).

## 3. Breakpoint demo

The conference deadline was missed, so the question of the demo's prover version no longer applies.
