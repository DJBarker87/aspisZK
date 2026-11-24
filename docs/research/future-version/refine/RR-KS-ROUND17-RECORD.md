# RR-KS round 17: collision-mass transport, partial

Proved: the prefix read budget and the shared collision-mass bound generalize to an arbitrary decision. Open: the single-pass extraction and collision-event transport, the nodeC verifier-read budget, the D4 campaign theorem and its requested figures, and the client merged-level body. This advances the D4 campaign theorem contract obligation; it does not establish it.

These are model theorems. The reference is client union extraction 6e52deafce8 of source c88da9f6fbd, not a pin of record; fixtures and devnet deployment remain owed. The call-graph check c00a8de6d66 is lexical, not a Lean proof. The measured public lengths are 1520 and 1524. The real program and any bit figure are out of scope.

The decision, decoder and adversary are arbitrary. The only hypothesis is `hbudget`, a bound on the entire campaign log's read count, including verifier reads. It bounds query counts, not query contents or submissions. The results do not establish the needed budget in the attacker's count, nor that an extraction failure implies the collision event. No transport from the old node address to nodeC is claimed by these lemmas.

`AspisRRKS17Collision.lean:17`:

```lean
theorem pre_budget (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State, (eval H (camp D d A k [] [])).1.length ≤ N)
    (i : Nat) (hi : i < k) :
    ∀ H : Bytes → State, (eval H (pre D d A i [] [])).1.length ≤ N
```

`hi` selects a submission in the campaign. The prefix prover's reads are bounded by the whole log.

`AspisRRKS17Collision.lean:27`:

```lean
theorem camp_collision_mass (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State, (eval H (camp D d A k [] [])).1.length ≤ N) :
    lazyMean (camp D d A k [] []) emptyTable
      (fun v => indicator
        (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N+1111) v)) ≤
      BinCombinedMerkleCollision.kappa (N+1111)
```

This bounds the existing collision event once over the shared campaign log, for any decision; it is not an extraction theorem. Focused X20 compilation and axiom output are in `RR-KS-ROUND17-RECEIPTS.json`; unchanged dependencies were reused. The next step is to port the single-pass extraction and event inclusion to nodeC, then prove the verifier-read budget and compose the campaign theorem. The client body was not reached. Landing check exits 0.

Status: target not yet established.
