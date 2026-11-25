# RR-KSH round 2: recovery at row 31

Proved conditional row-31 recovery and recovery persistence between ordered cuts of a consistent oracle run. The ordering hypothesis remains open; arbitrary sub-table recovery stability remains open. This model work advances the D4 campaign theorem contract obligation and does not establish it.

`lean/refine/AspisRRKSH2Recovery.lean:20` states:

```lean
theorem recovery_later_cut {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Bytes)
    (order : Before v.1 early late) (tag : BinMerkle32Path.Byte) (width : Nat)
    (slots : List (Fin 2)) (root : State) (data : BinMerkleLeafRecovery.LeafData)
    (found : AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 early)
      tag width slots root = some data) :
    AspisRR.RoundKS95.recoverFromTable node (tableBefore emptyTable v.1 late)
      tag width slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v
```

This model theorem states recovery persists or the recorded combined collision event occurs. Its hypotheses are oracle-log consistency, the permitted read budget, first-read order and successful earlier recovery. It handles ordered cuts, rather than arbitrary sub-tables. Round 113 proves table inclusion for those cuts. The proof reuses rounds 97 and 99; it does not prove the requested general arbitrary-subtable formulation.

`AspisRR.RoundKSH2.recovery_at_31` states:

```lean
theorem recovery_at_31 (order : AspisRR.RoundKS114.CommitBeforeQuery) :
    AspisRR.RoundKSW1.RecoveryAt31
```

This model theorem is CONDITIONAL on `CommitBeforeQuery`, the exact round 114 universally quantified accepted-run ordering statement. The read-order lane must discharge it. The conclusion is the exact `RecoveryAt31` definition from `AspisRRKSW1Alignment.lean` at revision 88f6a6f60bb0bedbcbf4401c239ada909ee76502. The module is an explicit source dependency on lane RR-KSW, to be joined by the lead. The conclusion has the original acceptance and read-budget premises and gives a row-31 first frame with the bad-hit, combined-collision, or recovery alternatives; it contains no prior-read alternative. The proof combines round 112 commitment recovery, ordered-cut stability, and the actual-frame identity. No additional adversary restriction or charge is introduced. It is not a source refinement or campaign bound.

The focused X20 compile and axiom audits are in `RR-KSH-ROUND2-RECEIPTS.json`; existing dependency objects were reused, including the exact RR-KSW module. Landing check exits 0.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. Measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

Stopped after conditional row-31 recovery. The general arbitrary-subtable stability statement and the accepted-run first-read ordering remain open; the remaining selected-word, single-pass, and D4 campaign obligations are assigned to their respective lanes. Status: target not yet established.
