# RR-KS round 76

Proved: a recorded nodeC table lookup returns the recorded children or the combined collision event, and this holds for every node on an accepted path in the actual commitment cut, unless the nodeC target event occurs. Open: an independently indexed comparison path from the cut, committed-value recovery, the terminal arm, word alignment, failure-or-collision transport, and campaign_D4. This advances the D4 campaign theorem obligation; it does not close cut recovery.

These are model theorems for nodeC corresponding to the 66-byte node layout in the item-29 extraction at 6e52deafce8. The call-graph check at c00a8de6d66 is lexical, not a Lean proof. Fixtures and devnet deployment are outstanding; this emission is not a pin of record. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`AspisRR.RoundKS76.lookup_node_or_collision` (lean/refine/AspisRRKS76Lookup.lean:15):

```lean
theorem lookup_node_or_collision {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (log : BinMerkleRecordedLog.Log) (sub : ∀ e ∈ log, e ∈ v.1)
    (c : Children) (entry : (AspisRR.RoundKS23.node c, H (AspisRR.RoundKS23.node c)) ∈ log) :
    BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
      (H (AspisRR.RoundKS23.node c)) = some c ∨
      BinCombinedMerkleCollision.Coll iv Q v
```

The hypotheses are trace consistency, the first-read budget, inclusion of the selected log in the view, and membership of the recorded node in that log. These are local model facts, not restrictions on adversary submissions or queries. This helper identifies the children returned by lookup or exposes the combined collision event.

`AspisRR.RoundKS76.accepted_cut_exact` (lean/refine/AspisRRKS76Accepted.lean:17):

```lean
theorem accepted_cut_exact (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q k.val pos)),
          AspisRR.RoundKS23.fold path (H (leaf p k.val pos)) H = committedRoot p k.val ∧
          (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
            (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
          ∀ j : Fin (AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).length,
            ∃ c, AspisRR.RoundKS23.node c =
              ((AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j) ∧
            (BinMerkleTable.lookup
              (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
                (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
                  (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
              (H ((AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j)) = some c ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))))
```

The hypotheses are acceptance and the first-read budget; the decoder, prover and oracle are arbitrary. The kind and position bounds select the modeled path. It derives the log consistency and inclusion used by the helper. It does not construct an independent comparison tree or identify a recovered committed value.

The focused compiles and axioms audits are in RR-KS-ROUND76-RECEIPTS.json; dependencies were reused. Next, construct the independent table walk and indexed comparison path, prove its root and recorded inputs, then apply terminal authentication. The terminal arm and the campaign theorem with adversary-only capMax charging remain to be proved.

Landing check exits 0. Status: target not yet established.
