# RR-KS round 86: canonical nodeC transcript checks

Proved: arbitrary recovered words reconstruct the canonical enriched transcript rows, and an accepted canonical nodeC run yields checks on that transcript or one of two collision events. Open: clean no-hit extraction, the single-pass failure-or-collision bound with separate masses, the ASK/honest-read split, campaign_D4 and its figure. These model theorems advance the D4 campaign theorem obligation; they do not establish it. Item 1 and word alignment are reused from rounds 78 and 79; separate campaign collision bounds are reused from round 85.

The model corresponds to item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statements

`lean/refine/AspisRRKS86Rows.lean:22`:

```lean
theorem canonical_rows (node : Node) (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D (decision node) (canon P))).2.2 = true)
    (p : Parsed) (q : Fin 22 → Fin 262144) (w : Words) :
    reword w (typedRows p q (reached40 D (canon P) H)) =
      (transcriptR33 (pr D) (input (canon P) H).stored H
        (input (canon P) H).statement (enrich w (input (canon P) H)).proof 40).rounds
```

`lean/refine/AspisRRKS86Terminal.lean:18`:

```lean
theorem canonical_nodeC_checks_or_collision (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))) ∨
       Nonempty (AspisChecksR33 (input (canon P) H).statement
        (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
          (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
            (input (canon P) H)).proof 40).rounds))
```

`canonical_rows` is a model reconstruction lemma for arbitrary words, parsed values and query indices. Its acceptance hypothesis supplies canonical row validity; it makes no claim that arbitrary words were recovered from a run. The decoder, node, prover and oracle are arbitrary. `canonical_nodeC_checks_or_collision` applies that reconstruction to the accepted nodeC run and the actual recovered words. Its hypotheses are acceptance and the permitted first-read count budget; the prover and oracle remain arbitrary. Its collision alternatives are separate propositions; no collision mass or extraction probability is bounded by this theorem. Neither theorem is a refinement of emitted code.

Both focused compiles exit 0; the receipts record resources, source hashes, the ordered search path and axiom audits. Existing dependency objects were reused. Landing check exits 0.

Stopped in item 2 after the terminal arm on canonical re-enriched rows: establish the no-hit condition on these rows and use the clean extraction argument, then combine the failure bound with the separate collision masses. The ASK/honest-read split and the campaign figure remain open. Status: target not yet established.
