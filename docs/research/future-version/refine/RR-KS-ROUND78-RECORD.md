# RR-KS round 78: nodeC cut-word checks

Proved: selected values recovered from the actual nodeC commitment cuts transport through the R33 arithmetic checks. An accepted parameterised model run with a first-read budget satisfies those checks on the cut-derived words, or the nodeC target-hit event or the combined Merkle collision event occurs. Open: alignment of these nodeC cut words with the run-word builder, the terminal failure-or-collision mass theorem, and campaign_D4 with the Q/Z read split. This advances the D4 campaign theorem obligation; it does not establish it.

These are model theorems, not source-to-model refinements. The node layout corresponds to item-29 emission 6e52deafce8; the call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`checks_of_selected` is a deterministic transport helper. Its hypotheses are acceptance, parser and query results, and agreement of each selected packed value with the supplied maps; the agreement is an intermediate interface, not an adversary restriction. `accepted_cut_checks` discharges that interface using round 77 and retains only acceptance and the allowed first-read budget. Its collision alternatives have not been assigned masses here. It does not establish equality with the existing run-word builder, which uses the earlier node-address recovery. No restriction on submitted proofs or queries is introduced.

Both focused compiles exit 0; receipts include their hashes and axiom audits. Dependencies are reused from X20. Landing check exits 0.

## Statements

### checks_of_selected

`lean/refine/AspisRRKS78Checks.lean:23`

```lean
theorem checks_of_selected (H : Bytes → State) (stored : Bytes)
    (tr : ErasedPrefix) (m : ErasedMessage) (p : Parsed)
    (q : Fin 22 → Fin 262144) (node : Node)
    (parsed : parseReachedS stored tr = some p)
    (query : queries (take33 tr) = some q)
    (accepted : (eval H (decision node stored tr m)).2 = true)
    (map0 map1 map2 : Nat → Option Bytes)
    (selectedWords : ∀ k : Fin 3, ∀ pos, pos < 22 →
      packed p q k.val (index q k.val pos) =
        (if k.val = 0 then map0 else if k.val = 1 then map1 else map2) (index q k.val pos)) :
    Nonempty (AspisChecksR33 tr.statement
      (reword (CanonicalCutEnrichedTranscript.wordsFromMaps
        (fun n => map0 n.val) (fun n => map1 n.val) (fun n => map2 n.val)) (typedRows p q tr)))
```

### accepted_cut_checks

`lean/refine/AspisRRKS78CutChecks.lean:25`

```lean
theorem accepted_cut_checks (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
          (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
       BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
       Nonempty (AspisChecksR33 (reached40 D P H).statement
        (reword (cutWords D P H p) (typedRows p q (reached40 D P H)))))
```

## Next obligation

Parameterise the run-word builder and its stability and probability transport at nodeC, align it with `cutWords`, and establish the single-pass terminal failure-or-collision bound with the two event masses. Then prove campaign_D4 with adversary reads Z charged at capMax and total reads Q only in collision terms. No campaign figure is established. Status: target not yet established.
