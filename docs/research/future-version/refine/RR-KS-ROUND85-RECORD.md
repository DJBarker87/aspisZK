# RR-KS round 85: separate campaign collision bounds

Proved: separate bounds for both collision masses of a campaign with an arbitrary parameterized decision, including nodeC. Open: nodeC clean extraction failure, the single-pass failure-or-collision bound, the ASK/honest-read split and campaign_D4 and its figure. This model theorem advances the D4 campaign theorem obligation; it does not establish it. Item 1 and the terminal arm of item 2 are reused from rounds 78 and 79.

The model corresponds to item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statement

`lean/refine/AspisRRKS85Collision.lean:16`:

```lean
theorem collision_masses (node : Node) (D : LiteralByteProtocol.Decoder) (A : Adv)
    (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D (decision node) A k [] [])).1.length ≤ N) :
    (lazyMean (camp D (decision node) A k [] []) emptyTable
      (fun v => indicator (BinCombinedMerkleCollision.Coll
        SelectedTranscriptParams.params.iv (N+1111) v)) ≤
      BinCombinedMerkleCollision.kappa (N+1111)) ∧
    (lazyMean (camp D (decision node) A k [] []) emptyTable
      (fun v => indicator (hitsBad (AllAddressCollision.bad
        SelectedTranscriptParams.params.iv AspisRR.RoundKS60.nodeCTarget (N+1111))
          emptyTable v.1)) ≤ 6 * ((N+1111 : Nat) : ℚ)^2 / (256^32 : ℚ))
```

The sole hypothesis is the permitted total query-count budget, bounding the whole campaign trace. The node, decoder, adversary, and submission count are arbitrary. The two conjuncts bound the original binary collision and nodeC target collision separately; the latter applies to the nodeC target parser even when the decision uses another node. The proof reuses round 17's generic campaign collision bound and round 60's nodeC collision bound. It does not establish clean extraction or connect either event to failure. Its focused compile exits 0; the receipt records resources and the axiom audit. Existing dependency objects were reused. Landing check exits 0.

Stopped in item 2: connect round 79's checks on nodeC words to the clean extraction argument and combine this with the separate collision masses. Then establish the ASK/honest-read split and campaign theorem. Status: target not yet established.
