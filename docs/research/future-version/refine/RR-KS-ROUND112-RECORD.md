# RR-KS round 112: commitment-row recovery

Proved: recovery at each tree's own commitment frame, outside the existing targeted-hit and combined-collision events; the ordinary, row-26 reseed, and query advance byte selectors and local target chains stated below. Open: concrete ordering from commitment frames to later rows, the full prior-read classification, selected-word alignment, the separate-mass single-pass theorem and the D4 campaign theorem. This model result advances the D4 campaign theorem contract obligation; it does not establish that theorem.

The model concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd. Call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record; fixtures and devnet deployment remain outstanding. The measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS112CommitRecovery.lean:18` states:

```lean
theorem accepted_commitment_row_recovery
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1
          (RawCutWordsFromView.frameFromView D
            (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) (OraclePortReachedRootsC6.frameRow k)))
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos)
```

This model theorem specializes round 101's first-occurrence recovery theorem to the actual commitment frame. Its only hypotheses are acceptance and the first-read budget, as in round 101; the index and position range selects an authenticated opening. It does not establish any new ordering between different frames or source refinement. The frame uses `frameRow`, definitionally the `commitRow` of round 111. Round 111 already proves that its values 0, 2, and 30 precede row 31, the challenge frame from which the query index is decoded. For rows before a tree's commitment the prior-read arm is genuine, and the campaign does not need recovery at those rows.

The focused X20 compile exits 0; its source hash, resource receipt and axiom audit are in `RR-KS-ROUND112-RECEIPTS.json`. Earlier objects are reused. Landing check exits 0.

Stopped within item (a): the concrete transcript link list and its read premises are not established. In ordinary rows the sampler also reads an advance input, so connecting consecutive first frames requires the intervening advance input; rows 26 and 31 have distinct sampler shapes. The next step is to prove their concrete transitions and reads, including rows 33–39, and compose them with the commitment-path result. Items (b) and (c) for all later rows remain open; the prior-read disjunct has only been removed at the commitment row. Selected-word alignment, separate-mass single-pass transport and the ASK/honest-read campaign bound remain open. Status: target not yet established.


## Second pass: transition layouts

The model's ordinary sampler reads an absorb frame, squeeze input and advance input. The advance bytes are `bytes (H frame) ++ [2]`; selector 4 reads offset 0. The following absorb is `bytes (H advance) ++ [0, label] ++ data`, also selector 4. Row 0 additionally has a row-zero absorb beginning with the output of its commitment frame, followed by the ordinary squeeze and advance. At row 26 the advance output appears in the reseed frame as `domain ++ [tag] ++ bytes (H advance)`; selector 2 reads its trailing 32 bytes. The next absorb uses the reseed output at offset 0. At row 31, the query sampler begins with the same absorb layout and follows with paired squeeze and advance reads; successive advances carry the previous advance output at offset 0. Squeeze reads share the current state and are not required as links. The layouts inspected do not require an additional selector.

The following model lemmas use arbitrary byte oracles, state, addresses, and parameter records. The length hypotheses only ensure that the existing address constructors are defined; they do not constrain adversarial queries. These are structural lemmas, not accepted-run read or chronology results, and they do not prove source refinement. Full statements follow.

`lean/refine/AspisRRKS112AdvanceLayout.lean:10`:

```lean
theorem advance_target {M Cv : Type} {L : Nat} (p : Params M Cv L) (s : State) :
    AspisRR.RoundKS60.nodeCTarget 4 (advanceA p s).toBytes = some s
```

`lean/refine/AspisRRKS112AbsorbLayout.lean:10`:

```lean
theorem absorb_target {M Cv : Type} {L : Nat} (p : Params M Cv L) (s : State)
    (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes) (h : data.length ≤ p.D) :
    AspisRR.RoundKS60.nodeCTarget 4 (absorbA p s label data h).toBytes = some s
```

`lean/refine/AspisRRKS112ReseedLayout.lean:11`:

```lean
theorem reseed_target (tag : AspisV8R19.DuplexFrames.Byte) (s : State) {L : Nat} (hL : 62 ≤ L) :
    AspisRR.RoundKS60.nodeCTarget 2 (OpeningReseedFrame.addr tag hL s).toBytes = some s
```

`lean/refine/AspisRRKS112PlainChain.lean:12`:

```lean
theorem plain_chain {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Bytes → State) (a : Bytes) (label : AspisV8R19.DuplexFrames.Byte)
    (data : Bytes) (h : data.length ≤ p.D) :
    let advance := (advanceA p (H a)).toBytes
    let next := (absorbA p (H advance) label data h).toBytes
    AspisRR.RoundKS111.targetChain H a [advance, next]
```

`lean/refine/AspisRRKS112ReseedChain.lean:13`:

```lean
theorem reseed_chain {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Bytes → State) (a : Bytes) (tag : AspisV8R19.DuplexFrames.Byte)
    (hL : 62 ≤ L) (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes)
    (h : data.length ≤ p.D) :
    let advance := (advanceA p (H a)).toBytes
    let reseed := (OpeningReseedFrame.addr tag hL (H advance)).toBytes
    let next := (absorbA p (H reseed) label data h).toBytes
    AspisRR.RoundKS111.targetChain H a [advance, reseed, next]
```

`lean/refine/AspisRRKS112QueryLayout.lean:11`:

```lean
theorem query_advance_target {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Addr L → State) (s : State) (k : Nat) :
    AspisRR.RoundKS60.nodeCTarget 4
      (advanceA p (QuerySampler.state p H s (k+1))).toBytes =
      some (H (advanceA p (QuerySampler.state p H s k)))
```

The six focused compiles exit 0; source hashes, resource receipts, and axiom audits are in `RR-KS-ROUND112-RECEIPTS.json`. Earlier objects were reused. Landing check exits 0.

Stopped before instantiating the local chains in the accepted run: the row-by-row read premises, composition from commitment rows 0, 2 and 30 to the row-31 frame, table monotonicity and recovery at row 31 remain open. The query-row selector lemma does not establish the query sampler's full returned-state connection or its read premises. The prior-read classification, selected-word alignment, separate-mass single-pass theorem, and D4 campaign theorem remain open. The real program and any bit figure remain out of scope. Status: target not yet established.
