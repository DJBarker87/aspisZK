# RR-KS round 104: recorded row frames and prior reads

Proved: for actual transcript frames at rows below 33 in an accepted nodeC model run with a first-read budget, each selected opening recovers at the frame or has a targeted hit, a combined collision, or an unpredicted frame previously read in the commitment cut. Open: eliminate or charge that prior-read alternative for actual decoder frames, connect the later decoder rows to the same run, selected-word alignment, charged-hit implication, separate-mass single-pass transport, and the ASK/honest-read campaign theorem and figure. This model result advances the D4 campaign theorem contract obligation; it does not establish it.

Item 1 and the terminal arm of item 2 are reused from rounds 77–80 and 86. The result concerns item-29 emission 6e52deafce8 derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS104Rows.lean:19` is a model theorem, not a source refinement. The parameters are arbitrary; `ha` is acceptance, `budget` is the permitted first-read budget, and `pos < 22` and `row < 33` select the openings and transcript rows covered by the conclusion. These bounds do not restrict adversary submissions or queries. The theorem discharges round 103's recorded-read premise for the named rows using `RoundKS71R33.frame_read40`. It does not establish freshness or rule out the prior-read alternative.

```lean
theorem accepted_row_recovery_or_prior_read
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ (row : Nat), row < 33 →
      let frame := RawCutWordsFromView.frameFromView D
        (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) row
      hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) ∨
      (Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
        (AspisRR.RoundKS71.frames40 separatedNode D P H k)) frame ∧
       ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j frame ≠ some (committedRoot p k.val))
```

The brief's proposed row-order route is not established by the available lemmas: `RoundKS71R33.frame_read40` covers `row < 33` and `frame_eq40` covers `n ≤ 33`, while round 90's hit can occur at any row below 40. Moreover, round 99's `repeated_later_frame` shows that later occurrence alone does not order first occurrences. This generic counterexample does not settle whether the actual decoder case is possible. The later rows' charged projected trace still needs a connection to the recovery cut or another argument charging the early read.

The focused X20 compile exits 0; its axiom audit and resource receipt are in `RR-KS-ROUND104-RECEIPTS.json`. Round 103 and the earlier proof objects are reused. Landing check exits 0.

Stopped in item 2 at the actual decoder-frame prior-read case and the later-row trace connection. The charged-hit implication, single-pass theorem, campaign theorem and campaign figure remain open. Status: target not yet established.
