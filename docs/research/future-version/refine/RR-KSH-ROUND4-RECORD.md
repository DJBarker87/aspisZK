# RR-KSH round 4: final-row restoration at nodeC

No new event; the old bridge's fixed-initial-state `badColl` premise is not derived for arbitrary `iv`; `capMax` and `verifierCharge40` are unchanged. Proved complete final-frame word-choice equality, exact restoration of the actual enriched output, and the structural final-branch premise for `NodeDec`, for every `iv` and every row 33–39. The requested `decodes_rows_final` and its `DecodesRowsDecAt NodeDec iv 33 40` corollary remain open for all seven rows: successful raw parsing and following are not yet supplied.

Obligation: these are model results advancing the final-row component of the D4 campaign theorem. They do not establish the single-pass or campaign theorem, the real program, or any bit figure.

## Established claims and assumptions

All new theorem names are in `AspisRR.RoundKSH4`.

- `AspisRRKSH4Statement.lean`: `decR1_none_iff` proves that changing the word chooser preserves R1 rejection; `NodeDecOf_old` proves equality to the legacy decoder at the old node grammar; `NodeDecOf_final` proves dispatch to `RoundKS95.fin node n` at every final-row frame and every table. Their inputs are an arbitrary node function, frame and table; the dispatch theorem additionally assumes only the frame's `finalRow = some n` equation. RR-KSW subsequently supplied its own `NodeDecOf_old` in the shared statement file; that shared theorem is available unchanged.
- `AspisRRKSH4Cut.lean`: `walk_at_predicted_cut` and `recover_at_predicted_cut` prove equality of the whole path-walk and recovery maps between a designated cut and the complete trace, including unsuccessful entries. The structural input `BeforeDigest` says every recorded preimage of the root precedes the designated frame. It is proved from a recorded root prediction in the next module. Other inputs are consistency, a first-read budget, and exclusion of the existing nodeC targeted-hit and combined collision events. No query selection or adversary restriction is assumed.
- `AspisRRKSH4Words.lean`: `decoder_recovery_eq_commitment_cut` proves that the table decoder at any ordered later cut equals recovery at the earlier predicted commitment cut, at every index. Its structural inputs are the commitment-frame read, its existing five-selector root prediction, and first-index order. These are discharged on the accepted final run in the next module. This strengthens successful-recovery persistence to equality of complete maps.
- `AspisRRKSH4Actual.lean`: `commitment_before_final` derives order from any row below 31 to each actual canonical final frame. `accepted_final_choose` proves that `RoundKS95.choose RoundKS23.node` at the actual final frame and first-read table equals the entire `wordsFromRun RoundKS23.node` value. Both have only actual canonical nodeC acceptance, the read budget, exclusion of the two existing events, and the stated row bounds/frame identity. No `RecoveryAt31`, query-link, word equality, format, tag, or late-shape hypothesis remains.
- `AspisRRKSH4Follow.lean`: `fin_retarget_follow` transports any successful legacy final-branch completion and follow to `RoundKS95.fin node`, restoring the same erased output using the new node chooser. Its hypotheses explicitly provide that legacy decoding and following; this is a local completion lemma, not an accepted-run decoding theorem.
- `AspisRRKSH4Final.lean`: `accepted_final_restoration` restores the actual erased prefix, effective message and challenge to exactly the enriched run's output at every final row. `accepted_NodeDec_dispatch` proves, for the same frames and every table `T`, `NodeDec a T = RoundKS95.fin RoundKS23.node n a T`. Both use only acceptance, budget, the two existing exclusions, row bounds and the actual frame equation. Thus the requested structural decoder premise is proved for `NodeDec`; successful raw parsing/following remains separate.

The full statements and source lines are below. Helper statements do not discharge their structural inputs by naming them: the accepted-run theorems explicitly derive order, root predictions, syntax, and word equality.

## Dependency reuse and interface

Read the round-3 record first; no round-4 record existed. Git status showed one uncommitted superseded statement attempt and no tracked modifications. Finished that new file under the corrected interface; retained the existing history. Merged `origin/future-version` first (already included), the main lane's unconditional row-31 recovery, RR-KSW's later-cut alignment and corrected statement, and then main-lane round 117.

The three RR-KSW polls found the corrected statement on the third poll. Imported `AspisRRKSW4Statement.lean` in namespace `AspisRR.RoundKSW4`; did not substitute `RoundKS95.decoder` for `NodeDec`. The shared decoder parameterises both branches by `RoundKS23.node`, the same node function used by `wordsFromRun` and `decision separatedNode`. No name, type, or argument-order repair to the shared definitions was needed.

`RoundKS116.recovery_at31` is available unconditionally. Round 117's `query_before_rho` and order composition were merged and compiled in this lane's own overlay. A draft named query-link hypothesis was removed before final validation. Round 2's successful ordered-cut persistence and RR-KSW round 3's selected-word alignment are retained; they alone do not give equality of full word functions. This round supplies the stronger all-index equality using root predictions and the nodeC child-order theorem. Round 3's shape, dispatch, prefix restoration and final-row order were reused without replaying their sources.

## Exact remaining obligation

For each final frame `a`, with `T = tableBefore emptyTable run.1 a`, prove successful raw public selection, canonical final component decoding, and its `bfollow` result equal to the actual erased prefix, effective message and challenge. `accepted_final_restoration` then identifies restoration with the required enriched output; `accepted_NodeDec_dispatch` supplies the structural dispatch premise for `NodeDec`.

The existing sufficient address-level route, `AspisRec40.FinalAddr.decodes_and_follows`, requires

```lean
¬ hitsBad (badColl SelectedTranscriptParams.params Q) emptyTable
  (RawBoundedTrace.trace SelectedTranscriptParams.L run.1)
```

and the trailing-state collision exclusion. The raw bridge `RWireRawBoundedCollision.no_duplex_collision` uses an event at `SelectedTranscriptParams.params.iv`; its selector-4 argument can use the retained nodeC prefix selector, but its fixed-initial-state arm excludes an oracle answer equal to that protocol IV. The requested interface instead excludes the nodeC event at arbitrary `iv`. No implication supplying that fixed-initial-state premise for arbitrary `iv` has been proved here. This is a gap in reuse of that sufficient bridge, not a counterexample to the requested theorem and not a claim that an extra event is necessary. No extra event or IV-equality premise was added to the requested statement.

All rows 33, 34, 35, 36, 37, 38 and 39 therefore remain open as `DecodesRowsDecAt` conclusions. The next deliverable is the raw parser/follow bridge under the existing nodeC exclusions for arbitrary `iv`, followed by the generic-decoder theorem with only the explicit final-branch structural premise, and its `NodeDec` corollary.

## Validation and scope

`RR-KSH-ROUND4-RECEIPTS.json` records all 18 focused compile attempts, including changed-source replacements for failed elaborations. Each final new source has a clean exit-0 X20 compile and its own axiom audit; final theorem axioms are only `propext`, `Classical.choice`, and `Quot.sound`. Every compile used the 8 GiB cgroup cap, 6 GiB high threshold and no swap. No limits were raised. The committed environment path-list SHA256 is recorded in every receipt, with ordered `LEAN_PATH` entries relative to the lane workspace. Existing dependency objects were reused by reference; no package-wide or unchanged full replay was run. No background job remains. landing check exits 0.

These model results name the item-29 emission recorded at `6e52deafce8`, source `c88da9f6fbd`, with lexical call-graph evidence `c00a8de6d66`: binary nodes use the 66-byte `0x12 || left || 0xFF || right` layout. That lexical result is not a Lean refinement or a pin of record; fixtures and devnet deployment remain outstanding. Measured public lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

## Full new theorem statements

The signatures use the namespaces opened in their source files. `BeforeDigest H tr frame d` is `∀ a, (a,d) ∈ tr → Before tr a frame`. In the completion lemma, `eraseOutput out` is `(LiteralTranscript.erasePrefix out.1, LiteralTranscript.erase out.2.1, out.2.2)`.

### AspisRRKSH4Actual.lean:32

```lean
theorem commitment_before_final (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (row n : Nat) (hrow : row < 31) (hlo : 33 ≤ n) (hhi : n < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) (canon P))).1
      (AspisRR.RoundKS115.frame D (canon P) H row)
      (frameFromView D (WordRun.Run40 D (canon P) H) n)
```

### AspisRRKSH4Actual.lean:54

```lean
theorem accepted_final_choose (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
    firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
    AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n))
      (LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n)) = w
```

### AspisRRKSH4Cut.lean:84

```lean
theorem walk_at_predicted_cut (root : State) (pinned : BeforeDigest H v.1 frame root) :
    ∀ slots : List (Fin 2),
    BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut v.1 frame)) slots root =
      BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) slots root ∧
    ∀ d, BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1) slots root = some d →
      BeforeDigest H v.1 frame d
```

### AspisRRKSH4Cut.lean:140

```lean
theorem recover_at_predicted_cut (root : State) (pinned : BeforeDigest H v.1 frame root)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut v.1 frame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) slots root =
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node v.1)
      (leaves tag width v.1) slots root
```

### AspisRRKSH4Final.lean:22

```lean
theorem accepted_final_restoration (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
    firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
    RawLiteralDecoderDensity.restore
      (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a))
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n),
        LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n),
        (eval H (chainR33 (pr D) i.stored H i.statement i.proof n).toProgram).2) =
      (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n,
        effectiveMessage D i.stored H i.statement (enrich w i).proof n,
        (eval H (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n).toProgram).2)
```

### AspisRRKSH4Final.lean:81

```lean
theorem accepted_NodeDec_dispatch (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
    firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
    ∀ T, AspisRR.RoundKSW4.NodeDec a T = AspisRR.RoundKS95.fin AspisRR.RoundKS23.node n a T
```

### AspisRRKSH4Follow.lean:27

```lean
theorem fin_retarget_follow (node : BinMerkle32Path.Children → Bytes)
    (n : Nat) (a : Bytes) (T : Table Bytes State) (tr : List (Bytes × State))
    (own : BS Bytes State (List State)) (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (out : RawLiteralDecoderDensity.LiteralOutput)
    (decoded : AspisRows40.FinalByte.fin n a T = some (own,pend,g))
    (followed : bfollow g tr own pend T = some out) :
    ∃ g', AspisRR.RoundKS95.fin node n a T = some (own,pend,g') ∧
      bfollow g' tr own pend T = some
        (RawLiteralDecoderDensity.restore (AspisRR.RoundKS95.choose node a T) (eraseOutput out))
```

### AspisRRKSH4Statement.lean:14

```lean
theorem decR1_none_iff (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) :
    decR1 node a T = none ↔ RecordedBinaryExperimentBin.dec a T = none
```

### AspisRRKSH4Statement.lean:26

```lean
theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput =
    AspisRows40.FinalStarts.decFinal
```

### AspisRRKSH4Statement.lean:45

```lean
theorem NodeDecOf_final (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (n : Nat)
    (row : AspisRows40.Starts.finalRow a = some n) :
    NodeDecOf node a T = AspisRR.RoundKS95.fin node n a T
```

### AspisRRKSH4Words.lean:14

```lean
theorem decoder_recovery_eq_commitment_cut {O : Type}
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ e ∈ v.1, e.2 = H e.1) (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (commitment decoder : Bytes) (j : Fin 5) (root : State)
    (read : Read v.1 commitment)
    (prediction : AspisRR.RoundKS60.nodeCTarget j commitment = some root)
    (order : firstIdx commitment v.1 ≤ firstIdx decoder v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 decoder) tag width slots root =
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
      (BinRawByteCutRecovery.cut v.1 commitment))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 commitment)) slots root
```

Stopped before successful raw final parsing/following and `decodes_rows_final`. Status: target not yet established.
