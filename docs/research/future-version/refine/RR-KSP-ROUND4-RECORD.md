# RR-KSP round 4

Proved rows 31–32 for `NodeDec` at `SelectedTranscriptParams.params.iv`, and for every decoder satisfying the explicit structural `QueryR1Branch` premise at that IV. Open: the requested `∀ iv, DecodesRowsDecAt dec iv 31 33`. The classifier event is the lead-mandated decoder-parameterised event from KSW4; no additional event is introduced. `capMax` and `verifierCharge40` are unchanged. Obligation advanced: the D4 campaign theorem, at the protocol IV used by that campaign. These are model theorems.

Read round 3 first; no round 4 record existed. Continued its p4 boundary and did not redo p1–p3. Merged the main lane through de363efc49b and the available shared KSW4 statement from the second scheduled fetch. `NodeDec` uses `RoundKS23.node`, exactly the node used by `wordsFromRun` and `separatedNode`. No definition, type, name or argument-order repair was needed. The shared statement was compiled in this lane's own overlay; dependency objects were reused by reference. The unconditional `RoundKS116.recovery_at31` is used as a theorem.

The completed query decoding theorem has the exact `DecodesRowsDecAt` conclusion at the protocol IV: the decoder is evaluated at the table strictly before the first occurrence of each enriched row's first frame, and `bfollow` returns the enriched prefix, effective message and actual challenge. It preserves the entire prover prefix, repeated reads, and the terminal suffix. `QueryR1Branch` says only that the supplied decoder equals nodeC `decR1` on the actual frames of rows 31–32. It contains no decoding or following conclusion, acceptance assumption, or restriction on submitted inputs or queries. The NodeDec corollary requires no structural hypothesis: successful R1 decoding forces NodeDec's R1 branch.

The prerequisite results hold for every collision-event IV. `row31_before32` proves first-occurrence order using the existing query-chain state targets, including whichever exit the sampler selects. `query_rows_recovery` combines the unconditional main-lane recovery with this order and later-cut transport. `nodeC_walk_cut` and `nodeC_recover_cut` show simultaneous whole-path stability, including paths whose recovery is `none`; `nodeC_table_later` identifies every later decoder-table recovery with its commitment-cut recovery. `query_choose_eq` then identifies the whole restored word triple at both query-adjacent rows with the same nodeC words used by the enriched experiment. No selected-coordinate equality is promoted to a whole-function equality.

The remaining uniform-IV step is specifically background completion. The reused `RWireRawLiteralDecoderRestore.decodes_and_follows` and `RWireRawFullPublicSelection.at_first_cell` require exclusion of the legacy combined event at `SelectedTranscriptParams.params.iv`. The supplied interface excludes that event at its argument `iv`. No implication between those two exclusions was assumed. The current theorem fixes the IV instead of adding that implication as a premise. No counterexample to uniform-IV completion is claimed. A direct query/rho completion proof with an arbitrary auxiliary collision IV, preserving the actual decoder and sampler projections, remains to be supplied. This is an unproved proof step, not a new charged event or an accepted campaign assumption.

The only top-level conditional premise is `QueryR1Branch dec`, explicitly authorised by the lead's structural-decoder requirement. `decodes_query_protocol_iv` and `decodes_query_NodeDec_protocol_iv` have no unproved hypothesis beyond the acceptance, budget and two exclusions already inside the shared row interface. Local helpers retain the displayed consistency, read, target and ordering antecedents; `query_choose_eq` derives them on accepted runs. The full statements below make every antecedent explicit.

Validation: focused X20 compiles and axiom audits appear in `RR-KSP-ROUND4-RECEIPTS.json`, with source revisions and hashes, attempts, exits, wall time, peak RSS, zero swap, caps, path-list hash and ordered relative `LEAN_PATH`. Every final source has an exit-0 receipt and reports only `propext`, `Classical.choice`, `Quot.sound`. The largest successful peak RSS was below 4.3 GiB. No limit was raised, no full manifest was replayed, and no unchanged compile was repeated. Failed attempts were elaboration or namespace/field alignment errors, retained separately in the receipts; their replacements change the source and have independent audits.

Stopped before the uniform-IV background completion. Row 26 was not taken, so lane rr-ksw retains that row. The next deliverable is `decodes_rows_query : QueryR1Branch dec → ∀ iv, DecodesRowsDecAt dec iv 31 33`, then its NodeDec corollary. The generic assembly remains with main lane round 117; this round does not repeat it or claim the full single-pass or campaign theorem.

Scope: nodeC model against node-tag-20261123, source c88da9f6fbd, extraction 6e52deafce8, lexical call-graph check c00a8de6d66. Its node layout is `0x12 || left || 0xFF || right` (66 bytes). This is not a pin of record; fixtures and devnet deployment remain open. Measured public lengths are 1520 and 1524. The real program and any bit figure are out of scope. No campaign figure is claimed.

## Statements

All statements are in namespace `AspisRR.RoundKSP4`; opened namespaces are those of their source files.

`lean/refine/AspisRRKSP4Cut.lean:28`:

```lean
theorem nodeC_walk_cut {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (frame : Bytes) (j : Fin 5) (root : State) (read : Read v.1 frame)
    (pred : AspisRR.RoundKS60.nodeCTarget j frame = some root) :
    ∀ (slots : List (Fin 2)) (d : State),
      BinMerkleTable.walk (nodes AspisRR.RoundKS23.node v.1) slots root = some d →
      BinMerkleTable.walk (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 frame))
        slots root = some d ∧
      ∀ a, Read v.1 a → H a = d → Before v.1 a frame
```

`lean/refine/AspisRRKSP4Cut.lean:88`:

```lean
theorem nodeC_recover_cut {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (frame : Bytes) (j : Fin 5) (root : State) (read : Read v.1 frame)
    (pred : AspisRR.RoundKS60.nodeCTarget j frame = some root)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    BinMerkleLeafRecovery.recover
      (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 frame))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 frame)) slots root =
    BinMerkleLeafRecovery.recover (nodes AspisRR.RoundKS23.node v.1)
      (leaves tag width v.1) slots root
```

`lean/refine/AspisRRKSP4Decoder.lean:12`:

```lean
theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput =
    AspisRows40.FinalStarts.decFinal
```

`lean/refine/AspisRRKSP4Decoder.lean:24`:

```lean
theorem NodeDecOf_of_low (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (low : AspisRows40.Starts.finalRow a = none) :
    NodeDecOf node a T = decR1 node a T
```

`lean/refine/AspisRRKSP4Decoder.lean:30`:

```lean
theorem NodeDecOf_of_success (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (success : decR1 node a T ≠ none) :
    NodeDecOf node a T = decR1 node a T
```

`lean/refine/AspisRRKSP4Follow.lean:22`:

```lean
theorem original_split_r1 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (HitMass.original D (decision separatedNode) P)).1 =
      RWireLiteralLegacyDecoderCompletion.rawTrace D (fun _ _ => true) H
        (input P H).statement (input P H).proof (eval H P).1 ++ tail
```

`lean/refine/AspisRRKSP4Follow.lean:51`:

```lean
theorem decodes_query_protocol_iv :
    DecodesRowsDecAt (decR1 AspisRR.RoundKS23.node) SelectedTranscriptParams.params.iv 31 33
```

`lean/refine/AspisRRKSP4Follow.lean:142`:

```lean
theorem decodes_query_NodeDec_protocol_iv :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 31 33
```

`lean/refine/AspisRRKSP4Later.lean:18`:

```lean
theorem nodeC_table_later {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (early late : Bytes) (order : firstIdx early v.1 ≤ firstIdx late v.1)
    (j : Fin 5) (root : State) (read : Read v.1 early)
    (pred : AspisRR.RoundKS60.nodeCTarget j early = some root)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) :
    AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 late) tag width slots root =
    BinMerkleLeafRecovery.recover
      (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut v.1 early))
      (leaves tag width (BinRawByteCutRecovery.cut v.1 early)) slots root
```

`lean/refine/AspisRRKSP4QueryOrder.lean:16`:

```lean
theorem query_before_next {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Bytes → State) (tr : List (Bytes × State)) (iv : State) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr)
    (P : UnifiedSampler.Prefix M Cv L) (m : M) (next : Bytes)
    (reads : ∀ x ∈ (eval H (ProgramSamplerMap.map Addr.toBytes
      (UnifiedSampler.samp p hD 31 P (.payload m))).toProgram).1.map Prod.fst, Read tr x)
    (nextRead : Read tr next)
    (target : AspisRR.RoundKS60.nodeCTarget 4 next = some
      (eval H (ProgramSamplerMap.map Addr.toBytes
        (UnifiedSampler.samp p hD 31 P (.payload m))).toProgram).2.2) :
    Before tr (UnifiedSampler.absorb p 31 P m).toBytes next
```

`lean/refine/AspisRRKSP4Recovery.lean:23`:

```lean
theorem frame_eq_first (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (n : Nat) (hn : n < 33) (a : Bytes)
    (hf : firstCell (chainR33 (pr D) (input P H).stored H (input P H).statement
      (input P H).proof n) = some a) : frame D P H n = a
```

`lean/refine/AspisRRKSP4Recovery.lean:40`:

```lean
theorem query_rows_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      ∀ (n : Nat), 31 ≤ n → n < 33 → ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ a,
      firstCell (chainR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
        (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (input (canon P) H)).proof n) = some a →
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (OraclePortBatchDraft.committedRoot p k.val) =
        some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos)
```

`lean/refine/AspisRRKSP4RowsOrder.lean:18`:

```lean
theorem row31_before32 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H 31) (frame D P H 32)
```

`lean/refine/AspisRRKSP4Statement.lean:16`:

```lean
def QueryR1Branch (dec : AspisRows40.Starts.BDec) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 31 ≤ n → n < 33 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
      dec a (tableBefore emptyTable run.1 a) =
        decR1 AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)
```

`lean/refine/AspisRRKSP4Statement.lean:26`:

```lean
theorem decodes_rows_query_protocol_iv (dec : AspisRows40.Starts.BDec)
    (branch : QueryR1Branch dec) :
    DecodesRowsDecAt dec SelectedTranscriptParams.params.iv 31 33
```

`lean/refine/AspisRRKSP4Words.lean:21`:

```lean
theorem query_choose_eq (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (n : Nat) (lo : 31 ≤ n) (hi : n < 33) (a : Bytes)
    (first : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement (input (canon P) H).proof n) = some a) :
    AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a
      (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) (input (canon P) H).stored H
        (input (canon P) H).statement (input (canon P) H).proof n))
      (LiteralTranscript.erase ((input (canon P) H).proof n)) =
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
```

Landing check exits 0.

Status: target not yet established.
