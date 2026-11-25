Proved: the corrected decoder interface, its legacy-instance equality, exact row-0 decoding for every iv, and full word-component and literal restoration through row 31. Open: DecodesRowsDecAt NodeDec iv 1 33; the raw parsing/follow composition for rows 1..31 and query-exit order for row 32 remain. The third classifier event uses the requested NodeDec; no further event or premise is added, and capMax and verifierCharge40 are unchanged.

Obligation: this advances the D4 campaign theorem. These are model theorems, not a single-pass or campaign closure and not a source refinement. The real program and any bit figure are out of scope.

The corrected definitions in AspisRRKSW4Statement.lean are decR1, NodeDecOf, NodeDec, DecodesRowsDecAt and SinglePassDecAt in namespace AspisRR.RoundKSW4. NodeDec uses RoundKS23.node, the node function used by wordsFromRun and separatedNode. No name, type or argument-order repair was needed. The interface was compiled and pushed first at 112f8893ab2. NodeDecOf_old proves the exact old-node instance equality without hypotheses and was then pushed at 8b598f7fbf4.

The exact nonempty decoding range proved this round is `∀ iv, DecodesRowsDecAt NodeDec iv 0 1` (decodes_row_zero). It retains exactly the acceptance, first-read budget and two event exclusions specified in DecodesRowsDecAt. The initial decoder's C1 metadata is recovered at the same commitment cut used by wordsFromRun. The auxiliary initial completion works at an arbitrary collision-event iv: changing the auxiliary collision-check parameters leaves the initial sampler projections unchanged. The actual decoder and protocol parameters remain the requested ones.

The nodeC_walk_witness and nodeC_recover_witness theorems reconstruct a nodeC path and actual recorded inputs from any successful recovery, not only selected openings. nodeC_recovery_stable proves equality of recovery Options at a root-predicting commitment cut and the whole log. nodeC_decoder_cut_stable proves equality at every containing decoder cut. This covers all coordinates, including unrecoverable coordinates; it does not infer equality of full word functions from equality at only the selected positions. The local hypotheses are consistency, the first-read budget, the two existing event exclusions, a recorded commitment frame, its existing target equation and the stated first-occurrence order. These are discharged in nodeC_components_through31 for accepted canonical runs and are not new campaign premises.

nodeC_components_through31 proves that every already committed C1/C2/final word component selected by the nodeC chooser equals the corresponding wordsFromRun component for every n <= 31. nodeC_restore_through31 composes that equality with LiteralWordAgreement.actual_output and proves exact restoration of the enriched literal prefix, message and challenge. This includes rows 0..30, the row-26 reseed and row 31. It does not assert that the raw decoder returned the erased transcript or that its follow succeeded. That composition remains open for every positive low row. Row 32 additionally needs order from the row-31 query exit to the next frame and the resulting restoration instance.

Merged the main lane through de363efc49b and the rr-ksh round-3 modules. The unconditional recovery_at31 theorem is imported and compiled into this lane's own overlay. selected_table_word_eq_cut_word_later instantiates it in the round-3 selected-position argument, removing RecoveryAt31 as a hypothesis. Its remaining later-cut order is local to the conclusion, not a new premise of DecodesRowsDecAt. The main lane's commit_before_query module was also compiled into this lane's own overlay before import; remaining valid dependency objects were reused.

All new formal results concern the nodeC model associated with item-29 source c88da9f6fbd and extraction 6e52deafce8. The explicit binary-parent and merged-loop inputs are the 66-byte node layout. The call-graph result at c00a8de6d66 is lexical, not a Lean proof. This round makes no new pin, fixture or deployment claim.

Focused X20 compiles and axiom audits are in RR-KSW-ROUND4-RECEIPTS.json. Successful new theorem audits contain only propext, Classical.choice and Quot.sound; initial_root uses propext and Quot.sound. The initial-row attempt that tried concrete byte-frame normalisation reached a deterministic heartbeat limit. Its replacement uses a named symbolic initial_root lemma and explicit frame rewrites and compiles in 2.12 seconds at unchanged limits. Other failed attempts were local elaboration or rewrite errors, retained in the receipts. No package-wide or unchanged regression was run, and no limits were raised.

landing check exits 0.

Full new top-theorem statements follow. Names resolve in namespace AspisRR.RoundKSW4 with the open declarations in their source files. Each local helper's antecedents describe its operation; no helper antecedent is inserted into the pointwise campaign interface. The exact accepted-run hypotheses are listed in the statements of decodes_row_zero, nodeC_components_through31, nodeC_restore_through31 and selected_table_word_eq_cut_word_later.

`lean/refine/AspisRRKSW4Components.lean:23`:

```lean
theorem nodeC_components_through31 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) (n : Nat) (bound : n ≤ 31) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let a := RawCutWordsFromView.frameFromView D (view run) n
    let selected := AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a)
      (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H i.statement i.proof n))
      (LiteralTranscript.erase (i.proof n))
    let W := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    selected.c1 = W.c1 ∧ (2 ≤ n → selected.c2 = W.c2) ∧ (30 ≤ n → selected.final = W.final)
```

`lean/refine/AspisRRKSW4Components.lean:132`:

```lean
theorem nodeC_restore_through31 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) (n : Nat) (bound : n ≤ 31) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let a := RawCutWordsFromView.frameFromView D (view run) n
    let W := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    let T := (LiteralByteProtocol.protocol D).transcript H i.statement i.proof n
    RawLiteralDecoderDensity.restore
      (AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a (tableBefore emptyTable run.1 a))
      (LiteralTranscript.erasePrefix T, LiteralTranscript.erase (i.proof n),
        (LiteralByteProtocol.protocol D).chal H i.statement i.proof n) =
      (enrichPrefix W T, enrichMessage W (i.proof n),
        (LiteralByteProtocol.protocol D).chal H i.statement i.proof n)
```

`lean/refine/AspisRRKSW4Initial.lean:14`:

```lean
theorem initial_erased_decodes {M Cv : Type} {L : Nat}
    (p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L)
    (hlen : pub.pubBytes.length < 2^32) (root iv : State)
    (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (budget : firstReads emptyTable tr ≤ Q)
    (outside : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable tr)
    (reads :
      let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
      let a := PublicInitFrame.row0 p hD (H init.toBytes)
      Read tr init.toBytes ∧ Read tr a.toBytes ∧
        Read tr (squeezeA p (H a.toBytes)).toBytes ∧
        Read tr (advanceA p (H a.toBytes)).toBytes) :
    let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
    let a := PublicInitFrame.row0 p hD (H init.toBytes)
    ∃ own pend g,
      RawUnifiedDecoder.decode p hD pub init.toBytes (tableBefore emptyTable tr init.toBytes) =
        some (own, pend, g) ∧
      bfollow g (traceFrom tr init.toBytes) own pend (tableBefore emptyTable tr init.toBytes) =
        some (FS.emptyPrefix pub, TranscriptView.Message.initial root,
          TranscriptView.liftChallenge
            (p.σ 0 (H (squeezeA p (H a.toBytes)).toBytes),
              H (advanceA p (H a.toBytes)).toBytes))
```

`lean/refine/AspisRRKSW4InitialWords.lean:13`:

```lean
theorem NodeDecOf_of_r1 (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (own : BS Bytes State (List State))
    (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (hd : decR1 node a T = some (own, pend, g)) :
    NodeDecOf node a T = some (own, pend, g)
```

`lean/refine/AspisRRKSW4InitialWords.lean:22`:

```lean
theorem choose_initial_c1 {O : Type} (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : View Bytes State O)
    (iv : State) (Q : Nat) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (rv : RawCutProverCompiler.RunView) (trace : rv.1 = v.1)
    (pub : LiteralTranscript.Public) (a : Bytes) (root : State)
    (frame : RawCutWordsFromView.frameFromView D rv 0 = a)
    (root_eq : RawCutWordsFromView.rootFrom 8 a = root) :
    (AspisRR.RoundKS95.choose node a (tableBefore emptyTable v.1 a)
      (FS.emptyPrefix pub) (.initial root)).c1 =
      (AspisRR.RoundKS79.wordsFromRun node D rv).c1
```

`lean/refine/AspisRRKSW4InitialWords.lean:43`:

```lean
theorem initial_node_decodes (node : BinMerkle32Path.Children → Bytes)
    (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (root iv : State) (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (budget : firstReads emptyTable tr ≤ Q)
    (outside : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable tr)
    (reads :
      let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
      let a := PublicInitFrame.row0 SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (H init.toBytes)
      Read tr init.toBytes ∧ Read tr a.toBytes ∧
        Read tr (squeezeA SelectedTranscriptParams.params (H a.toBytes)).toBytes ∧
        Read tr (advanceA SelectedTranscriptParams.params (H a.toBytes)).toBytes)
    (W : Words)
    (words :
      let raw := (PublicInitFrame.addr pub.pubBytes pub.initFits root).toBytes
      (AspisRR.RoundKS95.choose node raw (tableBefore emptyTable tr raw)
        (FS.emptyPrefix pub) (.initial root)).c1 = W.c1) :
    let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
    let a := PublicInitFrame.row0 SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (H init.toBytes)
    ∃ own pend g,
      NodeDecOf node init.toBytes (tableBefore emptyTable tr init.toBytes) = some (own, pend, g) ∧
      bfollow g (traceFrom tr init.toBytes) own pend (tableBefore emptyTable tr init.toBytes) =
        some (FS.emptyPrefix pub, LiteralTranscript.Message.initial root W.c1,
          TranscriptView.liftChallenge
            (SelectedTranscriptParams.params.σ 0
              (H (squeezeA SelectedTranscriptParams.params (H a.toBytes)).toBytes),
              H (advanceA SelectedTranscriptParams.params (H a.toBytes)).toBytes))
```

`lean/refine/AspisRRKSW4Selected.lean:21`:

```lean
theorem selected_table_word_eq_cut_word_later (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) P))) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ late, Before (eval H (HitMass.original D (decision separatedNode) P)).1
        (RawCutWordsFromView.frameFromView D (WordRun.Run40 D P H) 31) late →
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      (AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 late)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val)).map Prod.fst =
          AspisRR.RoundKS77.cutWord D P H p k (index q k.val pos)
```

`lean/refine/AspisRRKSW4Stability.lean:20`:

```lean
theorem nodeC_recovery_cut_of_full {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (frame : Bytes) (j : Fin 5) (frameRead : Read v.1 frame)
    (target : AspisRR.RoundKS60.nodeCTarget j frame = some root)
    (packed salt : Bytes) (found : nodeCRecoverLog v.1 tag width slots root = some (packed, salt)) :
    nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 frame) tag width slots root = some (packed, salt)
```

`lean/refine/AspisRRKSW4Stability.lean:75`:

```lean
theorem nodeC_recovery_stable {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (frame : Bytes) (j : Fin 5) (frameRead : Read v.1 frame)
    (target : AspisRR.RoundKS60.nodeCTarget j frame = some root) :
    nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 frame) tag width slots root =
      nodeCRecoverLog v.1 tag width slots root
```

`lean/refine/AspisRRKSW4Stability.lean:100`:

```lean
theorem nodeC_decoder_cut_stable {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable v.1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (commit late : Bytes) (order : firstIdx commit v.1 ≤ firstIdx late v.1)
    (j : Fin 5) (frameRead : Read v.1 commit)
    (target : AspisRR.RoundKS60.nodeCTarget j commit = some root) :
    AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
      (tableBefore emptyTable v.1 late) tag width slots root =
      nodeCRecoverLog (BinRawByteCutRecovery.cut v.1 commit) tag width slots root
```

`lean/refine/AspisRRKSW4Statement.lean:56`:

```lean
theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput =
    AspisRows40.FinalStarts.decFinal
```

`lean/refine/AspisRRKSW4Witness.lean:12`:

```lean
theorem nodeC_walk_witness (H : Bytes → State) (log : Log)
    (consistent : ∀ e ∈ log, e.2 = H e.1) :
    ∀ {slots : List (Fin 2)} (root leaf : State),
      BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) slots root = some leaf →
      ∃ path : Path slots, AspisRR.RoundKS23.fold path leaf H = root ∧
        ∀ input ∈ AspisRR.RoundKS23.trace path leaf H, Read log input
```

`lean/refine/AspisRRKSW4Witness.lean:63`:

```lean
theorem nodeC_recover_witness (H : Bytes → State) (log : Log)
    (consistent : ∀ e ∈ log, e.2 = H e.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2))
    (root : State) (packed salt : Bytes)
    (found : BinMerkleLeafRecovery.recover
      (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) (leaves tag width log)
      slots root = some (packed, salt)) :
    packed.length = width ∧ salt.length = 32 ∧
      ∃ path : Path slots,
        AspisRR.RoundKS23.fold path (H (leafInput tag packed salt)) H = root ∧
        ∀ input ∈ leafInput tag packed salt ::
          AspisRR.RoundKS23.trace path (H (leafInput tag packed salt)) H, Read log input
```

`lean/refine/AspisRRKSW4Zero.lean:27`:

```lean
theorem chain_zero (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (root : State) (word : LiteralTranscript.C1Word) (zero : pf 0 = .initial root word) :
    chainR33 (pr D) stored H pub pf 0 =
      ProgramSamplerMap.map Addr.toBytes
        (DuplexSamplers.initial SelectedTranscriptParams.params
          (PublicInitFrame.addr pub.pubBytes pub.initFits root)
          (PublicInitFrame.row0 SelectedTranscriptParams.params
            (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]))
          0 TranscriptView.liftChallenge)
```

`lean/refine/AspisRRKSW4Zero.lean:41`:

```lean
theorem chain_zero_eval (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (root : State) (word : LiteralTranscript.C1Word) (zero : pf 0 = .initial root word) :
    let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
    let a := PublicInitFrame.row0 SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (H init.toBytes)
    let sq := squeezeA SelectedTranscriptParams.params (H a.toBytes)
    let ad := advanceA SelectedTranscriptParams.params (H a.toBytes)
    eval H (chainR33 (pr D) stored H pub pf 0).toProgram =
      ([(init.toBytes, H init.toBytes), (a.toBytes, H a.toBytes),
        (sq.toBytes, H sq.toBytes), (ad.toBytes, H ad.toBytes)],
        TranscriptView.liftChallenge (SelectedTranscriptParams.params.σ 0 (H sq.toBytes), H ad.toBytes))
```

`lean/refine/AspisRRKSW4Zero.lean:58`:

```lean
theorem initial_root (pub : LiteralTranscript.Public) (root : State) :
    RawCutWordsFromView.rootFrom 8
      (PublicInitFrame.addr pub.pubBytes pub.initFits root).toBytes = root
```

`lean/refine/AspisRRKSW4Zero.lean:70`:

```lean
theorem decodes_row_zero : ∀ iv, DecodesRowsDecAt NodeDec iv 0 1
```

Stopped before decodes_rows_low. No theorem of DecodesRowsDecAt for a positive row has been claimed. Next deliverable: transport raw public selection, erased parsing and successful follow for rows 1..31 into the actual nodeC trace, compose nodeC_restore_through31, then prove the row-31 query-exit link and row-32 restoration. No task key was created. No background job remains running. Status: target not yet established.
