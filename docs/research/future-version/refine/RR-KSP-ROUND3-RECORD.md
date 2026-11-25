# RR-KSP round 3

Proved p1–p3 for every `iv`, conditional on the exact row-decoding interface. No new event or additional premise was introduced into the single-pass assembly. The unconditional decoding obligation remains open; p4, `RecoveryAt31 → DecodesRowsNodeCAt iv 31 33`, is not yet proved. Obligation advanced: the D4 campaign theorem, by delivering the single-pass interface consumed by lane rr-ksc. These are model theorems, not source-to-model refinements.

Read round 2 and continued at its first-read decoding boundary. No round 3 record existed. Merged `origin/future-version` (already current), fetched rr-ksw, then merged its frame results and the subsequently available `AspisRRKSW3Statement.lean` at c098d509a4d. The exact shared definitions are imported from `AspisRR.RoundKSW3`; no fallback definitions or argument repairs were needed. The shared module and its two lane dependencies were compiled into this lane's own overlay. Dependency objects were reused by reference.

The interface fixes the actual canonical nodeC run and its nodeC-recovered words. `DecodesRowsNodeCAt iv lo hi` quantifies over every decoder, prover, oracle and read budget, assumes acceptance, that budget, and exclusion of the existing targeted-hit and combined-collision events, then requires `decFinal` and `bfollow` at the table before the row frame's first read. Neither log membership alone nor a restriction on submitted inputs or queries is substituted for decoding.

The established theorem statements follow. The namespaces opened in the source are used here; `DecodesRowsNodeCAt` and `SinglePassNodeCAt` mean the shared round 3 definitions.

`lean/refine/AspisRRKSP3Statement.lean:19`:

```lean
theorem single_pass_iff : AspisRR.RoundKSP2.SinglePassNodeC ↔ ∀ iv, SinglePassNodeCAt iv
```

`lean/refine/AspisRRKSP3Join.lean:19`:

```lean
theorem decodes_rows_join (iv : State)
    (early : DecodesRowsNodeCAt iv 0 33) (late : DecodesRowsNodeCAt iv 33 40) :
    DecodesRowsNodeCAt iv 0 40
```

`lean/refine/AspisRRKSP3Assembly.lean:20`:

```lean
theorem enriched_reads (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement
      (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (input (canon P) H)).proof n) = some a) :
    a ∈ (eval H (HitMass.original D (decision separatedNode) (canon P))).1.map Prod.fst
```

`lean/refine/AspisRRKSP3Assembly.lean:45`:

```lean
theorem single_pass_of_decodes (iv : State) (decodes : DecodesRowsNodeCAt iv 0 40) :
    SinglePassNodeCAt iv
```

`lean/refine/AspisRRKSP3Assembly.lean:85`:

```lean
theorem single_pass_nodeC_of_decodes (decodes : ∀ iv, DecodesRowsNodeCAt iv 0 40) :
    AspisRR.RoundKSP2.SinglePassNodeC
```

`lean/refine/AspisRRKSP3Assembly.lean:90`:

```lean
theorem single_pass_selected_iv_of_decodes
    (decodes : DecodesRowsNodeCAt SelectedTranscriptParams.params.iv 0 40) :
    SinglePassNodeCAt SelectedTranscriptParams.params.iv
```

`single_pass_iff` checks the round 2 definition is unchanged and equivalent to the pointwise interface. `decodes_rows_join` splits at row 33. `enriched_reads` is unconditional for rows below 40, by the existing actual-frame read theorem and `FinalDecoding.chain_enriched`. `single_pass_of_decodes` uses the exact enriched view `(run.1, ((i.statement, (enrich w i).proof), true))`: `hit_implies_chain` contradicts the clean branch's excluded classifier event, and `nodeC_clean_failure` then supplies the existing `2^-126` term. Rejection has failure observable zero. The two collision indicators and the classifier indicator remain separate.

The only conditional hypothesis in p2 is `DecodesRowsNodeCAt iv 0 40`, explicitly required by the lead correction. Lane rr-ksw discharges rows 0–32 and lane rr-ksh rows 33–39. p1 takes the two corresponding row-range hypotheses; p3 universally quantifies the same hypothesis. The fixed-iv corollary needs it only at `SelectedTranscriptParams.params.iv`. The helper `enriched_reads` assumes only its row bound and displayed first-cell identity. The equivalence has no hypotheses.

`AspisRRKS3Campaign.lean:86` and `AspisRRKS17Collision.camp_collision_mass` use only the campaign's own `SelectedTranscriptParams.params.iv`; those proofs do not use another iv.

Validation: focused X20 compiles and axiom audits are in `RR-KSP-ROUND3-RECEIPTS.json`. The first assembly attempt exited 1 at the default heartbeat bound while unifying the transcript-hit application; no successful top theorem was emitted by that attempt. Its replacement keeps the large composed model definitions locally opaque and exits 0 at the same resource limits. All established top theorems report only `propext`, `Classical.choice`, `Quot.sound`. No package replay or unchanged regression was run.

For p4, `row31_enriched_recovery` now transports the named recovery obligation to every displayed first cell of the enriched row-31 sampler, using the table strictly before that address's first read on the actual log. Its only unproved hypothesis is the exact imported `AspisRR.RoundKSW1.RecoveryAt31`, assigned to the read-order/recovery lanes; acceptance, budget and exclusion of the same two events are the clean-run premises. `accepted_clean_shapes` derives original and enriched `Format`, tag `2`, and original and enriched `LatePayload` from that accepted clean run, with no recovery hypothesis. These facts are not assumed by the assembly.

The first shape attempts exposed a kernel reduction of a concrete 40-row transcript while transporting the tag. The replacement proves the projection on an arbitrary erased prefix and then transports an arbitrary row count symbolically; the concrete shape application exits 0. Two intermediate generic attempts were stopped with exit 143 to restructure this proof. Other failed attempts were namespace-resolution errors or a default kernel timeout. No failed attempt is credited as a theorem; successful source hashes and audits are separate receipt entries.

The p4 helper statements are:

`lean/refine/AspisRRKSP3RowsGeneric.lean:23`:

```lean
theorem guard_take33_tag (tr : RawCutTranscriptRun.ErasedPrefix)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33 tr)) : tr.statement.tag = 2
```

`lean/refine/AspisRRKSP3RowsGeneric.lean:29`:

```lean
theorem transcript_guard_tag (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf n)))) :
    pub.tag = 2
```

`lean/refine/AspisRRKSP3RowsGeneric.lean:39`:

```lean
theorem enriched_shapes_of_checks (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (w : CanonicalCutEnrichedTranscript.Words)
    (checks : AspisChecksR33 pub
      (transcriptR33 (pr D) s H pub (RawCutTranscriptRun.proof w pf) 40).rounds)
    (tag : pub.tag = 2) :
    RWireCheckedFormat.Format pf ∧
    RWireCheckedFormat.Format (RawCutTranscriptRun.proof w pf) ∧ pub.tag = 2 ∧
    FinalShape.LatePayload pf ∧ FinalShape.LatePayload (RawCutTranscriptRun.proof w pf)
```

`lean/refine/AspisRRKSP3RowsShape.lean:25`:

```lean
theorem accepted_clean_shapes (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let i
```

`lean/refine/AspisRRKSP3RowsRecovery.lean:23`:

```lean
theorem row31_enriched_recovery (recovery : AspisRR.RoundKSW1.RecoveryAt31)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ a,
        firstCell (chainR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
          (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
            (input (canon P) H)).proof 31) = some a →
        AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
          (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
          (OraclePortAllSelectedRecoveryC6.tag k.val) (OraclePortAllSelectedRecoveryC6.width k.val)
          (BinMultiproof.slots 18 (OraclePortSelectedDraft.index q k.val pos))
          (OraclePortBatchDraft.committedRoot p k.val) =
            some (OraclePortPackedChoiceC4.payload p k.val pos, OraclePortAllSelectedRecoveryC6.salt p k.val pos)
```

The generic tag helpers assume the displayed admission guard, and the generic shape helper assumes the existing `AspisChecksR33` checks and tag; `accepted_clean_shapes` discharges them through `canonical_nodeC_checks_or_collision` and `accepted_guard`. They are local symbolic helpers, not extra assumptions on the campaign.

Stopped at the p4 decoding application: `RecoveryAt31 → DecodesRowsNodeCAt iv 31 33` remains open. The exact next obligation is to prove `decFinal` and its `bfollow` equality at the actual first-read tables for these two enriched rows. The legacy completion template restores table-derived words via `LiteralTableWordChoiceBin.choose`; round 95's node-parameterized recovery and the recovery result above do not yet establish this fixed decoder's full reconstruction. No equality between the legacy and nodeC tables is assumed, no premise is added to p1–p3, and no new event or charge is claimed. Row-32 transport and the full decoder completion remain to be established.

The result is scoped to the nodeC model against the node-tag-20261123 emission: source c88da9f6fbd, extraction 6e52deafce8, lexical call-graph check c00a8de6d66. The 66-byte node layout is `0x12 || left || 0xFF || right`. This is not a pin of record; fixtures and devnet deployment remain open. Measured public lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. No campaign figure is claimed, and the ask/honest route-mass obligation remains with the campaign lane.

The landing check exits 0.

Status: target not yet established.
