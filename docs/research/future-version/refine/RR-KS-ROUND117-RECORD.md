# RR-KS round 117: later-cut order and recovery

Proved n1 (first-read order through rows 31–39), n2 (unconditional RecoveryAtRow n for 31 ≤ n < 40), and n3 (decoder-generic single-pass assembly). The classifier event is now hitsChain3 dec, specialising to the corrected NodeDec; the all-row DecodesRowsDecAt premise remains CONDITIONAL, assigned to rr-ksw for rows 0–32 and rr-ksh for rows 33–39. No additional event, adversary restriction, or change to capMax or verifierCharge40 is introduced. The changed decoder's charge/mass transport and resulting campaign remain open. RoundKS23.node is the same node function used by wordsFromRun, decision separatedNode and NodeDec.

Obligation: these model theorems advance the read-order, later-cut recovery and single-pass assembly components of the D4 campaign theorem. They establish neither source refinement nor the campaign theorem. The real program and any bit figure are out of scope. The model concerns the item-29 emission at 6e52deafce8 from c88da9f6fbd, with lexical call-graph evidence c00a8de6d66; this is not a pin of record, and fixtures and devnet deployment remain outstanding.

Read round 116 first and reused its unconditional recovery_at31. There was no round-117 record or uncommitted attempt. Preserved the stopped launch's merge. The future-version merge was already included. Reused the merged rr-ksh round-3 adjacent-row theorem; its missing Shape and Order objects were compiled only into this lane's overlay. Fetched rr-ksw twice; the corrected round-4 interface was present on the second fetch and merged unchanged. Read and merged rr-ksp round-3 assembly before porting it. No changes were made to any earlier source; only the merged prerequisites and new round-117 files were used. The round-4 shared definitions were imported without repairing names, types or argument order.

## Item n1

`AspisRRKS117Query.lean` proves `query_endpoint_before` by symbolic induction over the query advances. The eight-pair continuation theorem selects an advance output, including the sampler error case. `query_before_rho` identifies those reads in the actual accepted run and the row-32 input's selector-4 target. It assumes only acceptance, the first-read budget, and exclusion of the existing nodeC targeted-hit event; no query restriction is added.

`AspisRRKS117Order.lean` proves `rows_before32` with the unchanged round-115 premises. `accepted_late_payload` derives submitted rows 34–39's erased payload constructors directly from parseReachedS/AlignedCert. `accepted_payloads` also covers row 32 and internally derived row 33. Thus `later_rows_before` can reuse rr-ksh's final_adjacent for arbitrary provers without its canonical-prover wrapper or combined-collision exclusion. `query_before_later` covers 31 < n < 40, and `commitment_before_later` covers every tree and 31 ≤ n < 40. Its early commitment frame is exactly round 115's frame at OraclePortReachedRootsC6.frameRow k; `frameAt_early` identifies the effective decoder-view frames at rows below 33.

All order theorem hypotheses are acceptance, the first-read budget, and the existing targeted-hit exclusion, plus the displayed row bounds. Parser-shape theorems assume acceptance only. Consistency in query_endpoint_before is supplied by FS.eval_consistent at the actual-run call site. Its abstract read and endpoint-target premises are derived in query_before_rho. These are model statements with unrestricted prover and oracle quantifiers.

## Item n2

`AspisRRKS117Recovery.lean` defines RecoveryAtRow n by the verbatim RecoveryAt31 body with only the firstCell row changed from 31 to n. RecoveryAtRow_31 proves definitional equality to the earlier proposition. recovery_at_row proves it unconditionally for 31 ≤ n < 40: it instantiates recovery_at31, derives the actual late frame and query_before_later, and applies rr-ksh round 2 recovery_later_cut. The targeted-hit and combined-collision disjuncts are exactly the existing events. The theorem has no other hypothesis or adversary restriction; acceptance and budget remain inside the proposition, as before. All decoder, prover, oracle and iv quantifiers are unchanged.

## Item n3

`AspisRRKS117Hit.lean` ports AspisR33.CleanRun.hit_implies_chain to an arbitrary AspisRows40.Starts.BDec. Its only data premises are actual start-address membership, the explicitly defined pointwise decoding/bfollow statement Decodes40Dec, and the transcript hit. It calls the generic StartChargeHit.hit_implies_chain directly. It supplies ChainsRead (AspisRows40.Protocol.protocol D) from the existing sampler theorem, audited again as chains_read.

Exactly which decoder property is needed: the pointwise Decodes40Dec property, supplied by DecodesRowsDecAt in the actual-run assembly. There is no further BDec property. ChainsRead quantifies every sampler row, prefix and message and states that its firstCell is not none; it is independent of the classified decoder dec. Therefore the same proved chains_read supplies this premise for NodeDecOf node for every node, as used in the compiled single_pass_NodeDecOf specialization. The LiteralByteProtocol.Decoder parameter D is unchanged and universally quantified.

`AspisRRKS117Assembly.lean` ports rr-ksp round 3's separate_events argument and enriched_reads, replacing only its fixed legacy hit adapter with the generic adapter. single_pass_of_decodes states, for every dec and iv, DecodesRowsDecAt dec iv 0 40 → SinglePassDecAt dec iv. Both interfaces are exactly rr-ksw round 4's shared definitions. single_pass_NodeDecOf specializes to NodeDecOf node, and single_pass_NodeDec to NodeDecOf RoundKS23.node. decodes_rows_join joins the two row ranges without changing their hypotheses. Acceptance and both existing event exclusions are used internally exactly as in the shared interface; the failure residual remains 1/(2:ℚ)^126. No collision or classifier mass is combined with the failure term.

The all-row decoding premise is not discharged here: rr-ksw owns rows 0–32 and rr-ksh owns rows 33–39. It is the named Prop-valued shared definition DecodesRowsDecAt, universally quantified over D, P, H and Q, with no structure carrying the assembly conclusion. This round proves the requested implication and its specializations, not unconditional SinglePassDecAt NodeDec. The legacy campaign/weight theorems are not silently reused for the new event.

## Validation

Focused X20 attempts and axiom audits are recorded in RR-KS-ROUND117-RECEIPTS.json, including failed drafts and changed-source replacements. Every final theorem uses only propext, Classical.choice and Quot.sound. Each compile used an 8 GiB cgroup cap, no swap, and the read-only dependency overlay by reference. The first shared-interface compile encountered a missing AspisRRKSW2Statement object; that unchanged imported module was compiled into this overlay and the interface then compiled with the changed dependency environment. Imported modules with existing dependency objects were reused. No unchanged compile or full manifest was repeated. No background job remains.

Landing check exits 0. Stopped after all three requested items. The next deliverable is the concrete NodeDec all-row decoding join, followed by the new event’s charge/mass transport and campaign assembly. Status: target not yet established.

## Full theorem statements

AspisRRKS117Query.lean:21

```lean
theorem prefix_before (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr)
    (a b : Bytes) (ha : Read tr a) (hb : Read tr b)
    (target : AspisRR.RoundKS60.nodeCTarget 4 b = some (H a)) : Before tr a b
```

AspisRRKS117Query.lean:32

```lean
theorem query_endpoint_before {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (H : Bytes → State) (iv : State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr)
    (a b : Bytes) (ra : Read tr a) (rb : Read tr b)
    (reads : ∀ j, j < 8 → Read tr
      (advanceA p (QuerySampler.state p (fun x => H x.toBytes) (H a) j)).toBytes)
    (target : AspisRR.RoundKS60.nodeCTarget 4 b = some
      (QueryFirstRead.result p (fun x => H x.toBytes)
        (QuerySampler.state p (fun x => H x.toBytes) (H a))).2) :
    Before tr a b
```

AspisRRKS117Query.lean:66

```lean
private theorem mapped_eval {Cv : Type} {L : Nat} (H : Bytes → State)
    (s : Sampler (Addr L) State (TranscriptView.Challenge Cv)) :
    eval H (ProgramSamplerMap.map Addr.toBytes s).toProgram =
      mapView Addr.toBytes (eval (fun a => H a.toBytes) s.toProgram)
```

AspisRRKS117Query.lean:74

```lean
theorem query_before_rho (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H 31) (frame D P H 32)
```

AspisRRKS117Order.lean:25

```lean
theorem frameAt_early (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (hn : n < 33) : frameAt D P H n = frame D P H n
```

AspisRRKS117Order.lean:37

```lean
theorem accepted_late_payload (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    FinalShape.LatePayload (input P H).proof
```

AspisRRKS117Order.lean:55

```lean
theorem accepted_payloads (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (n : Nat) (hlo : 32 ≤ n) (hhi : n < 40) :
    ∃ b, LiteralTranscript.erase ((WordRun.Run40 D P H).2.1.2 n) = .payload b
```

AspisRRKS117Order.lean:75

```lean
theorem rows_before32 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (lo hi : Nat) (order : lo < hi) (bound : hi ≤ 32) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H lo) (frame D P H hi)
```

AspisRRKS117Order.lean:94

```lean
theorem later_rows_before (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (lo hi : Nat) (hlo : 32 ≤ lo) (order : lo < hi) (bound : hi < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frameAt D P H lo) (frameAt D P H hi)
```

AspisRRKS117Order.lean:120

```lean
theorem query_before_later (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (n : Nat) (hlo : 31 < n) (hhi : n < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frameAt D P H 31) (frameAt D P H n)
```

AspisRRKS117Order.lean:136

```lean
theorem commitment_before_later (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (k : Fin 3) (n : Nat) (hlo : 31 ≤ n) (hhi : n < 40) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H (OraclePortReachedRootsC6.frameRow k)) (frameAt D P H n)
```

## Recovery statement

```lean
def RecoveryAtRow (n : Nat) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true →
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q →
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 →
      ∃ frame, firstCell (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof n) = some frame ∧
      (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
        (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
      BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) ∨
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 frame)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (committedRoot p k.val) = some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos))

```

AspisRRKS117Recovery.lean:36

```lean
theorem RecoveryAtRow_31 : RecoveryAtRow 31 = AspisRR.RoundKSW1.RecoveryAt31
```

AspisRRKS117Recovery.lean:39

```lean
theorem recovery_at_row (n : Nat) (hlo : 31 ≤ n) (hhi : n < 40) : RecoveryAtRow n
```

AspisRRKS117Hit.lean:31

```lean
theorem chains_read (D : LiteralByteProtocol.Decoder) :
    ChainsRead (AspisRows40.Protocol.protocol D)
```

AspisRRKS117Hit.lean:38

```lean
theorem hit_implies_chain (dec : AspisRows40.Starts.BDec) (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView)
    (reads : ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
      a ∈ v.1.map Prod.fst)
    (hd : Decodes40Dec dec D s H v)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1 []
      (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) :
    hitsChain3 dec (AspisCharge40.classifier40 AspisOneTx.decodePairS)
      emptyTable v.1
```

Full pointwise decoding premise:

```lean
def Decodes40Dec (dec : AspisRows40.Starts.BDec) (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView) : Prop :=
  ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
    ∃ own pend g, dec a (tableBefore emptyTable v.1 a) = some (own,pend,g) ∧
      bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
        some (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 n,
          effectiveMessage D s H v.2.1.1 v.2.1.2 n,
          (eval H (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n).toProgram).2)


```

AspisRRKS117Assembly.lean:21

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

AspisRRKS117Assembly.lean:35

```lean
private theorem separate_events (x e : ℚ) (a b c : Prop)
    (he : 0 ≤ e) (hx : x ≤ 1) (clean : ¬ a → ¬ b → ¬ c → x ≤ e) :
    x ≤ indicator a + indicator b + indicator c + e
```

AspisRRKS117Assembly.lean:46

```lean
theorem single_pass_of_decodes (dec : AspisRows40.Starts.BDec) (iv : State) (decodes : DecodesRowsDecAt dec iv 0 40) :
    SinglePassDecAt dec iv
```

AspisRRKS117Assembly.lean:87

```lean
theorem single_pass_NodeDecOf (node : BinMerkle32Path.Children → Bytes) (iv : State)
    (decodes : DecodesRowsDecAt (NodeDecOf node) iv 0 40) :
    SinglePassDecAt (NodeDecOf node) iv
```

AspisRRKS117Assembly.lean:91

```lean
theorem single_pass_NodeDec (iv : State) (decodes : DecodesRowsDecAt NodeDec iv 0 40) :
    SinglePassDecAt NodeDec iv
```

AspisRRKS117Assembly.lean:94

```lean
theorem decodes_rows_join (dec : AspisRows40.Starts.BDec) (iv : State)
    (early : DecodesRowsDecAt dec iv 0 33) (late : DecodesRowsDecAt dec iv 33 40) :
    DecodesRowsDecAt dec iv 0 40
```
