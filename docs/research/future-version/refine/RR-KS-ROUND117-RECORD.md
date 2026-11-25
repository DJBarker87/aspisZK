# RR-KS round 117: later-cut order and recovery

Proved item n1: the row-31-to-row-32 first-read link, round 115 order extended through row 32, and commitment-frame order before every row n with 31 ≤ n < 40. Item n2 is also proved: unconditional RecoveryAtRow n at every row 31 ≤ n < 40, definitionally the round-116 proposition at row 31. Item n3 remains open at this landing. No new event, unproved premise, or change to capMax or verifierCharge40 is introduced. RoundKS23.node is the same node function used by wordsFromRun, decision separatedNode and the corrected NodeDec.

Obligation: these model theorems advance the read-order component of the D4 campaign theorem. They establish neither source refinement nor the campaign theorem. The real program and any bit figure are out of scope. The model concerns the item-29 emission at 6e52deafce8 from c88da9f6fbd, with lexical call-graph evidence c00a8de6d66; this is not a pin of record, and fixtures and devnet deployment remain outstanding.

Read round 116 first and reused its unconditional recovery_at31. There was no round-117 record or uncommitted attempt. Preserved the stopped launch's merge. The future-version merge was already included. Reused the merged rr-ksh round-3 adjacent-row theorem; its missing Shape and Order objects were compiled only into this lane's overlay. Fetched rr-ksw twice; the corrected round-4 interface was present on the second fetch and merged unchanged. Read rr-ksp round-3 assembly before preparing its generic port.

## Item n1

`AspisRRKS117Query.lean` proves `query_endpoint_before` by symbolic induction over the query advances. The eight-pair continuation theorem selects an advance output, including the sampler error case. `query_before_rho` identifies those reads in the actual accepted run and the row-32 input's selector-4 target. It assumes only acceptance, the first-read budget, and exclusion of the existing nodeC targeted-hit event; no query restriction is added.

`AspisRRKS117Order.lean` proves `rows_before32` with the unchanged round-115 premises. `accepted_late_payload` derives submitted rows 34–39's erased payload constructors directly from parseReachedS/AlignedCert. `accepted_payloads` also covers row 32 and internally derived row 33. Thus `later_rows_before` can reuse rr-ksh's final_adjacent for arbitrary provers without its canonical-prover wrapper or combined-collision exclusion. `query_before_later` covers 31 < n < 40, and `commitment_before_later` covers every tree and 31 ≤ n < 40. Its early commitment frame is exactly round 115's frame at OraclePortReachedRootsC6.frameRow k; `frameAt_early` identifies the effective decoder-view frames at rows below 33.

All order theorem hypotheses are acceptance, the first-read budget, and the existing targeted-hit exclusion, plus the displayed row bounds. Parser-shape theorems assume acceptance only. Consistency in query_endpoint_before is supplied by FS.eval_consistent at the actual-run call site. Its abstract read and endpoint-target premises are derived in query_before_rho. These are model statements with unrestricted prover and oracle quantifiers.

## Item n2

`AspisRRKS117Recovery.lean` defines RecoveryAtRow n by the verbatim RecoveryAt31 body with only the firstCell row changed from 31 to n. RecoveryAtRow_31 proves definitional equality to the earlier proposition. recovery_at_row proves it unconditionally for 31 ≤ n < 40: it instantiates recovery_at31, derives the actual late frame and query_before_later, and applies rr-ksh round 2 recovery_later_cut. The targeted-hit and combined-collision disjuncts are exactly the existing events. The theorem has no other hypothesis or adversary restriction; acceptance and budget remain inside the proposition, as before. All decoder, prover, oracle and iv quantifiers are unchanged.

## Validation

Focused X20 attempts and axiom audits are recorded in RR-KS-ROUND117-RECEIPTS.json, including failed drafts and changed-source replacements. Every final theorem uses only propext, Classical.choice and Quot.sound. Each compile used an 8 GiB cgroup cap, no swap, and the read-only dependency overlay by reference. No unchanged compile or full manifest was repeated. No background job remains.

Landing check exits 0. Stopped after items n1 and n2; n3 decoder-generic assembly remains to be landed. Status: target not yet established.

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
