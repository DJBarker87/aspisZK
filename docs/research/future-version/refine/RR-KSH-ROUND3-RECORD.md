# RR-KSH round 3: final-row decoding prerequisites

Proved final-row syntax, final decoder dispatch, prefix restoration, and first-read order from row 32 through row 39, for every iv. The requested `decodes_rows_final : RecoveryAt31 → ∀ iv, DecodesRowsNodeCAt iv 33 40` remains open for all seven rows. The missing step is final-frame word-choice alignment for the requested legacy `decFinal`; no additional event or adversary restriction is introduced. The row-31-to-row-32 first-read link also remains to be supplied before applying row-31 recovery to these cuts.

Obligation: this model work advances the final-row decoding component of the D4 campaign theorem. It establishes neither the single-pass theorem nor the campaign theorem, source refinement, or a numerical security result.

## Interface and dependency reuse

Read the round-2 record first; no earlier recovery or frame-membership theorem was replayed. Round-3 record did not yet exist. Fetched RR-KSW three times, at five-minute intervals; the shared `AspisRRKSW3Statement.lean` was present on the third fetch. Merged that interface from RR-KSW and imported it unchanged. No local replacement interface was defined. Its two definitions are `AspisRR.RoundKSW3.DecodesRowsNodeCAt` and `SinglePassNodeCAt`. The imported RR-KSW statement modules were compiled into this lane's own overlay. Earlier dependency objects were reused by reference.

Merged the available main-lane accepted-read dependencies and `origin/future-version` was already included. Round 2's `AspisRRKSH2Recovery.recovery_at_31` remains conditional on `AspisRR.RoundKS114.CommitBeforeQuery`; this round neither re-proves it nor assumes it for the results below. `RecoveryAt31` is not needed for the syntax, dispatch, restoration or final-row chronology established here. It has not been removed from an established decoding theorem, because that theorem remains open.

## Established claims

All names below are in `AspisRR.RoundKSH3`. All statements are model theorems.

- `AspisRRKSH3Shape.lean:16`, `accepted_final_shape`: derives tag 2, original and enriched Format, enriched LatePayload, enriched LateLiteral and enriched Valid40. Its only hypotheses are actual canonical nodeC acceptance, a first-read budget, exclusion of the existing nodeC targeted-hit event and exclusion of the existing combined collision event. Checks come from round 86; canonicalisation gives literal payload constructors. No Format, tag or late shape is assumed.
- `AspisRRKSH3Shape.lean:56`, `accepted_final_messages`: derives literal effective payload messages at each row 33 through 39, including internally derived row 33, under the same hypotheses.
- `AspisRRKSH3FinalRows.lean:15`, `accepted_final_dispatch`: the actual enriched frame has finalRow n and the requested decFinal dispatches to fin n at every table, for each row 33 through 39. Same hypotheses, plus the permitted row bounds and the row's firstCell equation. This is dispatch equality; it does not prove successful decoding or bfollow.
- `AspisRRKSH3FinalRows.lean:45`, `accepted_final_prefix_restore`: for every restoration Words and every n ≤ 40, restoration of the erased enriched prefix equals enrichment of that prefix. Same accepted-run hypotheses. This settles the literal-prefix part of the old final decoder argument independently of the word chooser.
- `AspisRRKSH3Order.lean:16`, `original_prefix_split`: for any node function, the actual run extends the pointwise effective 40-row prefix; no hypothesis or adversary restriction.
- `AspisRRKSH3Order.lean:31`, `prefix_state_before`: on a consistent budgeted trace outside the existing nodeC event, two recorded inputs are ordered if the second input's first 32 bytes encode the first input's oracle answer. This uses existing selector 4, with no extra target.
- `AspisRRKSH3Order.lean:44`, `final_adjacent`: adjacent ordinary frames n,n+1 with 32 ≤ n and n+1 < 40 are ordered in the actual nodeC run. Hypotheses are the existing budget and nodeC exclusion plus the two erased-payload shapes. These generic shape hypotheses are discharged in the accepted-run theorem.
- `AspisRRKSH3Order.lean:78`, `accepted_final_order`: for any 32 ≤ lo < hi < 40, the actual run's effective frames lo and hi are ordered. Only acceptance, budget and the two existing event exclusions are assumed; payload shape is derived. This does not cover query row 31.

## Remaining decoder obligation

The exact requested interface continues to use `AspisRows40.FinalStarts.decFinal`, whose final branch restores with `LiteralTableWordChoiceBin.choose`. That chooser uses the old node grammar. Round 95 instead defines `AspisRR.RoundKS95.decoder node` and its node-parameterised final branch; `decoder_old` identifies only its `nodeInput` instance with decFinal. Round 94's `nodeC_recorded_table_mismatch` proves the two node tables differ on a singleton nodeC log. It is a reused counterexample to unconditional table equality, not a counterexample to the full accepted-run statement requested this round.

The unresolved word-choice equation at each actual final frame a and first-read table T is:

```lean
LiteralTableWordChoiceBin.choose a T
  (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n))
  (LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n)) = w
```

Here i and w are exactly the canonical input and nodeC run words in DecodesRowsNodeCAt, and T is tableBefore emptyTable run.1 a. The ordered-cut recovery tool from round 2 concerns `recoverFromTable node`; it does not change the legacy chooser's grammar. No equality between those grammars was assumed, and no replacement decoder was substituted into the shared interface. A complete accepted-run counterexample to that interface has not been established. The next deliverable is the final-frame decoder/word correspondence, resolving this grammar issue explicitly, together with the query-row link if RecoveryAt31 is used. All rows 33–39 remain open as DecodesRowsNodeCAt conclusions.

## Validation and scope

`RR-KSH-ROUND3-RECEIPTS.json` records every focused compile attempted this round, including the three failed local drafts and their changed-source replacements. Each final source has an exit-0 X20 compile and its own axiom audit; all final theorems use only propext, Classical.choice and Quot.sound. Each compile used the 8 GiB cgroup cap with no swap; no limits were raised. No unchanged compile or full manifest was repeated. No background build remains.

These model statements concern the item-29 emission recorded at 6e52deafce8, from source c88da9f6fbd, with lexical call-graph evidence c00a8de6d66. This is not a pin of record; fixtures and devnet deployment remain outstanding. Measured P is 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

## Full new theorem statements

The signatures below use the namespaces opened in their source files. Their hypotheses are exactly as enumerated above.

### AspisRRKSH3Shape.lean

```lean
theorem accepted_final_shape (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    i.statement.tag = 2 ∧ RWireCheckedFormat.Format i.proof ∧
      RWireCheckedFormat.Format (enrich w i).proof ∧
      FinalShape.LatePayload (enrich w i).proof ∧
      FinalLiteral.LateLiteral (enrich w i).proof ∧
      FinalLegacy.Valid40 (enrich w i).proof

theorem accepted_final_messages (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n, 33 ≤ n → n < 40 → ∃ b,
      effectiveMessage D i.stored H i.statement (enrich w i).proof n = .payload b

```

### AspisRRKSH3FinalRows.lean

```lean
theorem accepted_final_dispatch (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n a, 33 ≤ n → n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
      AspisRows40.Starts.finalRow a = some n ∧
      ∀ T, AspisRows40.FinalStarts.decFinal a T = AspisRows40.FinalByte.fin n a T

theorem accepted_final_prefix_restore (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ (W : CanonicalCutEnrichedTranscript.Words) n, n ≤ 40 →
      LiteralDecoderEnrichment.restorePrefix W (LiteralTranscript.erasePrefix
        (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n)) =
      CanonicalCutEnrichedTranscript.enrichPrefix W
        (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n)

```

### AspisRRKSH3Order.lean

```lean
theorem original_prefix_split (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (HitMass.original D (decision node) P)).1 =
      (WordRun.Run40 D P H).1 ++ tail

theorem prefix_state_before (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable tr)
    (a b : Bytes) (ha : Read tr a) (hb : Read tr b)
    (hpref : b.take 32 = bytes (H a)) : Before tr a b

theorem final_adjacent (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (n : Nat) (hlo : 32 ≤ n) (hhi : n + 1 < 40)
    (here : ∃ b, LiteralTranscript.erase ((WordRun.Run40 D P H).2.1.2 n) = .payload b)
    (next : ∃ b, LiteralTranscript.erase ((WordRun.Run40 D P H).2.1.2 (n+1)) = .payload b) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D H (WordRun.Run40 D P H).2.1.1 (WordRun.Run40 D P H).2.1.2 n)
      (frame D H (WordRun.Run40 D P H).2.1.1 (WordRun.Run40 D P H).2.1.2 (n+1))

theorem accepted_final_order (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    ∀ lo hi, 32 ≤ lo → lo < hi → hi < 40 →
    Before (eval H (HitMass.original D (decision separatedNode) (canon P))).1
      (frame D H (WordRun.Run40 D (canon P) H).2.1.1 (WordRun.Run40 D (canon P) H).2.1.2 lo)
      (frame D H (WordRun.Run40 D (canon P) H).2.1.1 (WordRun.Run40 D (canon P) H).2.1.2 hi)

```

Stopped before successful final-row decoding and bfollow. Status: target not yet established.
