No new event or undischarged premise; `capMax` and `verifierCharge40` are unchanged. Proved the fixed-state collision bridge (h1) and `decodes_rows_final_iv0 : DecodesRowsDecAt NodeDec iv0 33 40` (h2). All seven rows 33–39 are closed at `iv0 := SelectedTranscriptParams.params.iv`; the single-pass and campaign composition remain outside this round's result.

# RR-KSH round 5: final-row decoding at the protocol IV

Obligation: this model theorem discharges the final-row decoding component needed by the D4 campaign theorem. The lead's 12:40 ruling replaces the earlier arbitrary-IV and interim hash-work requests. No arbitrary-IV raw bridge, source refinement, campaign figure, real-program result or bit figure is claimed.

## Continuation and interface

Read `RR-KSH-ROUND4-RECORD.md` first; no round-5 record existed. Continued precisely at its successful raw parsing/following gap. Fetched the three soundness lanes and `origin/future-version`; the required future-version merge was already included. Reused the corrected `AspisRR.RoundKSW4` statement already merged in round 4, unchanged, and its existing lane-local object. No imported dependency source changed and none was recompiled. No earlier file was edited.

The decoder is exactly shared `NodeDec = NodeDecOf RoundKS23.node`, with the same node function as `wordsFromRun` and `decision separatedNode`. No definition, name, type or argument-order repair was needed. The round-4 restoration and dispatch theorems are reused, rather than proved again. Unconditional `RoundKS116.recovery_at31` remains available; no recovery or other-lane target is introduced as a hypothesis.

## h1: existing events cover the raw bridge

`BinCombinedMerkleCollision.Coll iv Q v` abbreviates `BinRawByteCollisionTargets.event iv Q v`, whose body is exactly

```lean
hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable v.1
```

Thus at the required protocol IV the interface's combined collision exclusion is already the raw bridge's input exclusion. In `AllAddressCollision.bad`, the first arm is equality of the fresh answer with `iv`; the second is equality with a previous table output; the five parsed-target arms include trailing state (selector 2) and leading duplex state (selector 4). Both the fixed-initial-state arm of `badColl` and the trailing-state exclusion are covered on the same log. There is no new event and no additional mass term to evaluate at either requested Q.

In namespace `AspisRR.RoundKSH5`, `AspisRRKSH5Collision.lean:18`, `raw_collision_excluded`, proves this definitional implication for every IV and view. `bridge_exclusions` at line 23 applies the existing raw bridge to derive both address-level exclusions at `iv0`. Its hypotheses are trace consistency, the read budget and the existing combined collision exclusion. On an actual run consistency is `FS.eval_consistent`; acceptance and the nodeC exclusion are not needed for this implication. `prefix_exclusions` at line 37 derives the budget and raw exclusion on the entire prover-plus-40-row prefix from those of the full nodeC run, using the already proved prefix split. No prover reads are removed or restricted.

## h2: raw completion and the final decoder

`AspisRRKSH5Raw.lean:23`, `raw_final_follow`, proves successful final-branch parsing and following for every row 33–39 on the actual full nodeC log. It first invokes the existing completed raw parser/follow theorem on the actual prover prefix; first-read table equality and append stability extend its follow to the whole log. Round 4's `fin_retarget_follow` then changes restoration to the specified node chooser, and erasing the legacy enriched output gives the actual erased prefix, message and challenge. This route uses no equality between legacy and nodeC word recovery.

The helper is quantified over an arbitrary restoration node, decoder, prover and oracle. Its syntax premises are Format, LateLiteral and tag 2, plus the existing budget and combined collision exclusion at `iv0`; the row bounds and firstCell equation identify the requested frame. These are local parser inputs, not surviving premises in the deliverable.

`AspisRRKSH5Final.lean:19`, `decodes_rows_final_iv0`, has the exact shared-interface conclusion, with no theorem parameter:

```lean
theorem decodes_rows_final_iv0 :
    AspisRR.RoundKSW4.DecodesRowsDecAt AspisRR.RoundKSW4.NodeDec iv0 33 40
```

Its universally quantified decoder, prover, oracle and Q have exactly the four existing interface premises: actual canonical nodeC acceptance, a first-read budget, exclusion of the nodeC targeted event, and exclusion of the combined collision event. Format and tag are derived with round 3's accepted-run shape theorem; LateLiteral follows from the accepted late-payload shape and canonicalisation. The enriched frame's firstCell equals the base frame's firstCell. Round 4 supplies exact actual-output restoration and `NodeDec` dispatch. There is no separate parser, word-equality, follow, recovery, ordering, initial-state-equality or adversary-shape hypothesis.

Rows remaining in the requested interval: none. The theorem is a model decoding result, not a single-pass failure bound or a campaign theorem. The next composition is to use this range with the other lanes' corrected-decoder ranges in the single-pass theorem at `iv0`, then the campaign theorem.

## Validation and scope

`RR-KSH-ROUND5-RECEIPTS.json` gives all five focused compile attempts. The collision module compiled first, the raw completion module second, and the final bridge last. Two elaboration failures were corrected in their new round-5 sources: a private erasure helper was replaced by its explicit tuple, and the final dispatch table argument was made explicit. Each final source has a clean exit-0 X20 compile and an axiom audit reporting only `propext`, `Classical.choice`, `Quot.sound`.

Each compile used the ordinary 8 GiB cgroup cap, 6 GiB high threshold, zero swap, one Lean worker and the existing lane overlay followed by the read-only overlays and X20 roots. All search-path entries and the committed path-list hash are in each receipt. Sources were committed before compilation. No unchanged compile, package-wide replay or full regression was repeated. No background job remains. landing check exits 0.

These model results concern the item-29 emission recorded at `6e52deafce8`, source `c88da9f6fbd`, with lexical call-graph record `c00a8de6d66`: binary nodes use the 66-byte `0x12 || left || 0xFF || right` layout. The lexical check is not a Lean refinement or a pin of record; fixtures and devnet deployment remain outstanding. Measured public lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

## Full statements

The following signatures use the namespace opens in the corresponding source. `iv0` is the protocol IV above.

### AspisRRKSH5Collision.lean:18

```lean
theorem raw_collision_excluded {O : Type} (iv : State) (Q : Nat)
    (v : View Bytes State O) (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v) :
    ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable v.1
```

### AspisRRKSH5Collision.lean:23

```lean
theorem bridge_exclusions (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv0 Q (tr, ())) :
    (¬ hitsBad (badColl SelectedTranscriptParams.params Q) emptyTable
      (RawBoundedTrace.trace SelectedTranscriptParams.L tr)) ∧
    (¬ hitsBad (ParsedStateCollision.bad
      (TrailingStateFrame.tailState (L := SelectedTranscriptParams.L)) Q) emptyTable
      (RawBoundedTrace.trace SelectedTranscriptParams.L tr))
```

### AspisRRKSH5Collision.lean:37

```lean
theorem prefix_exclusions (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv0 Q
      (eval H (HitMass.original D (decision separatedNode) P))) :
    firstReads emptyTable (FinalRun.proverPrefix D P H) ≤ Q ∧
    ¬ hitsBad (AllAddressCollision.bad iv0 BinRawByteCollisionTargets.pred Q)
      emptyTable (FinalRun.proverPrefix D P H)
```

### AspisRRKSH5Raw.lean:23

```lean
theorem raw_final_follow (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat)
    (format : RWireCheckedFormat.Format (input P H).proof)
    (late : FinalLiteral.LateLiteral (input P H).proof)
    (tag : (input P H).statement.tag = 2)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv0 Q
      (eval H (HitMass.original D (decision separatedNode) P))) :
    let run := eval H (HitMass.original D (decision separatedNode) P)
    let i := input P H
    ∀ n a, 33 ≤ n → n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some a →
      ∃ own pend g,
        AspisRR.RoundKS95.fin node n a (tableBefore emptyTable run.1 a) = some (own,pend,g) ∧
        bfollow g (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) = some
          (RawLiteralDecoderDensity.restore
            (AspisRR.RoundKS95.choose node a (tableBefore emptyTable run.1 a))
            (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n),
              LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n),
              (eval H (chainR33 (pr D) i.stored H i.statement i.proof n).toProgram).2))
```

### AspisRRKSH5Final.lean:19, expanded shared-interface conclusion

```lean
∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat),
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    run.2.2 = true → firstReads emptyTable run.1 ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad iv0 AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1 →
    ¬ BinCombinedMerkleCollision.Coll iv0 Q run →
    ∀ n a, 33 ≤ n → n < 40 →
      firstCell (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n) = some a →
      ∃ own pend g,
        AspisRR.RoundKSW4.NodeDec a (tableBefore emptyTable run.1 a) = some (own, pend, g) ∧
        bfollow g (traceFrom run.1 a) own pend (tableBefore emptyTable run.1 a) =
          some (transcriptR33 (pr D) i.stored H i.statement (enrich w i).proof n,
            effectiveMessage D i.stored H i.statement (enrich w i).proof n,
            (eval H (chainR33 (pr D) i.stored H i.statement (enrich w i).proof n).toProgram).2)
```

Stopped after completing h1 and h2, including all rows 33–39 at iv0. Status: target not yet established.
