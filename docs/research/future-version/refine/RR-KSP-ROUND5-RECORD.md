Proved one generic theorem for every R1 row 0..32 at iv0, including the requested rows 21..25 and 3..9. No new event, no underived premise, and no change to capMax or verifierCharge40. Remaining handoff: join this range with rr-ksh's proved rows 33..39 through the existing single-pass and campaign assembly. No decoding row below 33 remains open at the campaign IV.

# RR-KSP round 5

Obligation advanced: the D4 campaign theorem. These are model theorems at `iv0 := SelectedTranscriptParams.params.iv`; they are not source-to-model refinement or a release security claim. `NodeDec`, `wordsFromRun`, and `decision separatedNode` all use the same `RoundKS23.node`. The shared KSW4 definitions are used without name, type, or argument-order repairs.

Read round 4 first; no round 5 record existed. The arbitrary-IV continuation in that record is superseded by the lead's protocol-IV priority. Reused its compiled query completion and cut stability; did not replay its work. Fetched and merged future-version and all four other soundness branches before proof work. Refetched rr-ksw, rr-ksc and rr-ks before the generic R1 extension and again before the requested range corollaries; the pushed records still left their respective low-row decoding work open. Rather than prove individual rows, this round extends the accepted component-wise restoration argument generically. The already-proved row 0 and query rows are included by generality, not separately reproved as new row cases.

`AspisRRKSP5Words.lean:20`, `r1_choose_agrees`, proves precisely the restoration premise for all `n < 33`. C1 is aligned with its row-0 cut; C2 is aligned with its own row-2 commitment cut only when `2 ≤ n`; the final word is aligned with its own row-30 commitment cut only when `30 ≤ n`. The ordering is an actual first-occurrence ordering, from `RoundKS115.rows_before`, with equality allowed at the commitment row itself and `row31_before32` at the final R1 row. `RoundKSP4.nodeC_table_later` compares each entire recovery map to that tree's commitment cut, including `none` results. Consequently selected-path existence from round 112 need not be invoked again: the stronger whole-map stability already gives exactly the committed components that restoration consumes. No recovery from the future query cut is used for an earlier row, and no equality for an uncommitted word is assumed.

`AspisRRKSP5Follow.lean:22`, `decodes_r1_protocol_iv`, combines that premise with the existing protocol-IV raw completion and public selection. It preserves the prover prefix, repeated reads, and the terminal suffix using `original_split_r1`, `tableBefore_append`, and `bfollow_append_of_some`. Line 117, `decodes_r1_NodeDec_protocol_iv`, uses successful R1 dispatch to prove the exact corrected interface for `NodeDec` on every row 0..32. The helper is generic in the row, decoder D, prover P and oracle H; the final decoder is the mandated nodeC decoder.

`AspisRRKSP5Middle.lean:8` proves exactly `DecodesRowsDecAt NodeDec iv0 21 26`, and `AspisRRKSP5Low.lean:8` proves exactly `DecodesRowsDecAt NodeDec iv0 3 10`. Each range was compiled on its own after the generic dependency. New coverage beyond the reused accepted rows is 1..30, including the row-26 reseed and row-30 commitment. Both assigned ranges are complete.

Hypotheses: the generic word helper has the displayed acceptance, first-read budget and two existing collision exclusions. The decoding theorems have no external premise: the same four antecedents are exactly those quantified inside `DecodesRowsDecAt`, together with the row bound and first-cell equality. Format, tag 2, commitment-message syntax, root targets, and first-occurrence ordering are derived. No proposition restricting submitted inputs or query bytes, structural decoder premise, `RecoveryAt31` hypothesis, or `WordsAligned` hypothesis was introduced. Round 116's recovery remains unconditional; it is inherited through the reused round-4 dependency rather than reinstated as an assumption.

Validation: `RR-KSP-ROUND5-RECEIPTS.json` records every cited compile, including failed elaboration attempts and the changed-source replacements, with exact module/source hash, source revision, attempt, exit, wall time, peak RSS, zero swap, cgroup cap, axiom output, path-list hash and ordered relative `LEAN_PATH`. All four final modules have exit-0 receipts. Every successful theorem reports only `propext`, `Classical.choice`, and `Quot.sound`. Jobs ran one at a time in this lane's X20 overlay under the unchanged 8 GiB cap and zero swap; the maximum successful RSS was 4,433,964 KiB. Existing dependency objects were reused by reference; no full manifest or unchanged successful compile was repeated. All jobs started by this round finished.

The next consumer is `RoundKSC4.single_pass_of_ranges` / `campaign_final_of_ranges`: restrict `decodes_r1_NodeDec_protocol_iv` to 0..31, reuse the accepted 31..33 result, and supply rr-ksh's 33..40 result. This round stops at the unconditional protocol-IV R1 decoding result and does not add a duplicate campaign assembly. The earlier separate-mass and numerical campaign results are unchanged; no new mass or coefficient is introduced here.

Scope: nodeC model against node-tag-20261123, source c88da9f6fbd, extraction 6e52deafce8, lexical call-graph check c00a8de6d66. Its node layout is `0x12 || left || 0xFF || right` (66 bytes). This is not a pin of record; fixtures and devnet deployment remain open. Measured public lengths are 1520 and 1524. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Full statements

All new statements are in namespace `AspisRR.RoundKSP5`. Opened namespaces are those in the source files. The shared proposition `DecodesRowsDecAt` is unchanged.

`lean/refine/AspisRRKSP5Words.lean:20`:

```lean
theorem r1_choose_agrees (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (n : Nat) (hi : n < 33) (a : Bytes)
    (first : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement (input (canon P) H).proof n) = some a) :
    let chosen := AspisRR.RoundKS95.choose AspisRR.RoundKS23.node a
      (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) (input (canon P) H).stored H
        (input (canon P) H).statement (input (canon P) H).proof n))
      (LiteralTranscript.erase ((input (canon P) H).proof n))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
    chosen.c1 = w.c1 ∧ (2 ≤ n → chosen.c2 = w.c2) ∧
      (30 ≤ n → chosen.final = w.final)
```

`lean/refine/AspisRRKSP5Follow.lean:22`:

```lean
theorem decodes_r1_protocol_iv :
    DecodesRowsDecAt (decR1 AspisRR.RoundKS23.node) SelectedTranscriptParams.params.iv 0 33
```

`lean/refine/AspisRRKSP5Follow.lean:117`:

```lean
theorem decodes_r1_NodeDec_protocol_iv :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 33
```

`lean/refine/AspisRRKSP5Middle.lean:8`:

```lean
theorem decodes_rows21_25_protocol_iv :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 21 26
```

`lean/refine/AspisRRKSP5Low.lean:8`:

```lean
theorem decodes_rows3_9_protocol_iv :
    DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 3 10
```

Landing check exits 0.

Status: target not yet established.
