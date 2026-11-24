Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round265.replay_rows` (`lean/refine/AspisRR265Rows.lean:13`) is a model theorem. Its full statement is:

```lean
theorem replay_rows (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (before : List (Bytes × State)) (inp : Input) (hp : eval H P = (before, inp)) :
    (eval H (rowsR33 (pr D) (eval H (canon P)).2.stored
      (eval H (ChargePrefix.charged D P)).2.1.2 40 0
      ⟨(eval H (ChargePrefix.charged D P)).2.1.1, []⟩)).1 =
    (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0 ⟨inp.statement, []⟩)).1
```

`AspisRR.Round265.classifier_raw_row` (`lean/refine/AspisRR265Witness.lean:18`) is a model theorem. Its full statement is:

```lean
theorem classifier_raw_row (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (before : List (Bytes × State)) (inp : Input) (hp : eval H P = (before, inp))
    (ha : (eval H (expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P)))) :
    ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
      ∃ (j : Nat), (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,H a)
```

`AspisRR.Round265.charged_selected_prefix` (`lean/refine/AspisRR265Prefix.lean:14`) is a model theorem. Its full statement is:

```lean
theorem charged_selected_prefix (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (before V : List (Bytes × State)) (inp : Input)
    (hp : eval H P = (before, inp))
    (hv : (eval H (HitMass.verifier D dV_aspisR33 inp)).1 = V) :
    ∃ tail, before ++ V = (eval H (ChargePrefix.charged D P)).1 ++ tail
```

`AspisRR.Round265.classifier_selected_table` (`lean/refine/AspisRR265Table.lean:19`) is a model theorem. Its full statement is:

```lean
theorem classifier_selected_table (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State)
    (before V : List (Bytes × State)) (inp : Input) (hp : eval H P = (before, inp))
    (hv : (eval H (HitMass.verifier D dV_aspisR33 inp)).1 = V)
    (ha : (eval H (expE D P)).2.2 = true)
    (hc : ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (expE D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (expE D P)).2.1.1 [] (rounds40 D P H (eval H (expE D P)))) :
    ∃ a, AspisRR.Round219.ForgedStartData D P H a ∧
      (∃ (j : Nat), (eval H (rowsR33 (pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,H a)) ∧
      ∃ T : Table Bytes State, (∀ b z, T b = some z → (b,z) ∈ before ++ V) ∧
        AspisRows40.FinalStarts.decFinal a T ≠ none
```

The first theorem aligns the charged replay rows with the raw input rows. The second carries a classifier witness and its oracle answer to those rows. The third embeds the charged trace in the selected complete pass. The fourth supplies a decoder table supported by that pass and retains the classifier witness. The hypotheses are the pointwise replay and verifier equalities, the existing uniform read budget, acceptance, collision exclusion, and classifier hit, as displayed. They impose no restriction on adversary submissions or queries. These results do not establish a probability law, a full campaign event inclusion, or a source refinement.

The X20 attempts and axiom audits are in `RR-LEAN-ROUND265-RECEIPTS.json`; the ordered search path is `RR-LEAN-ROUND265-LEAN-PATH.txt`. Successful audits list propext, Classical.choice and Quot.sound. Imported results are reused. Failed attempts are recorded; each following attempt used a changed source. Landing check exits 0.

Item 1 remains partial: instantiate the selected replay on the canonical genNK blocks, apply `forged_row_answer_union` to the supported decoder table, retain the follow-hit in an address-level event, and integrate the bank allowance. Item 2 remains open: prove the origin-weighted first-hit law on genNK and aggregate the excluded-event masses and symbolic route mass. Item 3 remains open because the campaign bound is unavailable. The real program and any bit figure are out of scope.

Status: target not yet established.
