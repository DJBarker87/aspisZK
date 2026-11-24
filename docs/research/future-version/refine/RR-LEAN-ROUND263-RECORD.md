Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

`AspisRR.Round263.exp_of_eval` (`lean/refine/AspisRR263Attach.lean:16`) is a model theorem. A generic pointwise single-pass log and verdict transport. The evaluation equality identifies the supplied prover run; it imposes no campaign restriction.

```lean
theorem exp_of_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (before : List (Bytes × State)) (inp : Input)
    (h : eval H P = (before, inp)) :
    (eval H (FailureBound.expE D P)).1 = before ++
      (eval H (HitMass.verifier D dV_aspisR33 inp)).1 ++
      (eval H (HitMass.verifier D dV_aspisR33 inp)).1 ∧
    (eval H (FailureBound.expE D P)).2.2 =
      (eval H (HitMass.verifier D dV_aspisR33 inp)).2
```

`AspisRR.Round263.replay_eval` (`lean/refine/AspisRR263Selected.lean:21`) is a model theorem. The replay returns the selected input and observed log when each recorded answer agrees with the oracle. The consistency condition is derived from the campaign run in the next theorem.

```lean
theorem replay_eval (before : List (Bytes × State)) (inp : Input) (H : Bytes → State)
    (consistent : ∀ a u, (a,u) ∈ before → u = H a) :
    eval H (replay before inp) = (before, inp)
```

`AspisRR.Round263.attach_selected_prefix` (`lean/refine/AspisRR263Selected.lean:35`) is a model theorem. A selected genNK block has an observed-run replay with the selected input, uniform replay length, acceptance and single-pass log. The replay depends on the observed oracle, and no probability-law transport is claimed.

```lean
theorem attach_selected_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
        bs = pre ++ KBlk.sub L inp ok V :: post →
        let before := pre.flatMap KBlk.log ++ L
        let P := replay before inp
        eval H P = (before, inp) ∧
        (∀ H', (eval H' P).1.length = before.length) ∧
        (eval H (AspisR33.FailureBound.expE D P)).1 = before ++ V ++ V ∧
        (eval H (AspisR33.FailureBound.expE D P)).2.2 = ok
```

`AspisRR.Round263.selected_collision_exclusion` (`lean/refine/AspisRR263Collision.lean:14`) is a model theorem. Global collision exclusion implies single-pass collision exclusion, including the repeated verifier pass. The prefix and verifier equalities identify the selected run; the collision exclusion is an existing excluded event.

```lean
theorem selected_collision_exclusion (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (before V tail : List (Bytes × State)) (inp : Input) (Q : Nat)
    (hp : eval H P = (before, inp))
    (hv : (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 = V)
    (hc : ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111)
      ((before ++ V) ++ tail, ())) :
    ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D P))
```

The block equality selects an existing submission; the oracle, campaign, decoder and submission are unrestricted. The replay length is exactly the selected prefix length, rather than a campaign budget bound. The collision theorem uses the existing collision exclusion and does not establish its mass. These results are not source refinement and do not prove the row-log alignment with the classifier witness.

Focused X20 attempts and axiom audits are in `RR-LEAN-ROUND263-RECEIPTS.json`; the search path is `RR-LEAN-ROUND263-LEAN-PATH.txt`. The successful audits list only propext, Classical.choice and Quot.sound. Imported results are reused. Landing check exits 0.

Item 1 is partial: connect `classifier_hit_row_witness` to the raw selected row log, its charged table and `forged_row_answer_union`, and include the bank allowance. Item 2 remains open: a fixed adaptive construction and first-hit mass law, adversary and verifier charges, and excluded-event masses with symbolic route mass. Item 3 remains open because the campaign bound is unavailable. Terminal-arm transport, stored-arm routing and END attachments remain open. The real program and any bit figure are out of scope.

Status: target not yet established.
