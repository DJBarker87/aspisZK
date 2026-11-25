Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; the terminal-arm target is not proved. The interleaved honest-read route mass through `NodeInert` / `mu_ev` has not been bounded, so its size and comparison with 0.152 per submission are unestablished.

All results below are model-level theorems, not source refinements. No hypothesis restricts submitted or queried inputs. The hypothesis `h` in the replay lemma is an evaluated trace decomposition; `hi` identifies an evaluated segment output. Other variables are universally quantified.

`lean/refine/AspisRR315Counterexample.lean:15`:

```lean
theorem segmentAsks_ne_askReads (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (H : Bytes → State) (a : Bytes) :
    segmentAsks (eval H (campOrigins D (originProdNK tape (CampNK.ask a (fun _ => CampNK.stop)) D fallback) 0 [] [])).2.2 ≠
      askReads (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape
        D H (CampNK.ask a (fun _ => CampNK.stop)) 0 Round168.Fixed.initial
```

`lean/refine/AspisRR315AfterSubmit.lean:15`:

```lean
theorem segmentAsks_ne_askReads_after_submit (tape : Nat → State)
    (D : LiteralByteProtocol.Decoder) (inp fallback : Input) (H : Bytes → State) (a : Bytes) :
    segmentAsks (eval H (campOrigins D
      (originProdNK tape (CampNK.submit (.done inp) (fun _ => CampNK.ask a (fun _ => CampNK.stop))) D fallback)
      1 [] [])).2.2 ≠
    askReads (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape
      D H (CampNK.submit (.done inp) (fun _ => CampNK.ask a (fun _ => CampNK.stop)))
      0 Round168.Fixed.initial
```

`lean/refine/AspisRR315ReplayCount.lean:13`:

```lean
theorem askCount_append (xs ys : List Tagged) :
    askCount (xs ++ ys) = askCount xs + askCount ys
```

`lean/refine/AspisRR315ReplayCount.lean:21`:

```lean
theorem replayOrigin_askCount {O : Type} (H : Bytes → State) (p : OriginProgram O)
    (xs ys : List Tagged) (h : xs ++ ys = (originEval H p).1) :
    askCount (originEval H p).1 = askCount xs +
      askCount (originEval H (replayOrigin (xs.map Prod.snd) p)).1
```

`lean/refine/AspisRR315BoundaryCount.lean:16`:

```lean
theorem askCount_verifier (xs : List (Bytes × State)) :
    askCount (xs.map (fun x => (true,x))) = xs.length
```

`lean/refine/AspisRR315BoundaryCount.lean:22`:

```lean
theorem originSegment_boundary_askCount {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail,
      let p := originSegment sample code nc pc D C j h i
      let next := originSegment sample code nc pc D C j h (i+1)
      let v := (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      askCount (originEval H next).1 = askCount (originEval H p).1 + v.length + askCount tail ∧
      (originEval H (replayOrigin (((originEval H p).1 ++ v.map (fun x => (true,x))).map Prod.snd) next)).1 = tail
```

The first two theorems refute the requested unconditional equality: the split campaign omits reads after its last submission, including in a campaign with one submission. A suitable replacement is a proof that `segmentAsks ≤ askReads`, followed by `AdvBudgetNK`; equality would additionally need the actual post-final-submission ask count to be zero, expressed as a structural execution premise. Neither replacement is proved here. The boundary theorem separates the previous segment and verifier reads from the replayed tail; it does not yet telescope over the campaign.

The failed attempts were corrected source errors and replaced by successful focused compiles. Compile receipts and axiom audits are in `RR-LEAN-ROUND276-RECEIPTS.json`. The fetched campaign branch did not contain `AspisRRKSC5Final.lean`. No single-pass hypothesis was discharged here.

Remaining: complete the corrected segment-count inequality and budget bound; transport and bound the honest route; prove per-submission and summed freshness comparisons; compose `RR_end_NK` with the separated-node campaign theorem. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
