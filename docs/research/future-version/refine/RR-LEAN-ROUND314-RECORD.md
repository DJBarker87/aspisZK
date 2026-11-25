Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. The terminal-arm target is not proved.

The honest-read route mass through `NodeInert` / `mu_ev` has not been bounded for the interleaved execution. Its size in units of 2^-100 per honest call and comparison with 0.152 per submission remain unestablished.

All results below are model-level theorems, not source refinements. `hj` bounds a submission index; `hi` identifies the output of an evaluated segment, and the generic replay hypotheses state trace equalities. None restricts the inputs submitted or queried. `AdvBudgetNK` is a read-count budget for all oracles and injective tapes, and is not yet connected to the split campaign ask count. Full compile receipts are in `RR-LEAN-ROUND276-RECEIPTS.json`; the first budget attempt failed and was replaced by a changed source.

`lean/refine/AspisRR314Boundary.lean:18`:

```lean
theorem campaign_marked_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      let p := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial j
      (originEval H p).2 = some inp ∧
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[j]? =
        some ((originEval H p).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).2))
```

`lean/refine/AspisRR314Replay.lean:17`:

```lean
theorem replayOrigin_prefix {O : Type} (H : Bytes → State) (p : OriginProgram O)
    (L tail : List (Bytes × State))
    (h : L ++ tail = (originEval H p).1.map Prod.snd) :
    ((originEval H (replayOrigin L p)).1.map Prod.snd,
      (originEval H (replayOrigin L p)).2) = (tail, (originEval H p).2)
```

`lean/refine/AspisRR314Replay.lean:29`:

```lean
theorem replayOrigin_next_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (inp : Input)
    (hi : (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp) :
    ∃ tail,
      let p := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i
      let next := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1)
      let prior := (originEval H p).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      ((originEval H (replayOrigin prior next)).1.map Prod.snd,
        (originEval H (replayOrigin prior next)).2) = (tail, (originEval H next).2) ∧
      prior ++ tail = (originEval H next).1.map Prod.snd
```

`lean/refine/AspisRR314Budget.lean:40`:

```lean
theorem askReads_eq_origins {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (H : Bytes → State) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) :
    askReads sample code nc pc D H C j h =
      ((run H (gameNK sample code nc pc D C j xs hs q h acc)).2.2.1.filter
        (fun o => o = VisitTrace.Origin.adversary)).length
```

`lean/refine/AspisRR314BudgetN.lean:16`:

```lean
theorem askReads_ofCampN {n : Nat} (tape : Nat → State) (C : Round196.CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    askReads (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape
      D H (ofCampN C) 0 Round168.Fixed.initial =
      ((run H (VisitTrace.game (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape
        Round155.tape (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.2.1.filter
          (fun o => o = VisitTrace.Origin.adversary)).length
```

`lean/refine/AspisRR314BudgetN.lean:31`:

```lean
theorem advBudgetNK_ofCampN_iff {n : Nat} (C : Round196.CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) :
    AdvBudgetNK (ofCampN C) D Q_H ↔ Round203.AdvBudgetN C Q_H
```

`lean/refine/AspisRR314Tags.lean:12`:

```lean
theorem replayOrigin_tagged_prefix {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    ∀ xs ys, xs ++ ys = (originEval H p).1 →
      originEval H (replayOrigin (xs.map Prod.snd) p) = (ys, (originEval H p).2)
```

`lean/refine/AspisRR314Eval.lean:11`:

```lean
theorem originEval_bind {O R : Type} (H : Bytes → State) (p : OriginProgram O)
    (f : O → OriginProgram R) :
    originEval H (bindOrigin p f) =
      ((originEval H p).1 ++ (originEval H (f (originEval H p).2)).1,
        (originEval H (f (originEval H p).2)).2)
```

`lean/refine/AspisRR314Eval.lean:21`:

```lean
theorem originEval_mark {O : Type} (H : Bytes → State) (b : Bool) (p : Program Bytes State O) :
    originEval H (markOrigin b p) = ((eval H p).1.map (fun x => (b,x)), (eval H p).2)
```

`lean/refine/AspisRR314Next.lean:17`:

```lean
theorem originSegment_next_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail, (originEval H (originSegment sample code nc pc D C j h (i+1))).1 =
      (originEval H (originSegment sample code nc pc D C j h i)).1 ++
      ((eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1.map (fun x => (true,x))) ++ tail
```

`lean/refine/AspisRR314Remove.lean:16`:

```lean
theorem originSegment_replay_next {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail,
      let p := originSegment sample code nc pc D C j h i
      let next := originSegment sample code nc pc D C j h (i+1)
      let prior := (originEval H p).1 ++
        ((eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1.map (fun x => (true,x)))
      (originEval H next).1 = prior ++ tail ∧
      originEval H (replayOrigin (prior.map Prod.snd) next) = (tail, (originEval H next).2)
```

`campaign_marked_boundary` identifies the evaluated marked segment underlying each actual campaign entry. `originSegment_next_prefix` establishes the corresponding tagged decomposition at successive boundaries; `originSegment_replay_next` removes the previous marked segment and its verifier reads while preserving the remaining tags. These do not yet identify the sum of the campaign's emitted ask tags with `askReads`. `askReads_eq_origins` proves the structural count equals the adversary-origin count of the full interleaved run, including submission-program reads. `askReads_ofCampN` and `advBudgetNK_ofCampN_iff` prove the new budget agrees with `AdvBudgetN` on the one-submission embedding; they do not assert that an arbitrary interleaved campaign is an old campaign.

Remaining N1: connect actual campaign segments and their tags to `segmentAsks`, telescope away prior verifier tags, and prove equality to `askReads`, hence the `AdvBudgetNK` bound. N2: transport and bound the honest-read route by `NodeInert` / `mu_ev`. N3: compose `RR_end_NK` with the separated decoder split theorem under `SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv` and the read-count and compression-call budgets; prove the per-submission and sum freshness comparisons. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
