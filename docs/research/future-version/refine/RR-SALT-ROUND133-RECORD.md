# RR-SALT round 133

Proved an extended lazy END event law, the conditional salt-output collision bound, a combined seed-and-output collision charge, and identification of the extra answers with `SaltOutputCollision` for complete oracles. The composed RR end bound, all-coordinate alias argument, public-replay factorisation, A1–A3 and the joint satisfier remain open. Out of scope: the real program; any bit figure.

Obligation note: these model theorems advance RR obligation 15 toward obligation 13. They are not source refinements or a composed security bound.

The following are the complete theorem statements in namespace `AspisRR.RoundSalt133`:

`AspisRRSalt133Event.lean:23`:

```lean
theorem readVector_eval (n : Nat) (a : Fin n → Bytes) (H : Bytes → State) :
    (eval H (readVector n a)).2 = H ∘ a
```

`AspisRRSalt133Event.lean:39`:

```lean
theorem extended_event_law {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t)
    (E : Round56.Observation → (Fin (Fintype.card (DerivIndex n)) → State) → Prop) :
    lazyMean (extendedEnd D C dec t) emptyTable
      (fun r => if E r.2.1 r.2.2 then (1:ℚ) else 0) =
    mean (fun values => lazyMean (extendedEnd D C dec t)
      (Round102.install (derivAddress D t) values emptyTable)
      (fun r => if E r.2.1 r.2.2 then (1:ℚ) else 0))
```

`AspisRRSalt133Bound.lean:18`:

```lean
theorem extended_collision_bound {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) :
    lazyMean (extendedEnd D C dec t) emptyTable
      (fun r => if Function.Injective r.2.2 then (0:ℚ) else 1) ≤
      ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2:ℚ)^256
```

`AspisRRSalt133Combined.lean:18`:

```lean
theorem combined_collision_bound {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    mean (fun t : Fin (8*n) → NZ =>
      if Function.Injective t then
        lazyMean (extendedEnd D C dec t) emptyTable
          (fun r => if Function.Injective r.2.2 then (0:ℚ) else 1)
      else 1) ≤
    ((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1) +
      ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2:ℚ)^256
```

`AspisRRSalt133Identify.lean:17`:

```lean
theorem extended_collision_identification {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) (H : Bytes → State) :
    (¬ Function.Injective (eval H (extendedEnd D C dec t)).2.2) ↔
      SaltOutputCollision D t H
```

`readVector` performs extra oracle reads after the END observation and returns their answers. `readVector_eval` identifies those answers on an arbitrary complete oracle. `extended_event_law` applies to every event on the END observation and that vector. Its only additional hypothesis is injectivity of the seeds, which yields distinct addresses. The joint bound averages independent uniformly distributed nonzero model seeds and charges a seed collision whenever they are non-injective; otherwise it charges a collision in the extra answers. The identification theorem relates that answer-vector event to `SaltOutputCollision` under the same seed condition. These theorems do not yet attach the charge to the full RR end theorem or prove equality of the augmented and original END marginal.

With M = 24 n × 262144, the seed charge is `4 n (8 n − 1)/(2^256 − 1)` and the salt-output charge is `choose(M,2)/2^256`. In units of 2^-100:

| n | Seed collision | Salt-output collision |
|---|---:|---:|
| 1 | 3.06534039071 × 10^-46 | 2.16667084305 × 10^-34 |
| 2^20 | 3.85185942960 × 10^-34 | 2.38228016415 × 10^-22 |

The recorded seed type is nonzero; these figures do not establish a bit-security claim. Source readers at the pinned revision are classified in the round 132 record and the round 126 lead ruling. D0 remains a model-instance obligation. Identifying the pinned prover with an `R3Data` satisfying the real squeeze frame, public-replay factorisation and any further structural premises remains open.

Focused compile receipts are in RR-SALT-ROUND133-RECEIPTS.json. Failed bound attempts a1–a3 and combined attempt a1 were elaboration errors; the successful attempts changed the source. Existing dependency objects were reused. No limit was raised. The next step is the all-coordinate alias argument, including a structural proof for any unsaved coordinate that cannot alias; then public replay, the swap, and their joint satisfier. The end-bound composition remains open. Items 1–3 remain done at model whole-visit level; item 4 partial, item 5 done at public replay level, item 6 partial, item 7 done only for its earlier one-call premises, item 8 partial, and items 9–10 open. Landing check exits 0.

Status: target not yet established.
