import R2LAttemptCGuard4
import R2LAttemptCGuard4Padding
import R2LAttemptCGuard4Aggregate
import R2LAttemptCGuard4Semantic
import GuardModelCorrectedDefs

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Model/code finding: `GuardModel.inactive c 0` is unconditionally true for every
`c : Public Ch` because `PTOP.LinkModelPivot.allInactive (physicalRow 0) c` inserts
`physicalRow 0` into `c.inactive`. Thus `row0Inactive (matricesFixed c)` holds even
when the Rust guard receives an `active` mask with bit 0 set and refuses. -/
theorem model_row0Inactive_always_true {Ch : Type} (c : PTOP.GuardModel.Public Ch) :
    PTOP.EndLink.row0Inactive (PTOP.GuardModel.matricesFixed c) := by
  simp only [PTOP.EndLink.row0Inactive, PTOP.GuardModel.matricesFixed,
    PTOP.GuardModel.matrices, PTOP.GuardModel.inactive,
    PTOP.LinkModelPivot.allInactive, Finset.mem_insert_self, decide_true]

/-- Refusal witness for the model/code disagreement class: whenever
`pool_v1_pair_forest_copy_active_row_masks_v1` returns `Ok active` with bit 0 of
`active[0]!` set, `prover.guard4.check` returns `ok false`, whereas
`model_row0Inactive_always_true` holds for every `c`. -/
theorem guard4_refuses_when_row0_active
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) (active : Array U16 64#usize)
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active))
    (hrow0 : (active[0]! &&& 1#u16) ≠ 0#u16) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries = ok false := by
  rw [guard4_check_spec]
  simp only [guard4Program, hmasks, bind_ok, if_neg hrow0]

/-! ### Loop invariants for the three guard4 rank stages -/

/-- Short-circuit lemma for `paddingRankOuterModel` when `ok1 = false`. -/
theorem paddingRankOuterModel_false (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize)
    (fuel : Nat) (matrix : PaddingMatrix) (j : Usize) :
    paddingRankOuterModel platform raw active fuel matrix j false = ok false := by
  cases fuel <;> simp [paddingRankOuterModel]

/-- Loop invariant for `paddingRankOuterModel` (`G4aAt 0`): given a step invariant
`Inv : Nat → PaddingMatrix → Prop` and a per-index property `stepProp : Nat → Prop`
matching `paddingRankOuterAction`, `paddingRankOuterModel` returns `ok true` iff
`stepProp k` holds for all `k` in `[j.val, min (j.val + fuel) 94)`. -/
theorem paddingRankOuterModel_invariant (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize)
    (Inv : Nat → PaddingMatrix → Prop) (stepProp : Nat → Prop)
    (hstep : ∀ (j : Usize) (matrix : PaddingMatrix),
      j.val < 94 → Inv j.val matrix →
      ∃ matrix1 ok3,
        paddingRankOuterAction platform raw active matrix j = ok (matrix1, ok3) ∧
        (ok3 = true ↔ stepProp j.val) ∧
        (ok3 = true → Inv (j.val + 1) matrix1))
    (fuel : Nat) (matrix : PaddingMatrix) (j : Usize) (hinv : Inv j.val matrix)
    (hprog : ∀ (k : Usize), k.val < 94 → (Usize.wrapping_add k 1#usize).val = k.val + 1) :
    paddingRankOuterModel platform raw active fuel matrix j true =
      ok (decide (∀ k : Nat, j.val ≤ k → k < min (j.val + fuel) 94 → stepProp k)) := by
  induction fuel generalizing matrix j with
  | zero =>
    simp only [paddingRankOuterModel, Nat.add_zero]
    have hnone : ∀ k : Nat, j.val ≤ k → k < min j.val 94 → stepProp k := by
      intro k hk1 hk2; omega
    rw [decide_eq_true hnone]
  | succ fuel ih =>
    rw [paddingRankOuterModel]
    by_cases hj : j.val < 94
    · simp only [hj, and_self, ite_true]
      obtain ⟨matrix1, ok3, hact, hok3, hinv1⟩ := hstep j matrix hj hinv
      rw [hact, bind_ok]
      dsimp! only
      cases ok3 with
      | false =>
        rw [paddingRankOuterModel_false]
        have hnot : ¬ (∀ k : Nat, j.val ≤ k → k < min (j.val + (fuel + 1)) 94 → stepProp k) := by
          intro hall
          have hjprop : stepProp j.val := hall j.val (le_refl _) (by omega)
          exact Bool.false_ne_true (hok3.mpr hjprop)
        rw [decide_eq_false hnot]
      | true =>
        have hstep_true : stepProp j.val := hok3.mp rfl
        have hnext : (Usize.wrapping_add j 1#usize).val = j.val + 1 := hprog j hj
        have hinv1' : Inv (Usize.wrapping_add j 1#usize).val matrix1 := by
          rw [hnext]; exact hinv1 rfl
        rw [ih matrix1 (Usize.wrapping_add j 1#usize) hinv1', hnext]
        apply congrArg Result.ok
        apply decide_eq_decide.mpr
        constructor
        · intro hall k hk1 hk2
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
          · exact hstep_true
          · exact hall k hgt (by omega)
        · intro hall k hk1 hk2
          exact hall k (by omega) (by omega)
    · simp only [hj, false_and, ite_false]
      have hnone : ∀ k : Nat, j.val ≤ k → k < min (j.val + (fuel + 1)) 94 → stepProp k := by
        intro k hk1 hk2; omega
      rw [decide_eq_true hnone]

/-- Once `b.rank ≥ 18`, `tailBlocks` ignores all remaining `(family, channel)` blocks. -/
theorem tailBlocks_of_not_lt
    (g : PTOP.EndLink.GuardMatrices FieldInstance54.M31 FieldInstance54.QM31 FieldInstance54.WideE)
    (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21) (hb : ¬ b.rank < 18)
    (l : List (Fin 2 × Fin 3)) :
    PTOP.EndLink.tailBlocks g b l ↔ b.rank = 18 ∧ b.used 0 = true := by
  cases l with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨f, c⟩
    simp [PTOP.EndLink.tailBlocks, hb]

/-- Short-circuit lemma for `aggregateRankInnerModel` when `ok1 = false`. -/
theorem aggregateRankInnerModel_false (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (family : Usize) (fuel : Nat)
    (result : prover.guard4.TailBasis) (channel : Usize) :
    aggregateRankInnerModel queries fb a0 a1 table family fuel result false channel =
      ok (result, false) := by
  cases fuel <;> simp [aggregateRankInnerModel]

/-- Short-circuit lemma for `aggregateRankOuterModel` when `ok1 = false`. -/
theorem aggregateRankOuterModel_false (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (fuel : Nat)
    (result : prover.guard4.TailBasis) (family : Usize) :
    aggregateRankOuterModel queries fb a0 a1 table fuel result family false =
      ok (result, false) := by
  cases fuel <;> simp [aggregateRankOuterModel]

/-- Loop invariant for `aggregateRankInnerModel`: preserves a `TailBasis`
correspondence `Match` and tracks `PTOP.EndLink.tailBlocks` across the 3 channels
`1, 2, 3` of a fixed `family`. -/
theorem aggregateRankInnerModel_invariant (platform : I1.PlatformWord64)
    (g : PTOP.EndLink.GuardMatrices FieldInstance54.M31 FieldInstance54.QM31 FieldInstance54.WideE)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable) (family : Fin 2) (familyU : Usize) (hfam : familyU.val = family.val)
    (Match : prover.guard4.TailBasis → PTOP.EndLink.SearchState FieldInstance54.WideE 21 → Prop)
    (hrank : ∀ r b, Match r b → r.rank.val = b.rank)
    (hstep : ∀ (ch : Fin 3) (r : prover.guard4.TailBasis)
      (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21),
      Match r b → b.rank < 18 →
      ∃ r1 ok2,
        aggregateRankInnerAction queries fb a0 a1 table familyU r
          (Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)) = ok (r1, ok2) ∧
        (ok2 = true ↔ PTOP.EndLink.scheduledChart (g.interpolation family)) ∧
        (ok2 = true → Match r1 (PTOP.EndLink.tailColumns b
          (if family = 0 then List.ofFn (g.tails0 ch) else List.ofFn (g.tails1 ch)))))
    (r : prover.guard4.TailBasis) (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21)
    (hmatch : Match r b) :
    ∃ r' b' ok',
      aggregateRankInnerModel queries fb a0 a1 table familyU 3 r true 1#usize = ok (r', ok') ∧
      (ok' = true → Match r' b' ∧ ∀ rest : List (Fin 2 × Fin 3),
        (PTOP.EndLink.tailBlocks g b ((family, 0) :: (family, 1) :: (family, 2) :: rest) ↔
          PTOP.EndLink.tailBlocks g b' rest)) ∧
      (ok' = false → ∀ rest : List (Fin 2 × Fin 3), ¬ PTOP.EndLink.tailBlocks g b
        ((family, 0) :: (family, 1) :: (family, 2) :: rest)) := by
  have h1 : (1#usize).val < 4 := by decide
  have h2 : (2#usize).val < 4 := by decide
  have h3 : (3#usize).val < 4 := by decide
  by_cases hr0 : b.rank < 18
  · have hrr0 : r.rank.val < 18 := by rw [hrank r b hmatch]; exact hr0
    obtain ⟨r1, ok1, hact1, hok1, hm1⟩ := hstep 0 r b hmatch hr0
    have hact1' : aggregateRankInnerAction queries fb a0 a1 table familyU r 1#usize = ok (r1, ok1) := hact1
    simp only [aggregateRankInnerModel, h1, hrr0, and_self, ite_true]
    rw [hact1', bind_ok]; dsimp! only
    have hw12 : Usize.wrapping_add 1#usize 1#usize = 2#usize :=
      UScalar.eq_of_val_eq (indexed_usize_progress platform 4 (by decide) 1#usize (by decide))
    rw [hw12]
    cases ok1 with
    | false =>
      simp only [aggregateRankInnerModel, Bool.false_eq_true, and_false, ite_false]
      refine ⟨r1, b, false, rfl, fun h => False.elim (Bool.false_ne_true h), fun _ rest => ?_⟩
      rw [PTOP.EndLink.tailBlocks.eq_def, if_pos hr0]
      rintro ⟨hc, _⟩
      exact Bool.false_ne_true (hok1.mpr hc)
    | true =>
      have hc0 : PTOP.EndLink.scheduledChart (g.interpolation family) := hok1.mp rfl
      let b1 := PTOP.EndLink.tailColumns b
        (if family = 0 then List.ofFn (g.tails0 0) else List.ofFn (g.tails1 0))
      have hm1' : Match r1 b1 := hm1 rfl
      by_cases hr1 : b1.rank < 18
      · have hrr1 : r1.rank.val < 18 := by rw [hrank r1 b1 hm1']; exact hr1
        obtain ⟨r2, ok2, hact2, hok2, hm2⟩ := hstep 1 r1 b1 hm1' hr1
        have hact2' : aggregateRankInnerAction queries fb a0 a1 table familyU r1 2#usize = ok (r2, ok2) := hact2
        simp only [aggregateRankInnerModel, h2, hrr1, and_self, ite_true]
        rw [hact2', bind_ok]; dsimp! only
        have hw23 : Usize.wrapping_add 2#usize 1#usize = 3#usize :=
          UScalar.eq_of_val_eq (indexed_usize_progress platform 4 (by decide) 2#usize (by decide))
        rw [hw23]
        cases ok2 with
        | false =>
          simp only [aggregateRankInnerModel, Bool.false_eq_true, and_false, ite_false]
          refine ⟨r2, b1, false, rfl, fun h => False.elim (Bool.false_ne_true h), fun _ rest => ?_⟩
          rw [PTOP.EndLink.tailBlocks.eq_def, if_pos hr0]
          rintro ⟨_, htb1⟩
          change (if b1.rank < 18 then _ else _) at htb1
          rw [if_pos hr1] at htb1
          exact Bool.false_ne_true (hok2.mpr htb1.1)
        | true =>
          have hc1 : PTOP.EndLink.scheduledChart (g.interpolation family) := hok2.mp rfl
          let b2 := PTOP.EndLink.tailColumns b1
            (if family = 0 then List.ofFn (g.tails0 1) else List.ofFn (g.tails1 1))
          have hm2' : Match r2 b2 := hm2 rfl
          by_cases hr2 : b2.rank < 18
          · have hrr2 : r2.rank.val < 18 := by rw [hrank r2 b2 hm2']; exact hr2
            obtain ⟨r3, ok3, hact3, hok3, hm3⟩ := hstep 2 r2 b2 hm2' hr2
            have hact3' : aggregateRankInnerAction queries fb a0 a1 table familyU r2 3#usize = ok (r3, ok3) := hact3
            simp only [aggregateRankInnerModel, h3, hrr2, and_self, ite_true]
            rw [hact3', bind_ok]; dsimp! only
            cases ok3 with
            | false =>
              refine ⟨r3, b2, false, rfl, fun h => False.elim (Bool.false_ne_true h), fun _ rest => ?_⟩
              rw [PTOP.EndLink.tailBlocks.eq_def, if_pos hr0]
              rintro ⟨_, htb1⟩
              change (if b1.rank < 18 then _ else _) at htb1
              rw [if_pos hr1] at htb1
              have htb2 := htb1.2
              change (if b2.rank < 18 then _ else _) at htb2
              rw [if_pos hr2] at htb2
              exact Bool.false_ne_true (hok3.mpr htb2.1)
            | true =>
              have hc2 : PTOP.EndLink.scheduledChart (g.interpolation family) := hok3.mp rfl
              let b3 := PTOP.EndLink.tailColumns b2
                (if family = 0 then List.ofFn (g.tails0 2) else List.ofFn (g.tails1 2))
              have hm3' : Match r3 b3 := hm3 rfl
              refine ⟨r3, b3, true, rfl, ?_, fun h => False.elim (Bool.false_ne_true.symm h)⟩
              intro _
              refine ⟨hm3', fun rest => ?_⟩
              rw [PTOP.EndLink.tailBlocks.eq_def, if_pos hr0, propext (iff_true_intro hc0), true_and]
              change (if b1.rank < 18 then _ else _) ↔ _
              rw [if_pos hr1, true_and]
              change (if b2.rank < 18 then _ else _) ↔ _
              rw [if_pos hr2, true_and]
          · have hrr2 : ¬ r2.rank.val < 18 := by rw [hrank r2 b2 hm2']; exact hr2
            simp only [aggregateRankInnerModel, hrr2, and_false, false_and, ite_false]
            refine ⟨r2, b2, true, rfl, ?_, fun h => False.elim (Bool.false_ne_true.symm h)⟩
            intro _
            refine ⟨hm2', fun rest => ?_⟩
            rw [PTOP.EndLink.tailBlocks.eq_def, if_pos hr0, propext (iff_true_intro hc0), true_and]
            change (if b1.rank < 18 then _ else _) ↔ _
            rw [if_pos hr1, true_and]
            change (if b2.rank < 18 then _ else _) ↔ _
            rw [if_neg hr2]
            exact (tailBlocks_of_not_lt g b2 hr2 rest).symm
      · have hrr1 : ¬ r1.rank.val < 18 := by rw [hrank r1 b1 hm1']; exact hr1
        simp only [aggregateRankInnerModel, hrr1, and_false, false_and, ite_false]
        refine ⟨r1, b1, true, rfl, ?_, fun h => False.elim (Bool.false_ne_true.symm h)⟩
        intro _
        refine ⟨hm1', fun rest => ?_⟩
        rw [PTOP.EndLink.tailBlocks.eq_def, if_pos hr0, propext (iff_true_intro hc0), true_and]
        change (if b1.rank < 18 then _ else _) ↔ _
        rw [if_neg hr1]
        exact (tailBlocks_of_not_lt g b1 hr1 rest).symm
  · have hrr0 : ¬ r.rank.val < 18 := by rw [hrank r b hmatch]; exact hr0
    simp only [aggregateRankInnerModel, hrr0, and_false, false_and, ite_false]
    refine ⟨r, b, true, rfl, ?_, fun h => False.elim (Bool.false_ne_true.symm h)⟩
    intro _
    refine ⟨hmatch, fun rest => ?_⟩
    rw [PTOP.EndLink.tailBlocks.eq_def]; dsimp only; rw [if_neg hr0]
    exact (tailBlocks_of_not_lt g b hr0 rest).symm

/-- Loop invariant for `aggregateRankOuterModel` (`G4e`): composes the two
families `0` and `1` against `PTOP.EndLink.tailBlocks` starting from `b0`. -/
theorem aggregateRankOuterModel_invariant (platform : I1.PlatformWord64)
    (g : PTOP.EndLink.GuardMatrices FieldInstance54.M31 FieldInstance54.QM31 FieldInstance54.WideE)
    (queries : Array U32 22#usize) (fb : FbTable)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (table : TailTable)
    (Match : prover.guard4.TailBasis → PTOP.EndLink.SearchState FieldInstance54.WideE 21 → Prop)
    (hrank : ∀ r b, Match r b → r.rank.val = b.rank)
    (hstep : ∀ (family : Fin 2) (ch : Fin 3) (r : prover.guard4.TailBasis)
      (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21),
      Match r b → b.rank < 18 →
      ∃ r1 ok2,
        aggregateRankInnerAction queries fb a0 a1 table
          (Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)) r
          (Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)) = ok (r1, ok2) ∧
        (ok2 = true ↔ PTOP.EndLink.scheduledChart (g.interpolation family)) ∧
        (ok2 = true → Match r1 (PTOP.EndLink.tailColumns b
          (if family = 0 then List.ofFn (g.tails0 ch) else List.ofFn (g.tails1 ch)))))
    (r0 : prover.guard4.TailBasis) (b0 : PTOP.EndLink.SearchState FieldInstance54.WideE 21)
    (hmatch0 : Match r0 b0) :
    ∃ r' b' ok',
      aggregateRankOuterModel queries fb a0 a1 table 2 r0 0#usize true = ok (r', ok') ∧
      (ok' = true → Match r' b' ∧
        (PTOP.EndLink.tailBlocks g b0 [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)] ↔
          b'.rank = 18 ∧ b'.used 0 = true)) ∧
      (ok' = false → ¬ PTOP.EndLink.tailBlocks g b0 [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]) := by
  have hf0 : (0#usize).val < 2 := by decide
  have hf1 : (1#usize).val < 2 := by decide
  by_cases hr0 : b0.rank < 18
  · have hrr0 : r0.rank.val < 18 := by rw [hrank r0 b0 hmatch0]; exact hr0
    obtain ⟨r1, b1, ok1, hinner0, hok1, hno1⟩ :=
      aggregateRankInnerModel_invariant platform g queries fb a0 a1 table 0 0#usize rfl Match hrank (hstep 0) r0 b0 hmatch0
    rw [aggregateRankOuterModel.eq_2, if_pos ⟨hf0, hrr0, rfl⟩]
    rw [hinner0, bind_ok]
    change ∃ r' b' ok',
      (if (Usize.wrapping_add 0#usize 1#usize).val < 2 ∧ r1.rank.val < 18 ∧ ok1 = true then do
        let (result1, ok2) ← aggregateRankInnerModel queries fb a0 a1 table
          (Usize.wrapping_add 0#usize 1#usize) 3 r1 true 1#usize
        aggregateRankOuterModel queries fb a0 a1 table 0 result1
          (Usize.wrapping_add (Usize.wrapping_add 0#usize 1#usize) 1#usize) ok2
      else ok (r1, ok1)) = ok (r', ok') ∧ _
    have hw01 : Usize.wrapping_add 0#usize 1#usize = 1#usize :=
      UScalar.eq_of_val_eq (indexed_usize_progress platform 2 (by decide) 0#usize (by decide))
    rw [hw01]
    cases ok1 with
    | false =>
      rw [if_neg (by simp)]
      refine ⟨r1, b1, false, rfl, fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
      exact hno1 rfl [(1,0),(1,1),(1,2)]
    | true =>
      obtain ⟨hmatch1, hiff1⟩ := hok1 rfl
      by_cases hr1 : b1.rank < 18
      · have hrr1 : r1.rank.val < 18 := by rw [hrank r1 b1 hmatch1]; exact hr1
        obtain ⟨r2, b2, ok2, hinner1, hok2, hno2⟩ :=
          aggregateRankInnerModel_invariant platform g queries fb a0 a1 table 1 1#usize rfl Match hrank (hstep 1) r1 b1 hmatch1
        rw [if_pos ⟨hf1, hrr1, rfl⟩]
        rw [hinner1, bind_ok]
        change ∃ r' b' ok', ok (r2, ok2) = ok (r', ok') ∧ _
        cases ok2 with
        | false =>
          refine ⟨r2, b2, false, rfl, fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
          have h1 := hiff1 [(1,0),(1,1),(1,2)]
          intro htb
          exact hno2 rfl [] (h1.mp htb)
        | true =>
          obtain ⟨hmatch2, hiff2⟩ := hok2 rfl
          refine ⟨r2, b2, true, rfl, ?_, fun h => False.elim (Bool.false_ne_true.symm h)⟩
          intro _
          refine ⟨hmatch2, ?_⟩
          exact (hiff1 [(1,0),(1,1),(1,2)]).trans (hiff2 [])
      · have hrr1 : ¬ r1.rank.val < 18 := by rw [hrank r1 b1 hmatch1]; exact hr1
        rw [if_neg (by simp [hrr1])]
        refine ⟨r1, b1, true, rfl, ?_, fun h => False.elim (Bool.false_ne_true.symm h)⟩
        intro _
        refine ⟨hmatch1, ?_⟩
        exact (hiff1 [(1,0),(1,1),(1,2)]).trans (tailBlocks_of_not_lt g b1 hr1 [(1,0),(1,1),(1,2)])
  · have hrr0 : ¬ r0.rank.val < 18 := by rw [hrank r0 b0 hmatch0]; exact hr0
    rw [aggregateRankOuterModel.eq_2, if_neg (by simp [hrr0])]
    refine ⟨r0, b0, true, rfl, ?_, fun h => False.elim (Bool.false_ne_true.symm h)⟩
    intro _
    refine ⟨hmatch0, ?_⟩
    exact tailBlocks_of_not_lt g b0 hr0 _

/-- Short-circuit lemma for `semanticRankOuterModel` when `ok1 = false`. -/
theorem semanticRankOuterModel_false (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31)
    (fuel : Nat) (basis : prover.guard4.SemanticBasis) (next lane : Usize) :
    semanticRankOuterModel platform raw alpha active gamma g d iv fuel basis next lane false =
      ok (basis, next, false) := by
  cases fuel <;> simp [semanticRankOuterModel]

/-- Loop invariant for `semanticRankOuterModel` (`G4b` and `G4d`): given a step
invariant `Inv : Nat → prover.guard4.SemanticBasis → Usize → Prop` and a per-lane
predicate `laneProp : Nat → Prop` matching `semanticRankOuterAction`,
`semanticRankOuterModel` preserves `Inv` and returns `ok' = true` iff `laneProp k`
holds for all `k` in `[lane.val, min (lane.val + fuel) 26)`. -/
theorem semanticRankOuterModel_invariant (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31)
    (Inv : Nat → prover.guard4.SemanticBasis → Usize → Prop) (laneProp : Nat → Prop)
    (hstep : ∀ (lane : Usize) (basis : prover.guard4.SemanticBasis) (next : Usize),
      lane.val < 26 → Inv lane.val basis next →
      ∃ basis1 next1 ok3,
        semanticRankOuterAction platform raw alpha active gamma g d iv basis next lane =
          ok (basis1, next1, ok3) ∧
        (ok3 = true ↔ laneProp lane.val) ∧
        (ok3 = true → Inv (lane.val + 1) basis1 next1))
    (fuel : Nat) (basis : prover.guard4.SemanticBasis) (next lane : Usize)
    (hle : lane.val ≤ 26)
    (hinv : Inv lane.val basis next)
    (hprog : ∀ (k : Usize), k.val < 26 → (Usize.wrapping_add k 1#usize).val = k.val + 1) :
    ∃ basis' next' ok',
      semanticRankOuterModel platform raw alpha active gamma g d iv fuel basis next lane true =
        ok (basis', next', ok') ∧
      (ok' = true ↔ ∀ k : Nat, lane.val ≤ k → k < min (lane.val + fuel) 26 → laneProp k) ∧
      (ok' = true → Inv (min (lane.val + fuel) 26) basis' next') := by
  induction fuel generalizing basis next lane with
  | zero =>
    refine ⟨basis, next, true, rfl, ?_, fun _ => by
      have hmin : min (lane.val + 0) 26 = lane.val := by omega
      rw [hmin]; exact hinv⟩
    simp only [Nat.add_zero, true_iff]
    intro k hk1 hk2; omega
  | succ fuel ih =>
    by_cases hl : lane.val < 26
    · obtain ⟨basis1, next1, ok3, hact, hok3, hinv1⟩ := hstep lane basis next hl hinv
      simp only [semanticRankOuterModel, hl, and_self, ite_true, hact, bind_ok]
      dsimp! only
      cases ok3 with
      | false =>
        rw [semanticRankOuterModel_false]
        refine ⟨basis1, next1, false, rfl, ?_, fun h => False.elim (Bool.false_ne_true h)⟩
        constructor
        · intro h; exact False.elim (Bool.false_ne_true h)
        · intro hall
          have hlprop : laneProp lane.val := hall lane.val (le_refl _) (by omega)
          exact False.elim (Bool.false_ne_true (hok3.mpr hlprop))
      | true =>
        have hlprop : laneProp lane.val := hok3.mp rfl
        have hnext : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 := hprog lane hl
        have hinv1' : Inv (Usize.wrapping_add lane 1#usize).val basis1 next1 := by
          rw [hnext]; exact hinv1 rfl
        obtain ⟨basis', next', ok', hrec, hiff, hinv'⟩ :=
          ih basis1 next1 (Usize.wrapping_add lane 1#usize) (by omega) hinv1'
        rw [hrec]
        refine ⟨basis', next', ok', rfl, ?_, ?_⟩
        · rw [hiff, hnext]
          constructor
          · intro hall k hk1 hk2
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
            · exact hlprop
            · exact hall k hgt (by omega)
          · intro hall k hk1 hk2
            exact hall k (by omega) (by omega)
        · intro hok'
          have hinv'' := hinv' hok'
          have hmin : min ((Usize.wrapping_add lane 1#usize).val + fuel) 26 =
              min (lane.val + (fuel + 1)) 26 := by rw [hnext]; omega
          rw [hmin] at hinv''
          exact hinv''
    · have h26 : lane.val = 26 := by omega
      refine ⟨basis, next, true, ?_, ?_, ?_⟩
      · simp [semanticRankOuterModel, hl]
      · simp only [true_iff]
        intro k hk1 hk2; omega
      · intro _
        have hmin : min (lane.val + (fuel + 1)) 26 = lane.val := by omega
        rw [hmin]; exact hinv

/-! ### Named bridge B_guard4 -/

/-- Explicit padding-rank (`G4aAt 0`) correspondence between `paddingRankOuterAction`
and `PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c)`. -/
def Guard4PaddingCorr {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace) (active : Array U16 64#usize) : Prop :=
  ∃ (Inv : Nat → PaddingMatrix → Prop) (stepProp : Nat → Prop),
    Inv 0 (Array.repeat 94#usize (Array.repeat 94#usize aspis_core.field.QM31.ZERO)) ∧
    (∀ (j : Usize) (matrix : PaddingMatrix),
      j.val < 94 → Inv j.val matrix →
      ∃ matrix1 ok3,
        paddingRankOuterAction platform raw1 active matrix j = ok (matrix1, ok3) ∧
        (ok3 = true ↔ stepProp j.val) ∧
        (ok3 = true → Inv (j.val + 1) matrix1)) ∧
    ((∀ k : Nat, 0 ≤ k → k < 94 → stepProp k) ↔
      PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c))

/-- Explicit aggregate-rank (`G4e`) correspondence between `aggregate_rank`
and `PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c)`. -/
def Guard4AggCorr {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace) (w : weights.Weights)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) : Prop :=
  ∃ (fb : FbTable) (w1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (a0 a1 : Array aspis_core.field.wide_exact.WideExact 4#usize) (table1 : TailTable)
    (Match : prover.guard4.TailBasis → PTOP.EndLink.SearchState FieldInstance54.WideE 21 → Prop),
    foldBasesModel platform queries 88
      (Array.repeat 88#usize (Array.repeat 256#usize aspis_core.field.M31.ZERO)) 0#usize true =
      ok (fb, true) ∧
    prover.fold publicWeights alpha0 true = ok w1 ∧
    weights.powers 4#usize alpha0 = ok a0 ∧
    weights.powers 4#usize alpha1 = ok a1 ∧
    indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
      (aggregateRank0Action raw1 w publicWeights w1 a0) 1024
      (Array.repeat 1024#usize
        (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)) 0#usize =
      ok table1 ∧
    Match
      { columns := Array.repeat 21#usize
          (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO),
        used := Array.repeat 21#usize false,
        rank := 0#usize }
      (PTOP.EndLink.emptyState FieldInstance54.WideE 21) ∧
    (∀ r b, Match r b → r.rank.val = b.rank) ∧
    (∀ r b, Match r b → r.rank = 18#usize → Array.index_usize r.used 0#usize = ok (b.used 0)) ∧
    (∀ (family : Fin 2) (ch : Fin 3) (r : prover.guard4.TailBasis)
      (b : PTOP.EndLink.SearchState FieldInstance54.WideE 21),
      Match r b → b.rank < 18 →
      ∃ r1 ok2,
        aggregateRankInnerAction queries fb a0 a1 table1
          (Usize.ofNatCore family.val (by have := family.isLt; scalar_tac)) r
          (Usize.ofNatCore (ch.val + 1) (by have := ch.isLt; scalar_tac)) = ok (r1, ok2) ∧
        (ok2 = true ↔ PTOP.EndLink.scheduledChart
          ((PTOP.GuardModel.matricesFixed c).interpolation family)) ∧
        (ok2 = true → Match r1 (PTOP.EndLink.tailColumns b
          (if family = 0 then List.ofFn ((PTOP.GuardModel.matricesFixed c).tails0 ch)
           else List.ofFn ((PTOP.GuardModel.matricesFixed c).tails1 ch)))))

/-- Explicit semantic-rank (`G4b ∧ G4c ∧ G4d`) correspondence between `semantic_rank`
and `PTOP.GuardModel.matricesFixed c`. -/
def Guard4SemCorr {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch) (raw1 : RawTrace)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (gamma : aspis_core.field.wide_exact.WideExact) : Prop :=
  ∃ (g d : aspis_core.field.wide_exact.WideExact)
    (q q1 q2 q3 q4 q5 det : aspis_core.field.QM31) (b : Bool),
    aspis_core.field.wide_exact.WideExact.pow gamma 27#u64 = ok g ∧
    aspis_core.field.wide_exact.WideExact.pow gamma 28#u64 = ok d ∧
    aspis_core.field.wide_exact.WideExact.impl.c0 g = ok q ∧
    aspis_core.field.wide_exact.WideExact.impl.c1 d = ok q1 ∧
    aspis_core.field.QM31.mul q q1 = ok q2 ∧
    aspis_core.field.wide_exact.WideExact.impl.c1 g = ok q3 ∧
    aspis_core.field.wide_exact.WideExact.impl.c0 d = ok q4 ∧
    aspis_core.field.QM31.mul q3 q4 = ok q5 ∧
    aspis_core.field.QM31.sub q2 q5 = ok det ∧
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq det aspis_core.field.QM31.ZERO = ok b ∧
    (b = false ↔ PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c)) ∧
    (b = false → ∃ (iv : aspis_core.field.QM31)
      (Inv : Nat → prover.guard4.SemanticBasis → Usize → Prop) (laneProp : Nat → Prop),
      aspis_core.field.QM31.inv det = ok iv ∧
      Inv 16
        { columns := Array.repeat 1084#usize
            (Array.repeat 10#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO)),
          used := Array.repeat 1084#usize false,
          rank := 0#usize }
        0#usize ∧
      (∀ (lane : Usize) (basis : prover.guard4.SemanticBasis) (next : Usize),
        lane.val < 26 → Inv lane.val basis next →
        ∃ basis1 next1 ok3,
          semanticRankOuterAction platform raw1 alpha active gamma g d iv basis next lane =
            ok (basis1, next1, ok3) ∧
          (ok3 = true ↔ laneProp lane.val) ∧
          (ok3 = true → Inv (lane.val + 1) basis1 next1)) ∧
      (∀ basis' next', Inv 26 basis' next' →
        next' = 1080#usize ∧
        (basis'.rank = 1080#usize ↔ PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c))) ∧
      ((∀ k : Nat, 16 ≤ k → k < 26 → laneProp k) ↔
        PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c)))

/-- Named bridge `B_guard4` (complete result): under active-mask agreement
(`hmasks`, `hrow0`), weight/query trace construction (`hw`, `hq`), and the three
explicit operational-to-rank correspondences (`hpadding_corr`, `hagg_corr`,
`hsem_corr`), `prover.guard4.check` computes `decide (guard4Fixed c)`. -/
theorem B_guard4_result {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) (active : Array U16 64#usize) (raw raw1 : RawTrace)
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active))
    (hrow0 : (active[0]! &&& 1#u16) = 0#u16)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hpadding_corr : Guard4PaddingCorr platform c raw1 active)
    (hagg_corr : Guard4AggCorr platform c raw1 w publicWeights alpha0 alpha1 queries)
    (hsem_corr : Guard4SemCorr platform c raw1 alpha active gamma) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries =
      ok (decide (PTOP.GuardModel.guard4Fixed c)) := by
  -- 1. Unfold guard4.check via guard4_check_spec and discharge masks, row0, raw, queries.
  rw [guard4_check_spec]
  simp only [guard4Program, hmasks, bind_ok, hrow0, ite_true, hw, hq]
  dsimp! only
  -- 2. Padding rank via paddingRankOuterModel_invariant.
  have hpad : prover.guard4.padding_rank raw1 active =
      ok (decide (PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c))) := by
    rw [guard4_padding_rank_spec platform]
    obtain ⟨Inv, stepProp, hinv0, hstep, hiff⟩ := hpadding_corr
    have hprog : ∀ (k : Usize), k.val < 94 → (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      fun k hk => indexed_usize_progress platform 94 (by decide) k hk
    rw [paddingRankOuterModel_invariant platform raw1 active Inv stepProp hstep 94 _ 0#usize hinv0 hprog]
    apply congrArg Result.ok
    apply decide_eq_decide.mpr
    simpa [show (0#usize).val = 0 from rfl] using hiff
  -- 3. Aggregate rank via aggregateRankOuterModel_invariant.
  have hagg : prover.guard4.aggregate_rank raw1 active w publicWeights alpha0 alpha1 queries =
      ok (decide (PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c))) := by
    rw [guard4_aggregate_rank_spec platform]
    obtain ⟨fb, w1, a0, a1, table1, Match, hfb, hw1, ha0, ha1, htbl, hm0, hrank, hused, hstep⟩ := hagg_corr
    dsimp only
    rw [hfb, bind_ok]
    change (do
        let w1 ← prover.fold publicWeights alpha0 true
        let a0 ← weights.powers 4#usize alpha0
        let a1 ← weights.powers 4#usize alpha1
        let table0 := Array.repeat 1024#usize
          (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)
        let table1 ← indexedModel 1024 (fun i : Usize => i.val)
          (fun i => Usize.wrapping_add i 1#usize)
          (aggregateRank0Action raw1 w publicWeights w1 a0) 1024 table0 0#usize
        let basis0 : prover.guard4.TailBasis :=
          { columns := Array.repeat 21#usize
              (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO),
            used := Array.repeat 21#usize false,
            rank := 0#usize }
        let (result, ok1) ←
          aggregateRankOuterModel queries fb a0 a1 table1 2 basis0 0#usize true
        if ok1 then
          if result.rank = 18#usize then Array.index_usize result.used 0#usize
          else ok false
        else ok false) = _
    simp only [hw1, bind_tc_eq, bind_ok, ha0, ha1]
    simp only [htbl, bind_tc_eq, bind_ok]
    obtain ⟨r', b', ok', houter, hok', hno'⟩ :=
      aggregateRankOuterModel_invariant platform (PTOP.GuardModel.matricesFixed c) queries fb a0 a1 table1
        Match hrank hstep _ (PTOP.EndLink.emptyState FieldInstance54.WideE 21) hm0
    rw [houter, bind_ok]; dsimp! only
    cases ok' with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hne : ¬ PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c) := hno' rfl
      simp [hne]
    | true =>
      obtain ⟨hm', hiff⟩ := hok' rfl
      simp only [ite_true]
      by_cases h18 : r'.rank = 18#usize
      · have hb18 : b'.rank = 18 := by rw [← hrank r' b' hm', h18]; rfl
        rw [if_pos h18, hused r' b' hm' h18]
        apply congrArg Result.ok
        change decide (b'.used 0 = true) = decide (PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c))
        apply decide_eq_decide.mpr
        rw [PTOP.EndLink.G4e, hiff]
        simp [hb18]
      · have hb18 : b'.rank ≠ 18 := by
          intro heq
          apply h18
          apply UScalar.eq_of_val_eq
          rw [hrank r' b' hm', heq]
          rfl
        rw [if_neg h18]
        have hne : ¬ PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c) := by
          rw [PTOP.EndLink.G4e, hiff]
          intro ⟨h, _⟩
          exact hb18 h
        simp [hne]
  -- 4. Semantic rank via semanticRankOuterModel_invariant.
  have hsem : prover.guard4.semantic_rank raw1 alpha active gamma =
      ok (decide (PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
        PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c))) := by
    rw [guard4_semantic_rank_spec platform]
    obtain ⟨g, d, q, q1, q2, q3, q4, q5, det, b, hg, hd, hc0g, hc1d, hq2, hc1g, hc0d, hq5, hdet, hb, hg4c, hrest⟩ := hsem_corr
    simp only [hg, hd, hc0g, hc1d, hq2, hc1g, hc0d, hq5, hdet, hb, bind_ok]
    cases b with
    | true =>
      simp only [ite_true]
      have hnc : ¬ PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) := by
        intro hc; exact Bool.false_ne_true.symm (hg4c.mpr hc)
      simp [hnc]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hc : PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) := hg4c.mp rfl
      obtain ⟨iv, Inv, laneProp, hiv, hinv16, hstep, hterm, hiff⟩ := hrest rfl
      rw [hiv, bind_ok]
      have hprog : ∀ (k : Usize), k.val < 26 → (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        fun k hk => indexed_usize_progress platform 26 (by decide) k hk
      obtain ⟨basis', next', ok1, houter, hok1, hinv26⟩ :=
        semanticRankOuterModel_invariant platform raw1 alpha active gamma g d iv
          Inv laneProp hstep 10 _ 0#usize 16#usize (by decide) hinv16 hprog
      rw [houter, bind_ok]; dsimp! only
      cases ok1 with
      | false =>
        rw [if_neg Bool.false_ne_true]
        have hnb : ¬ PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) := by
          intro hb'
          have hall : ∀ k : Nat, 16 ≤ k → k < 26 → laneProp k := hiff.mpr hb'
          have h16 : (16#usize).val = 16 := rfl
          exact Bool.false_ne_true (hok1.mpr (by
            intro k hk1 hk2
            rw [h16] at hk1 hk2
            exact hall k hk1 (by omega)))
        rw [decide_eq_false (fun h => hnb h.1)]
      | true =>
        rw [if_pos rfl]
        have hb' : PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) := by
          apply hiff.mp
          have hall := hok1.mp rfl
          have h16 : (16#usize).val = 16 := rfl
          intro k hk1 hk2
          rw [← h16] at hk1
          exact hall k hk1 (by rw [h16]; omega)
        have hmin : min ((16#usize).val + 10) 26 = 26 := by decide
        have hinv26' : Inv 26 basis' next' := by
          have := hinv26 rfl
          rwa [hmin] at this
        obtain ⟨hnext, hrank⟩ := hterm basis' next' hinv26'
        rw [if_pos hnext]
        apply congrArg Result.ok
        apply decide_eq_decide.mpr
        rw [hrank]
        exact ⟨fun hd => ⟨hb', hc, hd⟩, fun ⟨_, _, hd⟩ => hd⟩
  -- 5. Combine via guard4_rank_values and model_row0Inactive_always_true.
  rw [hpad, hagg, hsem, guard4_rank_values]
  apply congrArg Result.ok
  have hrow0m := model_row0Inactive_always_true c
  by_cases ha : PTOP.EndLinkPivot.G4aAt 0 (PTOP.GuardModel.matricesFixed c) <;>
    by_cases he : PTOP.EndLink.G4e (PTOP.GuardModel.matricesFixed c) <;>
    by_cases hbcd : PTOP.EndLink.G4b (PTOP.GuardModel.matricesFixed c) ∧
      PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ∧
      PTOP.EndLink.G4d (PTOP.GuardModel.matricesFixed c) <;>
    simp [ha, he, hbcd, PTOP.GuardModel.guard4Fixed, PTOP.EndLinkPivot.Guard4PassAt, hrow0m]

/-- Named bridge `B_guard4` (acceptance iff). -/
theorem B_guard4 {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) (active : Array U16 64#usize) (raw raw1 : RawTrace)
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active))
    (hrow0 : (active[0]! &&& 1#u16) = 0#u16)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hpadding_corr : Guard4PaddingCorr platform c raw1 active)
    (hagg_corr : Guard4AggCorr platform c raw1 w publicWeights alpha0 alpha1 queries)
    (hsem_corr : Guard4SemCorr platform c raw1 alpha active gamma) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries = ok true ↔
      PTOP.GuardModel.guard4Fixed c := by
  rw [B_guard4_result platform c w alpha publicWeights gamma alpha0 alpha1 queries active raw raw1
    hmasks hrow0 hw hq hpadding_corr hagg_corr hsem_corr]
  simp only [Result.ok.injEq, decide_eq_true_eq]

/-- Named bridge `B_guard4` (refusal iff). -/
theorem B_guard4_false {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) (active : Array U16 64#usize) (raw raw1 : RawTrace)
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active))
    (hrow0 : (active[0]! &&& 1#u16) = 0#u16)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hpadding_corr : Guard4PaddingCorr platform c raw1 active)
    (hagg_corr : Guard4AggCorr platform c raw1 w publicWeights alpha0 alpha1 queries)
    (hsem_corr : Guard4SemCorr platform c raw1 alpha active gamma) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries = ok false ↔
      ¬ PTOP.GuardModel.guard4Fixed c := by
  rw [B_guard4_result platform c w alpha publicWeights gamma alpha0 alpha1 queries active raw raw1
    hmasks hrow0 hw hq hpadding_corr hagg_corr hsem_corr]
  simp only [Result.ok.injEq, decide_eq_false_iff_not]

#print axioms model_row0Inactive_always_true
#print axioms guard4_refuses_when_row0_active
#print axioms paddingRankOuterModel_invariant
#print axioms aggregateRankInnerModel_invariant
#print axioms aggregateRankOuterModel_invariant
#print axioms semanticRankOuterModel_invariant
#print axioms B_guard4_result
#print axioms B_guard4
#print axioms B_guard4_false
end PTOP.R2L.C
end
