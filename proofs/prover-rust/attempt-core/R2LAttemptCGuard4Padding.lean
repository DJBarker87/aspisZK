import R2LAttemptCGuard4Local

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Inhabited aspis_core.field.QM31 :=
  ⟨aspis_core.field.QM31.ZERO⟩

abbrev PaddingVec := Array aspis_core.field.QM31 94#usize
abbrev PaddingMatrix := Array PaddingVec 94#usize

local instance : Inhabited PaddingVec :=
  ⟨Array.repeat 94#usize aspis_core.field.QM31.ZERO⟩

theorem guard4_padding_table_spec :
    prover.guard4.PADDING.val.length = 94 :=
  prover.guard4.PADDING.property

theorem guard3_coverage_columns_table_spec :
    prover.guard3.COVERAGE_COLUMNS.val.length = 1272 :=
  prover.guard3.COVERAGE_COLUMNS.property

def paddingScaleAction (x : aspis_core.field.QM31) (v : PaddingVec) (k : Usize) :
    Result PaddingVec := do
  let next ← aspis_core.field.QM31.mul v[k.val]! x
  ok (v.set k next)

theorem guard4_padding_scale_body_spec (x : aspis_core.field.QM31)
    (v : PaddingVec) (k : Usize) :
    prover.guard4.padding_scale_loop.body x v k =
      indexedStep 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingScaleAction x) v k := by
  by_cases entered : k < 94#usize
  · simp only [prover.guard4.padding_scale_loop.body, indexedStep, paddingScaleAction,
      entered, show k.val < 94 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    rw [I2.idx_ok29 v k entered, bind_ok]
    congr 1; funext next
    rw [guard_update_ok v k next entered, bind_ok]
  · simp only [prover.guard4.padding_scale_loop.body, indexedStep,
      entered, show ¬k.val < 94 from entered, ite_false]

theorem guard4_padding_scale_loop_spec (platform : I1.PlatformWord64)
    (v : PaddingVec) (x : aspis_core.field.QM31) (k : Usize) :
    prover.guard4.padding_scale_loop v x k =
      indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingScaleAction x) (94 - k.val) v k := by
  unfold prover.guard4.padding_scale_loop
  simp only [guard4_padding_scale_body_spec]
  exact indexed_loop_spec 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (paddingScaleAction x) (indexed_usize_progress platform 94 (by decide)) v k

theorem guard4_padding_scale_spec (platform : I1.PlatformWord64)
    (v : PaddingVec) (x : aspis_core.field.QM31) (start : Usize) :
    prover.guard4.padding_scale v x start =
      indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingScaleAction x) (94 - start.val) v start := by
  exact guard4_padding_scale_loop_spec platform v x start

def paddingReduceAction (b : PaddingVec) (x : aspis_core.field.QM31)
    (v : PaddingVec) (k : Usize) : Result PaddingVec := do
  let q2 ← aspis_core.field.QM31.mul x b[k.val]!
  let next ← aspis_core.field.QM31.sub v[k.val]! q2
  ok (v.set k next)

theorem guard4_padding_reduce_body_spec (b : PaddingVec) (x : aspis_core.field.QM31)
    (v : PaddingVec) (k : Usize) :
    prover.guard4.padding_reduce_loop.body b x v k =
      indexedStep 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingReduceAction b x) v k := by
  by_cases entered : k < 94#usize
  · simp only [prover.guard4.padding_reduce_loop.body, indexedStep, paddingReduceAction,
      entered, show k.val < 94 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    rw [I2.idx_ok29 v k entered, bind_ok, I2.idx_ok29 b k entered, bind_ok]
    congr 1; funext q2
    congr 1; funext next
    rw [guard_update_ok v k next entered, bind_ok]
  · simp only [prover.guard4.padding_reduce_loop.body, indexedStep,
      entered, show ¬k.val < 94 from entered, ite_false]

theorem guard4_padding_reduce_loop_spec (platform : I1.PlatformWord64)
    (v b : PaddingVec) (x : aspis_core.field.QM31) (k : Usize) :
    prover.guard4.padding_reduce_loop v b x k =
      indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingReduceAction b x) (94 - k.val) v k := by
  unfold prover.guard4.padding_reduce_loop
  simp only [guard4_padding_reduce_body_spec]
  exact indexed_loop_spec 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (paddingReduceAction b x) (indexed_usize_progress platform 94 (by decide)) v k

theorem guard4_padding_reduce_spec (platform : I1.PlatformWord64)
    (v b : PaddingVec) (x : aspis_core.field.QM31) (start : Usize) :
    prover.guard4.padding_reduce v b x start =
      indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingReduceAction b x) (94 - start.val) v start := by
  exact guard4_padding_reduce_loop_spec platform v b x start

def ownK0Action (p : RawRow) (v : PaddingVec) (j : Usize) : Result PaddingVec := do
  let at_ := Usize.wrapping_mul 4#usize j
  let m ← Array.index_usize p at_
  let m1 ← Array.index_usize p (Usize.wrapping_add at_ 1#usize)
  let m2 ← Array.index_usize p (Usize.wrapping_add at_ 2#usize)
  let m3 ← Array.index_usize p (Usize.wrapping_add at_ 3#usize)
  ok (v.set j { c0 := { a := m, b := m1 }, c1 := { a := m2, b := m3 } })

theorem guard4_own_k_loop0_body_spec (p : RawRow) (v : PaddingVec) (j : Usize) :
    prover.guard4.own_k_loop0.body p v j =
      if j.val < 6 then do
        let v1 ← ownK0Action p v j
        ok (ControlFlow.cont (v1, Usize.wrapping_add j 1#usize))
      else ok (ControlFlow.done (v, j)) := by
  by_cases entered : j < 6#usize
  · simp only [prover.guard4.own_k_loop0.body, ownK0Action,
      entered, show j.val < 6 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    congr 1; funext m
    congr 1; funext m1
    congr 1; funext m2
    congr 1; funext m3
    rw [guard_update_ok v j _ (by change j.val < 94; have : j.val < 6 := entered; omega), bind_ok]
  · simp only [prover.guard4.own_k_loop0.body,
      entered, show ¬j.val < 6 from entered, ite_false]

def ownK0Model (p : RawRow) : Nat → PaddingVec → Usize → Result (PaddingVec × Usize)
  | 0, v, j => ok (v, j)
  | fuel + 1, v, j =>
    if j.val < 6 then do
      let v1 ← ownK0Action p v j
      ownK0Model p fuel v1 (Usize.wrapping_add j 1#usize)
    else ok (v, j)

theorem own_k_loop0_step (p : RawRow) (v : PaddingVec) (j : Usize) :
    prover.guard4.own_k_loop0 p v j =
      if j.val < 6 then do
        let v1 ← ownK0Action p v j
        prover.guard4.own_k_loop0 p v1 (Usize.wrapping_add j 1#usize)
      else ok (v, j) := by
  unfold prover.guard4.own_k_loop0
  rw [loop.eq_1]
  dsimp only
  rw [guard4_own_k_loop0_body_spec]
  split
  · simp only [Std.bind_assoc]
    congr 1; funext v1
    rw [bind_ok]
  · simp only [bind_ok]

theorem own_k_loop0_fuel (platform : I1.PlatformWord64) (p : RawRow) (fuel : Nat)
    (v : PaddingVec) (j : Usize) (budget : 6 ≤ j.val + fuel) :
    prover.guard4.own_k_loop0 p v j = ownK0Model p fuel v j := by
  induction fuel generalizing v j with
  | zero =>
    rw [own_k_loop0_step]
    simp only [ownK0Model, show ¬j.val < 6 from by omega, ite_false]
  | succ fuel ih =>
    rw [own_k_loop0_step, ownK0Model]
    by_cases entered : j.val < 6
    · simp only [entered]
      apply congrArg (fun f => ownK0Action p v j >>= f)
      funext v1
      apply ih
      rw [indexed_usize_progress platform 6 (by decide) j entered]
      omega
    · simp only [entered, ite_false]

theorem guard4_own_k_loop0_spec (platform : I1.PlatformWord64)
    (p : RawRow) (v : PaddingVec) (j : Usize) :
    prover.guard4.own_k_loop0 p v j = ownK0Model p (6 - j.val) v j := by
  exact own_k_loop0_fuel platform p _ v j (by omega)

def ownK1Action (p : RawRow) (v : PaddingVec) (j : Usize) : Result PaddingVec := do
  let i1 := Usize.wrapping_sub (Usize.wrapping_add 24#usize j) 6#usize
  let m ← Array.index_usize p i1
  let q ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m
  ok (v.set j q)

theorem guard4_own_k_loop1_body_spec (p : RawRow) (v : PaddingVec) (j : Usize) :
    prover.guard4.own_k_loop1.body p v j =
      indexedStep 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownK1Action p) v j := by
  by_cases entered : j < 94#usize
  · simp only [prover.guard4.own_k_loop1.body, indexedStep, ownK1Action,
      entered, show j.val < 94 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    congr 1; funext m
    congr 1; funext q
    rw [guard_update_ok v j q entered, bind_ok]
  · simp only [prover.guard4.own_k_loop1.body, indexedStep,
      entered, show ¬j.val < 94 from entered, ite_false]

theorem guard4_own_k_loop1_spec (platform : I1.PlatformWord64)
    (p : RawRow) (v : PaddingVec) (j : Usize) :
    prover.guard4.own_k_loop1 p v j =
      indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownK1Action p) (94 - j.val) v j := by
  unfold prover.guard4.own_k_loop1
  simp only [guard4_own_k_loop1_body_spec]
  exact indexed_loop_spec 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (ownK1Action p) (indexed_usize_progress platform 94 (by decide)) v j

theorem guard4_own_k_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize) (r : Usize) :
    prover.guard4.own_k raw active r = (do
      let p ← prover.guard4.own_column raw active r
      let v := Array.repeat 94#usize aspis_core.field.QM31.ZERO
      let (v1, j) ← ownK0Model p 6 v 0#usize
      indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (ownK1Action p) (94 - j.val) v1 j) := by
  unfold prover.guard4.own_k
  dsimp only
  congr 1; funext p
  rw [guard4_own_k_loop0_spec platform]
  congr 1; funext pair
  rcases pair with ⟨v1, j⟩
  exact guard4_own_k_loop1_spec platform p v1 j

def paddingRankInnerAction (_platform : I1.PlatformWord64)
    (matrix : PaddingMatrix) (v : PaddingVec) (p : Usize) :
    Result (PaddingMatrix × PaddingVec × Bool) := do
  let x := v[p.val]!
  let b ← core.cmp.PartialEq.ne.trait_default
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 x aspis_core.field.QM31.ZERO
  if b then do
    let a := matrix[p.val]!
    let q := a[p.val]!
    let b1 ← core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q aspis_core.field.QM31.ZERO
    if b1 then do
      let v1 ← indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingReduceAction a x) (94 - p.val) v p
      ok (matrix, v1, false)
    else do
      let iv ← aspis_core.field.QM31.inv x
      let v1 ← indexedModel 94 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (paddingScaleAction iv) (94 - p.val) v p
      ok (matrix.set p v1, v1, true)
  else ok (matrix, v, false)

theorem guard4_padding_rank_inner_body_spec (platform : I1.PlatformWord64)
    (matrix : PaddingMatrix) (v : PaddingVec) (p : Usize) (added : Bool) :
    prover.guard4.padding_rank_loop0_loop0.body matrix v p added =
      if p.val < 94 ∧ added = false then do
        let (matrix1, v1, added1) ← paddingRankInnerAction platform matrix v p
        ok (ControlFlow.cont (matrix1, v1, Usize.wrapping_add p 1#usize, added1))
      else ok (ControlFlow.done (matrix, added)) := by
  by_cases entered : p < 94#usize
  · cases added with
    | true =>
      simp only [prover.guard4.padding_rank_loop0_loop0.body, entered, ite_true,
        Bool.true_eq_false, and_false, ite_false]
    | false =>
      simp only [prover.guard4.padding_rank_loop0_loop0.body, paddingRankInnerAction,
        entered, show p.val < 94 from entered, and_self, ite_true, lift, bind_ok, Std.bind_assoc]
      rw [I2.idx_ok29 v p entered, bind_ok]
      apply congrArg (fun f => core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 v[p.val]! aspis_core.field.QM31.ZERO >>= f)
      funext b
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_ok]
        rfl
      | true =>
        simp only [eq_self, ite_true, Std.bind_assoc]
        rw [I2.idx_ok29 matrix p entered, bind_ok,
          I2.idx_ok29 matrix[p.val]! p entered, bind_ok]
        congr 1; funext b1
        cases b1 with
        | true =>
          simp only [eq_self, ite_true, Std.bind_assoc]
          rw [guard4_padding_reduce_spec platform v matrix[p.val]! v[p.val]! p]
          congr 1; funext v1
          rw [bind_ok]
          rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false, Std.bind_assoc]
          congr 1; funext iv
          rw [guard4_padding_scale_spec platform v iv p]
          congr 1; funext v1
          rw [guard_update_ok matrix p v1 entered, bind_ok, bind_ok]
          rfl
  · simp only [prover.guard4.padding_rank_loop0_loop0.body,
      entered, show ¬p.val < 94 from entered, false_and, ite_false]

def paddingRankInnerModel (platform : I1.PlatformWord64) :
    Nat → PaddingMatrix → PaddingVec → Usize → Bool → Result (PaddingMatrix × Bool)
  | 0, matrix, _, _, added => ok (matrix, added)
  | fuel + 1, matrix, v, p, added =>
    if p.val < 94 ∧ added = false then do
      let (matrix1, v1, added1) ← paddingRankInnerAction platform matrix v p
      paddingRankInnerModel platform fuel matrix1 v1 (Usize.wrapping_add p 1#usize) added1
    else ok (matrix, added)

theorem padding_rank_inner_loop_step (platform : I1.PlatformWord64)
    (matrix : PaddingMatrix) (v : PaddingVec) (p : Usize) (added : Bool) :
    prover.guard4.padding_rank_loop0_loop0 matrix v p added =
      if p.val < 94 ∧ added = false then do
        let (matrix1, v1, added1) ← paddingRankInnerAction platform matrix v p
        prover.guard4.padding_rank_loop0_loop0 matrix1 v1 (Usize.wrapping_add p 1#usize) added1
      else ok (matrix, added) := by
  unfold prover.guard4.padding_rank_loop0_loop0
  rw [loop.eq_1]
  dsimp only
  rw [guard4_padding_rank_inner_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    congr 1; funext triple
    rcases triple with ⟨matrix1, v1, added1⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem padding_rank_inner_loop_fuel (platform : I1.PlatformWord64)
    (fuel : Nat) (matrix : PaddingMatrix) (v : PaddingVec) (p : Usize) (added : Bool)
    (budget : 94 ≤ p.val + fuel) :
    prover.guard4.padding_rank_loop0_loop0 matrix v p added =
      paddingRankInnerModel platform fuel matrix v p added := by
  induction fuel generalizing matrix v p added with
  | zero =>
    rw [padding_rank_inner_loop_step platform]
    simp only [paddingRankInnerModel, show ¬p.val < 94 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [padding_rank_inner_loop_step platform, paddingRankInnerModel]
    by_cases entered : p.val < 94 ∧ added = false
    · simp only [entered]
      apply congrArg (fun f => paddingRankInnerAction platform matrix v p >>= f)
      funext triple
      apply ih
      rw [indexed_usize_progress platform 94 (by decide) p entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_padding_rank_inner_loop_spec (platform : I1.PlatformWord64)
    (matrix : PaddingMatrix) (v : PaddingVec) (p : Usize) (added : Bool) :
    prover.guard4.padding_rank_loop0_loop0 matrix v p added =
      paddingRankInnerModel platform (94 - p.val) matrix v p added := by
  exact padding_rank_inner_loop_fuel platform _ matrix v p added (by omega)

def paddingRankOuterAction (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize) (matrix : PaddingMatrix) (j : Usize) :
    Result (PaddingMatrix × Bool) := do
  let row := UScalar.cast .Usize prover.guard4.PADDING[j.val]!
  let ok2 ← if row != 0#usize then prover.guard4.inactive active row else ok false
  let v ← prover.guard4.own_k raw active row
  let (matrix1, added) ← paddingRankInnerModel platform 94 matrix v 0#usize false
  ok (matrix1, if ok2 then added else false)

theorem guard4_padding_rank_outer_body_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize)
    (matrix : PaddingMatrix) (j : Usize) (ok1 : Bool) :
    prover.guard4.padding_rank_loop0.body raw active matrix j ok1 =
      if j.val < 94 ∧ ok1 = true then do
        let (matrix1, ok3) ← paddingRankOuterAction platform raw active matrix j
        ok (ControlFlow.cont (matrix1, Usize.wrapping_add j 1#usize, ok3))
      else ok (ControlFlow.done ok1) := by
  by_cases entered : j < 94#usize
  · cases ok1 with
    | false =>
      simp only [prover.guard4.padding_rank_loop0.body, entered, ite_true,
        Bool.false_eq_true, and_false, ite_false]
    | true =>
      simp only [prover.guard4.padding_rank_loop0.body, paddingRankOuterAction,
        entered, show j.val < 94 from entered, and_self, ite_true, lift, bind_ok, Std.bind_assoc]
      rw [I2.idx_ok29 prover.guard4.PADDING j entered, bind_ok]
      congr 1; funext ok2
      congr 1; funext v
      rw [guard4_padding_rank_inner_loop_spec platform]
      congr 1; funext pair
      rcases pair with ⟨matrix1, added⟩
      cases ok2 with
      | false => simp only [Bool.false_eq_true, ite_false, bind_ok]; dsimp! only; rw [bind_ok]; rfl
      | true => simp only [eq_self, ite_true, bind_ok]; dsimp! only; rw [bind_ok]; rfl
  · simp only [prover.guard4.padding_rank_loop0.body,
      entered, show ¬j.val < 94 from entered, false_and, ite_false]

def paddingRankOuterModel (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize) :
    Nat → PaddingMatrix → Usize → Bool → Result Bool
  | 0, _, _, ok1 => ok ok1
  | fuel + 1, matrix, j, ok1 =>
    if j.val < 94 ∧ ok1 = true then do
      let (matrix1, ok3) ← paddingRankOuterAction platform raw active matrix j
      paddingRankOuterModel platform raw active fuel matrix1 (Usize.wrapping_add j 1#usize) ok3
    else ok ok1

theorem padding_rank_outer_loop_step (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize)
    (matrix : PaddingMatrix) (j : Usize) (ok1 : Bool) :
    prover.guard4.padding_rank_loop0 raw active matrix j ok1 =
      if j.val < 94 ∧ ok1 = true then do
        let (matrix1, ok3) ← paddingRankOuterAction platform raw active matrix j
        prover.guard4.padding_rank_loop0 raw active matrix1 (Usize.wrapping_add j 1#usize) ok3
      else ok ok1 := by
  unfold prover.guard4.padding_rank_loop0
  rw [loop.eq_1]
  dsimp only
  rw [guard4_padding_rank_outer_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    congr 1; funext pair
    rcases pair with ⟨matrix1, ok3⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem padding_rank_outer_loop_fuel (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize) (fuel : Nat)
    (matrix : PaddingMatrix) (j : Usize) (ok1 : Bool) (budget : 94 ≤ j.val + fuel) :
    prover.guard4.padding_rank_loop0 raw active matrix j ok1 =
      paddingRankOuterModel platform raw active fuel matrix j ok1 := by
  induction fuel generalizing matrix j ok1 with
  | zero =>
    rw [padding_rank_outer_loop_step platform]
    simp only [paddingRankOuterModel, show ¬j.val < 94 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [padding_rank_outer_loop_step platform, paddingRankOuterModel]
    by_cases entered : j.val < 94 ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => paddingRankOuterAction platform raw active matrix j >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform 94 (by decide) j entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_padding_rank_loop0_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize)
    (matrix : PaddingMatrix) (j : Usize) (ok1 : Bool) :
    prover.guard4.padding_rank_loop0 raw active matrix j ok1 =
      paddingRankOuterModel platform raw active (94 - j.val) matrix j ok1 := by
  exact padding_rank_outer_loop_fuel platform raw active _ matrix j ok1 (by omega)

theorem guard4_padding_rank_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (active : Array U16 64#usize) :
    prover.guard4.padding_rank raw active =
      paddingRankOuterModel platform raw active 94
        (Array.repeat 94#usize (Array.repeat 94#usize aspis_core.field.QM31.ZERO)) 0#usize true := by
  unfold prover.guard4.padding_rank
  exact guard4_padding_rank_loop0_spec platform raw active _ 0#usize true

def guardQueryColumnAction (at_ : Usize) (w : weights.Weights) (raw : RawTrace) (j : Usize) :
    Result RawTrace := do
  let i ← transport.Variant.row transport.Variant.S2 j
  let column ← Array.index_usize raw i
  let q ← weights.Weights.raw w 5#usize j
  let column1 ← Array.update column at_ q.c0.a
  Array.update raw i column1

theorem guard_query_column_body_spec (at_ : Usize) (w : weights.Weights)
    (raw : RawTrace) (j : Usize) :
    prover.guard_query_column_loop.body at_ w raw j =
      indexedStep 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (guardQueryColumnAction at_ w) raw j := by
  by_cases entered : j < 1024#usize
  · simp only [prover.guard_query_column_loop.body, indexedStep, guardQueryColumnAction,
      entered, show j.val < 1024 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
  · simp only [prover.guard_query_column_loop.body, indexedStep,
      entered, show ¬j.val < 1024 from entered, ite_false]

theorem guard_query_column_loop_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (at_ : Usize) (w : weights.Weights) (j : Usize) :
    prover.guard_query_column_loop raw at_ w j =
      indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (guardQueryColumnAction at_ w) (1024 - j.val) raw j := by
  unfold prover.guard_query_column_loop
  simp only [guard_query_column_body_spec]
  exact indexed_loop_spec 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (guardQueryColumnAction at_ w) (indexed_usize_progress platform 1024 (by decide)) raw j

theorem guard_query_column_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (query : U32) (at_ s : Usize) :
    prover.guard_query_column raw alpha query at_ s = (do
      let i2 := Usize.wrapping_add (Usize.wrapping_mul 4#usize (UScalar.cast .Usize query)) s
      let r ← aspis_core.r0.domain.InitialIndex.new i2
      match r with
      | core.result.Result.Ok index =>
        let p ← aspis_core.r0.domain.stored_point
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField index
        let r1 ← weights.Weights.new transport.Variant.S2 alpha
          (Array.make 2#usize [ { x := p.x, y := p.y }, { x := p.x, y := p.y } ])
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let raw1 ← indexedModel 1024 (fun i : Usize => i.val)
            (fun i => Usize.wrapping_add i 1#usize) (guardQueryColumnAction at_ val) 1024 raw 0#usize
          ok (core.result.Result.Ok (), raw1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame verifier.Error) residual
          ok (r2, raw)
      | core.result.Result.Err _ => ok (core.result.Result.Err verifier.Error.Rejected, raw)) := by
  unfold prover.guard_query_column
  simp only [lift, bind_ok]
  congr 1; funext r
  cases r with
  | Err _ => rfl
  | Ok index =>
    dsimp only
    congr 1; funext p
    congr 1; funext r1
    congr 1; funext cf
    cases cf with
    | Break residual => rfl
    | Continue val =>
      dsimp only
      rw [guard_query_column_loop_spec platform]
      rfl

def guardQueryColumnsAction (alpha : Array aspis_core.field.QM31 10#usize)
    (queries : Array U32 22#usize) (raw : RawTrace) (i : Usize)
    (result : core.result.Result Unit verifier.Error) :
    Result (RawTrace × core.result.Result Unit verifier.Error) := do
  match result with
  | core.result.Result.Ok _ =>
    let i1 ← i / 4#usize
    let i2 ← Array.index_usize queries i1
    let i3 := Usize.wrapping_add 24#usize i
    let i4 ← i % 4#usize
    let (result2, raw2) ← prover.guard_query_column raw alpha i2 i3 i4
    ok (raw2, result2)
  | core.result.Result.Err _ => ok (raw, result)

theorem guard_query_columns_body_spec (alpha : Array aspis_core.field.QM31 10#usize)
    (queries : Array U32 22#usize) (raw : RawTrace) (i : Usize)
    (result : core.result.Result Unit verifier.Error) :
    prover.guard_query_columns_loop.body alpha queries raw i result =
      if i.val < 88 then do
        let (raw1, result1) ← guardQueryColumnsAction alpha queries raw i result
        ok (ControlFlow.cont (raw1, Usize.wrapping_add i 1#usize, result1))
      else ok (ControlFlow.done (result, raw)) := by
  by_cases entered : i < 88#usize
  · simp only [prover.guard_query_columns_loop.body, guardQueryColumnsAction,
      entered, show i.val < 88 from entered, ite_true, lift, bind_ok]
    cases result with
    | Err _ => simp only [bind_ok]
    | Ok _ => simp only [Std.bind_assoc]
  · simp only [prover.guard_query_columns_loop.body,
      entered, show ¬i.val < 88 from entered, ite_false]

def guardQueryColumnsModel (alpha : Array aspis_core.field.QM31 10#usize)
    (queries : Array U32 22#usize) :
    Nat → RawTrace → Usize → core.result.Result Unit verifier.Error →
      Result (core.result.Result Unit verifier.Error × RawTrace)
  | 0, raw, _, result => ok (result, raw)
  | fuel + 1, raw, i, result =>
    if i.val < 88 then do
      let (raw1, result1) ← guardQueryColumnsAction alpha queries raw i result
      guardQueryColumnsModel alpha queries fuel raw1 (Usize.wrapping_add i 1#usize) result1
    else ok (result, raw)

theorem guard_query_columns_loop_step (alpha : Array aspis_core.field.QM31 10#usize)
    (queries : Array U32 22#usize) (raw : RawTrace) (i : Usize)
    (result : core.result.Result Unit verifier.Error) :
    prover.guard_query_columns_loop raw alpha queries i result =
      if i.val < 88 then do
        let (raw1, result1) ← guardQueryColumnsAction alpha queries raw i result
        prover.guard_query_columns_loop raw1 alpha queries (Usize.wrapping_add i 1#usize) result1
      else ok (result, raw) := by
  unfold prover.guard_query_columns_loop
  rw [loop.eq_1]
  dsimp only
  rw [guard_query_columns_body_spec]
  split
  · simp only [Std.bind_assoc]
    congr 1; funext pair
    rcases pair with ⟨raw1, result1⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem guard_query_columns_loop_fuel (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (queries : Array U32 22#usize)
    (fuel : Nat) (raw : RawTrace) (i : Usize) (result : core.result.Result Unit verifier.Error)
    (budget : 88 ≤ i.val + fuel) :
    prover.guard_query_columns_loop raw alpha queries i result =
      guardQueryColumnsModel alpha queries fuel raw i result := by
  induction fuel generalizing raw i result with
  | zero =>
    rw [guard_query_columns_loop_step]
    simp only [guardQueryColumnsModel, show ¬i.val < 88 from by omega, ite_false]
  | succ fuel ih =>
    rw [guard_query_columns_loop_step, guardQueryColumnsModel]
    by_cases entered : i.val < 88
    · simp only [entered]
      apply congrArg (fun f => guardQueryColumnsAction alpha queries raw i result >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform 88 (by decide) i entered]
      omega
    · simp only [entered, ite_false]

theorem guard_query_columns_loop_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (queries : Array U32 22#usize) (i : Usize) (result : core.result.Result Unit verifier.Error) :
    prover.guard_query_columns_loop raw alpha queries i result =
      guardQueryColumnsModel alpha queries (88 - i.val) raw i result := by
  exact guard_query_columns_loop_fuel platform alpha queries _ raw i result (by omega)

theorem guard_query_columns_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (queries : Array U32 22#usize) :
    prover.guard_query_columns raw alpha queries =
      guardQueryColumnsModel alpha queries 88 raw 0#usize (core.result.Result.Ok ()) := by
  exact guard_query_columns_loop_spec platform raw alpha queries 0#usize (core.result.Result.Ok ())

#print axioms guard4_padding_table_spec
#print axioms guard3_coverage_columns_table_spec
#print axioms guard4_padding_scale_body_spec
#print axioms guard4_padding_scale_loop_spec
#print axioms guard4_padding_scale_spec
#print axioms guard4_padding_reduce_body_spec
#print axioms guard4_padding_reduce_loop_spec
#print axioms guard4_padding_reduce_spec
#print axioms guard4_own_k_loop0_body_spec
#print axioms guard4_own_k_loop0_spec
#print axioms guard4_own_k_loop1_body_spec
#print axioms guard4_own_k_loop1_spec
#print axioms guard4_own_k_spec
#print axioms guard4_padding_rank_inner_body_spec
#print axioms guard4_padding_rank_inner_loop_spec
#print axioms guard4_padding_rank_outer_body_spec
#print axioms guard4_padding_rank_loop0_spec
#print axioms guard4_padding_rank_spec
#print axioms guard_query_column_body_spec
#print axioms guard_query_column_loop_spec
#print axioms guard_query_column_spec
#print axioms guard_query_columns_body_spec
#print axioms guard_query_columns_loop_spec
#print axioms guard_query_columns_spec
end PTOP.R2L.C
end
