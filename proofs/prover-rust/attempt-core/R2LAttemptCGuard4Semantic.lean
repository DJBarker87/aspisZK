import R2LAttemptCGuard4Local

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Inhabited aspis_core.field.QM31 :=
  ⟨aspis_core.field.QM31.ZERO⟩

local instance : Inhabited SemanticVec :=
  ⟨Array.repeat 271#usize aspis_core.field.QM31.ZERO⟩

theorem guard4_own_table_spec :
    prover.guard4.OWN.val.length = 112 :=
  prover.guard4.OWN.property

theorem guard4_semantic_table_spec :
    prover.guard4.SEMANTIC.val.length = 1080 :=
  prover.guard4.SEMANTIC.property

theorem guard4_semantic_dependencies_spec
    (alpha : Array aspis_core.field.QM31 10#usize) (lane : Usize) :
    prover.guard4.semantic_dependencies alpha lane = (do
      let z := Array.repeat 271#usize aspis_core.field.QM31.ZERO
      let m1 ← prover.guard3.coverage_semantics z alpha lane 0#usize
      let g1 ← prover.guard3.coverage_semantics z alpha 27#usize 0#usize
      let d1 ← prover.guard3.coverage_semantics z alpha 28#usize 0#usize
      ok (Array.make 3#usize [ m1, g1, d1 ])) := by
  rfl

theorem guard4_local_chart_inner_body_spec (v : LocalBlock) (p : Usize) :
    prover.guard4.local_chart_loop0_loop0.body v p =
      if p.val < 112 then do
        let b ← aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq (v[0]!)[p.val]!
          aspis_core.field.M31.ZERO
        if b then ok (ControlFlow.cont (Usize.wrapping_add p 1#usize))
        else ok (ControlFlow.done p)
      else ok (ControlFlow.done p) := by
  by_cases entered : p < 112#usize
  · simp only [prover.guard4.local_chart_loop0_loop0.body,
      entered, show p.val < 112 from entered, ite_true, lift, bind_ok]
    rw [I2.idx_ok29 v 0#usize (by decide), bind_ok]
    simp only [show (0#usize).val = 0 from rfl]
    rw [I2.idx_ok29 v[0]! p entered, bind_ok]
  · simp only [prover.guard4.local_chart_loop0_loop0.body,
      entered, show ¬p.val < 112 from entered, ite_false]

def localChartInnerModel (v : LocalBlock) : Nat → Usize → Result Usize
  | 0, p => ok p
  | fuel + 1, p =>
    if p.val < 112 then do
      let b ← aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq (v[0]!)[p.val]!
        aspis_core.field.M31.ZERO
      if b then localChartInnerModel v fuel (Usize.wrapping_add p 1#usize)
      else ok p
    else ok p

theorem local_chart_inner_loop_step (v : LocalBlock) (p : Usize) :
    prover.guard4.local_chart_loop0_loop0 v p =
      if p.val < 112 then do
        let b ← aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq (v[0]!)[p.val]!
          aspis_core.field.M31.ZERO
        if b then prover.guard4.local_chart_loop0_loop0 v (Usize.wrapping_add p 1#usize)
        else ok p
      else ok p := by
  unfold prover.guard4.local_chart_loop0_loop0
  rw [loop.eq_1]
  rw [guard4_local_chart_inner_body_spec]
  split
  · simp only [Std.bind_assoc]
    congr 1
    funext b
    cases b with
    | false => simp only [Bool.false_eq_true, ite_false, bind_ok]
    | true => simp only [eq_self, ite_true, bind_ok]
  · simp only [bind_ok]

theorem local_chart_inner_loop_fuel (platform : I1.PlatformWord64)
    (v : LocalBlock) (fuel : Nat) (p : Usize) (budget : 112 ≤ p.val + fuel) :
    prover.guard4.local_chart_loop0_loop0 v p = localChartInnerModel v fuel p := by
  induction fuel generalizing p with
  | zero =>
    rw [local_chart_inner_loop_step]
    simp only [localChartInnerModel, show ¬p.val < 112 from by omega, ite_false]
  | succ fuel ih =>
    rw [local_chart_inner_loop_step, localChartInnerModel]
    by_cases entered : p.val < 112
    · simp only [entered]
      apply congrArg (fun f => aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq (v[0]!)[p.val]!
        aspis_core.field.M31.ZERO >>= f)
      funext b
      cases b with
      | false => simp only [Bool.false_eq_true, ite_false]
      | true =>
        simp only [eq_self, ite_true]
        apply ih
        rw [indexed_usize_progress platform 112 (by decide) p entered]
        omega
    · simp only [entered, ite_false]

theorem guard4_local_chart_inner_loop_spec (platform : I1.PlatformWord64)
    (v : LocalBlock) (p : Usize) :
    prover.guard4.local_chart_loop0_loop0 v p = localChartInnerModel v (112 - p.val) p := by
  exact local_chart_inner_loop_fuel platform v _ p (by omega)

def localChartAction (_platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (matrix : LocalMatrix) (j : Usize) :
    Result (LocalMatrix × Bool) := do
  let i1 := UScalar.cast .Usize prover.guard4.OWN[j.val]!
  let v ← prover.guard4.compensated_column raw alpha active lane i1 a b deps
  let v1 ← indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
    (localReduceAction matrix) 112 v 0#usize
  let p ← localChartInnerModel v1 112 0#usize
  let matrix1 ← if p < 112#usize then do
    let a1 ← Array.index_usize v1 0#usize
    let m ← Array.index_usize a1 p
    let iv ← aspis_core.field.M31.inv m
    let v2 ← prover.guard4.local_normalize v1 iv p
    Array.update matrix p v2
    else ok matrix
  ok (matrix1, decide (p < 112#usize))

theorem guard4_local_chart_outer_body_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (matrix : LocalMatrix) (j : Usize) (ok1 : Bool) :
    prover.guard4.local_chart_loop0.body raw alpha active lane a b deps matrix j ok1 =
      if j.val < 112 ∧ ok1 = true then do
        let (matrix1, ok2) ← localChartAction platform raw alpha active lane a b deps matrix j
        ok (ControlFlow.cont (matrix1, Usize.wrapping_add j 1#usize, ok2))
      else ok (ControlFlow.done (ok1, matrix)) := by
  by_cases entered : j < 112#usize
  · cases ok1 with
    | false =>
      simp only [prover.guard4.local_chart_loop0.body, entered, ite_true,
        Bool.false_eq_true, and_false, ite_false]
    | true =>
      simp only [prover.guard4.local_chart_loop0.body, localChartAction,
        entered, show j.val < 112 from entered, and_self, ite_true, lift, bind_ok, Std.bind_assoc]
      rw [I2.idx_ok29 prover.guard4.OWN j entered, bind_ok]
      congr 1; funext v
      rw [guard4_local_reduce_spec platform v matrix 112#usize (by decide)]
      congr 1; funext v1
      rw [guard4_local_chart_inner_loop_spec platform v1 0#usize]
      simp only [show 112 - (0#usize).val = 112 from rfl]
      apply congrArg (fun f => localChartInnerModel v1 112 0#usize >>= f)
      funext p
      by_cases hp : p < 112#usize
      · simp only [hp, ite_true, decide_true, Std.bind_assoc]; rfl
      · simp only [hp, ite_false, decide_false, bind_ok]
        rfl
  · simp only [prover.guard4.local_chart_loop0.body,
      entered, show ¬j.val < 112 from entered, false_and, ite_false]

def localChartModel (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) :
    Nat → LocalMatrix → Usize → Bool → Result (Bool × LocalMatrix)
  | 0, matrix, _, ok1 => ok (ok1, matrix)
  | fuel + 1, matrix, j, ok1 =>
    if j.val < 112 ∧ ok1 = true then do
      let (matrix1, ok2) ← localChartAction platform raw alpha active lane a b deps matrix j
      localChartModel platform raw alpha active lane a b deps fuel matrix1
        (Usize.wrapping_add j 1#usize) ok2
    else ok (ok1, matrix)

theorem local_chart_outer_loop_step (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (matrix : LocalMatrix) (j : Usize) (ok1 : Bool) :
    prover.guard4.local_chart_loop0 raw alpha active lane a b deps matrix j ok1 =
      if j.val < 112 ∧ ok1 = true then do
        let (matrix1, ok2) ← localChartAction platform raw alpha active lane a b deps matrix j
        prover.guard4.local_chart_loop0 raw alpha active lane a b deps matrix1
          (Usize.wrapping_add j 1#usize) ok2
      else ok (ok1, matrix) := by
  unfold prover.guard4.local_chart_loop0
  rw [loop.eq_1]
  dsimp only
  rw [guard4_local_chart_outer_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    congr 1; funext pair
    rcases pair with ⟨matrix1, ok2⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem local_chart_outer_loop_fuel (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (fuel : Nat)
    (matrix : LocalMatrix) (j : Usize) (ok1 : Bool) (budget : 112 ≤ j.val + fuel) :
    prover.guard4.local_chart_loop0 raw alpha active lane a b deps matrix j ok1 =
      localChartModel platform raw alpha active lane a b deps fuel matrix j ok1 := by
  induction fuel generalizing matrix j ok1 with
  | zero =>
    rw [local_chart_outer_loop_step platform]
    simp only [localChartModel, show ¬j.val < 112 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [local_chart_outer_loop_step platform, localChartModel]
    by_cases entered : j.val < 112 ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => localChartAction platform raw alpha active lane a b deps matrix j >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform 112 (by decide) j entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_local_chart_loop0_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (matrix : LocalMatrix) (j : Usize) (ok1 : Bool) :
    prover.guard4.local_chart_loop0 raw alpha active lane a b deps matrix j ok1 =
      localChartModel platform raw alpha active lane a b deps (112 - j.val) matrix j ok1 := by
  exact local_chart_outer_loop_fuel platform raw alpha active lane a b deps _ matrix j ok1 (by omega)

theorem guard4_local_chart_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (matrix : LocalMatrix) :
    prover.guard4.local_chart raw alpha active lane a b deps matrix =
      localChartModel platform raw alpha active lane a b deps 112 matrix 0#usize true := by
  exact guard4_local_chart_loop0_spec platform raw alpha active lane a b deps matrix 0#usize true

abbrev SemanticRow := Array (Array aspis_core.field.M31 112#usize) 10#usize

def semanticCopyAction (v : LocalBlock) (sem : SemanticRow) (block : Usize) :
    Result SemanticRow := do
  let a ← Array.index_usize v (Usize.wrapping_add 1#usize block)
  ok (sem.set block a)

theorem guard4_semantic_rank_copy_body_spec (v : LocalBlock) (sem : SemanticRow) (block : Usize) :
    prover.guard4.semantic_rank_loop0_loop0_loop0.body v sem block =
      indexedStep 10 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (semanticCopyAction v) sem block := by
  by_cases entered : block < 10#usize
  · simp only [prover.guard4.semantic_rank_loop0_loop0_loop0.body, indexedStep,
      semanticCopyAction, entered, show block.val < 10 from entered, ite_true,
      lift, bind_ok, Std.bind_assoc]
    congr 1; funext a
    rw [guard_update_ok sem block a entered, bind_ok]
  · simp only [prover.guard4.semantic_rank_loop0_loop0_loop0.body, indexedStep,
      entered, show ¬block.val < 10 from entered, ite_false]

theorem guard4_semantic_rank_copy_loop_spec (platform : I1.PlatformWord64)
    (v : LocalBlock) (sem : SemanticRow) (block : Usize) :
    prover.guard4.semantic_rank_loop0_loop0_loop0 v sem block =
      indexedModel 10 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (semanticCopyAction v) (10 - block.val) sem block := by
  unfold prover.guard4.semantic_rank_loop0_loop0_loop0
  simp only [guard4_semantic_rank_copy_body_spec]
  exact indexed_loop_spec 10 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (semanticCopyAction v) (indexed_usize_progress platform 10 (by decide)) sem block

def semanticRankInnerAction (_platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (local_ : LocalMatrix)
    (basis : prover.guard4.SemanticBasis) (i : U32) :
    Result (prover.guard4.SemanticBasis × Bool) := do
  let row := UScalar.cast .Usize (i &&& 1023#u32)
  let v ← prover.guard4.compensated_column raw alpha active lane row a b deps
  let v1 ← indexedModel 112 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
    (localReduceAction local_) 112 v 0#usize
  let sem0 := Array.repeat 10#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO)
  let sem1 ← indexedModel 10 (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
    (semanticCopyAction v1) 10 sem0 0#usize
  let (ok2, basis1, _) ← prover.guard4.semantic_insert basis sem1
  ok (basis1, ok2)

theorem guard4_semantic_rank_inner_body_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (local_ : LocalMatrix)
    (basis : prover.guard4.SemanticBasis) (next : Usize) (ok1 : Bool) :
    prover.guard4.semantic_rank_loop0_loop0.body raw alpha active lane a b deps local_
        basis next ok1 =
      if next.val < 1080 ∧ ok1 = true then
        let i := prover.guard4.SEMANTIC[next.val]!
        let i3 := Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr i 10#u32)) 16#usize
        if i3 = lane then do
          let (basis1, ok2) ← semanticRankInnerAction platform raw alpha active lane a b deps
            local_ basis i
          ok (ControlFlow.cont (basis1, Usize.wrapping_add next 1#usize, ok2))
        else ok (ControlFlow.done (basis, next, ok1))
      else ok (ControlFlow.done (basis, next, ok1)) := by
  by_cases entered : next < 1080#usize
  · cases ok1 with
    | false =>
      simp only [prover.guard4.semantic_rank_loop0_loop0.body, entered, ite_true,
        Bool.false_eq_true, and_false, ite_false]
    | true =>
      simp only [prover.guard4.semantic_rank_loop0_loop0.body, semanticRankInnerAction,
        entered, show next.val < 1080 from entered, and_self, ite_true, lift, bind_ok]
      rw [I2.idx_ok29 prover.guard4.SEMANTIC next entered, bind_ok]
      by_cases hl : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr
          prover.guard4.SEMANTIC[next.val]! 10#u32)) 16#usize = lane
      · simp only [hl, ite_true, Std.bind_assoc]
        congr 1; funext v
        rw [guard4_local_reduce_spec platform v local_ 112#usize (by decide)]
        congr 1; funext v1
        rw [guard4_semantic_rank_copy_loop_spec platform v1 _ 0#usize]
        congr 1; funext sem1
        congr 1; funext triple
        rcases triple with ⟨ok2, basis1, _⟩
        dsimp! only
        rw [bind_ok]
        rfl
      · simp only [hl, ite_false]
  · simp only [prover.guard4.semantic_rank_loop0_loop0.body,
      entered, show ¬next.val < 1080 from entered, false_and, ite_false]

def semanticRankInnerModel (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (local_ : LocalMatrix) :
    Nat → prover.guard4.SemanticBasis → Usize → Bool →
      Result (prover.guard4.SemanticBasis × Usize × Bool)
  | 0, basis, next, ok1 => ok (basis, next, ok1)
  | fuel + 1, basis, next, ok1 =>
    if next.val < 1080 ∧ ok1 = true then
      let i := prover.guard4.SEMANTIC[next.val]!
      let i3 := Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr i 10#u32)) 16#usize
      if i3 = lane then do
        let (basis1, ok2) ← semanticRankInnerAction platform raw alpha active lane a b deps
          local_ basis i
        semanticRankInnerModel platform raw alpha active lane a b deps local_
          fuel basis1 (Usize.wrapping_add next 1#usize) ok2
      else ok (basis, next, ok1)
    else ok (basis, next, ok1)

theorem semantic_rank_inner_loop_step (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (local_ : LocalMatrix)
    (basis : prover.guard4.SemanticBasis) (next : Usize) (ok1 : Bool) :
    prover.guard4.semantic_rank_loop0_loop0 raw alpha active basis next lane ok1 a b deps local_ =
      if next.val < 1080 ∧ ok1 = true then
        let i := prover.guard4.SEMANTIC[next.val]!
        let i3 := Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr i 10#u32)) 16#usize
        if i3 = lane then do
          let (basis1, ok2) ← semanticRankInnerAction platform raw alpha active lane a b deps
            local_ basis i
          prover.guard4.semantic_rank_loop0_loop0 raw alpha active basis1
            (Usize.wrapping_add next 1#usize) lane ok2 a b deps local_
        else ok (basis, next, ok1)
      else ok (basis, next, ok1) := by
  unfold prover.guard4.semantic_rank_loop0_loop0
  rw [loop.eq_1]
  dsimp only
  rw [guard4_semantic_rank_inner_body_spec platform]
  split
  · by_cases hl : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr
        prover.guard4.SEMANTIC[next.val]! 10#u32)) 16#usize = lane
    · simp only [hl, ite_true, Std.bind_assoc]
      apply congrArg (fun f => semanticRankInnerAction platform raw alpha active lane a b deps
        local_ basis prover.guard4.SEMANTIC[next.val]! >>= f)
      funext pair
      rcases pair with ⟨basis1, ok2⟩
      dsimp! only
      rw [bind_ok]
    · simp only [hl, ite_false]
      rw [bind_ok]
  · rw [bind_ok]

theorem semantic_rank_inner_loop_fuel (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (lane : Usize) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (local_ : LocalMatrix) (fuel : Nat)
    (basis : prover.guard4.SemanticBasis) (next : Usize) (ok1 : Bool)
    (budget : 1080 ≤ next.val + fuel) :
    prover.guard4.semantic_rank_loop0_loop0 raw alpha active basis next lane ok1 a b deps local_ =
      semanticRankInnerModel platform raw alpha active lane a b deps local_ fuel basis next ok1 := by
  induction fuel generalizing basis next ok1 with
  | zero =>
    rw [semantic_rank_inner_loop_step platform]
    simp only [semanticRankInnerModel, show ¬next.val < 1080 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [semantic_rank_inner_loop_step platform, semanticRankInnerModel]
    by_cases entered : next.val < 1080 ∧ ok1 = true
    · simp only [entered]
      by_cases hl : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr
          prover.guard4.SEMANTIC[next.val]! 10#u32)) 16#usize = lane
      · simp only [hl, ite_true]
        apply congrArg (fun f => semanticRankInnerAction platform raw alpha active lane a b deps
          local_ basis prover.guard4.SEMANTIC[next.val]! >>= f)
        funext pair
        apply ih
        rw [indexed_usize_progress platform 1080 (by decide) next entered.1]
        omega
      · simp only [hl, ite_false]
    · simp only [entered, ite_false]

theorem guard4_semantic_rank_inner_loop_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (basis : prover.guard4.SemanticBasis)
    (next lane : Usize) (ok1 : Bool) (a b : aspis_core.field.QM31)
    (deps : Array SemanticVec 3#usize) (local_ : LocalMatrix) :
    prover.guard4.semantic_rank_loop0_loop0 raw alpha active basis next lane ok1 a b deps local_ =
      semanticRankInnerModel platform raw alpha active lane a b deps local_
        (1080 - next.val) basis next ok1 := by
  exact semantic_rank_inner_loop_fuel platform raw alpha active lane a b deps local_
    _ basis next ok1 (by omega)

def semanticRankOuterAction (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31)
    (basis : prover.guard4.SemanticBasis) (next lane : Usize) :
    Result (prover.guard4.SemanticBasis × Usize × Bool) := do
  if next < 1080#usize then
    let i := prover.guard4.SEMANTIC[next.val]!
    let i3 := Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr i 10#u32)) 16#usize
    if i3 = lane then do
      let z ← aspis_core.field.wide_exact.WideExact.pow gamma (UScalar.cast .U64 lane)
      let q ← aspis_core.field.wide_exact.WideExact.impl.c0 z
      let q1 ← aspis_core.field.wide_exact.WideExact.impl.c1 d
      let q2 ← aspis_core.field.QM31.mul q q1
      let q3 ← aspis_core.field.wide_exact.WideExact.impl.c1 z
      let q4 ← aspis_core.field.wide_exact.WideExact.impl.c0 d
      let q5 ← aspis_core.field.QM31.mul q3 q4
      let q6 ← aspis_core.field.QM31.sub q2 q5
      let a ← aspis_core.field.QM31.mul q6 iv
      let q7 ← aspis_core.field.wide_exact.WideExact.impl.c0 g
      let q8 ← aspis_core.field.QM31.mul q7 q3
      let q9 ← aspis_core.field.wide_exact.WideExact.impl.c1 g
      let q10 ← aspis_core.field.QM31.mul q9 q
      let q11 ← aspis_core.field.QM31.sub q8 q10
      let b ← aspis_core.field.QM31.mul q11 iv
      let deps ← prover.guard4.semantic_dependencies alpha lane
      let local0 := Array.repeat 112#usize
        (Array.repeat 11#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO))
      let (ok2, local1) ←
        localChartModel platform raw alpha active lane a b deps 112 local0 0#usize true
      semanticRankInnerModel platform raw alpha active lane a b deps local1
        (1080 - next.val) basis next ok2
    else ok (basis, next, true)
  else ok (basis, next, true)

theorem guard4_semantic_rank_outer_body_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31)
    (basis : prover.guard4.SemanticBasis) (next lane : Usize) (ok1 : Bool) :
    prover.guard4.semantic_rank_loop0.body raw alpha active gamma g d iv basis next lane ok1 =
      if lane.val < 26 ∧ ok1 = true then do
        let (basis1, next1, ok3) ←
          semanticRankOuterAction platform raw alpha active gamma g d iv basis next lane
        ok (ControlFlow.cont (basis1, next1, Usize.wrapping_add lane 1#usize, ok3))
      else ok (ControlFlow.done (basis, next, ok1)) := by
  by_cases entered : lane < 26#usize
  · cases ok1 with
    | false =>
      simp only [prover.guard4.semantic_rank_loop0.body, entered, ite_true,
        Bool.false_eq_true, and_false, ite_false]
    | true =>
      simp only [prover.guard4.semantic_rank_loop0.body, semanticRankOuterAction,
        entered, show lane.val < 26 from entered, and_self, ite_true, lift, bind_ok]
      by_cases hnext : next < 1080#usize
      · simp only [hnext, ite_true]
        rw [I2.idx_ok29 prover.guard4.SEMANTIC next hnext, bind_ok]
        by_cases hl : Usize.wrapping_add (UScalar.cast .Usize (U32.wrapping_shr
            prover.guard4.SEMANTIC[next.val]! 10#u32)) 16#usize = lane
        · simp only [hl, ite_true, Std.bind_assoc]
          congr 1; funext z
          congr 1; funext q
          congr 1; funext q1
          congr 1; funext q2
          congr 1; funext q3
          congr 1; funext q4
          congr 1; funext q5
          congr 1; funext q6
          congr 1; funext a
          congr 1; funext q7
          congr 1; funext q8
          congr 1; funext q9
          congr 1; funext q10
          congr 1; funext q11
          congr 1; funext b
          congr 1; funext deps
          rw [guard4_local_chart_spec platform]
          apply congrArg (fun f => localChartModel platform raw alpha active lane a b deps 112
            (Array.repeat 112#usize (Array.repeat 11#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO)))
            0#usize true >>= f)
          funext pair
          rcases pair with ⟨ok2, local1⟩
          dsimp! only
          rw [guard4_semantic_rank_inner_loop_spec platform]
        · simp only [hl, ite_false, bind_ok]; rfl
      · simp only [hnext, ite_false, bind_ok]; rfl
  · simp only [prover.guard4.semantic_rank_loop0.body,
      entered, show ¬lane.val < 26 from entered, false_and, ite_false]

def semanticRankOuterModel (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31) :
    Nat → prover.guard4.SemanticBasis → Usize → Usize → Bool →
      Result (prover.guard4.SemanticBasis × Usize × Bool)
  | 0, basis, next, _, ok1 => ok (basis, next, ok1)
  | fuel + 1, basis, next, lane, ok1 =>
    if lane.val < 26 ∧ ok1 = true then do
      let (basis1, next1, ok3) ←
        semanticRankOuterAction platform raw alpha active gamma g d iv basis next lane
      semanticRankOuterModel platform raw alpha active gamma g d iv
        fuel basis1 next1 (Usize.wrapping_add lane 1#usize) ok3
    else ok (basis, next, ok1)

theorem semantic_rank_outer_loop_step (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31)
    (basis : prover.guard4.SemanticBasis) (next lane : Usize) (ok1 : Bool) :
    prover.guard4.semantic_rank_loop0 raw alpha active gamma g d iv basis next lane ok1 =
      if lane.val < 26 ∧ ok1 = true then do
        let (basis1, next1, ok3) ←
          semanticRankOuterAction platform raw alpha active gamma g d iv basis next lane
        prover.guard4.semantic_rank_loop0 raw alpha active gamma g d iv
          basis1 next1 (Usize.wrapping_add lane 1#usize) ok3
      else ok (basis, next, ok1) := by
  unfold prover.guard4.semantic_rank_loop0
  rw [loop.eq_1]
  dsimp only
  rw [guard4_semantic_rank_outer_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    congr 1; funext triple
    rcases triple with ⟨basis1, next1, ok3⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem semantic_rank_outer_loop_fuel (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31)
    (fuel : Nat) (basis : prover.guard4.SemanticBasis) (next lane : Usize) (ok1 : Bool)
    (budget : 26 ≤ lane.val + fuel) :
    prover.guard4.semantic_rank_loop0 raw alpha active gamma g d iv basis next lane ok1 =
      semanticRankOuterModel platform raw alpha active gamma g d iv fuel basis next lane ok1 := by
  induction fuel generalizing basis next lane ok1 with
  | zero =>
    rw [semantic_rank_outer_loop_step platform]
    simp only [semanticRankOuterModel, show ¬lane.val < 26 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [semantic_rank_outer_loop_step platform, semanticRankOuterModel]
    by_cases entered : lane.val < 26 ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => semanticRankOuterAction platform raw alpha active gamma g d iv
        basis next lane >>= f)
      funext triple
      apply ih
      rw [indexed_usize_progress platform 26 (by decide) lane entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_semantic_rank_loop0_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize)
    (gamma g d : aspis_core.field.wide_exact.WideExact) (iv : aspis_core.field.QM31)
    (basis : prover.guard4.SemanticBasis) (next lane : Usize) (ok1 : Bool) :
    prover.guard4.semantic_rank_loop0 raw alpha active gamma g d iv basis next lane ok1 =
      semanticRankOuterModel platform raw alpha active gamma g d iv
        (26 - lane.val) basis next lane ok1 := by
  exact semantic_rank_outer_loop_fuel platform raw alpha active gamma g d iv _ basis next lane ok1 (by omega)

theorem guard4_semantic_rank_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (alpha : Array aspis_core.field.QM31 10#usize)
    (active : Array U16 64#usize) (gamma : aspis_core.field.wide_exact.WideExact) :
    prover.guard4.semantic_rank raw alpha active gamma = (do
      let g ← aspis_core.field.wide_exact.WideExact.pow gamma 27#u64
      let d ← aspis_core.field.wide_exact.WideExact.pow gamma 28#u64
      let q ← aspis_core.field.wide_exact.WideExact.impl.c0 g
      let q1 ← aspis_core.field.wide_exact.WideExact.impl.c1 d
      let q2 ← aspis_core.field.QM31.mul q q1
      let q3 ← aspis_core.field.wide_exact.WideExact.impl.c1 g
      let q4 ← aspis_core.field.wide_exact.WideExact.impl.c0 d
      let q5 ← aspis_core.field.QM31.mul q3 q4
      let det ← aspis_core.field.QM31.sub q2 q5
      let b ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq det aspis_core.field.QM31.ZERO
      if b then ok false
      else do
        let iv ← aspis_core.field.QM31.inv det
        let basis0 : prover.guard4.SemanticBasis :=
          { columns := Array.repeat 1084#usize
              (Array.repeat 10#usize (Array.repeat 112#usize aspis_core.field.M31.ZERO)),
            used := Array.repeat 1084#usize false,
            rank := 0#usize }
        let (basis, next, ok1) ←
          semanticRankOuterModel platform raw alpha active gamma g d iv 10 basis0 0#usize 16#usize true
        if ok1 then if next = 1080#usize then ok (decide (basis.rank = 1080#usize)) else ok false
        else ok false) := by
  unfold prover.guard4.semantic_rank
  congr 1; funext g
  congr 1; funext d
  congr 1; funext q
  congr 1; funext q1
  congr 1; funext q2
  congr 1; funext q3
  congr 1; funext q4
  congr 1; funext q5
  congr 1; funext det
  congr 1; funext b
  cases b with
  | true => rfl
  | false =>
    apply congrArg (fun f => aspis_core.field.QM31.inv det >>= f)
    funext iv
    dsimp only
    rw [guard4_semantic_rank_loop0_spec platform]
    rfl

#print axioms guard4_own_table_spec
#print axioms guard4_semantic_table_spec
#print axioms guard4_semantic_dependencies_spec
#print axioms guard4_local_chart_inner_body_spec
#print axioms guard4_local_chart_inner_loop_spec
#print axioms guard4_local_chart_outer_body_spec
#print axioms guard4_local_chart_loop0_spec
#print axioms guard4_local_chart_spec
#print axioms guard4_semantic_rank_copy_body_spec
#print axioms guard4_semantic_rank_copy_loop_spec
#print axioms guard4_semantic_rank_inner_body_spec
#print axioms guard4_semantic_rank_inner_loop_spec
#print axioms guard4_semantic_rank_outer_body_spec
#print axioms guard4_semantic_rank_loop0_spec
#print axioms guard4_semantic_rank_spec
end PTOP.R2L.C
end
