import R2LAttemptCGuard4Chart

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

def familyRankInnerAction (_platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (state : InterpolationColumn × TailVector) (p : Usize) :
    Result (InterpolationColumn × TailVector) := do
  let x := state.1[p.val]!
  let a := prefix_[p.val]!
  let v1 ← indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (interpolationReduceAction a x) (22 - p.val) state.1 p
  let a1 := tails[p.val]!
  let t1 ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailSubtractBaseAction a1 x) 21 state.2 0#usize
  ok (v1, t1)

theorem guard4_family_rank_inner_body_spec (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (v : InterpolationColumn) (t : TailVector) (p : Usize) :
    prover.guard4.family_rank_loop0_loop0.body prefix_ tails v t p =
      if p.val < 22 then do
        let next ← familyRankInnerAction platform prefix_ tails (v, t) p
        ok (ControlFlow.cont (next.1, next.2, Usize.wrapping_add p 1#usize))
      else ok (ControlFlow.done t) := by
  by_cases entered : p < 22#usize
  · simp only [prover.guard4.family_rank_loop0_loop0.body,
      familyRankInnerAction, entered, show p.val < 22 from entered, ite_true,
      lift, bind_ok, Std.bind_assoc]
    rw [I2.idx_ok29 v p entered, bind_ok, I2.idx_ok29 prefix_ p entered, bind_ok,
      guard4_interpolation_reduce_spec platform v prefix_[p.val]! v[p.val]! p]
    apply congrArg (fun f => indexedModel 22 (fun i : Usize => i.val)
      (fun i => Usize.wrapping_add i 1#usize)
      (interpolationReduceAction prefix_[p.val]! v[p.val]!) (22 - p.val) v p >>= f)
    funext v1
    rw [I2.idx_ok29 tails p entered, bind_ok,
      guard4_tail_subtract_base_spec platform t tails[p.val]! v[p.val]! ]
  · simp only [prover.guard4.family_rank_loop0_loop0.body,
      entered, show ¬p.val < 22 from entered, ite_false]

def familyRankInnerModel (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) :
    Nat → InterpolationColumn → TailVector → Usize → Result TailVector
  | 0, _, t, _ => ok t
  | fuel + 1, v, t, p =>
    if p.val < 22 then do
      let next ← familyRankInnerAction platform prefix_ tails (v, t) p
      familyRankInnerModel platform prefix_ tails fuel next.1 next.2
        (Usize.wrapping_add p 1#usize)
    else ok t

theorem family_rank_inner_loop_step (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (v : InterpolationColumn) (t : TailVector) (p : Usize) :
    prover.guard4.family_rank_loop0_loop0 prefix_ tails v t p =
      if p.val < 22 then do
        let next ← familyRankInnerAction platform prefix_ tails (v, t) p
        prover.guard4.family_rank_loop0_loop0 prefix_ tails next.1 next.2
          (Usize.wrapping_add p 1#usize)
      else ok t := by
  unfold prover.guard4.family_rank_loop0_loop0
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_family_rank_inner_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => familyRankInnerAction platform prefix_ tails (v, t) p >>= f)
    funext next
    rw [bind_ok]
  · simp only [bind_ok]

theorem family_rank_inner_loop_fuel (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (fuel : Nat)
    (v : InterpolationColumn) (t : TailVector) (p : Usize) (budget : 22 ≤ p.val + fuel) :
    prover.guard4.family_rank_loop0_loop0 prefix_ tails v t p =
      familyRankInnerModel platform prefix_ tails fuel v t p := by
  induction fuel generalizing v t p with
  | zero =>
    rw [family_rank_inner_loop_step platform]
    simp only [familyRankInnerModel, show ¬p.val < 22 from by omega, ite_false]
  | succ fuel ih =>
    rw [family_rank_inner_loop_step platform, familyRankInnerModel]
    by_cases entered : p.val < 22
    · simp only [entered]
      apply congrArg (fun f => familyRankInnerAction platform prefix_ tails (v, t) p >>= f)
      funext next
      apply ih
      rw [indexed_usize_progress platform 22 (by decide) p entered]
      omega
    · simp only [entered, ite_false]

theorem guard4_family_rank_inner_loop_spec (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (v : InterpolationColumn) (t : TailVector) (p : Usize) :
    prover.guard4.family_rank_loop0_loop0 prefix_ tails v t p =
      familyRankInnerModel platform prefix_ tails (22 - p.val) v t p := by
  exact family_rank_inner_loop_fuel platform prefix_ tails _ v t p (by omega)

def familyRankAction (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (result : prover.guard4.TailBasis) (d : Usize) :
    Result (prover.guard4.TailBasis × Bool) := do
  let v ← indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (interpolationColumnAction fb queries family d) 22
    (Array.repeat 22#usize aspis_core.field.M31.ZERO) 0#usize
  let at_ := if family = 0#usize
    then Usize.wrapping_add (Usize.wrapping_mul 4#usize d) channel
    else Usize.wrapping_add (Usize.wrapping_mul 16#usize d) (Usize.wrapping_mul 4#usize channel)
  let dep := if family = 0#usize
    then Usize.wrapping_mul 4#usize d
    else Usize.wrapping_mul 16#usize d
  let t ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (familyTailAction table scale at_ dep) 21
    (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize
  let t1 ← familyRankInnerModel platform prefix_ tails 22 v t 0#usize
  let (ok2, result1, _) ← tailInsertModel 21 result t1 0#usize false true
  ok (result1, ok2)

theorem guard4_family_rank_outer_body_spec (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (n : Usize) (result : prover.guard4.TailBasis) (ok1 : Bool) (d : Usize) :
    prover.guard4.family_rank_loop0.body table fb queries family channel scale
        prefix_ tails n result ok1 d =
      if d.val < n.val ∧ result.rank.val < 18 ∧ ok1 = true then do
        let (result1, ok2) ← familyRankAction platform table fb queries family channel scale
          prefix_ tails result d
        ok (ControlFlow.cont (result1, ok2, Usize.wrapping_add d 1#usize))
      else ok (ControlFlow.done (ok1, result)) := by
  by_cases hd : d < n
  · by_cases hr : result.rank < 18#usize
    · cases ok1 with
      | false =>
        simp only [prover.guard4.family_rank_loop0.body, hd, hr, ite_true,
          Bool.false_eq_true, and_false, ite_false]
      | true =>
        simp only [prover.guard4.family_rank_loop0.body, familyRankAction,
          hd, show d.val < n.val from hd, hr, show result.rank.val < 18 from hr,
          and_self, ite_true, lift, bind_ok, Std.bind_assoc]
        rw [guard4_interpolation_column_spec platform fb queries family d]
        apply congrArg (fun f => indexedModel 22 (fun i : Usize => i.val)
          (fun i => Usize.wrapping_add i 1#usize)
          (interpolationColumnAction fb queries family d) 22
          (Array.repeat 22#usize aspis_core.field.M31.ZERO) 0#usize >>= f)
        funext v
        rw [guard4_family_tail_spec platform table family channel d scale]
        dsimp! only
        apply congrArg (fun f => indexedModel 21 (fun i : Usize => i.val)
          (fun i => Usize.wrapping_add i 1#usize)
          (familyTailAction table scale _ _) 21
          (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize >>= f)
        funext t
        rw [guard4_family_rank_inner_loop_spec platform prefix_ tails v t 0#usize]
        apply congrArg (fun f => familyRankInnerModel platform prefix_ tails 22 v t 0#usize >>= f)
        funext t1
        rw [guard4_tail_insert_spec platform result t1]
        apply congrArg (fun f => tailInsertModel 21 result t1 0#usize false true >>= f)
        funext triple
        rcases triple with ⟨ok2, result1, _⟩
        simp only [bind_ok]
        rfl
    · simp only [prover.guard4.family_rank_loop0.body, hd, hr, ite_true,
        show ¬result.rank.val < 18 from hr, false_and, and_false, ite_false]
  · simp only [prover.guard4.family_rank_loop0.body, hd,
      show ¬d.val < n.val from hd, false_and, ite_false]

def familyRankModel (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (n : Usize) :
    Nat → prover.guard4.TailBasis → Bool → Usize → Result (Bool × prover.guard4.TailBasis)
  | 0, result, ok1, _ => ok (ok1, result)
  | fuel + 1, result, ok1, d =>
    if d.val < n.val ∧ result.rank.val < 18 ∧ ok1 = true then do
      let (result1, ok2) ← familyRankAction platform table fb queries family channel scale
        prefix_ tails result d
      familyRankModel platform table fb queries family channel scale prefix_ tails n
        fuel result1 ok2 (Usize.wrapping_add d 1#usize)
    else ok (ok1, result)

theorem family_rank_outer_loop_step (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (n : Usize)
    (result : prover.guard4.TailBasis) (ok1 : Bool) (d : Usize) :
    prover.guard4.family_rank_loop0 table fb queries family channel scale
        result prefix_ tails ok1 n d =
      if d.val < n.val ∧ result.rank.val < 18 ∧ ok1 = true then do
        let (result1, ok2) ← familyRankAction platform table fb queries family channel scale
          prefix_ tails result d
        prover.guard4.family_rank_loop0 table fb queries family channel scale
          result1 prefix_ tails ok2 n (Usize.wrapping_add d 1#usize)
      else ok (ok1, result) := by
  unfold prover.guard4.family_rank_loop0
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_family_rank_outer_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => familyRankAction platform table fb queries family channel scale
      prefix_ tails result d >>= f)
    funext pair
    rcases pair with ⟨result1, ok2⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem family_rank_outer_loop_fuel (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (n : Usize) (hn : n.val ≤ 65535) (fuel : Nat)
    (result : prover.guard4.TailBasis) (ok1 : Bool) (d : Usize)
    (budget : n.val ≤ d.val + fuel) :
    prover.guard4.family_rank_loop0 table fb queries family channel scale
        result prefix_ tails ok1 n d =
      familyRankModel platform table fb queries family channel scale prefix_ tails n
        fuel result ok1 d := by
  induction fuel generalizing result ok1 d with
  | zero =>
    rw [family_rank_outer_loop_step platform]
    simp only [familyRankModel, show ¬d.val < n.val from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [family_rank_outer_loop_step platform, familyRankModel]
    by_cases entered : d.val < n.val ∧ result.rank.val < 18 ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => familyRankAction platform table fb queries family channel scale
        prefix_ tails result d >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform n.val hn d entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_family_rank_loop0_spec (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (result : prover.guard4.TailBasis) (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (ok1 : Bool) (n : Usize) (hn : n.val ≤ 65535) (d : Usize) :
    prover.guard4.family_rank_loop0 table fb queries family channel scale
        result prefix_ tails ok1 n d =
      familyRankModel platform table fb queries family channel scale prefix_ tails n
        (n.val - d.val) result ok1 d := by
  exact family_rank_outer_loop_fuel platform table fb queries family channel scale
    prefix_ tails n hn _ result ok1 d (by omega)

theorem guard4_family_rank_spec (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (result : prover.guard4.TailBasis) :
    prover.guard4.family_rank table fb queries family channel scale result = (do
      let prefix0 := Array.repeat 22#usize (Array.repeat 22#usize aspis_core.field.M31.ZERO)
      let tails0 := Array.repeat 22#usize
        (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO)
      let (ok1, prefix1, tails1) ←
        interpolationChartModel platform table fb queries family channel scale
          22 prefix0 tails0 0#usize true
      let n := if family = 0#usize then 256#usize else 64#usize
      familyRankModel platform table fb queries family channel scale prefix1 tails1 n
        (n.val - 22) result ok1 22#usize) := by
  unfold prover.guard4.family_rank
  dsimp! only
  rw [guard4_interpolation_chart_spec platform]
  apply congrArg (fun f => interpolationChartModel platform table fb queries family channel scale
    22 _ _ 0#usize true >>= f)
  funext triple
  rcases triple with ⟨ok1, prefix1, tails1⟩
  dsimp! only
  by_cases hf : family = 0#usize
  · simp only [hf, ite_true, bind_ok]
    rw [← hf]
    exact guard4_family_rank_loop0_spec platform table fb queries family channel scale
      result prefix1 tails1 ok1 256#usize (by decide) 22#usize
  · simp only [hf, ite_false, bind_ok]
    exact guard4_family_rank_loop0_spec platform table fb queries family channel scale
      result prefix1 tails1 ok1 64#usize (by decide) 22#usize

abbrev RawTrace := Array (Array aspis_core.field.M31 112#usize) 1024#usize

def tailColumn0Action (raw : RawTrace) (row : Usize) (v : TailVector) (k : Usize) :
    Result TailVector := do
  let p := Usize.wrapping_mul 4#usize k
  let a ← Array.index_usize raw row
  let m ← Array.index_usize a p
  let m1 ← Array.index_usize a (Usize.wrapping_add p 1#usize)
  let m2 ← Array.index_usize a (Usize.wrapping_add p 2#usize)
  let m3 ← Array.index_usize a (Usize.wrapping_add p 3#usize)
  let we ← aspis_core.field.wide_exact.WideExact.from_qm31
    { c0 := { a := m, b := m1 }, c1 := { a := m2, b := m3 } }
  Array.update v (Usize.wrapping_add 1#usize k) we

theorem guard4_tail_column_loop0_body_spec (raw : RawTrace) (row : Usize)
    (v : TailVector) (k : Usize) :
    prover.guard4.tail_column_loop0.body raw row v k =
      indexedStep 6 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn0Action raw row) v k := by
  by_cases entered : k < 6#usize
  · simp only [prover.guard4.tail_column_loop0.body, indexedStep, tailColumn0Action,
      entered, show k.val < 6 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
  · simp only [prover.guard4.tail_column_loop0.body, indexedStep,
      entered, show ¬k.val < 6 from entered, ite_false]

theorem guard4_tail_column_loop0_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (row : Usize) (v : TailVector) (k : Usize) :
    prover.guard4.tail_column_loop0 raw row v k =
      indexedModel 6 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn0Action raw row) (6 - k.val) v k := by
  unfold prover.guard4.tail_column_loop0
  simp only [guard4_tail_column_loop0_body_spec]
  exact indexed_loop_spec 6 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailColumn0Action raw row) (indexed_usize_progress platform 6 (by decide)) v k

def tailColumn1Action (public_weights w1 : Slice aspis_core.field.wide_exact.WideExact)
    (a0 : Array aspis_core.field.wide_exact.WideExact 4#usize) (j : Usize)
    (v : TailVector) (t : Usize) : Result TailVector := do
  let i ← j / 4#usize
  let i2 := Usize.wrapping_add (Usize.wrapping_mul 4#usize i) t
  let we ← Slice.index_usize public_weights i2
  let we1 ← aspis_core.field.wide_exact.WideExact.mul_m31 we weights.QUARTER
  let i3 ← j % 4#usize
  let i5 := weights.PERM[t.val]!
  let i6 := Usize.wrapping_add (Usize.wrapping_add 7#usize i3) i5
  let v1 ← Array.update v i6 we1
  let i7 ← j / 16#usize
  let i9 := Usize.wrapping_add (Usize.wrapping_mul 4#usize i7) t
  let we2 ← Slice.index_usize w1 i9
  let we3 ← Array.index_usize a0 i3
  let we4 ← aspis_core.field.wide_exact.WideExact.mul we2 we3
  let we5 ← aspis_core.field.wide_exact.WideExact.mul_m31 we4 weights.QUARTER
  let i10 ← i % 4#usize
  let i12 := Usize.wrapping_add (Usize.wrapping_add 14#usize i10) i5
  Array.update v1 i12 we5

theorem guard4_tail_column_loop1_body_spec
    (public_weights w1 : Slice aspis_core.field.wide_exact.WideExact)
    (a0 : Array aspis_core.field.wide_exact.WideExact 4#usize) (j : Usize)
    (v : TailVector) (t : Usize) :
    prover.guard4.tail_column_loop1.body public_weights w1 a0 j v t =
      indexedStep 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn1Action public_weights w1 a0 j) v t := by
  by_cases entered : t < 4#usize
  · simp only [prover.guard4.tail_column_loop1.body, indexedStep, tailColumn1Action,
      entered, show t.val < 4 from entered, ite_true, lift, bind_ok, Std.bind_assoc]
    apply congrArg (fun f => j / 4#usize >>= f)
    funext i
    apply congrArg (fun f => Slice.index_usize public_weights
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) t) >>= f)
    funext we
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.mul_m31 we weights.QUARTER >>= f)
    funext we1
    apply congrArg (fun f => j % 4#usize >>= f)
    funext i3
    rw [I2.idx_ok29 weights.PERM t entered, bind_ok]
  · simp only [prover.guard4.tail_column_loop1.body, indexedStep,
      entered, show ¬t.val < 4 from entered, ite_false]

theorem guard4_tail_column_loop1_spec (platform : I1.PlatformWord64)
    (public_weights w1 : Slice aspis_core.field.wide_exact.WideExact)
    (a0 : Array aspis_core.field.wide_exact.WideExact 4#usize) (j : Usize)
    (v : TailVector) (t : Usize) :
    prover.guard4.tail_column_loop1 public_weights w1 a0 j v t =
      indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn1Action public_weights w1 a0 j) (4 - t.val) v t := by
  unfold prover.guard4.tail_column_loop1
  simp only [guard4_tail_column_loop1_body_spec]
  exact indexed_loop_spec 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailColumn1Action public_weights w1 a0 j) (indexed_usize_progress platform 4 (by decide)) v t

theorem guard4_tail_column_spec (platform : I1.PlatformWord64)
    (raw : RawTrace) (w : weights.Weights)
    (public_weights w1 : Slice aspis_core.field.wide_exact.WideExact)
    (a0 : Array aspis_core.field.wide_exact.WideExact 4#usize) (j : Usize) :
    prover.guard4.tail_column raw w public_weights w1 a0 j = (do
      let row ← transport.Variant.row transport.Variant.S2 j
      let v := Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO
      let q ← weights.Weights.raw w 0#usize j
      let we ← aspis_core.field.wide_exact.WideExact.from_qm31 q
      let v1 ← indexedModel 6 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn0Action raw row) 6 (v.set 0#usize we) 0#usize
      indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailColumn1Action public_weights w1 a0 j) 4 v1 0#usize) := by
  unfold prover.guard4.tail_column
  dsimp! only
  apply congrArg (fun f => transport.Variant.row transport.Variant.S2 j >>= f)
  funext row
  apply congrArg (fun f => weights.Weights.raw w 0#usize j >>= f)
  funext q
  apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.from_qm31 q >>= f)
  funext we
  rw [guard_update_ok (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize we (by decide),
    bind_ok, guard4_tail_column_loop0_spec platform raw row _ 0#usize]
  apply congrArg (fun f => indexedModel 6 (fun i : Usize => i.val)
    (fun i => Usize.wrapping_add i 1#usize) (tailColumn0Action raw row) 6 _ 0#usize >>= f)
  funext v1
  exact guard4_tail_column_loop1_spec platform public_weights w1 a0 j v1 0#usize

#print axioms guard4_family_rank_inner_body_spec
#print axioms guard4_family_rank_inner_loop_spec
#print axioms guard4_family_rank_outer_body_spec
#print axioms guard4_family_rank_loop0_spec
#print axioms guard4_family_rank_spec
#print axioms guard4_tail_column_loop0_body_spec
#print axioms guard4_tail_column_loop0_spec
#print axioms guard4_tail_column_loop1_body_spec
#print axioms guard4_tail_column_loop1_spec
#print axioms guard4_tail_column_spec
end PTOP.R2L.C
end
