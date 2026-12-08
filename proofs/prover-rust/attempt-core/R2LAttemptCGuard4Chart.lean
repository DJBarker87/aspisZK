import R2LAttemptCGuard4Tail

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

abbrev InterpolationPrefix := Array InterpolationColumn 22#usize
abbrev InterpolationTails := Array TailVector 22#usize

def interpolationChartInnerAction (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (state : InterpolationColumn × TailVector) (p : Usize) :
    Result (InterpolationColumn × TailVector) := do
  let x ← Array.index_usize state.1 p
  let a ← Array.index_usize prefix_ p
  let v1 ← indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (interpolationReduceAction a x) (22 - p.val) state.1 p
  let a1 ← Array.index_usize tails p
  let t1 ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailSubtractBaseAction a1 x) 21 state.2 0#usize
  ok (v1, t1)

theorem guard4_interpolation_chart_inner_body_spec (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (d : Usize) (v : InterpolationColumn) (t : TailVector) (p : Usize) :
    prover.guard4.interpolation_chart_loop0_loop0.body prefix_ tails d v t p =
      if p.val < d.val then do
        let next ← interpolationChartInnerAction platform prefix_ tails (v, t) p
        ok (ControlFlow.cont (next.1, next.2, Usize.wrapping_add p 1#usize))
      else ok (ControlFlow.done (v, t)) := by
  by_cases entered : p < d
  · simp only [prover.guard4.interpolation_chart_loop0_loop0.body,
      interpolationChartInnerAction, entered, show p.val < d.val from entered, ite_true,
      lift, bind_ok, Std.bind_assoc]
    apply congrArg (fun f => Array.index_usize v p >>= f)
    funext x
    apply congrArg (fun f => Array.index_usize prefix_ p >>= f)
    funext a
    rw [guard4_interpolation_reduce_spec platform v a x p]
    apply congrArg (fun f => indexedModel 22 (fun i : Usize => i.val)
      (fun i => Usize.wrapping_add i 1#usize) (interpolationReduceAction a x) (22 - p.val) v p >>= f)
    funext v1
    apply congrArg (fun f => Array.index_usize tails p >>= f)
    funext a1
    rw [guard4_tail_subtract_base_spec platform t a1 x]
  · simp only [prover.guard4.interpolation_chart_loop0_loop0.body,
      entered, show ¬p.val < d.val from entered, ite_false]

def interpolationChartInnerModel (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (d : Usize) :
    Nat → InterpolationColumn → TailVector → Usize →
      Result (InterpolationColumn × TailVector)
  | 0, v, t, _ => ok (v, t)
  | fuel + 1, v, t, p =>
    if p.val < d.val then do
      let next ← interpolationChartInnerAction platform prefix_ tails (v, t) p
      interpolationChartInnerModel platform prefix_ tails d fuel next.1 next.2
        (Usize.wrapping_add p 1#usize)
    else ok (v, t)

theorem interpolation_chart_inner_loop_step (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (d : Usize) (v : InterpolationColumn) (t : TailVector) (p : Usize) :
    prover.guard4.interpolation_chart_loop0_loop0 prefix_ tails d v t p =
      if p.val < d.val then do
        let next ← interpolationChartInnerAction platform prefix_ tails (v, t) p
        prover.guard4.interpolation_chart_loop0_loop0 prefix_ tails d next.1 next.2
          (Usize.wrapping_add p 1#usize)
      else ok (v, t) := by
  unfold prover.guard4.interpolation_chart_loop0_loop0
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_interpolation_chart_inner_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => interpolationChartInnerAction platform prefix_ tails (v, t) p >>= f)
    funext next
    rw [bind_ok]
  · simp only [bind_ok]

theorem interpolation_chart_inner_loop_fuel (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (d : Usize) (hd : d.val ≤ 65535) (fuel : Nat)
    (v : InterpolationColumn) (t : TailVector) (p : Usize) (budget : d.val ≤ p.val + fuel) :
    prover.guard4.interpolation_chart_loop0_loop0 prefix_ tails d v t p =
      interpolationChartInnerModel platform prefix_ tails d fuel v t p := by
  induction fuel generalizing v t p with
  | zero =>
    rw [interpolation_chart_inner_loop_step platform]
    simp only [interpolationChartInnerModel, show ¬p.val < d.val from by omega, ite_false]
  | succ fuel ih =>
    rw [interpolation_chart_inner_loop_step platform, interpolationChartInnerModel]
    by_cases entered : p.val < d.val
    · simp only [entered]
      apply congrArg (fun f => interpolationChartInnerAction platform prefix_ tails (v, t) p >>= f)
      funext next
      apply ih
      rw [indexed_usize_progress platform d.val hd p entered]
      omega
    · simp only [entered, ite_false]

theorem guard4_interpolation_chart_inner_loop_spec (platform : I1.PlatformWord64)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (d : Usize) (hd : d.val ≤ 65535)
    (v : InterpolationColumn) (t : TailVector) (p : Usize) :
    prover.guard4.interpolation_chart_loop0_loop0 prefix_ tails d v t p =
      interpolationChartInnerModel platform prefix_ tails d (d.val - p.val) v t p := by
  exact interpolation_chart_inner_loop_fuel platform prefix_ tails d hd _ v t p (by omega)

def interpolationChartAction (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (d : Usize) :
    Result (InterpolationPrefix × InterpolationTails × Bool) := do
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
  let (v1, t1) ← interpolationChartInnerModel platform prefix_ tails d d.val v t 0#usize
  let m := v1[d.val]!
  let ok2 ← core.cmp.PartialEq.ne.trait_default
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m aspis_core.field.M31.ZERO
  if ok2 then do
    let iv ← aspis_core.field.M31.inv m
    let v2 ← indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
      (interpolationScaleAction iv) (22 - d.val) v1 d
    let t2 ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
      (tailScaleBaseAction iv) 21 t1 0#usize
    ok (prefix_.set d v2, tails.set d t2, true)
  else ok (prefix_, tails, false)

theorem guard4_interpolation_chart_outer_body_spec (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (d : Usize) (ok1 : Bool) :
    prover.guard4.interpolation_chart_loop0.body table fb queries family channel scale
        prefix_ tails d ok1 =
      if d.val < 22 ∧ ok1 = true then do
        let (prefix1, tails1, ok2) ←
          interpolationChartAction platform table fb queries family channel scale prefix_ tails d
        ok (ControlFlow.cont (prefix1, tails1, Usize.wrapping_add d 1#usize, ok2))
      else ok (ControlFlow.done (ok1, prefix_, tails)) := by
  by_cases entered : d < 22#usize
  · cases ok1 with
    | false =>
      simp only [prover.guard4.interpolation_chart_loop0.body, entered, ite_true,
        Bool.false_eq_true, and_false, ite_false]
    | true =>
      have hd : d.val ≤ 65535 := by
        have hlt : d.val < 22 := entered
        omega
      simp only [prover.guard4.interpolation_chart_loop0.body, interpolationChartAction,
        entered, show d.val < 22 from entered, and_self, ite_true, lift, bind_ok, Std.bind_assoc]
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
      rw [guard4_interpolation_chart_inner_loop_spec platform prefix_ tails d hd v t 0#usize]
      simp only [show d.val - (0#usize).val = d.val from by change d.val - 0 = d.val; omega]
      apply congrArg (fun f => interpolationChartInnerModel platform prefix_ tails d d.val v t 0#usize >>= f)
      funext pair
      rcases pair with ⟨v1, t1⟩
      dsimp! only
      rw [I2.idx_ok29 v1 d entered, bind_ok]
      simp only [Std.bind_assoc]
      apply congrArg (fun f => core.cmp.PartialEq.ne.trait_default
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31 v1[d.val]! aspis_core.field.M31.ZERO >>= f)
      funext ok2
      cases ok2 with
      | false => simp only [Bool.false_eq_true, ite_false, bind_ok]; rfl
      | true =>
        simp only [eq_self, ite_true, Std.bind_assoc]
        apply congrArg (fun f => aspis_core.field.M31.inv v1[d.val]! >>= f)
        funext iv
        rw [guard4_interpolation_scale_spec platform v1 iv d]
        apply congrArg (fun f => indexedModel 22 (fun i : Usize => i.val)
          (fun i => Usize.wrapping_add i 1#usize) (interpolationScaleAction iv) (22 - d.val) v1 d >>= f)
        funext v2
        rw [guard4_tail_scale_base_spec platform t1 iv]
        apply congrArg (fun f => indexedModel 21 (fun i : Usize => i.val)
          (fun i => Usize.wrapping_add i 1#usize) (tailScaleBaseAction iv) 21 t1 0#usize >>= f)
        funext t2
        rw [guard_update_ok prefix_ d v2 entered, guard_update_ok tails d t2 entered]
        simp only [bind_ok]
        rfl
  · simp only [prover.guard4.interpolation_chart_loop0.body,
      entered, show ¬d.val < 22 from entered, false_and, ite_false]

def interpolationChartModel (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact) :
    Nat → InterpolationPrefix → InterpolationTails → Usize → Bool →
      Result (Bool × InterpolationPrefix × InterpolationTails)
  | 0, prefix_, tails, _, ok1 => ok (ok1, prefix_, tails)
  | fuel + 1, prefix_, tails, d, ok1 =>
    if d.val < 22 ∧ ok1 = true then do
      let (prefix1, tails1, ok2) ←
        interpolationChartAction platform table fb queries family channel scale prefix_ tails d
      interpolationChartModel platform table fb queries family channel scale
        fuel prefix1 tails1 (Usize.wrapping_add d 1#usize) ok2
    else ok (ok1, prefix_, tails)

theorem interpolation_chart_outer_loop_step (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (d : Usize) (ok1 : Bool) :
    prover.guard4.interpolation_chart_loop0 table fb queries family channel scale
        prefix_ tails d ok1 =
      if d.val < 22 ∧ ok1 = true then do
        let (prefix1, tails1, ok2) ←
          interpolationChartAction platform table fb queries family channel scale prefix_ tails d
        prover.guard4.interpolation_chart_loop0 table fb queries family channel scale
          prefix1 tails1 (Usize.wrapping_add d 1#usize) ok2
      else ok (ok1, prefix_, tails) := by
  unfold prover.guard4.interpolation_chart_loop0
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_interpolation_chart_outer_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => interpolationChartAction platform table fb queries family channel scale
      prefix_ tails d >>= f)
    funext triple
    rcases triple with ⟨prefix1, tails1, ok2⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem interpolation_chart_outer_loop_fuel (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (fuel : Nat) (prefix_ : InterpolationPrefix) (tails : InterpolationTails)
    (d : Usize) (ok1 : Bool) (budget : 22 ≤ d.val + fuel) :
    prover.guard4.interpolation_chart_loop0 table fb queries family channel scale
        prefix_ tails d ok1 =
      interpolationChartModel platform table fb queries family channel scale
        fuel prefix_ tails d ok1 := by
  induction fuel generalizing prefix_ tails d ok1 with
  | zero =>
    rw [interpolation_chart_outer_loop_step platform]
    simp only [interpolationChartModel, show ¬d.val < 22 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [interpolation_chart_outer_loop_step platform, interpolationChartModel]
    by_cases entered : d.val < 22 ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => interpolationChartAction platform table fb queries family channel scale
        prefix_ tails d >>= f)
      funext triple
      apply ih
      rw [indexed_usize_progress platform 22 (by decide) d entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_interpolation_chart_loop0_spec (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) (d : Usize) (ok1 : Bool) :
    prover.guard4.interpolation_chart_loop0 table fb queries family channel scale
        prefix_ tails d ok1 =
      interpolationChartModel platform table fb queries family channel scale
        (22 - d.val) prefix_ tails d ok1 := by
  exact interpolation_chart_outer_loop_fuel platform table fb queries family channel scale
    _ prefix_ tails d ok1 (by omega)

theorem guard4_interpolation_chart_spec (platform : I1.PlatformWord64)
    (table : TailTable) (fb : FbTable) (queries : Array U32 22#usize)
    (family channel : Usize) (scale : aspis_core.field.wide_exact.WideExact)
    (prefix_ : InterpolationPrefix) (tails : InterpolationTails) :
    prover.guard4.interpolation_chart table fb queries family channel scale prefix_ tails =
      interpolationChartModel platform table fb queries family channel scale
        22 prefix_ tails 0#usize true := by
  exact guard4_interpolation_chart_loop0_spec platform table fb queries family channel scale
    prefix_ tails 0#usize true

def tailInsertAction (basis : prover.guard4.TailBasis) (v : TailVector) (p : Usize) :
    Result (prover.guard4.TailBasis × TailVector × Bool × Bool) := do
  let x := v[p.val]!
  let b ← core.cmp.PartialEq.ne.trait_default
    aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
    x aspis_core.field.wide_exact.WideExact.ZERO
  if b then
    if basis.used[p.val]! then do
      let a := basis.columns[p.val]!
      let v1 ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractAction a x) (21 - p.val) v p
      ok (basis, v1, false, true)
    else do
      let o ← aspis_core.field.wide_exact.WideExact.try_inv x
      match o with
      | none => ok (basis, v, false, false)
      | some iv => do
        let v1 ← indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
          (tailScaleAction iv) (21 - p.val) v p
        ok ({ columns := basis.columns.set p v1,
              used := basis.used.set p true,
              rank := Usize.wrapping_add basis.rank 1#usize }, v1, true, true)
  else ok (basis, v, false, true)

theorem guard4_tail_insert_body_spec (platform : I1.PlatformWord64)
    (basis : prover.guard4.TailBasis) (v : TailVector) (p : Usize) (added ok1 : Bool) :
    prover.guard4.tail_insert_loop.body basis v p added ok1 =
      if p.val < 21 ∧ added = false ∧ ok1 = true then do
        let (basis1, v1, added1, ok2) ← tailInsertAction basis v p
        ok (ControlFlow.cont (basis1, v1, Usize.wrapping_add p 1#usize, added1, ok2))
      else ok (ControlFlow.done (ok1, basis, v)) := by
  by_cases entered : p < 21#usize
  · cases added with
    | true =>
      simp only [prover.guard4.tail_insert_loop.body, entered, ite_true,
        Bool.true_eq_false, false_and, and_false, ite_false]
    | false =>
      cases ok1 with
      | false =>
        simp only [prover.guard4.tail_insert_loop.body, entered, ite_true,
          Bool.false_eq_true, and_false, ite_false]
      | true =>
        simp only [prover.guard4.tail_insert_loop.body, tailInsertAction,
          entered, show p.val < 21 from entered, and_self, ite_true, lift, bind_ok, Std.bind_assoc]
        rw [I2.idx_ok29 v p entered, bind_ok]
        apply congrArg (fun f => core.cmp.PartialEq.ne.trait_default
          aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
          v[p.val]! aspis_core.field.wide_exact.WideExact.ZERO >>= f)
        funext b
        cases b with
        | false => simp only [Bool.false_eq_true, ite_false, bind_ok]; rfl
        | true =>
          simp only [ite_true]
          rw [I2.idx_ok29 basis.used p entered, bind_ok]
          cases basis.used[p.val]! with
          | true =>
            simp only [ite_true, Std.bind_assoc]
            rw [I2.idx_ok29 basis.columns p entered, bind_ok,
              guard4_tail_subtract_spec platform v basis.columns[p.val]! v[p.val]! p]
            apply congrArg (fun f => indexedModel 21 (fun i : Usize => i.val)
              (fun i => Usize.wrapping_add i 1#usize)
              (tailSubtractAction basis.columns[p.val]! v[p.val]!) (21 - p.val) v p >>= f)
            funext v1
            simp only [bind_ok]
            rfl
          | false =>
            simp only [Bool.false_eq_true, ite_false, Std.bind_assoc]
            apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.try_inv v[p.val]! >>= f)
            funext o
            cases o with
            | none => simp only [bind_ok]; rfl
            | some iv =>
              dsimp! only
              rw [guard4_tail_scale_spec platform v iv p]
              simp only [Std.bind_assoc]
              apply congrArg (fun f => indexedModel 21 (fun i : Usize => i.val)
                (fun i => Usize.wrapping_add i 1#usize) (tailScaleAction iv) (21 - p.val) v p >>= f)
              funext v1
              rw [guard_update_ok basis.columns p v1 entered, bind_ok,
                guard_update_ok basis.used p true entered, bind_ok, bind_ok]
              rfl
  · simp only [prover.guard4.tail_insert_loop.body,
      entered, show ¬p.val < 21 from entered, false_and, ite_false]

def tailInsertModel :
    Nat → prover.guard4.TailBasis → TailVector → Usize → Bool → Bool →
      Result (Bool × prover.guard4.TailBasis × TailVector)
  | 0, basis, v, _, _, ok1 => ok (ok1, basis, v)
  | fuel + 1, basis, v, p, added, ok1 =>
    if p.val < 21 ∧ added = false ∧ ok1 = true then do
      let (basis1, v1, added1, ok2) ← tailInsertAction basis v p
      tailInsertModel fuel basis1 v1 (Usize.wrapping_add p 1#usize) added1 ok2
    else ok (ok1, basis, v)

theorem tail_insert_loop_step (platform : I1.PlatformWord64)
    (basis : prover.guard4.TailBasis) (v : TailVector) (p : Usize) (added ok1 : Bool) :
    prover.guard4.tail_insert_loop basis v p added ok1 =
      if p.val < 21 ∧ added = false ∧ ok1 = true then do
        let (basis1, v1, added1, ok2) ← tailInsertAction basis v p
        prover.guard4.tail_insert_loop basis1 v1 (Usize.wrapping_add p 1#usize) added1 ok2
      else ok (ok1, basis, v) := by
  unfold prover.guard4.tail_insert_loop
  rw [loop.eq_1]
  dsimp! only
  rw [guard4_tail_insert_body_spec platform]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => tailInsertAction basis v p >>= f)
    funext quad
    rcases quad with ⟨basis1, v1, added1, ok2⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem tail_insert_loop_fuel (platform : I1.PlatformWord64)
    (fuel : Nat) (basis : prover.guard4.TailBasis) (v : TailVector)
    (p : Usize) (added ok1 : Bool) (budget : 21 ≤ p.val + fuel) :
    prover.guard4.tail_insert_loop basis v p added ok1 =
      tailInsertModel fuel basis v p added ok1 := by
  induction fuel generalizing basis v p added ok1 with
  | zero =>
    rw [tail_insert_loop_step platform]
    simp only [tailInsertModel, show ¬p.val < 21 from by omega, false_and, ite_false]
  | succ fuel ih =>
    rw [tail_insert_loop_step platform, tailInsertModel]
    by_cases entered : p.val < 21 ∧ added = false ∧ ok1 = true
    · simp only [entered]
      apply congrArg (fun f => tailInsertAction basis v p >>= f)
      funext quad
      apply ih
      rw [indexed_usize_progress platform 21 (by decide) p entered.1]
      omega
    · simp only [entered, ite_false]

theorem guard4_tail_insert_loop_spec (platform : I1.PlatformWord64)
    (basis : prover.guard4.TailBasis) (v : TailVector) (p : Usize) (added ok1 : Bool) :
    prover.guard4.tail_insert_loop basis v p added ok1 =
      tailInsertModel (21 - p.val) basis v p added ok1 := by
  exact tail_insert_loop_fuel platform _ basis v p added ok1 (by omega)

theorem guard4_tail_insert_spec (platform : I1.PlatformWord64)
    (basis : prover.guard4.TailBasis) (v : TailVector) :
    prover.guard4.tail_insert basis v =
      tailInsertModel 21 basis v 0#usize false true := by
  exact guard4_tail_insert_loop_spec platform basis v 0#usize false true

#print axioms guard4_interpolation_chart_inner_body_spec
#print axioms guard4_interpolation_chart_inner_loop_spec
#print axioms guard4_interpolation_chart_outer_body_spec
#print axioms guard4_interpolation_chart_loop0_spec
#print axioms guard4_interpolation_chart_spec
#print axioms guard4_tail_insert_body_spec
#print axioms guard4_tail_insert_loop_spec
#print axioms guard4_tail_insert_spec
end PTOP.R2L.C
end
