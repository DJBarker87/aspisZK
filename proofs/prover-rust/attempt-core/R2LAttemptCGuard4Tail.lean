import R2LAttemptCInterpolation

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev TailVector := Array aspis_core.field.wide_exact.WideExact 21#usize
abbrev TailTable := Array TailVector 1024#usize
abbrev FbTable := Array (Array aspis_core.field.M31 256#usize) 88#usize

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

def tailScaleBaseAction (x : aspis_core.field.M31) (v : TailVector) (k : Usize) :
    Result TailVector := do
  let we1 ← aspis_core.field.wide_exact.WideExact.mul_m31 v[k.val]! x
  ok (v.set k we1)

theorem guard4_tail_scale_base_body_spec (x : aspis_core.field.M31)
    (v : TailVector) (k : Usize) :
    prover.guard4.tail_scale_base_loop.body x v k =
      indexedStep 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleBaseAction x) v k := by
  by_cases entered : k < 21#usize
  · simp only [prover.guard4.tail_scale_base_loop.body, indexedStep,
      tailScaleBaseAction, entered, show k.val < 21 from entered, ite_true]
    rw [I2.idx_ok29 v k entered, bind_ok]
    simp only [Std.bind_assoc, bind_ok]
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.mul_m31 v[k.val]! x >>= f)
    funext value
    rw [guard_update_ok v k value entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard4.tail_scale_base_loop.body, indexedStep,
      entered, show ¬k.val < 21 from entered, ite_false]

theorem guard4_tail_scale_base_loop_spec (platform : I1.PlatformWord64)
    (v : TailVector) (x : aspis_core.field.M31) (k : Usize) :
    prover.guard4.tail_scale_base_loop v x k =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleBaseAction x) (21 - k.val) v k := by
  unfold prover.guard4.tail_scale_base_loop
  simp only [guard4_tail_scale_base_body_spec]
  exact indexed_loop_spec 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailScaleBaseAction x) (indexed_usize_progress platform 21 (by decide)) v k

theorem guard4_tail_scale_base_spec (platform : I1.PlatformWord64)
    (v : TailVector) (x : aspis_core.field.M31) :
    prover.guard4.tail_scale_base v x =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleBaseAction x) 21 v 0#usize := by
  exact guard4_tail_scale_base_loop_spec platform v x 0#usize

def tailSubtractBaseAction (b : TailVector) (x : aspis_core.field.M31)
    (v : TailVector) (k : Usize) : Result TailVector := do
  let we2 ← aspis_core.field.wide_exact.WideExact.mul_m31 b[k.val]! x
  let we3 ← aspis_core.field.wide_exact.WideExact.sub v[k.val]! we2
  ok (v.set k we3)

theorem guard4_tail_subtract_base_body_spec (b : TailVector) (x : aspis_core.field.M31)
    (v : TailVector) (k : Usize) :
    prover.guard4.tail_subtract_base_loop.body b x v k =
      indexedStep 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractBaseAction b x) v k := by
  by_cases entered : k < 21#usize
  · simp only [prover.guard4.tail_subtract_base_loop.body, indexedStep,
      tailSubtractBaseAction, entered, show k.val < 21 from entered, ite_true]
    rw [I2.idx_ok29 v k entered, bind_ok, I2.idx_ok29 b k entered, bind_ok]
    simp only [Std.bind_assoc, bind_ok]
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.mul_m31 b[k.val]! x >>= f)
    funext we2
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.sub v[k.val]! we2 >>= f)
    funext we3
    rw [guard_update_ok v k we3 entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard4.tail_subtract_base_loop.body, indexedStep,
      entered, show ¬k.val < 21 from entered, ite_false]

theorem guard4_tail_subtract_base_loop_spec (platform : I1.PlatformWord64)
    (v b : TailVector) (x : aspis_core.field.M31) (k : Usize) :
    prover.guard4.tail_subtract_base_loop v b x k =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractBaseAction b x) (21 - k.val) v k := by
  unfold prover.guard4.tail_subtract_base_loop
  simp only [guard4_tail_subtract_base_body_spec]
  exact indexed_loop_spec 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailSubtractBaseAction b x) (indexed_usize_progress platform 21 (by decide)) v k

theorem guard4_tail_subtract_base_spec (platform : I1.PlatformWord64)
    (v b : TailVector) (x : aspis_core.field.M31) :
    prover.guard4.tail_subtract_base v b x =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractBaseAction b x) 21 v 0#usize := by
  exact guard4_tail_subtract_base_loop_spec platform v b x 0#usize

def tailScaleAction (x : aspis_core.field.wide_exact.WideExact) (v : TailVector) (k : Usize) :
    Result TailVector := do
  let we1 ← aspis_core.field.wide_exact.WideExact.mul v[k.val]! x
  ok (v.set k we1)

theorem guard4_tail_scale_body_spec (x : aspis_core.field.wide_exact.WideExact)
    (v : TailVector) (k : Usize) :
    prover.guard4.tail_scale_loop.body x v k =
      indexedStep 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleAction x) v k := by
  by_cases entered : k < 21#usize
  · simp only [prover.guard4.tail_scale_loop.body, indexedStep,
      tailScaleAction, entered, show k.val < 21 from entered, ite_true]
    rw [I2.idx_ok29 v k entered, bind_ok]
    simp only [Std.bind_assoc, bind_ok]
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.mul v[k.val]! x >>= f)
    funext value
    rw [guard_update_ok v k value entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard4.tail_scale_loop.body, indexedStep,
      entered, show ¬k.val < 21 from entered, ite_false]

theorem guard4_tail_scale_loop_spec (platform : I1.PlatformWord64)
    (v : TailVector) (x : aspis_core.field.wide_exact.WideExact) (k : Usize) :
    prover.guard4.tail_scale_loop v x k =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleAction x) (21 - k.val) v k := by
  unfold prover.guard4.tail_scale_loop
  simp only [guard4_tail_scale_body_spec]
  exact indexed_loop_spec 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailScaleAction x) (indexed_usize_progress platform 21 (by decide)) v k

theorem guard4_tail_scale_spec (platform : I1.PlatformWord64)
    (v : TailVector) (x : aspis_core.field.wide_exact.WideExact) (start : Usize) :
    prover.guard4.tail_scale v x start =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailScaleAction x) (21 - start.val) v start := by
  exact guard4_tail_scale_loop_spec platform v x start

def tailSubtractAction (b : TailVector) (x : aspis_core.field.wide_exact.WideExact)
    (v : TailVector) (k : Usize) : Result TailVector := do
  let we2 ← aspis_core.field.wide_exact.WideExact.mul x b[k.val]!
  let we3 ← aspis_core.field.wide_exact.WideExact.sub v[k.val]! we2
  ok (v.set k we3)

theorem guard4_tail_subtract_body_spec (b : TailVector)
    (x : aspis_core.field.wide_exact.WideExact) (v : TailVector) (k : Usize) :
    prover.guard4.tail_subtract_loop.body b x v k =
      indexedStep 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractAction b x) v k := by
  by_cases entered : k < 21#usize
  · simp only [prover.guard4.tail_subtract_loop.body, indexedStep,
      tailSubtractAction, entered, show k.val < 21 from entered, ite_true]
    rw [I2.idx_ok29 v k entered, bind_ok, I2.idx_ok29 b k entered, bind_ok]
    simp only [Std.bind_assoc, bind_ok]
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.mul x b[k.val]! >>= f)
    funext we2
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.sub v[k.val]! we2 >>= f)
    funext we3
    rw [guard_update_ok v k we3 entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard4.tail_subtract_loop.body, indexedStep,
      entered, show ¬k.val < 21 from entered, ite_false]

theorem guard4_tail_subtract_loop_spec (platform : I1.PlatformWord64)
    (v b : TailVector) (x : aspis_core.field.wide_exact.WideExact) (k : Usize) :
    prover.guard4.tail_subtract_loop v b x k =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractAction b x) (21 - k.val) v k := by
  unfold prover.guard4.tail_subtract_loop
  simp only [guard4_tail_subtract_body_spec]
  exact indexed_loop_spec 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (tailSubtractAction b x) (indexed_usize_progress platform 21 (by decide)) v k

theorem guard4_tail_subtract_spec (platform : I1.PlatformWord64)
    (v b : TailVector) (x : aspis_core.field.wide_exact.WideExact) (start : Usize) :
    prover.guard4.tail_subtract v b x start =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (tailSubtractAction b x) (21 - start.val) v start := by
  exact guard4_tail_subtract_loop_spec platform v b x start

def familyTailAction (table : TailTable) (scale : aspis_core.field.wide_exact.WideExact)
    (at_ dep : Usize) (v : TailVector) (k : Usize) : Result TailVector := do
  let a ← Array.index_usize table at_
  let a1 ← Array.index_usize table dep
  let we2 ← aspis_core.field.wide_exact.WideExact.mul scale a1[k.val]!
  let we3 ← aspis_core.field.wide_exact.WideExact.sub a[k.val]! we2
  ok (v.set k we3)

theorem guard4_family_tail_body_spec (table : TailTable)
    (scale : aspis_core.field.wide_exact.WideExact) (at_ dep : Usize)
    (v : TailVector) (k : Usize) :
    prover.guard4.family_tail_loop.body table scale at_ dep v k =
      indexedStep 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (familyTailAction table scale at_ dep) v k := by
  by_cases entered : k < 21#usize
  · simp only [prover.guard4.family_tail_loop.body, indexedStep,
      familyTailAction, entered, show k.val < 21 from entered, ite_true, Std.bind_assoc]
    apply congrArg (fun f => Array.index_usize table at_ >>= f)
    funext a
    rw [I2.idx_ok29 a k entered, bind_ok]
    apply congrArg (fun f => Array.index_usize table dep >>= f)
    funext a1
    rw [I2.idx_ok29 a1 k entered, bind_ok]
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.mul scale a1[k.val]! >>= f)
    funext we2
    apply congrArg (fun f => aspis_core.field.wide_exact.WideExact.sub a[k.val]! we2 >>= f)
    funext we3
    rw [guard_update_ok v k we3 entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard4.family_tail_loop.body, indexedStep,
      entered, show ¬k.val < 21 from entered, ite_false]

theorem guard4_family_tail_loop_spec (platform : I1.PlatformWord64)
    (table : TailTable) (scale : aspis_core.field.wide_exact.WideExact)
    (at_ dep : Usize) (v : TailVector) (k : Usize) :
    prover.guard4.family_tail_loop table scale at_ dep v k =
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (familyTailAction table scale at_ dep) (21 - k.val) v k := by
  unfold prover.guard4.family_tail_loop
  simp only [guard4_family_tail_body_spec]
  exact indexed_loop_spec 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (familyTailAction table scale at_ dep) (indexed_usize_progress platform 21 (by decide)) v k

theorem guard4_family_tail_spec (platform : I1.PlatformWord64)
    (table : TailTable) (family channel d : Usize)
    (scale : aspis_core.field.wide_exact.WideExact) :
    prover.guard4.family_tail table family channel d scale =
      let at_ := if family = 0#usize
        then Usize.wrapping_add (Usize.wrapping_mul 4#usize d) channel
        else Usize.wrapping_add (Usize.wrapping_mul 16#usize d) (Usize.wrapping_mul 4#usize channel)
      let dep := if family = 0#usize
        then Usize.wrapping_mul 4#usize d
        else Usize.wrapping_mul 16#usize d
      indexedModel 21 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (familyTailAction table scale at_ dep) 21
        (Array.repeat 21#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize := by
  by_cases hf : family = 0#usize
  · simp only [prover.guard4.family_tail, hf, ite_true, lift, bind_ok]
    exact guard4_family_tail_loop_spec platform table scale _ _ _ 0#usize
  · simp only [prover.guard4.family_tail, hf, ite_false, lift, bind_ok]
    exact guard4_family_tail_loop_spec platform table scale _ _ _ 0#usize

def interpolationColumnAction (fb : FbTable) (queries : Array U32 22#usize)
    (family d : Usize) (v : InterpolationColumn) (q : Usize) : Result InterpolationColumn := do
  let m ←
    if family = 0#usize then do
      let i := Usize.wrapping_mul 4#usize q
      let i2 ← lift (UScalar.cast .Usize queries[q.val]!)
      let i3 ← i2 % 4#usize
      let i4 := Usize.wrapping_add i i3
      let a ← Array.index_usize fb i4
      Array.index_usize a d
    else do
      let i := Usize.wrapping_mul 4#usize q
      let i1 := Usize.wrapping_mul 4#usize d
      let a ← Array.index_usize fb i
      Array.index_usize a i1
  ok (v.set q m)

theorem guard4_interpolation_column_body_spec (fb : FbTable)
    (queries : Array U32 22#usize) (family d : Usize)
    (v : InterpolationColumn) (q : Usize) :
    prover.guard4.interpolation_column_loop.body fb queries family d v q =
      indexedStep 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationColumnAction fb queries family d) v q := by
  by_cases entered : q < 22#usize
  · by_cases hf : family = 0#usize
    · simp only [prover.guard4.interpolation_column_loop.body, indexedStep,
        interpolationColumnAction, entered, show q.val < 22 from entered, hf, ite_true,
        lift, bind_ok, Std.bind_assoc]
      rw [I2.idx_ok29 queries q entered, bind_ok]
      apply congrArg (fun f => (UScalar.cast .Usize queries[q.val]! : Usize) % 4#usize >>= f)
      funext i3
      apply congrArg (fun f => Array.index_usize fb (Usize.wrapping_add (Usize.wrapping_mul 4#usize q) i3) >>= f)
      funext a
      apply congrArg (fun f => Array.index_usize a d >>= f)
      funext m
      rw [guard_update_ok v q m entered, bind_ok]
    · simp only [prover.guard4.interpolation_column_loop.body, indexedStep,
        interpolationColumnAction, entered, show q.val < 22 from entered, hf, ite_true, ite_false,
        lift, bind_ok, Std.bind_assoc]
      apply congrArg (fun f => Array.index_usize fb (Usize.wrapping_mul 4#usize q) >>= f)
      funext a
      apply congrArg (fun f => Array.index_usize a (Usize.wrapping_mul 4#usize d) >>= f)
      funext m
      rw [guard_update_ok v q m entered, bind_ok]
  · simp only [prover.guard4.interpolation_column_loop.body, indexedStep,
      entered, show ¬q.val < 22 from entered, ite_false]

theorem guard4_interpolation_column_loop_spec (platform : I1.PlatformWord64)
    (fb : FbTable) (queries : Array U32 22#usize) (family d : Usize)
    (v : InterpolationColumn) (q : Usize) :
    prover.guard4.interpolation_column_loop fb queries family d v q =
      indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationColumnAction fb queries family d) (22 - q.val) v q := by
  unfold prover.guard4.interpolation_column_loop
  simp only [guard4_interpolation_column_body_spec]
  exact indexed_loop_spec 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (interpolationColumnAction fb queries family d) (indexed_usize_progress platform 22 (by decide)) v q

theorem guard4_interpolation_column_spec (platform : I1.PlatformWord64)
    (fb : FbTable) (queries : Array U32 22#usize) (family d : Usize) :
    prover.guard4.interpolation_column fb queries family d =
      indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationColumnAction fb queries family d) 22
        (Array.repeat 22#usize aspis_core.field.M31.ZERO) 0#usize := by
  exact guard4_interpolation_column_loop_spec platform fb queries family d _ 0#usize

#print axioms guard4_tail_scale_base_body_spec
#print axioms guard4_tail_scale_base_loop_spec
#print axioms guard4_tail_scale_base_spec
#print axioms guard4_tail_subtract_base_body_spec
#print axioms guard4_tail_subtract_base_loop_spec
#print axioms guard4_tail_subtract_base_spec
#print axioms guard4_tail_scale_body_spec
#print axioms guard4_tail_scale_loop_spec
#print axioms guard4_tail_scale_spec
#print axioms guard4_tail_subtract_body_spec
#print axioms guard4_tail_subtract_loop_spec
#print axioms guard4_tail_subtract_spec
#print axioms guard4_family_tail_body_spec
#print axioms guard4_family_tail_loop_spec
#print axioms guard4_family_tail_spec
#print axioms guard4_interpolation_column_body_spec
#print axioms guard4_interpolation_column_loop_spec
#print axioms guard4_interpolation_column_spec
end PTOP.R2L.C
end
