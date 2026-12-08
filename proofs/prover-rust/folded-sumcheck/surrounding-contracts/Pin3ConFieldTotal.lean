import Pin3FoldBase
import I3StdMapPointwise
import I3RangeClone

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Con
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Generic totality combinators & stdlib total rows -/

theorem bind_total {α β : Type} {m : Result α} {f : α → Result β}
    (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ b, f a = ok b) :
    ∃ b, (m >>= f) = ok b := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hf a
  exact ⟨b, by simp only [bind_tc_eq, ha, bind_ok, hb]⟩

theorem array_index_total' {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) : ∃ x, Array.index_usize a i = ok x := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val]'hl, by simp [Array.index_usize, List.getElem?_eq_getElem hl]⟩

theorem array_update_total' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) : ∃ a', Array.update a i v = ok a' := by
  simp [Array.update, hi]

theorem slice_index_total' {α : Type} (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) : ∃ x, Slice.index_usize s i = ok x := by
  exact ⟨s.val[i.val]'hi, by simp [Slice.index_usize, List.getElem?_eq_getElem hi]⟩

/-- Total + pointwise specification for the opaque Rust stdlib `core.array.Array.map`.
    Extends `I3.StdArrayMapPointwise19` with totality when the per-element callback is total. -/
def StdArrayMapTotal : Prop :=
  ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F)
    (f : T → Result U)
    (_pure : ∀ a, inst.call_mut state a = (do let b ← f a; ok (b, state)))
    (_tot : ∀ i : Fin n.val, ∃ y, f input[i.val]! = ok y),
    ∃ output : Array U n,
      core.array.Array.map inst input state = ok output ∧
      ∀ i : Fin n.val, f input[i.val]! = ok output[i.val]!

/-- Total + identity specification for the opaque Rust stdlib `Range<usize>::clone`.
    Directly implies `I3.StdRangeCloneUsize19`. -/
def StdRangeCloneUsizeTotal : Prop :=
  ∀ input : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize input = ok input

theorem stdRangeCloneUsize19_of_total (h : StdRangeCloneUsizeTotal) :
    I3.StdRangeCloneUsize19 := by
  intro input out hout
  exact (Result.ok_injective ((h input).symm.trans hout)).symm

private lemma vector_ofFnM_total {α C : Type} (n : Nat) (fm : Fin n → StateT C Result α)
    (state : C)
    (hstep : ∀ i : Fin n, ∃ x, (fm i).run state = ok (x, state)) :
    ∃ v : Vector α n, (Vector.ofFnM fm).run state = ok (v, state) := by
  induction n with
  | zero =>
    exact ⟨#v[], by simp [Vector.ofFnM_zero, StateT.run_pure, pure_tc_eq]⟩
  | succ k ih =>
    obtain ⟨vs, hvs⟩ := ih (fun i => fm i.castSucc) (fun i => hstep i.castSucc)
    obtain ⟨x, hx⟩ := hstep (Fin.last k)
    refine ⟨vs.push x, ?_⟩
    simp only [Vector.ofFnM_succ, StateT.run_bind, bind_tc_eq, hvs, bind_ok, hx, StateT.run_pure, pure_tc_eq]

/-- Totality of `core.array.from_fn` for any state-preserving closure that succeeds on all
    indices `i < n.val`. -/
theorem from_fn_total {α F : Type} (n : Usize)
    (inst : core.ops.function.FnMut F Usize α) (state : F)
    (hstep : ∀ (i : Fin n.val), ∃ y,
      inst.call_mut state (UScalar.ofNatCore i.val (by have := n.hBounds; omega)) = ok (y, state)) :
    ∃ arr : Array α n, core.array.from_fn n inst state = ok arr := by
  unfold core.array.from_fn
  obtain ⟨v, hv⟩ := vector_ofFnM_total n.val
    (fun (i : Fin n.val) s => inst.call_mut s (UScalar.ofNatCore i.val (by have := n.hBounds; omega)))
    state hstep
  simp only [hv, bind_tc_eq, bind_ok]
  exact ⟨_, rfl⟩

/-! ## Unconditional totality of `M31`, `CM31`, `QM31`, `PreparedQm31Multiplier` -/

theorem reduce_u64_total (x : U64) : ∃ y, aspis_core.field.reduce_u64 x = ok y := by
  unfold aspis_core.field.reduce_u64
  simp only [lift, bind_tc_eq, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_reduce_u64_total (x : U64) : ∃ y, aspis_core.field.M31.reduce_u64 x = ok y := by
  unfold aspis_core.field.M31.reduce_u64
  obtain ⟨y, hy⟩ := reduce_u64_total x
  exact ⟨y, by simp [hy]⟩

theorem m31_reduce_u62_total (x : U64) : ∃ y, aspis_core.field.M31.reduce_u62 x = ok y := by
  unfold aspis_core.field.M31.reduce_u62
  obtain ⟨y, hy⟩ := reduce_u64_total x
  exact ⟨y, by simp [hy]⟩

theorem m31_add_total (a b : aspis_core.field.M31) : ∃ y, aspis_core.field.M31.add a b = ok y := by
  unfold aspis_core.field.M31.add
  simp only [lift, bind_tc_eq, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_sub_total (a b : aspis_core.field.M31) : ∃ y, aspis_core.field.M31.sub a b = ok y := by
  unfold aspis_core.field.M31.sub
  simp only [lift, bind_tc_eq, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_mul_total (a b : aspis_core.field.M31) : ∃ y, aspis_core.field.M31.mul a b = ok y := by
  unfold aspis_core.field.M31.mul
  simp only [lift, bind_tc_eq, bind_ok]
  apply bind_total (reduce_u64_total _)
  intro y; exact ⟨y, rfl⟩

theorem m31_double_total (a : aspis_core.field.M31) : ∃ y, aspis_core.field.M31.double a = ok y :=
  m31_add_total a a

theorem m31_neg_total (a : aspis_core.field.M31) : ∃ y, aspis_core.field.M31.neg a = ok y := by
  unfold aspis_core.field.M31.neg
  split_ifs <;> simp [lift]

theorem m31_constructor_total (x : U32) : ∃ y, aspis_core.field.M31.constructor x = ok y :=
  ⟨x, rfl⟩

theorem cm31_new_total (a b : aspis_core.field.M31) : ∃ y, aspis_core.field.CM31.new a b = ok y :=
  ⟨{ a := a, b := b }, rfl⟩

theorem cm31_from_m31_total (a : aspis_core.field.M31) : ∃ y, aspis_core.field.CM31.from_m31 a = ok y :=
  ⟨{ a := a, b := aspis_core.field.M31.ZERO }, rfl⟩

theorem cm31_add_total (a b : aspis_core.field.CM31) : ∃ y, aspis_core.field.CM31.add a b = ok y := by
  unfold aspis_core.field.CM31.add
  obtain ⟨x, hx⟩ := m31_add_total a.a b.a
  obtain ⟨y, hy⟩ := m31_add_total a.b b.b
  exact ⟨{ a := x, b := y }, by simp [hx, hy]⟩

theorem cm31_sub_total (a b : aspis_core.field.CM31) : ∃ y, aspis_core.field.CM31.sub a b = ok y := by
  unfold aspis_core.field.CM31.sub
  obtain ⟨x, hx⟩ := m31_sub_total a.a b.a
  obtain ⟨y, hy⟩ := m31_sub_total a.b b.b
  exact ⟨{ a := x, b := y }, by simp [hx, hy]⟩

theorem cm31_double_total (a : aspis_core.field.CM31) : ∃ y, aspis_core.field.CM31.double a = ok y :=
  cm31_add_total a a

theorem cm31_mul_m31_total (a : aspis_core.field.CM31) (r : aspis_core.field.M31) :
    ∃ y, aspis_core.field.CM31.mul_m31 a r = ok y := by
  unfold aspis_core.field.CM31.mul_m31
  obtain ⟨x, hx⟩ := m31_mul_total a.a r
  obtain ⟨y, hy⟩ := m31_mul_total a.b r
  exact ⟨{ a := x, b := y }, by simp [hx, hy]⟩

theorem mul_by_r_total (x : aspis_core.field.CM31) : ∃ y, aspis_core.field.mul_by_r x = ok y := by
  unfold aspis_core.field.mul_by_r
  obtain ⟨a, ha⟩ := m31_double_total x.a
  obtain ⟨b, hb⟩ := m31_sub_total a x.b
  obtain ⟨c, hc⟩ := m31_double_total x.b
  obtain ⟨d, hd⟩ := m31_add_total x.a c
  exact ⟨{ a := b, b := d }, by simp [ha, hb, hc, hd]⟩

theorem cm31_mul_total (a b : aspis_core.field.CM31) : ∃ y, aspis_core.field.CM31.mul a b = ok y := by
  unfold aspis_core.field.CM31.mul
  obtain ⟨m0, hm0⟩ := m31_mul_total a.a b.a
  obtain ⟨m1, hm1⟩ := m31_mul_total a.b b.b
  simp only [hm0, hm1, lift, bind_tc_eq, bind_ok]
  apply bind_total (m31_reduce_u64_total _)
  intro m2
  obtain ⟨m, hm⟩ := m31_sub_total m0 m1
  obtain ⟨m3, hm3⟩ := m31_sub_total m2 m0
  obtain ⟨m4, hm4⟩ := m31_sub_total m3 m1
  exact ⟨{ a := m, b := m4 }, by simp [hm, hm3, hm4]⟩

theorem cm31_square_total (a : aspis_core.field.CM31) : ∃ y, aspis_core.field.CM31.square a = ok y := by
  unfold aspis_core.field.CM31.square
  simp only [lift, bind_tc_eq, bind_ok]
  apply bind_total (m31_reduce_u64_total _)
  intro m
  obtain ⟨m1, hm1⟩ := m31_mul_total a.a a.b
  obtain ⟨m2, hm2⟩ := m31_double_total m1
  exact ⟨{ a := m, b := m2 }, by simp [hm1, hm2]⟩

theorem qm31_from_cm31_total (c : aspis_core.field.CM31) : ∃ y, aspis_core.field.QM31.from_cm31 c = ok y :=
  ⟨{ c0 := c, c1 := aspis_core.field.CM31.ZERO }, rfl⟩

theorem qm31_add_total (a b : aspis_core.field.QM31) : ∃ y, aspis_core.field.QM31.add a b = ok y := by
  unfold aspis_core.field.QM31.add
  obtain ⟨x, hx⟩ := cm31_add_total a.c0 b.c0
  obtain ⟨y, hy⟩ := cm31_add_total a.c1 b.c1
  exact ⟨{ c0 := x, c1 := y }, by simp [hx, hy]⟩

theorem qm31_sub_total (a b : aspis_core.field.QM31) : ∃ y, aspis_core.field.QM31.sub a b = ok y := by
  unfold aspis_core.field.QM31.sub
  obtain ⟨x, hx⟩ := cm31_sub_total a.c0 b.c0
  obtain ⟨y, hy⟩ := cm31_sub_total a.c1 b.c1
  exact ⟨{ c0 := x, c1 := y }, by simp [hx, hy]⟩

theorem qm31_mul_m31_total (a : aspis_core.field.QM31) (r : aspis_core.field.M31) :
    ∃ y, aspis_core.field.QM31.mul_m31 a r = ok y := by
  unfold aspis_core.field.QM31.mul_m31
  obtain ⟨x, hx⟩ := cm31_mul_m31_total a.c0 r
  obtain ⟨y, hy⟩ := cm31_mul_m31_total a.c1 r
  exact ⟨{ c0 := x, c1 := y }, by simp [hx, hy]⟩

theorem qm31_mul_total (a b : aspis_core.field.QM31) : ∃ y, aspis_core.field.QM31.mul a b = ok y := by
  unfold aspis_core.field.QM31.mul
  obtain ⟨c0, hc0⟩ := cm31_mul_total a.c0 b.c0
  obtain ⟨c1, hc1⟩ := cm31_mul_total a.c1 b.c1
  obtain ⟨s1, hs1⟩ := cm31_add_total a.c0 a.c1
  obtain ⟨s2, hs2⟩ := cm31_add_total b.c0 b.c1
  obtain ⟨c2, hc2⟩ := cm31_mul_total s1 s2
  obtain ⟨r1, hr1⟩ := mul_by_r_total c1
  obtain ⟨o0, ho0⟩ := cm31_add_total c0 r1
  obtain ⟨d1, hd1⟩ := cm31_sub_total c2 c0
  obtain ⟨o1, ho1⟩ := cm31_sub_total d1 c1
  exact ⟨{ c0 := o0, c1 := o1 }, by simp [hc0, hc1, hs1, hs2, hc2, hr1, ho0, hd1, ho1]⟩

theorem qm31_square_total (a : aspis_core.field.QM31) : ∃ y, aspis_core.field.QM31.square a = ok y := by
  unfold aspis_core.field.QM31.square
  obtain ⟨c0, hc0⟩ := cm31_square_total a.c0
  obtain ⟨c1, hc1⟩ := cm31_square_total a.c1
  obtain ⟨r1, hr1⟩ := mul_by_r_total c1
  obtain ⟨o0, ho0⟩ := cm31_add_total c0 r1
  obtain ⟨m, hm⟩ := cm31_mul_total a.c0 a.c1
  obtain ⟨o1, ho1⟩ := cm31_double_total m
  exact ⟨{ c0 := o0, c1 := o1 }, by simp [hc0, hc1, hr1, ho0, hm, ho1]⟩

theorem prepared_qm31_new_total (v : aspis_core.field.QM31) :
    ∃ p, aspis_core.field.PreparedQm31Multiplier.new v = ok p := by
  have hcl : ∀ c : aspis_core.field.CM31,
      ∃ a, aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call () c = ok a := by
    intro c
    unfold aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call
    obtain ⟨s, hs⟩ := m31_add_total c.a c.b
    exact ⟨_, by simp only [hs, bind_tc_eq, bind_ok]; rfl⟩
  unfold aspis_core.field.PreparedQm31Multiplier.new
  obtain ⟨a0, ha0⟩ := hcl v.c0
  obtain ⟨a1, ha1⟩ := hcl v.c1
  obtain ⟨s, hs⟩ := cm31_add_total v.c0 v.c1
  obtain ⟨a2, ha2⟩ := hcl s
  exact ⟨_, by simp only [ha0, ha1, hs, ha2, bind_tc_eq, bind_ok]; rfl⟩

theorem prepared_qm31_mul_total (p : aspis_core.field.PreparedQm31Multiplier) (rhs : aspis_core.field.QM31) :
    ∃ q, aspis_core.field.PreparedQm31Multiplier.mul p rhs = ok q := by
  have hcl : ∀ (a : Array aspis_core.field.M31 3#usize) (c : aspis_core.field.CM31),
      ∃ out, aspis_core.field.PreparedQm31Multiplier.mul.closure.Insts.CoreOpsFunctionFnPairArrayM313CM31CM31.call () (a, c) = ok out := by
    intro a c
    unfold aspis_core.field.PreparedQm31Multiplier.mul.closure.Insts.CoreOpsFunctionFnPairArrayM313CM31CM31.call
    obtain ⟨a0, ha0⟩ := array_index_total' a 0#usize (by decide)
    obtain ⟨a1, ha1⟩ := array_index_total' a 1#usize (by decide)
    obtain ⟨a2, ha2⟩ := array_index_total' a 2#usize (by decide)
    obtain ⟨s, hs⟩ := m31_add_total c.a c.b
    obtain ⟨m0, hm0⟩ := m31_mul_total a0 c.a
    obtain ⟨m1, hm1⟩ := m31_mul_total a1 c.b
    obtain ⟨m2, hm2⟩ := m31_mul_total a2 s
    obtain ⟨o0, ho0⟩ := m31_sub_total m0 m1
    obtain ⟨d, hd⟩ := m31_sub_total m2 m0
    obtain ⟨o1, ho1⟩ := m31_sub_total d m1
    exact ⟨_, by simp [ha0, ha1, ha2, hs, hm0, hm1, hm2, ho0, hd, ho1, bind_tc_eq, bind_ok]; rfl⟩
  unfold aspis_core.field.PreparedQm31Multiplier.mul
  obtain ⟨c0, hc0⟩ := array_index_total' p.components 0#usize (by decide)
  obtain ⟨m0, hm0⟩ := hcl c0 rhs.c0
  obtain ⟨c1, hc1⟩ := array_index_total' p.components 1#usize (by decide)
  obtain ⟨m1, hm1⟩ := hcl c1 rhs.c1
  obtain ⟨c2, hc2⟩ := array_index_total' p.components 2#usize (by decide)
  obtain ⟨s, hs⟩ := cm31_add_total rhs.c0 rhs.c1
  obtain ⟨m2, hm2⟩ := hcl c2 s
  obtain ⟨r1, hr1⟩ := mul_by_r_total m1
  obtain ⟨o0, ho0⟩ := cm31_add_total m0 r1
  obtain ⟨d, hd⟩ := cm31_sub_total m2 m0
  obtain ⟨o1, ho1⟩ := cm31_sub_total d m1
  exact ⟨_, by simp only [hc0, hm0, hc1, hm1, hc2, hs, hm2, hr1, ho0, hd, ho1, bind_tc_eq, bind_ok]; rfl⟩

#print axioms from_fn_total
#print axioms stdRangeCloneUsize19_of_total
#print axioms qm31_add_total
#print axioms qm31_sub_total
#print axioms qm31_mul_total
#print axioms qm31_square_total
#print axioms prepared_qm31_new_total
#print axioms prepared_qm31_mul_total
end Pin3Con
