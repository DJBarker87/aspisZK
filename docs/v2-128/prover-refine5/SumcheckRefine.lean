import Prover4Base
import TranscriptAndOodRefine

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Module 4b (Part 1): `M31.{pow, try_inv}`, `cube_sum_f`, `mask_at`,
`interpolate_28_f`, `eval_poly_28_f`, `boundary_sum_28_f`, `successor_point_f`,
`xor12_point_f`, `FoldedF5`, `carried_claims_f5`, `point_claims_f5`, and `prove_sumcheck_f5`

Refines every sumcheck subroutine directly against `AspisV2Prover/Funs.lean` (`4dced9af`),
discharging every internal `Option.unwrap`, `massert`, and `Err Semantic` check on valid
inputs given `TerminalF5W24Spec`.
-/

private theorem array10_len {α : Type} (a : Array α 10#usize) : a.val.length = 10 := a.property
private theorem array28_len {α : Type} (a : Array α 28#usize) : a.val.length = 28 := a.property
private theorem array30_len {α : Type} (a : Array α 30#usize) : a.val.length = 30 := a.property
private theorem array1024_len {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

private theorem quintic_one_canon : CanonF Quintic.ONE := by
  rw [Quintic.ONE]; unfold CanonF CanonM31; decide

private theorem quintic_one_abs : absF Quintic.ONE = 1 := by
  rw [Quintic.ONE]; simp [absF, limb, absM31, eval5]

private theorem m31_one_canon : CanonM31 M31.ONE := by
  rw [M31.ONE]; unfold CanonM31; decide

private theorem m31_one_abs : absM31 M31.ONE = 1 := by
  rw [M31.ONE]; simp [absM31]

private theorem m31_zero_canon : CanonM31 M31.ZERO := by
  rw [M31.ZERO]; unfold CanonM31; decide

private theorem m31_zero_abs : absM31 M31.ZERO = 0 := by
  rw [M31.ZERO]; simp [absM31]

private theorem usize_range_next_lt (i b : Usize) (hlt : i.val < b.val) (hb : b.val ≤ 2 ^ 30) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := i, «end» := b } =
      Result.ok (some i, { start := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega)), «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt_ok : liftFun2 core.cmp.impls.PartialOrdUsize.lt i b = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact hlt
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone i = Result.ok i := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  have hle_max : i.val + (1#usize).val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.max, h] <;> omega
  have hfc : core.iter.range.UScalarStep.forward_checked i 1#usize =
      Result.ok (some (UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega)))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hle_max) ?_
    exact congrArg (Result.ok ∘ some) (UScalar.val_eq_imp _ _ rfl)
  rw [hlt_ok, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]

private theorem usize_range_next_eq (b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt b b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem u32_range_next_lt (i b : U32) (hlt : i.val < b.val) (hb : b.val ≤ 2 ^ 30) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := i, «end» := b } =
      Result.ok (some i, { start := UScalar.ofNatCore (i.val + 1) (by change i.val + 1 < 2 ^ 32; omega), «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.clone.CloneU32
  dsimp only
  have hlt_ok : liftFun2 core.cmp.impls.PartialOrdU32.lt i b = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdU32.lt]; exact hlt
  have hcl : liftFun1 core.clone.impls.CloneU32.clone i = Result.ok i := by
    simp [liftFun1, core.clone.impls.CloneU32.clone]
  have hle_max : i.val + (1#usize).val ≤ UScalar.max .U32 := by
    rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]; change i.val + 1 ≤ _; omega
  have hfc : core.iter.range.UScalarStep.forward_checked i 1#usize =
      Result.ok (some (UScalar.ofNatCore (i.val + 1) (by change i.val + 1 < 2 ^ 32; omega))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hle_max) ?_
    exact congrArg (Result.ok ∘ some) (UScalar.val_eq_imp _ _ rfl)
  rw [hlt_ok, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]

private theorem u32_range_next_eq (b : U32) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepU32 core.iter.range.UScalarStep
    core.cmp.PartialOrdU32 core.clone.CloneU32
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdU32.lt b b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdU32.lt]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem vec_push_ok {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 30) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push; simp [show v.length < Usize.max from hlt]

private theorem usize_div_eq (x y q : Usize) (hy : y.val ≠ 0) (hq : x.val / y.val = q.val) :
    (x / y : Result Usize) = Result.ok q := by
  have hbv : y.bv ≠ 0 := fun h => hy (by change y.bv.toNat = 0; rw [h]; rfl)
  change UScalar.div x y = Result.ok q
  unfold UScalar.div
  simp only [bne_iff_ne, ne_eq, hbv, not_false_eq_true, ↓reduceIte, BitVec.udiv_eq]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change (x.bv / y.bv).toNat = q.val
  rw [BitVec.toNat_udiv]
  exact hq

private theorem array_index_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x := by
  refine ⟨Aeneas.Std.Array.set a i x, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem slice_index_ok {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]'hi) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

private theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (v.val[i.val]'hi) := by
  have hsv : v.slice.val = v.val := rfl
  simp [alloc.vec.Vec.index, Slice.index_usize, hsv, List.getElem?_eq_getElem hi]

private theorem sumcheck_basis_value {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f) ^ i.val := by
  subst n
  let b := AdjoinRoot.powerBasis h
  have eq : b.dim = f.natDegree := AdjoinRoot.powerBasis_dim h
  let e := finCongr eq
  change b.basis.equivFun.symm (fun i => x (e i)) = _
  rw [Module.Basis.equivFun_symm_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def]
  rfl

private theorem quintic_eq_iff_absF (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    x.val = y.val ↔ absF x = absF y := by
  constructor
  · intro h; unfold absF; congr 1 <;> simp [limb, h]
  · intro h
    have hpb : Payload.quinticBasis (absF x) = Payload.quinticBasis (absF y) := congrArg _ h
    have hcoords : ∀ q : Quintic, Payload.quinticBasis (absF q) = fun i : Fin 5 => absM31 (limb q i.val) := by
      intro q; apply Payload.quinticBasis.symm.injective
      rw [Equiv.symm_apply_apply, Payload.quinticBasis, sumcheck_basis_value]
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, Nat.reduceAdd,
        pow_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      unfold absF eval5
      simp only [← add_assoc]
    rw [hcoords x, hcoords y] at hpb
    apply List.ext_getElem (by rw [x.property, y.property])
    intro i hi1 hi2
    have hi5 : i < 5 := by rw [x.property] at hi1; exact hi1
    have hf : absM31 (limb x i) = absM31 (limb y i) := congrFun hpb ⟨i, hi5⟩
    have hcx : CanonM31 (limb x i) := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · exact hx.1
      · exact hx.2.1
      · exact hx.2.2.1
      · exact hx.2.2.2.1
      · exact hx.2.2.2.2
    have hcy : CanonM31 (limb y i) := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · exact hy.1
      · exact hy.2.1
      · exact hy.2.2.1
      · exact hy.2.2.2.1
      · exact hy.2.2.2.2
    have hl_eq : limb x i = limb y i := by
      apply UScalar.val_eq_imp
      have hz := congrArg ZMod.val hf
      rw [absM31, absM31, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hcx, Nat.mod_eq_of_lt hcy] at hz
      exact hz
    have hgx : x.val[i]'hi1 = limb x i := by unfold limb; rw [List.getElem?_eq_getElem hi1]; rfl
    have hgy : y.val[i]'hi2 = limb y i := by unfold limb; rw [List.getElem?_eq_getElem hi2]; rfl
    rw [hgx, hgy, hl_eq]

private theorem sumcheck_monad_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem sumcheck_allM_u32_zip : ∀ (xs ys : List U32), xs.length = ys.length →
    List.allM (m := Result) (fun x : U32 × U32 => do
      let b ← liftFun2 core.cmp.impls.PartialEqU32.ne x.1 x.2
      Result.ok (decide (¬b = true))) (xs.zip ys) = Result.ok (decide (xs = ys))
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [List.zip_cons_cons, List.allM_cons]
    have h1 : (do
        let b ← liftFun2 core.cmp.impls.PartialEqU32.ne x y
        Result.ok (decide (¬b = true))) = Result.ok (decide (x = y)) := by
      by_cases hxy : x = y
      · subst hxy; simp [liftFun2, core.cmp.impls.PartialEqU32.ne]
      · simp [liftFun2, core.cmp.impls.PartialEqU32.ne, hxy]
    rw [h1, sumcheck_monad_bind_ok]
    by_cases hxy : x = y
    · subst hxy
      simp only [decide_true, ↓reduceIte]
      exact (sumcheck_allM_u32_zip xs ys (by simpa using h)).trans (by simp)
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, false_and]
      rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem quintic_eq_refines (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    Quintic.Insts.CoreCmpPartialEqQuintic.eq x y = Result.ok (decide (absF x = absF y)) := by
  unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
  have hl : x.val.length = y.val.length := by rw [x.property, y.property]
  simp only [hl, ↓reduceIte]
  exact (sumcheck_allM_u32_zip x.val y.val hl).trans (congrArg Result.ok (by simp [quintic_eq_iff_absF x y hx hy]))

theorem quintic_ne_refines (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic x y =
      Result.ok (decide (absF x ≠ absF y)) := by
  have hpe := quintic_eq_refines x y hx hy
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  dsimp only [Quintic.Insts.CoreCmpPartialEqQuintic]
  rw [hpe, sumcheck_monad_bind_ok]
  by_cases h : absF x = absF y <;> simp [h]

/-! ### 1. `M31.pow` and `M31.try_inv` refinements -/

theorem m31_pow_refines (x : M31) (hx : CanonM31 x) (exp : U64) :
    ∃ z : M31, M31.pow x exp = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x ^ exp.val := by
  have hloop : ∀ (n : ℕ) (e : U64) (he : e.val < 2 ^ n) (base acc : M31)
      (hb : CanonM31 base) (ha : CanonM31 acc),
      ∃ z : M31, M31.pow_loop e base acc = Result.ok z ∧
        CanonM31 z ∧ absM31 z = absM31 acc * absM31 base ^ e.val := by
    intro n; induction n with
    | zero =>
      intro e he base acc hb ha
      have he0 : e.val = 0 := by omega
      have hgt : ¬ (e > 0#u64) := by change ¬ (e.val > 0); omega
      refine ⟨acc, ?_, ha, by rw [he0, pow_zero, mul_one]⟩
      unfold M31.pow_loop; rw [loop]; simp only [M31.pow_loop.body, hgt, ↓reduceIte, bind_ok]
    | succ n ih =>
      intro e he base acc hb ha
      by_cases hpos : e.val = 0
      · have hgt : ¬ (e > 0#u64) := by change ¬ (e.val > 0); omega
        refine ⟨acc, ?_, ha, by rw [hpos, pow_zero, mul_one]⟩
        unfold M31.pow_loop; rw [loop]; simp only [M31.pow_loop.body, hgt, ↓reduceIte, bind_ok]
      · have hgt : e > 0#u64 := by change e.val > 0; omega
        have hand : (e &&& 1#u64).val = e.val % 2 := by
          rw [UScalar.val_and]
          change e.val &&& (2 ^ 1 - 1) = e.val % 2 ^ 1
          exact Nat.and_two_pow_sub_one_eq_mod e.val 1
        have hshr : (U64.wrapping_shr e 1#u32).val = e.val / 2 := by
          rw [u64_shr_val e 1#u32 (by decide), Nat.shiftRight_eq_div_pow]; rfl
        obtain ⟨base1, hbase1, cb1, ab1⟩ := m31_mul_refines base base hb hb
        have hstep_acc : ∃ acc1 : M31,
            (if (e &&& 1#u64) = 1#u64 then M31.mul acc base else Result.ok acc) = Result.ok acc1 ∧
            CanonM31 acc1 ∧ absM31 acc1 = absM31 acc * absM31 base ^ (e.val % 2) := by
          by_cases hodd : e.val % 2 = 1
          · have h1 : (e &&& 1#u64) = 1#u64 := UScalar.val_eq_imp _ _ (by rw [hand, hodd]; rfl)
            obtain ⟨a1, ha1, ca1, aa1⟩ := m31_mul_refines acc base ha hb
            exact ⟨a1, by rw [ite_eq_left h1, ha1], ca1, by rw [hodd, pow_one, aa1]⟩
          · have h0 : e.val % 2 = 0 := by omega
            have h1 : (e &&& 1#u64) ≠ 1#u64 := fun h => by
              have := congrArg UScalar.val h; rw [hand] at this; change e.val % 2 = 1 at this; omega
            exact ⟨acc, by rw [ite_eq_right h1], ha, by rw [h0, pow_zero, mul_one]⟩
        obtain ⟨acc1, hacc1, ca1, aa1⟩ := hstep_acc
        have hbody : M31.pow_loop.body e base acc =
            Result.ok (ControlFlow.cont (U64.wrapping_shr e 1#u32, base1, acc1)) := by
          unfold M31.pow_loop.body
          rw [ite_eq_left hgt, bind_lift, hacc1, bind_ok, hbase1, bind_ok, bind_lift]
        obtain ⟨z, hz, cz, az⟩ := ih (U64.wrapping_shr e 1#u32) (by rw [hshr]; omega) base1 acc1 cb1 ca1
        refine ⟨z, ?_, cz, ?_⟩
        · unfold M31.pow_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hz
        · rw [az, aa1, ab1, hshr, mul_assoc, ← sq, ← pow_mul, ← pow_add]
          congr 2; omega
  obtain ⟨z, hz, cz, az⟩ := hloop 64 exp (u64_val_lt exp) x M31.ONE hx m31_one_canon
  refine ⟨z, hz, cz, ?_⟩
  rw [az, m31_one_abs, one_mul]

theorem m31_try_inv_refines (x : M31) (hx : CanonM31 x) (hne : absM31 x ≠ 0) :
    ∃ z : M31,
      M31.Insts.Aspis_coreR0ScalarCodeField.try_inv x = Result.ok (some z) ∧
      CanonM31 z ∧ absM31 z = (absM31 x)⁻¹ := by
  have hx0 : x ≠ M31.ZERO := by
    intro h; subst h; exact hne m31_zero_abs
  have hpe : M31.Insts.CoreCmpPartialEqM31.eq x M31.ZERO = Result.ok false := by
    unfold M31.Insts.CoreCmpPartialEqM31.eq; simp [hx0]
  let exp32 := U32.wrapping_sub aspis_core.field.P 2#u32
  let exp64 := core.convert.num.FromU64U32.from exp32
  have hexp : exp64.val = p - 2 := by
    have h1 : exp64.val = exp32.val := core.convert.num.FromU64U32.from_val_eq exp32
    rw [h1]; unfold exp32; rw [u32_sub_no_wrap _ _ (by rw [emitted_P_val]; decide), emitted_P_val]; rfl
  obtain ⟨z, hz, cz, az⟩ := m31_pow_refines x hx exp64
  refine ⟨z, ?_, cz, ?_⟩
  · unfold M31.Insts.Aspis_coreR0ScalarCodeField.try_inv
    rw [hpe, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, bind_lift]
    dsimp only [exp64, exp32] at hz; rw [hz, bind_ok]
  · rw [az, hexp]
    have : Fact (Nat.Prime p) := ⟨prime_p⟩
    have hfermat : absM31 x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
    have hmul : absM31 x ^ (p - 2) * absM31 x = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by decide, hfermat]
    exact eq_inv_of_mul_eq_one_left hmul

/-! ### 2. `cube_sum_f` and `mask_at` refinements -/

/-- Index of the `(i, j)`-th mask coefficient inside a 1024-coefficient S2 array. -/
def maskSlot (i j : ℕ) : ℕ :=
  (if i < 8 then 64 + 32 * i else 960 + 32 * (i - 8)) + j + 2 * (j / 14)

theorem maskSlot_lt (i j : ℕ) (hi : i < 10) (hj : j < 28) : maskSlot i j < 1024 := by
  unfold maskSlot; split_ifs <;> omega

/-- Univariate mask polynomial evaluated at `x : Fin 10 → F`. -/
def maskEval (d : Fin 1024 → F) (x : Fin 10 → F) : F :=
  ∑ i : Fin 10, ∑ j : Fin 28, d ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩ * x i ^ j.val

/-- Hypercube sum of `maskEval d` over `{0, 1}^10`. -/
def cubeSumF (d : Fin 1024 → F) : F :=
  (512 : F) * ∑ i : Fin 10,
    ((∑ j : Fin 28, d ⟨maskSlot i.val j.val, maskSlot_lt i.val j.val i.isLt j.isLt⟩) +
      d ⟨maskSlot i.val 0, maskSlot_lt i.val 0 i.isLt (by decide)⟩)

private theorem maskStart_val (i : Usize) (hi : i.val < 10) :
    ∃ st : Usize,
      (if i < 8#usize then do let i1 ← lift (Usize.wrapping_mul 32#usize i); Result.ok (Usize.wrapping_add 64#usize i1)
       else do let i1 ← lift (Usize.wrapping_sub i 8#usize); let i2 ← lift (Usize.wrapping_mul 32#usize i1);
               Result.ok (Usize.wrapping_add 960#usize i2)) = Result.ok st ∧
      st.val = if i.val < 8 then 64 + 32 * i.val else 960 + 32 * (i.val - 8) := by
  by_cases h8 : i.val < 8
  · have hlt : i < 8#usize := h8
    let st := Usize.wrapping_add 64#usize (Usize.wrapping_mul 32#usize i)
    refine ⟨st, by rw [ite_eq_left hlt, bind_lift], ?_⟩
    rw [ite_eq_left h8]; unfold st
    have hm : (Usize.wrapping_mul 32#usize i).val = 32 * i.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 32 * i.val ≤ 2 ^ 30; omega))
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 64 + 32 * i.val ≤ 2 ^ 30; omega))
  · have hge : ¬ (i < 8#usize) := h8
    let st := Usize.wrapping_add 960#usize (Usize.wrapping_mul 32#usize (Usize.wrapping_sub i 8#usize))
    refine ⟨st, by rw [ite_eq_right hge, bind_lift, bind_lift], ?_⟩
    rw [ite_eq_right h8]; unfold st
    have hs : (Usize.wrapping_sub i 8#usize).val = i.val - 8 := by
      have hi_le : 8 ≤ i.val := by omega
      have hsz : 2 ^ UScalarTy.Usize.numBits > i.val := i.hBounds
      rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
      change (i.val + (2 ^ UScalarTy.Usize.numBits - 8)) % 2 ^ UScalarTy.Usize.numBits = i.val - 8
      rw [show i.val + (2 ^ UScalarTy.Usize.numBits - 8) = (i.val - 8) + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm : (Usize.wrapping_mul 32#usize (Usize.wrapping_sub i 8#usize)).val = 32 * (i.val - 8) := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hs]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 32 * (i.val - 8) ≤ 2 ^ 30; omega))
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 960 + 32 * (i.val - 8) ≤ 2 ^ 30; omega))

private theorem maskSlot_compute (st j : Usize) (i : ℕ) (hi : i < 10) (hj : j.val < 28)
    (hst : st.val = if i < 8 then 64 + 32 * i else 960 + 32 * (i - 8)) :
    let q := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
    let k := Usize.wrapping_add (Usize.wrapping_add st j) (Usize.wrapping_mul 2#usize q)
    j / 14#usize = Result.ok q ∧ k.val = maskSlot i j.val := by
  dsimp only
  let q := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
  refine ⟨usize_div_eq j 14#usize q (by decide) rfl, ?_⟩
  have h1 : (Usize.wrapping_add st j).val = st.val + j.val := by
    rw [Usize.wrapping_add_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by split_ifs at hst <;> omega))
  have h2 : (Usize.wrapping_mul 2#usize q).val = 2 * (j.val / 14) := by
    rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 * (j.val / 14) ≤ 2 ^ 30; omega))
  rw [Usize.wrapping_add_val_eq, UScalar.size_def, h1, h2, hst]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by split_ifs <;> omega))

/-- **Headline `cube_sum_f` refinement**: computes `cubeSumF (fun j => absF coeffs[j])`. -/
theorem cube_sum_f_refines (coeffs : Array Quintic 1024#usize)
    (hc : ∀ j : Fin 1024, CanonF (coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))) :
    ∃ res : Quintic,
      f5w24_prover.cube_sum_f coeffs = Result.ok res ∧
      CanonF res ∧
      absF res = cubeSumF (fun j : Fin 1024 => absF (coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))) := by
  let cf : Fin 1024 → F := fun j => absF (coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
  have hinner : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 28) (i : ℕ) (hi : i < 10)
      (st : Usize) (hst : st.val = if i < 8 then 64 + 32 * i else 960 + 32 * (i - 8))
      (acc : Quintic) (hacc : CanonF acc),
      ∃ out : Quintic,
        f5w24_prover.cube_sum_f_loop0_loop0 { start := j, «end» := 28#usize } coeffs st acc = Result.ok out ∧
        CanonF out ∧
        absF out = absF acc + ∑ d ∈ Finset.range rem,
          if hlt : j.val + d < 28 then cf ⟨maskSlot i (j.val + d), maskSlot_lt i (j.val + d) hi hlt⟩ else 0 := by
    intro rem; induction rem with
    | zero =>
      intro j hj i hi st hst acc hacc
      have hje : j = 28#usize := UScalar.val_eq_imp _ _ (by change j.val = 28; omega)
      refine ⟨acc, ?_, hacc, by simp⟩
      rw [hje]; unfold f5w24_prover.cube_sum_f_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.cube_sum_f_loop0_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj i hi st hst acc hacc
      have hjlt : j.val < 28 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt j 28#usize (by change j.val < 28; exact hjlt) (by decide)
      obtain ⟨hdiv, hk_val⟩ := maskSlot_compute st j i hi hjlt hst
      let q := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
      let k := Usize.wrapping_add (Usize.wrapping_add st j) (Usize.wrapping_mul 2#usize q)
      have hk_lt : k.val < 1024 := by rw [hk_val]; exact maskSlot_lt i j.val hi hjlt
      have hget := array_index_ok coeffs k (by rw [array1024_len]; exact hk_lt)
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc (coeffs.val[k.val]'(by rw [array1024_len]; exact hk_lt)) hacc (hc ⟨k.val, hk_lt⟩)
      obtain ⟨out, hrest, cout, aout⟩ := ih j1 (by change j.val + 1 + rem = 28; omega) i hi st hst acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.cube_sum_f_loop0_loop0.body coeffs st { start := j, «end» := 28#usize } acc =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 28#usize }, acc1)) := by
          unfold f5w24_prover.cube_sum_f_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift, hdiv, bind_ok, bind_lift, bind_lift]
          dsimp only [k, q] at hget hacc1
          rw [hget, bind_ok, hacc1, bind_ok]
        unfold f5w24_prover.cube_sum_f_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, Finset.sum_range_succ']
        have hcf0 : absF (coeffs.val[k.val]'(by rw [array1024_len]; exact hk_lt)) =
            (if hlt : j.val + 0 < 28 then cf ⟨maskSlot i (j.val + 0), maskSlot_lt i (j.val + 0) hi hlt⟩ else 0) := by
          have hk_v' : k.val = maskSlot i j.val := hk_val
          rw [dite_eq_left (by omega)]; dsimp only [cf]; simp only [Nat.add_zero, hk_v']
        rw [hcf0]
        have hsum_eq : ∑ d ∈ Finset.range rem,
              (if hlt : j1.val + d < 28 then cf ⟨maskSlot i (j1.val + d), maskSlot_lt i (j1.val + d) hi hlt⟩ else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : j.val + (d + 1) < 28 then cf ⟨maskSlot i (j.val + (d + 1)), maskSlot_lt i (j.val + (d + 1)) hi hlt⟩ else 0) := by
          apply Finset.sum_congr rfl; intro d _
          have heq : j1.val + d = j.val + (d + 1) := by change j.val + 1 + d = j.val + (d + 1); omega
          simp only [heq]
        rw [hsum_eq]; ring
  have houter : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10) (acc : Quintic) (hacc : CanonF acc),
      ∃ out : Quintic,
        f5w24_prover.cube_sum_f_loop0 { start := i, «end» := 10#usize } coeffs acc = Result.ok out ∧
        CanonF out ∧
        absF out = absF acc + ∑ d ∈ Finset.range rem,
          if hlt : i.val + d < 10 then
            ((∑ j : Fin 28, cf ⟨maskSlot (i.val + d) j.val, maskSlot_lt (i.val + d) j.val hlt j.isLt⟩) +
              cf ⟨maskSlot (i.val + d) 0, maskSlot_lt (i.val + d) 0 hlt (by decide)⟩)
          else 0 := by
    intro rem; induction rem with
    | zero =>
      intro i hi acc hacc
      have hie : i = 10#usize := UScalar.val_eq_imp _ _ (by change i.val = 10; omega)
      refine ⟨acc, ?_, hacc, by simp⟩
      rw [hie]; unfold f5w24_prover.cube_sum_f_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.cube_sum_f_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi acc hacc
      have hilt : i.val < 10 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt i 10#usize (by change i.val < 10; exact hilt) (by decide)
      obtain ⟨st, hst_ok, hst_val⟩ := maskStart_val i hilt
      obtain ⟨s, hs_ok, cs, asum_in⟩ := hinner 28 0#usize (by decide) i.val hilt st hst_val Quintic.ZERO quintic_zero_canon
      have hst_eq : st.val = maskSlot i.val 0 := by rw [hst_val]; unfold maskSlot; simp
      have hst_lt : st.val < 1024 := by rw [hst_eq]; exact maskSlot_lt i.val 0 hilt (by decide)
      have hget := array_index_ok coeffs st (by rw [array1024_len]; exact hst_lt)
      obtain ⟨s1, hs1_ok, cs1, as1⟩ := f_add s (coeffs.val[st.val]'(by rw [array1024_len]; exact hst_lt)) cs (hc ⟨st.val, hst_lt⟩)
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc s1 hacc cs1
      obtain ⟨out, hrest, cout, aout⟩ := ih i1 (by change i.val + 1 + rem = 10; omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.cube_sum_f_loop0.body coeffs { start := i, «end» := 10#usize } acc =
            Result.ok (ControlFlow.cont ({ start := i1, «end» := 10#usize }, acc1)) := by
          unfold f5w24_prover.cube_sum_f_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hst_ok, bind_ok, hs_ok, bind_ok, hget, bind_ok, hs1_ok, bind_ok, hacc1, bind_ok]
        unfold f5w24_prover.cube_sum_f_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, as1, asum_in, quintic_zero_abs, zero_add]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [dite_eq_left (by omega : i.val + 0 < 10)]
        have hs0 : ∑ d ∈ Finset.range 28,
              (if hlt : (0#usize).val + d < 28 then cf ⟨maskSlot i.val ((0#usize).val + d), maskSlot_lt i.val _ hilt hlt⟩ else 0) =
            ∑ j : Fin 28, cf ⟨maskSlot (i.val + 0) j.val, maskSlot_lt (i.val + 0) j.val (by omega) j.isLt⟩ := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro j _
          simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, dite_eq_left j.isLt, Nat.add_zero]
        have hst0 : absF (coeffs.val[st.val]'(by rw [array1024_len]; exact hst_lt)) =
            cf ⟨maskSlot (i.val + 0) 0, maskSlot_lt (i.val + 0) 0 (by omega) (by decide)⟩ := by
          dsimp only [cf]; simp only [Nat.add_zero, hst_eq]
        have hrest_sum : ∑ d ∈ Finset.range rem,
              (if hlt : i1.val + d < 10 then
                ((∑ j : Fin 28, cf ⟨maskSlot (i1.val + d) j.val, maskSlot_lt (i1.val + d) j.val hlt j.isLt⟩) +
                  cf ⟨maskSlot (i1.val + d) 0, maskSlot_lt (i1.val + d) 0 hlt (by decide)⟩)
              else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : i.val + (d + 1) < 10 then
                ((∑ j : Fin 28, cf ⟨maskSlot (i.val + (d + 1)) j.val, maskSlot_lt (i.val + (d + 1)) j.val hlt j.isLt⟩) +
                  cf ⟨maskSlot (i.val + (d + 1)) 0, maskSlot_lt (i.val + (d + 1)) 0 hlt (by decide)⟩)
              else 0) := by
          apply Finset.sum_congr rfl; intro d _
          have heq : i1.val + d = i.val + (d + 1) := by change i.val + 1 + d = i.val + (d + 1); omega
          simp only [heq]
        rw [hs0, hst0, hrest_sum]; ring
  obtain ⟨sum, hsum_ok, csum, asum⟩ := houter 10 0#usize (by decide) Quintic.ZERO quintic_zero_canon
  obtain ⟨res, hres_ok, cres, ares⟩ := f_mul_m31 sum 512#u32 csum (by unfold CanonM31; decide)
  refine ⟨res, ?_, cres, ?_⟩
  · unfold f5w24_prover.cube_sum_f; rw [hsum_ok, bind_ok, hres_ok]
  · rw [ares, asum, quintic_zero_abs, zero_add, cubeSumF, ← Fin.sum_univ_eq_sum_range]
    have h512 : algebraMap M F (absM31 512#u32) = (512 : F) := by
      unfold absM31; rw [map_natCast]; rfl
    rw [h512, mul_comm]
    exact congrArg ((512 : F) * ·) (Finset.sum_congr rfl fun i _ => by simp [i.isLt, cf])

/-- **Headline `mask_at` refinement**: evaluates `maskEval` at `x : Array Quintic 10#usize`. -/
theorem mask_at_refines (d_coeffs : Array Quintic 1024#usize) (x : Array Quintic 10#usize)
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
    (hx : ∀ i : Fin 10, CanonF (x.val[i.val]'(by rw [array10_len]; exact i.isLt))) :
    ∃ res : Quintic,
      f5w24_prover.mask_at d_coeffs x = Result.ok res ∧
      CanonF res ∧
      absF res = maskEval (fun j => absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt)))
                          (fun i => absF (x.val[i.val]'(by rw [array10_len]; exact i.isLt))) := by
  let df : Fin 1024 → F := fun j => absF (d_coeffs.val[j.val]'(by rw [array1024_len]; exact j.isLt))
  let xf : Fin 10 → F := fun i => absF (x.val[i.val]'(by rw [array10_len]; exact i.isLt))
  -- Horner loop for fixed coordinate i: t = 0..27 visits j = 27 - t, computing ∑_{m=0}^{rem-1} df[27-t-m] * xi^(rem-1-m) + acc * xi^rem
  have hinner : ∀ (rem : ℕ) (t : Usize) (_ : t.val + rem = 28) (i : Usize) (hi : i.val < 10)
      (st : Usize) (hst : st.val = if i.val < 8 then 64 + 32 * i.val else 960 + 32 * (i.val - 8))
      (acc : Quintic) (hacc : CanonF acc),
      ∃ out : Quintic,
        f5w24_prover.mask_at_loop0_loop0 { start := t, «end» := 28#usize } d_coeffs x i st acc = Result.ok out ∧
        CanonF out ∧
        absF out = absF acc * xf ⟨i.val, hi⟩ ^ rem +
          ∑ m ∈ Finset.range rem, if hm : m < 28 then df ⟨maskSlot i.val m, maskSlot_lt i.val m hi hm⟩ * xf ⟨i.val, hi⟩ ^ m else 0 := by
    intro rem; induction rem with
    | zero =>
      intro t ht i hi st hst acc hacc
      have hte : t = 28#usize := UScalar.val_eq_imp _ _ (by change t.val = 28; omega)
      refine ⟨acc, ?_, hacc, by simp⟩
      rw [hte]; unfold f5w24_prover.mask_at_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.mask_at_loop0_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro t ht i hi st hst acc hacc
      have htlt : t.val < 28 := by omega
      let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt t 28#usize (by change t.val < 28; exact htlt) (by decide)
      let j := Usize.wrapping_sub 27#usize t
      have hj_val : j.val = 27 - t.val := by
        unfold j; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
        have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow_big 27 (by decide)
        change (27 + (2 ^ UScalarTy.Usize.numBits - t.val)) % 2 ^ UScalarTy.Usize.numBits = 27 - t.val
        rw [show 27 + (2 ^ UScalarTy.Usize.numBits - t.val) = (27 - t.val) + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hj_eq_rem : j.val = rem := by omega
      obtain ⟨hdiv, hk_val⟩ := maskSlot_compute st j i.val hi (by omega) hst
      let q := UScalar.ofNatCore (j.val / 14) (usize_lt_pow_big _ (by omega))
      let k := Usize.wrapping_add (Usize.wrapping_add st j) (Usize.wrapping_mul 2#usize q)
      have hk_lt : k.val < 1024 := by rw [hk_val]; exact maskSlot_lt i.val j.val hi (by omega)
      have hgx := array_index_ok x i (by rw [array10_len]; exact hi)
      have hgd := array_index_ok d_coeffs k (by rw [array1024_len]; exact hk_lt)
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_mul_add acc (x.val[i.val]'(by rw [array10_len]; exact hi))
        (d_coeffs.val[k.val]'(by rw [array1024_len]; exact hk_lt)) hacc (hx ⟨i.val, hi⟩) (hd ⟨k.val, hk_lt⟩)
      obtain ⟨out, hrest, cout, aout⟩ := ih t1 (by change t.val + 1 + rem = 28; omega) i hi st hst acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.mask_at_loop0_loop0.body d_coeffs x i st { start := t, «end» := 28#usize } acc =
            Result.ok (ControlFlow.cont ({ start := t1, «end» := 28#usize }, acc1)) := by
          unfold f5w24_prover.mask_at_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift, bind_lift]
          dsimp only [j] at hdiv
          rw [hdiv, bind_ok, bind_lift, bind_lift]
          dsimp only [k, q, j] at hgd hacc1
          rw [hgx, bind_ok, hgd, bind_ok, hacc1, bind_ok]
        unfold f5w24_prover.mask_at_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, Finset.sum_range_succ, dite_eq_left (by omega)]
        have hdf : absF (d_coeffs.val[k.val]'(by rw [array1024_len]; exact hk_lt)) =
            df ⟨maskSlot i.val rem, maskSlot_lt i.val rem hi (by omega)⟩ := by
          have hk_v' : k.val = maskSlot i.val rem := by rw [← hj_eq_rem]; exact hk_val
          dsimp only [df]; simp only [hk_v']
        change (absF acc * xf ⟨i.val, hi⟩ + absF (d_coeffs.val[k.val]'_)) * xf ⟨i.val, hi⟩ ^ rem + _ = _
        rw [hdf]; ring
  have houter : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10) (acc : Quintic) (hacc : CanonF acc),
      ∃ out : Quintic,
        f5w24_prover.mask_at_loop0 { start := i, «end» := 10#usize } d_coeffs x acc = Result.ok out ∧
        CanonF out ∧
        absF out = absF acc + ∑ d ∈ Finset.range rem,
          if hlt : i.val + d < 10 then
            ∑ j : Fin 28, df ⟨maskSlot (i.val + d) j.val, maskSlot_lt (i.val + d) j.val hlt j.isLt⟩ *
              xf ⟨i.val + d, hlt⟩ ^ j.val
          else 0 := by
    intro rem; induction rem with
    | zero =>
      intro i hi acc hacc
      have hie : i = 10#usize := UScalar.val_eq_imp _ _ (by change i.val = 10; omega)
      refine ⟨acc, ?_, hacc, by simp⟩
      rw [hie]; unfold f5w24_prover.mask_at_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.mask_at_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi acc hacc
      have hilt : i.val < 10 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt i 10#usize (by change i.val < 10; exact hilt) (by decide)
      obtain ⟨st, hst_ok, hst_val⟩ := maskStart_val i hilt
      obtain ⟨v, hv_ok, cv, av⟩ := hinner 28 0#usize (by decide) i hilt st hst_val Quintic.ZERO quintic_zero_canon
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc v hacc cv
      obtain ⟨out, hrest, cout, aout⟩ := ih i1 (by change i.val + 1 + rem = 10; omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.mask_at_loop0.body d_coeffs x { start := i, «end» := 10#usize } acc =
            Result.ok (ControlFlow.cont ({ start := i1, «end» := 10#usize }, acc1)) := by
          unfold f5w24_prover.mask_at_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hst_ok, bind_ok, hv_ok, bind_ok, hacc1, bind_ok]
        unfold f5w24_prover.mask_at_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, av, quintic_zero_abs, zero_mul, zero_add]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [dite_eq_left (by omega : i.val + 0 < 10)]
        have hv0 : ∑ m ∈ Finset.range 28, (if hm : m < 28 then df ⟨maskSlot i.val m, maskSlot_lt i.val m hilt hm⟩ * xf ⟨i.val, hilt⟩ ^ m else 0) =
            ∑ j : Fin 28, df ⟨maskSlot (i.val + 0) j.val, maskSlot_lt (i.val + 0) j.val (by omega) j.isLt⟩ *
              xf ⟨i.val + 0, by omega⟩ ^ j.val := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro j _
          simp only [dite_eq_left j.isLt, Nat.add_zero]
        have hrest_sum : ∑ d ∈ Finset.range rem,
              (if hlt : i1.val + d < 10 then
                ∑ j : Fin 28, df ⟨maskSlot (i1.val + d) j.val, maskSlot_lt (i1.val + d) j.val hlt j.isLt⟩ *
                  xf ⟨i1.val + d, hlt⟩ ^ j.val
              else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : i.val + (d + 1) < 10 then
                ∑ j : Fin 28, df ⟨maskSlot (i.val + (d + 1)) j.val, maskSlot_lt (i.val + (d + 1)) j.val hlt j.isLt⟩ *
                  xf ⟨i.val + (d + 1), hlt⟩ ^ j.val
              else 0) := by
          apply Finset.sum_congr rfl; intro d _
          have heq : i1.val + d = i.val + (d + 1) := by change i.val + 1 + d = i.val + (d + 1); omega
          simp only [heq]
        rw [hv0, hrest_sum]; ring
  obtain ⟨out, hout, cout, aout⟩ := houter 10 0#usize (by decide) Quintic.ZERO quintic_zero_canon
  refine ⟨out, hout, cout, ?_⟩
  rw [aout, quintic_zero_abs, zero_add, maskEval, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _; simp [i.isLt, df, xf]

/-! ### 3. `eval_poly_28_f`, `boundary_sum_28_f`, and `interpolate_28_f` refinements -/

def evalPoly28 (c : Fin 28 → F) (x : F) : F := ∑ k : Fin 28, c k * x ^ k.val

/-- **Headline `eval_poly_28_f` refinement**: Horner evaluation of degree-27 polynomial over `F`. -/
theorem eval_poly_28_f_refines (poly : Array Quintic 28#usize) (x : Quintic)
    (hp : ∀ k : Fin 28, CanonF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) (hx : CanonF x) :
    ∃ res : Quintic,
      f5w24_prover.eval_poly_28_f poly x = Result.ok res ∧
      CanonF res ∧
      absF res = evalPoly28 (fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) (absF x) := by
  let cf : Fin 28 → F := fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))
  have hloop : ∀ (rem : ℕ) (r : Usize) (_ : r.val + rem = 27) (acc : Quintic) (hacc : CanonF acc),
      ∃ out : Quintic,
        f5w24_prover.eval_poly_28_f_loop { start := r, «end» := 27#usize } poly x acc = Result.ok out ∧
        CanonF out ∧
        absF out = absF acc * absF x ^ rem +
          ∑ m ∈ Finset.range rem, if hm : m < 28 then cf ⟨m, hm⟩ * absF x ^ m else 0 := by
    intro rem; induction rem with
    | zero =>
      intro r hr acc hacc
      have hre : r = 27#usize := UScalar.val_eq_imp _ _ (by change r.val = 27; omega)
      refine ⟨acc, ?_, hacc, by simp⟩
      rw [hre]; unfold f5w24_prover.eval_poly_28_f_loop; rw [loop]; dsimp only
      unfold f5w24_prover.eval_poly_28_f_loop.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro r hr acc hacc
      have hrlt : r.val < 27 := by omega
      let r1 : Usize := UScalar.ofNatCore (r.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt r 27#usize (by change r.val < 27; exact hrlt) (by decide)
      let j := Usize.wrapping_sub 26#usize r
      have hj_val : j.val = rem := by
        unfold j; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
        have hsz : 26 < 2 ^ UScalarTy.Usize.numBits := usize_lt_pow_big 26 (by decide)
        change (26 + (2 ^ UScalarTy.Usize.numBits - r.val)) % 2 ^ UScalarTy.Usize.numBits = rem
        rw [show 26 + (2 ^ UScalarTy.Usize.numBits - r.val) = (26 - r.val) + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hj_lt : j.val < 28 := by omega
      have hget := array_index_ok poly j (by rw [array28_len]; exact hj_lt)
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_mul_add acc x (poly.val[j.val]'(by rw [array28_len]; exact hj_lt))
        hacc hx (hp ⟨j.val, hj_lt⟩)
      obtain ⟨out, hrest, cout, aout⟩ := ih r1 (by change r.val + 1 + rem = 27; omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.eval_poly_28_f_loop.body poly x { start := r, «end» := 27#usize } acc =
            Result.ok (ControlFlow.cont ({ start := r1, «end» := 27#usize }, acc1)) := by
          unfold f5w24_prover.eval_poly_28_f_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift]; dsimp only [j] at hget hacc1; rw [hget, bind_ok, hacc1, bind_ok]
        unfold f5w24_prover.eval_poly_28_f_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, Finset.sum_range_succ, dite_eq_left (by omega)]
        have hcf : absF (poly.val[j.val]'(by rw [array28_len]; exact hj_lt)) = cf ⟨rem, by omega⟩ := by
          dsimp only [cf]; simp only [hj_val]
        rw [hcf]; ring
  have h27 := array_index_ok poly 27#usize (by rw [array28_len]; decide)
  obtain ⟨out, hout, cout, aout⟩ := hloop 27 0#usize (by decide)
    (poly.val[27]'(by rw [array28_len]; decide)) (hp ⟨27, by decide⟩)
  refine ⟨out, ?_, cout, ?_⟩
  · unfold f5w24_prover.eval_poly_28_f; rw [h27, bind_ok]; exact hout
  · rw [aout, evalPoly28, Fin.sum_univ_castSucc]
    have h27' : ∑ m ∈ Finset.range 27, (if hm : m < 28 then cf ⟨m, hm⟩ * absF x ^ m else 0) =
        ∑ i : Fin 27, cf i.castSucc * absF x ^ i.castSucc.val := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro i _
      rw [dite_eq_left (by omega)]; rfl
    rw [h27']; change absF (poly.val[27]'_) * absF x ^ 27 + _ = _
    dsimp only [cf]; simp only [Fin.val_last]; ring

/-- **Headline `boundary_sum_28_f` refinement**: computes `poly(0) + poly(1)`. -/
theorem boundary_sum_28_f_refines (poly : Array Quintic 28#usize)
    (hp : ∀ k : Fin 28, CanonF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) :
    ∃ res : Quintic,
      f5w24_prover.boundary_sum_28_f poly = Result.ok res ∧
      CanonF res ∧
      absF res =
        evalPoly28 (fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) 0 +
        evalPoly28 (fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) 1 := by
  let cf : Fin 28 → F := fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))
  let sl := Array.to_slice poly
  have hsl_len : sl.val.length = 28 := by rw [Array.val_to_slice, array28_len]
  have hloop : ∀ (rem idx : ℕ) (_ : idx + rem = 28) (acc : Quintic) (hacc : CanonF acc),
      ∃ out : Quintic,
        f5w24_prover.boundary_sum_28_f_loop { slice := sl, i := idx } acc = Result.ok out ∧
        CanonF out ∧
        absF out = absF acc + ∑ d ∈ Finset.range rem,
          if hlt : idx + d < 28 then cf ⟨idx + d, hlt⟩ else 0 := by
    intro rem; induction rem with
    | zero =>
      intro idx hidx acc hacc
      have hge : ¬ idx < sl.val.length := by omega
      refine ⟨acc, ?_, hacc, by simp⟩
      unfold f5w24_prover.boundary_sum_28_f_loop; rw [loop]; dsimp only
      unfold f5w24_prover.boundary_sum_28_f_loop.body
      simp [core.slice.iter.IteratorSliceIter.next, hge]
    | succ rem ih =>
      intro idx hidx acc hacc
      have hlt : idx < sl.val.length := by omega
      let x := sl.val[idx]'hlt
      have hx_eq : x = poly.val[idx]'(by rw [array28_len]; omega) := by simp [x, sl]
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := sl, i := idx } =
          Result.ok (some x, { slice := sl, i := idx + 1 }) := by
        simp [core.slice.iter.IteratorSliceIter.next, hlt, x]; rfl
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc x hacc (hx_eq ▸ hp ⟨idx, by omega⟩)
      obtain ⟨out, hrest, cout, aout⟩ := ih (idx + 1) (by omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.boundary_sum_28_f_loop.body { slice := sl, i := idx } acc =
            Result.ok (ControlFlow.cont ({ slice := sl, i := idx + 1 }, acc1)) := by
          unfold f5w24_prover.boundary_sum_28_f_loop.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hacc1, bind_ok]
        unfold f5w24_prover.boundary_sum_28_f_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, Finset.sum_range_succ', dite_eq_left (by omega)]
        have hx_cf : absF x = cf ⟨idx + 0, by omega⟩ := by simp [hx_eq, cf]
        have hrest_eq : ∑ d ∈ Finset.range rem, (if hlt : idx + 1 + d < 28 then cf ⟨idx + 1 + d, hlt⟩ else 0) =
            ∑ d ∈ Finset.range rem, (if hlt : idx + (d + 1) < 28 then cf ⟨idx + (d + 1), hlt⟩ else 0) := by
          apply Finset.sum_congr rfl; intro d _
          have heq : idx + 1 + d = idx + (d + 1) := by omega
          simp only [heq]
        rw [hx_cf, hrest_eq]; ring
  have h0 := array_index_ok poly 0#usize (by rw [array28_len]; decide)
  obtain ⟨out, hout, cout, aout⟩ := hloop 28 0 (by decide) (poly.val[0]'(by rw [array28_len]; decide)) (hp ⟨0, by decide⟩)
  refine ⟨out, ?_, cout, ?_⟩
  · unfold f5w24_prover.boundary_sum_28_f
    rw [h0, bind_ok]
    have hiter : SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter poly =
        Result.ok { slice := sl, i := 0 } := rfl
    rw [hiter, bind_ok]; exact hout
  · rw [aout]
    have he0 : evalPoly28 cf 0 = cf 0 := by unfold evalPoly28; rw [Fin.sum_univ_succ]; simp
    have he1 : evalPoly28 cf 1 = ∑ d ∈ Finset.range 28, (if hlt : 0 + d < 28 then cf ⟨0 + d, hlt⟩ else 0) := by
      unfold evalPoly28; rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro k _; simp [k.isLt]
    rw [he0, he1]; rfl

/-- **Headline `interpolate_28_f` refinement**: Lagrange interpolation on `{0, 1, ..., 27}` returns
a canonical degree-27 polynomial matching `values` at every `t ∈ Fin 28`. -/
theorem interpolate_28_f_refines (values : Array Quintic 28#usize)
    (hv : ∀ t : Fin 28, CanonF (values.val[t.val]'(by rw [array28_len]; exact t.isLt))) :
    ∃ poly : Array Quintic 28#usize,
      f5w24_prover.interpolate_28_f values = Result.ok poly ∧
      (∀ k : Fin 28, CanonF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
      ∀ t : Fin 28,
        evalPoly28 (fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) (t.val : F) =
          absF (values.val[t.val]'(by rw [array28_len]; exact t.isLt)) := by
  have hp_eq : p = 2147483647 := rfl
  -- Loop 2: multiply polynomial `basis` (degree ≤ deg < 27) by `(X + neg_j)` in-place
  have hmul_lin : ∀ (deg : Usize) (hdeg : deg.val < 27) (neg_j : M31) (hneg : CanonM31 neg_j)
      (b0 : Array Quintic 28#usize)
      (hb0_c : ∀ k : Fin 28, CanonF (b0.val[k.val]'(by rw [array28_len]; exact k.isLt)))
      (hb0_z : ∀ k : Fin 28, deg.val < k.val → absF (b0.val[k.val]'(by rw [array28_len]; exact k.isLt)) = 0),
      ∃ b1 : Array Quintic 28#usize,
        f5w24_prover.interpolate_28_f_loop0_loop0_loop0
          { start := 0#usize, «end» := Usize.wrapping_add deg 1#usize } b0 deg neg_j = Result.ok b1 ∧
        (∀ k : Fin 28, CanonF (b1.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
        (∀ k : Fin 28, deg.val + 1 < k.val → absF (b1.val[k.val]'(by rw [array28_len]; exact k.isLt)) = 0) ∧
        ∀ x : F, evalPoly28 (fun k => absF (b1.val[k.val]'(by rw [array28_len]; exact k.isLt))) x =
          evalPoly28 (fun k => absF (b0.val[k.val]'(by rw [array28_len]; exact k.isLt))) x *
            (x + algebraMap M F (absM31 neg_j)) := by
    intro deg hdeg neg_j hneg b0 hb0_c hb0_z
    have hdeg1 : (Usize.wrapping_add deg 1#usize).val = deg.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change deg.val + 1 ≤ 2 ^ 30; omega))
    -- Track exact coefficients after processing r = 0..r_cur (descending d = deg .. deg - r_cur + 1)
    let target (k : ℕ) (hk : k < 28) : F :=
      (if h1 : 0 < k then absF (b0.val[k - 1]'(by rw [array28_len]; omega)) else 0) +
      absF (b0.val[k]'(by rw [array28_len]; exact hk)) * algebraMap M F (absM31 neg_j)
    have hstep_loop : ∀ (rem : ℕ) (r : Usize) (_ : r.val + rem = deg.val + 1)
        (cur : Array Quintic 28#usize)
        (hc : ∀ k : Fin 28, CanonF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt)))
        (hlo : ∀ k : Fin 28, k.val ≤ deg.val - r.val → r.val ≤ deg.val →
          absF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt)) = absF (b0.val[k.val]'(by rw [array28_len]; exact k.isLt)))
        (hhi : ∀ k : Fin 28, deg.val + 1 < k.val → absF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt)) = 0)
        (hmid : ∀ k : Fin 28, deg.val + 1 - r.val < k.val → k.val ≤ deg.val + 1 →
          absF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt)) = target k.val k.isLt)
        (hseam : ∀ (_ : 0 < r.val), absF (cur.val[deg.val + 1 - r.val]'(by rw [array28_len]; omega)) =
          absF (b0.val[deg.val + 1 - r.val]'(by rw [array28_len]; omega)) * algebraMap M F (absM31 neg_j))
        (hinit0 : r.val = 0 → absF (cur.val[deg.val + 1]'(by rw [array28_len]; omega)) = 0),
        ∃ out : Array Quintic 28#usize,
          f5w24_prover.interpolate_28_f_loop0_loop0_loop0
            { start := r, «end» := Usize.wrapping_add deg 1#usize } cur deg neg_j = Result.ok out ∧
          (∀ k : Fin 28, CanonF (out.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
          (∀ k : Fin 28, deg.val + 1 < k.val → absF (out.val[k.val]'(by rw [array28_len]; exact k.isLt)) = 0) ∧
          ∀ k : Fin 28, k.val ≤ deg.val + 1 →
            absF (out.val[k.val]'(by rw [array28_len]; exact k.isLt)) = target k.val k.isLt := by
      intro rem; induction rem with
      | zero =>
        intro r hr cur hc _ hhi hmid hseam _
        have hre : r = Usize.wrapping_add deg 1#usize := UScalar.val_eq_imp _ _ (by omega)
        refine ⟨cur, ?_, hc, hhi, fun k hk => ?_⟩
        · rw [hre]; unfold f5w24_prover.interpolate_28_f_loop0_loop0_loop0; rw [loop]; dsimp only
          unfold f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body
          rw [usize_range_next_eq, prod_bind_ok, bind_ok]
        · by_cases hk0 : k.val = 0
          · have hs := hseam (by omega)
            have h0eq : deg.val + 1 - r.val = 0 := by omega
            simp only [hk0, target, lt_self_iff_false, ↓reduceDIte, zero_add]
            simpa only [h0eq] using hs
          · exact hmid k (by omega) hk
      | succ rem ih =>
        intro r hr cur hc hlo hhi hmid hseam hinit0
        have hrlt : r.val < (Usize.wrapping_add deg 1#usize).val := by omega
        let r1 : Usize := UScalar.ofNatCore (r.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt r (Usize.wrapping_add deg 1#usize) hrlt (by omega)
        let d := Usize.wrapping_sub deg r
        have hd_val : d.val = deg.val - r.val := by
          unfold d; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
          have hsz := deg.hBounds
          change (deg.val + (2 ^ UScalarTy.Usize.numBits - r.val)) % 2 ^ UScalarTy.Usize.numBits = deg.val - r.val
          rw [show deg.val + (2 ^ UScalarTy.Usize.numBits - r.val) = (deg.val - r.val) + 2 ^ UScalarTy.Usize.numBits by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        let d1 := Usize.wrapping_add d 1#usize
        have hd1_val : d1.val = d.val + 1 := by
          unfold d1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]
          exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change d.val + 1 ≤ 2 ^ 30; omega))
        have hgd := array_index_ok cur d (by rw [array28_len]; omega)
        have hgd1 := array_index_ok cur d1 (by rw [array28_len]; omega)
        let cd := cur.val[d.val]'(by rw [array28_len]; omega)
        let cd1 := cur.val[d1.val]'(by rw [array28_len]; omega)
        obtain ⟨q1, hq1, cq1, aq1⟩ := f_add cd1 cd (hc ⟨d1.val, by omega⟩) (hc ⟨d.val, by omega⟩)
        obtain ⟨cur1, hup1, hcur1_v⟩ := array_update_ok cur d1 q1 (by rw [array28_len]; omega)
        obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul_m31 cd neg_j (hc ⟨d.val, by omega⟩) hneg
        obtain ⟨cur2, hup2, hcur2_v⟩ := array_update_ok cur1 d q2 (by rw [array28_len]; omega)
        have hcur2_at : ∀ (k : ℕ) (hk : k < 28),
            cur2.val[k]'(by rw [array28_len]; exact hk) =
              if k = d.val then q2 else if k = d1.val then q1 else cur.val[k]'(by rw [array28_len]; exact hk) := by
          intro k hk
          by_cases hkd : k = d.val
          · subst hkd; simp [hcur2_v]
          · rw [ite_eq_right hkd]
            have hne1 : cur2.val[k]'(by rw [array28_len]; exact hk) = cur1.val[k]'(by rw [array28_len]; exact hk) := by
              simp [hcur2_v, List.getElem_set_ne (Ne.symm hkd)]
            rw [hne1]
            by_cases hkd1 : k = d1.val
            · subst hkd1; simp [hcur1_v]
            · rw [ite_eq_right hkd1]; simp [hcur1_v, List.getElem_set_ne (Ne.symm hkd1)]
        have hc2 : ∀ k : Fin 28, CanonF (cur2.val[k.val]'(by rw [array28_len]; exact k.isLt)) := by
          intro k; rw [hcur2_at k.val k.isLt]; split_ifs <;> [exact cq2; exact cq1; exact hc k]
        have hcd_eq : absF cd = absF (b0.val[d.val]'(by rw [array28_len]; omega)) :=
          hlo ⟨d.val, by omega⟩ (by show d.val ≤ deg.val - r.val; omega) (by omega)
        have hcd1_eq : absF cd1 = absF (b0.val[d1.val]'(by rw [array28_len]; omega)) * algebraMap M F (absM31 neg_j) := by
          by_cases hr0 : r.val = 0
          · have hd1_eq : d1.val = deg.val + 1 := by omega
            have hz_c : absF cd1 = 0 := by
              dsimp only [cd1]; simp only [hd1_eq]; exact hinit0 hr0
            have hz0 := hb0_z ⟨d1.val, by omega⟩ (by show deg.val < d1.val; omega)
            rw [hz_c, hz0, zero_mul]
          · have hs := hseam (by omega)
            have heq : deg.val + 1 - r.val = d1.val := by omega
            simpa only [heq] using hs
        obtain ⟨out, hrest, cout, hout_z, hout_t⟩ := ih r1 (by change r.val + 1 + rem = deg.val + 1; omega) cur2 hc2
          (fun k hk hr1 => by
            have hk' : k.val ≤ deg.val - (r.val + 1) := hk
            have hr1' : r.val + 1 ≤ deg.val := hr1
            rw [hcur2_at k.val k.isLt, ite_eq_right (by omega), ite_eq_right (by omega)]
            exact hlo k (by omega) (by omega))
          (fun k hk => by
            rw [hcur2_at k.val k.isLt, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hhi k hk)
          (fun k hk1 hk2 => by
            have hk1' : deg.val + 1 - (r.val + 1) < k.val := hk1
            rw [hcur2_at k.val k.isLt, ite_eq_right (by omega)]
            by_cases hkd1 : k.val = d1.val
            · rw [ite_eq_left hkd1, aq1, hcd1_eq, hcd_eq]
              simp only [target, dite_eq_left (by omega : 0 < k.val)]
              have hm1 : d1.val - 1 = d.val := by omega
              simp only [hkd1, hm1]; ring
            · rw [ite_eq_right hkd1]; exact hmid k (by omega) hk2)
          (fun _ => by
            have heq : deg.val + 1 - r1.val = d.val := by change deg.val + 1 - (r.val + 1) = d.val; omega
            simp only [heq]
            rw [hcur2_at d.val (by omega), ite_eq_left rfl, aq2, hcd_eq])
          (fun h => by change r.val + 1 = 0 at h; omega)
        refine ⟨out, ?_, cout, hout_z, hout_t⟩
        have hbody : f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body deg neg_j
            { start := r, «end» := Usize.wrapping_add deg 1#usize } cur =
            Result.ok (ControlFlow.cont ({ start := r1, «end» := Usize.wrapping_add deg 1#usize }, cur2)) := by
          unfold f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift]; dsimp only [d] at hgd hup2
          rw [hgd, bind_ok, bind_lift]; dsimp only [d1] at hgd1 hup1
          rw [hgd1, bind_ok, hq1, bind_ok, bind_lift, hup1, bind_ok, hq2, bind_ok, hup2, bind_ok]
        unfold f5w24_prover.interpolate_28_f_loop0_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
    obtain ⟨b1, hb1_ok, hb1_c, hb1_z, hb1_t⟩ :=
      hstep_loop (deg.val + 1) 0#usize (by change 0 + (deg.val + 1) = deg.val + 1; omega) b0 hb0_c
        (fun k _ _ => rfl) (fun k hk => hb0_z k (by omega))
        (fun k h1 h2 => by change deg.val + 1 - 0 < k.val at h1; omega) (fun h => by simp at h)
        (fun _ => hb0_z ⟨deg.val + 1, by omega⟩ (by show deg.val < deg.val + 1; omega))
    refine ⟨b1, hb1_ok, hb1_c, hb1_z, fun x => ?_⟩
    -- Algebraic identity: ∑_{k=0}^{27} target(k) * x^k = (∑_{k=0}^{27} b0[k] * x^k) * (x + neg_j)
    unfold evalPoly28
    have hb1_eq : ∀ k : Fin 28, absF (b1.val[k.val]'(by rw [array28_len]; exact k.isLt)) = target k.val k.isLt := by
      intro k
      by_cases hle : k.val ≤ deg.val + 1
      · exact hb1_t k hle
      · rw [hb1_z k (by omega)]
        simp only [target, dite_eq_left (by omega : 0 < k.val)]
        have hkm : deg.val < k.val - 1 := by omega
        rw [hb0_z ⟨k.val - 1, by omega⟩ hkm, hb0_z k (by omega), zero_mul, add_zero]
    simp_rw [hb1_eq, target, add_mul, Finset.sum_add_distrib]
    have hmul_c : ∑ k : Fin 28, absF (b0.val[k.val]'(by rw [array28_len]; exact k.isLt)) *
          algebraMap M F (absM31 neg_j) * x ^ k.val =
        (∑ k : Fin 28, absF (b0.val[k.val]'(by rw [array28_len]; exact k.isLt)) * x ^ k.val) *
          algebraMap M F (absM31 neg_j) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
    have hmul_x : ∑ k : Fin 28,
          (if h1 : 0 < k.val then absF (b0.val[k.val - 1]'(by rw [array28_len]; omega)) else 0) * x ^ k.val =
        (∑ k : Fin 28, absF (b0.val[k.val]'(by rw [array28_len]; exact k.isLt)) * x ^ k.val) * x := by
      rw [Fin.sum_univ_succ, dite_eq_right (by decide : ¬ 0 < (0 : Fin 28).val), zero_mul, zero_add]
      rw [Finset.sum_mul]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hlast0 : absF (b0.val[(Fin.last 27 : Fin 28).val]'(by rw [array28_len]; exact (Fin.last 27).isLt)) = 0 :=
        hb0_z (Fin.last 27) (by simp; omega)
      rw [hlast0, zero_mul, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro k _
      rw [dite_eq_left (by simp : 0 < k.succ.val)]
      simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.val_castSucc, pow_succ]; ring
    rw [hmul_c, hmul_x]; ring
  -- Loop 1: for fixed i < 28, builds basis polynomial ∏_{j ≠ i} (X - j) and denom = ∏_{j ≠ i} (i - j)
  have hlagrange_basis : ∀ (i : Usize) (hi : i.val < 28),
      ∃ (basis : Array Quintic 28#usize) (denom : M31),
        f5w24_prover.interpolate_28_f_loop0_loop0 { start := 0#usize, «end» := 28#usize } i
          (Aeneas.Std.Array.set (Array.repeat 28#usize Quintic.ZERO) 0#usize Quintic.ONE) M31.ONE 0#usize =
            Result.ok (basis, denom) ∧
        (∀ k : Fin 28, CanonF (basis.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
        CanonM31 denom ∧ absM31 denom ≠ 0 ∧
        ∀ t : Fin 28,
          evalPoly28 (fun k => absF (basis.val[k.val]'(by rw [array28_len]; exact k.isLt))) (t.val : F) =
            if t.val = i.val then algebraMap M F (absM31 denom) else 0 := by
    intro i hi
    have hinit_b : ∀ (a : Array Quintic 28#usize),
        a = Aeneas.Std.Array.set (Array.repeat 28#usize Quintic.ZERO) 0#usize Quintic.ONE →
        (∀ k : Fin 28, CanonF (a.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
        (∀ k : Fin 28, 0 < k.val → absF (a.val[k.val]'(by rw [array28_len]; exact k.isLt)) = 0) ∧
        ∀ x : F, evalPoly28 (fun k => absF (a.val[k.val]'(by rw [array28_len]; exact k.isLt))) x = 1 := by
      intro a ha; subst ha
      have hset_val : (Aeneas.Std.Array.set (Array.repeat 28#usize Quintic.ZERO) 0#usize Quintic.ONE).val =
          (List.replicate 28 Quintic.ZERO).set 0 Quintic.ONE := rfl
      have hrep_at : ∀ (k : ℕ) (hk : k < 28),
          (Aeneas.Std.Array.set (Array.repeat 28#usize Quintic.ZERO) 0#usize Quintic.ONE).val[k]'(by rw [array28_len]; exact hk) =
            if k = 0 then Quintic.ONE else Quintic.ZERO := by
        intro k hk; by_cases hk0 : k = 0
        · subst hk0; simp [hset_val]
        · rw [ite_eq_right hk0]; simp only [hset_val]
          exact (List.getElem_set_ne (Ne.symm hk0) _).trans (List.getElem_replicate _)
      refine ⟨fun k => ?_, fun k hk => ?_, fun x => ?_⟩
      · rw [hrep_at k.val k.isLt]; split_ifs <;> [exact quintic_one_canon; exact quintic_zero_canon]
      · rw [hrep_at k.val k.isLt, ite_eq_right (by omega), quintic_zero_abs]
      · unfold evalPoly28; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, hrep_at 0 (by decide), ↓reduceIte, quintic_one_abs]
        have hrest : ∑ k : Fin 27, absF ((Aeneas.Std.Array.set (Array.repeat 28#usize Quintic.ZERO) 0#usize Quintic.ONE).val[k.succ.val]'(by rw [array28_len]; exact k.succ.isLt)) * x ^ k.succ.val = 0 := by
          apply Finset.sum_eq_zero; intro k _
          rw [hrep_at k.succ.val k.succ.isLt, ite_eq_right (by simp), quintic_zero_abs, zero_mul]
        rw [hrest, add_zero]
    -- Track loop over j = 0..27
    have hloop1 : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 28)
        (bcur : Array Quintic 28#usize) (dcur : M31) (deg : Usize)
        (hdeg_eq : deg.val = if j.val ≤ i.val then j.val else j.val - 1)
        (hb_c : ∀ k : Fin 28, CanonF (bcur.val[k.val]'(by rw [array28_len]; exact k.isLt)))
        (hb_z : ∀ k : Fin 28, deg.val < k.val → absF (bcur.val[k.val]'(by rw [array28_len]; exact k.isLt)) = 0)
        (hd_c : CanonM31 dcur) (hd_ne : absM31 dcur ≠ 0)
        (hb_val : ∀ x : F, evalPoly28 (fun k => absF (bcur.val[k.val]'(by rw [array28_len]; exact k.isLt))) x =
          ∏ m ∈ (Finset.range j.val).filter (fun m => m ≠ i.val), (x - (m : F)))
        (hd_val : absM31 dcur = ∏ m ∈ (Finset.range j.val).filter (fun m => m ≠ i.val), ((i.val : M) - (m : M))),
        ∃ (bout : Array Quintic 28#usize) (dout : M31),
          f5w24_prover.interpolate_28_f_loop0_loop0 { start := j, «end» := 28#usize } i bcur dcur deg =
            Result.ok (bout, dout) ∧
          (∀ k : Fin 28, CanonF (bout.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
          CanonM31 dout ∧ absM31 dout ≠ 0 ∧
          (∀ x : F, evalPoly28 (fun k => absF (bout.val[k.val]'(by rw [array28_len]; exact k.isLt))) x =
            ∏ m ∈ (Finset.range 28).filter (fun m => m ≠ i.val), (x - (m : F))) ∧
          absM31 dout = ∏ m ∈ (Finset.range 28).filter (fun m => m ≠ i.val), ((i.val : M) - (m : M)) := by
      intro rem; induction rem with
      | zero =>
        intro j hj bcur dcur deg _ hb_c _ hd_c hd_ne hb_val hd_val
        have hje : j = 28#usize := UScalar.val_eq_imp _ _ (by change j.val = 28; omega)
        subst hje
        refine ⟨bcur, dcur, ?_, hb_c, hd_c, hd_ne, hb_val, hd_val⟩
        unfold f5w24_prover.interpolate_28_f_loop0_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.interpolate_28_f_loop0_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro j hj bcur dcur deg hdeg_eq hb_c hb_z hd_c hd_ne hb_val hd_val
        have hjlt : j.val < 28 := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt j 28#usize (by change j.val < 28; exact hjlt) (by decide)
        by_cases hij : i = j
        · have hij_v : i.val = j.val := congrArg UScalar.val hij
          have hfilt : (Finset.range j1.val).filter (fun m => m ≠ i.val) =
              (Finset.range j.val).filter (fun m => m ≠ i.val) := by
            change (Finset.range (j.val + 1)).filter _ = _
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (by omega)]
          obtain ⟨bout, dout, hrest, cb, cd, dne, hbv, hdv⟩ := ih j1 (by change j.val + 1 + rem = 28; omega)
            bcur dcur deg (by
              have hj1v : j1.val = j.val + 1 := rfl
              rw [hj1v]; split_ifs at hdeg_eq ⊢ <;> omega)
            hb_c hb_z hd_c hd_ne (fun x => by rw [hfilt]; exact hb_val x) (by rw [hfilt]; exact hd_val)
          refine ⟨bout, dout, ?_, cb, cd, dne, hbv, hdv⟩
          have hbody : f5w24_prover.interpolate_28_f_loop0_loop0.body i { start := j, «end» := 28#usize } bcur dcur deg =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := 28#usize }, bcur, dcur, deg)) := by
            unfold f5w24_prover.interpolate_28_f_loop0_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only; rw [ite_eq_left hij]
          unfold f5w24_prover.interpolate_28_f_loop0_loop0; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · have hij_v : i.val ≠ j.val := fun h => hij (UScalar.val_eq_imp _ _ h)
          have hdeg_lt : deg.val < 27 := by split_ifs at hdeg_eq <;> omega
          -- diff = (i - j) mod P
          have hdiff : ∃ diff : M31,
              (if i > j then do let i2 ← lift (Usize.wrapping_sub i j); Result.ok (UScalar.cast .U32 i2)
               else do let i2 ← lift (Usize.wrapping_sub j i); let i3 ← lift (UScalar.cast .U32 i2);
                       Result.ok (U32.wrapping_sub aspis_core.field.P i3)) = Result.ok diff ∧
              CanonM31 diff ∧ absM31 diff = (i.val : M) - (j.val : M) ∧ absM31 diff ≠ 0 := by
            by_cases hgt : i.val > j.val
            · have hsub : (Usize.wrapping_sub i j).val = i.val - j.val := by
                rw [Usize.wrapping_sub_val_eq, UScalar.size_def]; have := i.hBounds
                change (i.val + (2 ^ UScalarTy.Usize.numBits - j.val)) % 2 ^ UScalarTy.Usize.numBits = i.val - j.val
                rw [show i.val + (2 ^ UScalarTy.Usize.numBits - j.val) = (i.val - j.val) + 2 ^ UScalarTy.Usize.numBits by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              let diff := UScalar.cast .U32 (Usize.wrapping_sub i j)
              have hdv : diff.val = i.val - j.val := by
                unfold diff; rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hsub]; change _ < 2 ^ 32; omega), hsub]
              refine ⟨diff, by rw [ite_eq_left (show i > j from hgt), bind_lift],
                by unfold CanonM31; rw [hdv]; change _ < 2147483647; omega,
                by unfold absM31; rw [hdv, Nat.cast_sub (by omega)], ?_⟩
              intro hz; have := congrArg ZMod.val hz
              rw [absM31, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hdv]; change _ < 2147483647; omega), ZMod.val_zero] at this
              omega
            · have hlt' : i.val < j.val := by omega
              have hsub : (Usize.wrapping_sub j i).val = j.val - i.val := by
                rw [Usize.wrapping_sub_val_eq, UScalar.size_def]; have := j.hBounds
                change (j.val + (2 ^ UScalarTy.Usize.numBits - i.val)) % 2 ^ UScalarTy.Usize.numBits = j.val - i.val
                rw [show j.val + (2 ^ UScalarTy.Usize.numBits - i.val) = (j.val - i.val) + 2 ^ UScalarTy.Usize.numBits by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              let d32 := UScalar.cast .U32 (Usize.wrapping_sub j i)
              have hd32 : d32.val = j.val - i.val := by
                unfold d32; rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hsub]; change _ < 2 ^ 32; omega), hsub]
              let diff := U32.wrapping_sub aspis_core.field.P d32
              have hdv : diff.val = p - (j.val - i.val) := by
                unfold diff; rw [u32_sub_no_wrap _ _ (by rw [emitted_P_val, hd32]; change _ ≤ 2147483647; omega),
                  emitted_P_val, hd32]
              refine ⟨diff, by rw [ite_eq_right (show ¬ i > j from hgt), bind_lift, bind_lift],
                by unfold CanonM31; rw [hdv, hp_eq]; omega, ?_, ?_⟩
              · unfold absM31; rw [hdv, Nat.cast_sub (by rw [hp_eq]; omega),
                  ZMod.natCast_self, zero_sub, Nat.cast_sub (by omega)]; ring
              · intro hz; have := congrArg ZMod.val hz
                rw [absM31, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hdv, hp_eq]; omega), ZMod.val_zero] at this
                rw [hdv, hp_eq] at this; omega
          obtain ⟨diff, hdiff_ok, cdiff, adiff, diff_ne⟩ := hdiff
          obtain ⟨dcur1, hdcur1, cdcur1, adcur1⟩ := m31_mul_refines dcur diff hd_c cdiff
          have hnegj : ∃ nj : M31,
              (if j = 0#usize then Result.ok M31.ZERO
               else do let i2 ← lift (UScalar.cast .U32 j); let i3 ← lift (U32.wrapping_sub aspis_core.field.P i2); Result.ok i3) =
                Result.ok nj ∧
              CanonM31 nj ∧ absM31 nj = -(j.val : M) := by
            by_cases hj0 : j = 0#usize
            · subst hj0; exact ⟨M31.ZERO, by rw [ite_eq_left rfl], m31_zero_canon, by simp [m31_zero_abs]⟩
            · have hjpos : 0 < j.val := by
                by_contra h; exact hj0 (UScalar.val_eq_imp _ _ (by change j.val = 0; omega))
              let j32 := UScalar.cast .U32 j
              have hj32 : j32.val = j.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change j.val < 2 ^ 32; omega)
              let nj := U32.wrapping_sub aspis_core.field.P j32
              have hnj : nj.val = p - j.val := by
                unfold nj; rw [u32_sub_no_wrap _ _ (by rw [emitted_P_val, hj32]; change _ ≤ 2147483647; omega),
                  emitted_P_val, hj32]
              refine ⟨nj, by rw [ite_eq_right hj0, bind_lift, bind_lift],
                by unfold CanonM31; rw [hnj, hp_eq]; omega, ?_⟩
              unfold absM31; rw [hnj, Nat.cast_sub (by rw [hp_eq]; omega), ZMod.natCast_self, zero_sub]
          obtain ⟨nj, hnj_ok, cnj, anj⟩ := hnegj
          obtain ⟨bcur1, hbcur1, cb1, zb1, vb1⟩ := hmul_lin deg hdeg_lt nj cnj bcur hb_c hb_z
          let deg1 := Usize.wrapping_add deg 1#usize
          have hdeg1_val : deg1.val = deg.val + 1 := by
            unfold deg1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]
            exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change deg.val + 1 ≤ 2 ^ 30; omega))
          have hfilt : (Finset.range j1.val).filter (fun m => m ≠ i.val) =
              insert j.val ((Finset.range j.val).filter (fun m => m ≠ i.val)) := by
            change (Finset.range (j.val + 1)).filter _ = _
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left (Ne.symm hij_v)]
          have hj_notin : j.val ∉ (Finset.range j.val).filter (fun m => m ≠ i.val) := by simp
          obtain ⟨bout, dout, hrest, cb, cd, dne, hbv, hdv⟩ := ih j1 (by change j.val + 1 + rem = 28; omega)
            bcur1 dcur1 deg1 (by
              have hj1v : j1.val = j.val + 1 := rfl
              rw [hdeg1_val, hj1v]; split_ifs at hdeg_eq ⊢ <;> omega)
            cb1 (fun k hk => zb1 k (by omega)) cdcur1 (by rw [adcur1]; exact mul_ne_zero hd_ne diff_ne)
            (fun x => by
              rw [hfilt, Finset.prod_insert hj_notin, vb1 x, hb_val x, anj, map_neg, map_natCast]; ring)
            (by rw [hfilt, Finset.prod_insert hj_notin, adcur1, adiff, hd_val]; ring)
          refine ⟨bout, dout, ?_, cb, cd, dne, hbv, hdv⟩
          have hbody : f5w24_prover.interpolate_28_f_loop0_loop0.body i { start := j, «end» := 28#usize } bcur dcur deg =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := 28#usize }, bcur1, dcur1, deg1)) := by
            unfold f5w24_prover.interpolate_28_f_loop0_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [ite_eq_right hij, hdiff_ok, bind_ok, hdcur1, bind_ok, hnj_ok, bind_ok, bind_lift,
                hbcur1, bind_ok, bind_lift]
          unfold f5w24_prover.interpolate_28_f_loop0_loop0; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
    obtain ⟨hc0, hz0, hv0⟩ := hinit_b _ rfl
    obtain ⟨bout, dout, hok, cb, cd, dne, hbv, hdv⟩ :=
      hloop1 28 0#usize (by decide) _ M31.ONE 0#usize (by simp) hc0 hz0 m31_one_canon
        (by rw [m31_one_abs]; exact one_ne_zero)
        (fun x => by rw [hv0 x]; simp)
        (by simp [m31_one_abs])
    refine ⟨bout, dout, hok, cb, cd, dne, fun t => ?_⟩
    rw [hbv (t.val : F)]
    by_cases hti : t.val = i.val
    · rw [ite_eq_left hti, hti, hdv, map_prod]
      apply Finset.prod_congr rfl; intro m _; simp
    · rw [ite_eq_right hti]
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.isLt, hti⟩) (sub_self _)
  -- Loop 3: poly[d] += basis[d] * weight
  have hadd_scaled : ∀ (poly basis : Array Quintic 28#usize) (w : Quintic)
      (hp : ∀ k : Fin 28, CanonF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt)))
      (hb : ∀ k : Fin 28, CanonF (basis.val[k.val]'(by rw [array28_len]; exact k.isLt)))
      (hw : CanonF w),
      ∃ out : Array Quintic 28#usize,
        f5w24_prover.interpolate_28_f_loop0_loop1 { start := 0#usize, «end» := 28#usize } poly basis w = Result.ok out ∧
        (∀ k : Fin 28, CanonF (out.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
        ∀ x : F, evalPoly28 (fun k => absF (out.val[k.val]'(by rw [array28_len]; exact k.isLt))) x =
          evalPoly28 (fun k => absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt))) x +
          evalPoly28 (fun k => absF (basis.val[k.val]'(by rw [array28_len]; exact k.isLt))) x * absF w := by
    intro poly basis w hp hb hw
    have hloop3 : ∀ (rem : ℕ) (d : Usize) (_ : d.val + rem = 28) (cur : Array Quintic 28#usize)
        (hc : ∀ k : Fin 28, CanonF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt)))
        (hlo : ∀ k : Fin 28, k.val < d.val → absF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt)) =
          absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt)) +
          absF (basis.val[k.val]'(by rw [array28_len]; exact k.isLt)) * absF w)
        (hhi : ∀ k : Fin 28, d.val ≤ k.val → cur.val[k.val]'(by rw [array28_len]; exact k.isLt) =
          poly.val[k.val]'(by rw [array28_len]; exact k.isLt)),
        ∃ out : Array Quintic 28#usize,
          f5w24_prover.interpolate_28_f_loop0_loop1 { start := d, «end» := 28#usize } cur basis w = Result.ok out ∧
          (∀ k : Fin 28, CanonF (out.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
          ∀ k : Fin 28, absF (out.val[k.val]'(by rw [array28_len]; exact k.isLt)) =
            absF (poly.val[k.val]'(by rw [array28_len]; exact k.isLt)) +
            absF (basis.val[k.val]'(by rw [array28_len]; exact k.isLt)) * absF w := by
      intro rem; induction rem with
      | zero =>
        intro d hd cur hc hlo _
        have hde : d = 28#usize := UScalar.val_eq_imp _ _ (by change d.val = 28; omega)
        subst hde
        refine ⟨cur, ?_, hc, fun k => hlo k k.isLt⟩
        unfold f5w24_prover.interpolate_28_f_loop0_loop1; rw [loop]; dsimp only
        unfold f5w24_prover.interpolate_28_f_loop0_loop1.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro d hd cur hc hlo hhi
        have hdlt : d.val < 28 := by omega
        let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := usize_range_next_lt d 28#usize (by change d.val < 28; exact hdlt) (by decide)
        have hgc := array_index_ok cur d (by rw [array28_len]; exact hdlt)
        have hgb := array_index_ok basis d (by rw [array28_len]; exact hdlt)
        obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul (basis.val[d.val]'(by rw [array28_len]; exact hdlt)) w (hb ⟨d.val, hdlt⟩) hw
        obtain ⟨q3, hq3, cq3, aq3⟩ := f_add (cur.val[d.val]'(by rw [array28_len]; exact hdlt)) q2 (hc ⟨d.val, hdlt⟩) cq2
        obtain ⟨cur1, hup, hcur1_v⟩ := array_update_ok cur d q3 (by rw [array28_len]; exact hdlt)
        have hcur1_at : ∀ (k : ℕ) (hk : k < 28),
            cur1.val[k]'(by rw [array28_len]; exact hk) =
              if k = d.val then q3 else cur.val[k]'(by rw [array28_len]; exact hk) := by
          intro k hk; by_cases hkd : k = d.val
          · subst hkd; simp [hcur1_v]
          · rw [ite_eq_right hkd]; simp only [hcur1_v]; exact List.getElem_set_ne (Ne.symm hkd) _
        obtain ⟨out, hrest, cout, aout⟩ := ih d1 (by change d.val + 1 + rem = 28; omega) cur1
          (fun k => by rw [hcur1_at k.val k.isLt]; split_ifs <;> [exact cq3; exact hc k])
          (fun k hk => by
            rw [hcur1_at k.val k.isLt]
            by_cases hkd : k.val = d.val
            · rw [ite_eq_left hkd, aq3, aq2, hhi ⟨d.val, hdlt⟩ le_rfl]; simp only [hkd]
            · rw [ite_eq_right hkd]; exact hlo k (by change k.val < d.val + 1 at hk; omega))
          (fun k hk => by
            rw [hcur1_at k.val k.isLt, ite_eq_right (by change d.val + 1 ≤ k.val at hk; omega)]
            exact hhi k (by change d.val + 1 ≤ k.val at hk; omega))
        refine ⟨out, ?_, cout, aout⟩
        have hbody : f5w24_prover.interpolate_28_f_loop0_loop1.body basis w { start := d, «end» := 28#usize } cur =
            Result.ok (ControlFlow.cont ({ start := d1, «end» := 28#usize }, cur1)) := by
          unfold f5w24_prover.interpolate_28_f_loop0_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgc, bind_ok, hgb, bind_ok, hq2, bind_ok, hq3, bind_ok, hup, bind_ok]
        unfold f5w24_prover.interpolate_28_f_loop0_loop1; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
    obtain ⟨out, hok, cout, aout⟩ := hloop3 28 0#usize (by decide) poly hp (fun _ h => by simp at h) (fun _ _ => rfl)
    refine ⟨out, hok, cout, fun x => ?_⟩
    unfold evalPoly28
    simp_rw [aout, add_mul, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  -- Outer loop 0: i = 0..27
  have houter : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 28) (cur : Array Quintic 28#usize)
      (hc : ∀ k : Fin 28, CanonF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt)))
      (he : ∀ t : Fin 28, evalPoly28 (fun k => absF (cur.val[k.val]'(by rw [array28_len]; exact k.isLt))) (t.val : F) =
        if t.val < i.val then absF (values.val[t.val]'(by rw [array28_len]; exact t.isLt)) else 0),
      ∃ out : Array Quintic 28#usize,
        f5w24_prover.interpolate_28_f_loop0 { start := i, «end» := 28#usize } values cur = Result.ok out ∧
        (∀ k : Fin 28, CanonF (out.val[k.val]'(by rw [array28_len]; exact k.isLt))) ∧
        ∀ t : Fin 28, evalPoly28 (fun k => absF (out.val[k.val]'(by rw [array28_len]; exact k.isLt))) (t.val : F) =
          absF (values.val[t.val]'(by rw [array28_len]; exact t.isLt)) := by
    intro rem; induction rem with
    | zero =>
      intro i hi cur hc he
      have hie : i = 28#usize := UScalar.val_eq_imp _ _ (by change i.val = 28; omega)
      subst hie
      refine ⟨cur, ?_, hc, fun t => by rw [he t]; exact ite_eq_left (by change t.val < 28; exact t.isLt)⟩
      unfold f5w24_prover.interpolate_28_f_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.interpolate_28_f_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi cur hc he
      have hilt : i.val < 28 := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt i 28#usize (by change i.val < 28; exact hilt) (by decide)
      have hup0 : Array.update (Array.repeat 28#usize Quintic.ZERO) 0#usize Quintic.ONE =
          Result.ok (Aeneas.Std.Array.set (Array.repeat 28#usize Quintic.ZERO) 0#usize Quintic.ONE) := by
        simp [Array.update, Aeneas.Std.Array.set]
      obtain ⟨basis, denom, hbas_ok, cbas, cden, den_ne, vbas⟩ := hlagrange_basis i hilt
      obtain ⟨inv, hinv_ok, cinv, ainv⟩ := m31_try_inv_refines denom cden den_ne
      have hunwrap : core.option.Option.unwrap (some inv) = Result.ok inv := rfl
      have hgv := array_index_ok values i (by rw [array28_len]; exact hilt)
      obtain ⟨wt, hwt_ok, cwt, awt⟩ := f_mul_m31 (values.val[i.val]'(by rw [array28_len]; exact hilt)) inv (hv ⟨i.val, hilt⟩) cinv
      obtain ⟨cur1, hcur1_ok, ccur1, vcur1⟩ := hadd_scaled cur basis wt hc cbas cwt
      obtain ⟨out, hrest, cout, vout⟩ := ih i1 (by change i.val + 1 + rem = 28; omega) cur1 ccur1 (fun t => by
        rw [vcur1 (t.val : F), he t, vbas t, awt, ainv, map_inv₀]
        by_cases hti : t.val = i.val
        · rw [ite_eq_right (by omega : ¬ t.val < i.val), ite_eq_left hti, zero_add,
              ite_eq_left (by change t.val < i.val + 1; omega)]
          have hne_f : algebraMap M F (absM31 denom) ≠ 0 := (map_ne_zero (algebraMap M F)).mpr den_ne
          rw [mul_comm (absF (values.val[i.val]'_)), ← mul_assoc, mul_inv_cancel₀ hne_f, one_mul]
          simp only [hti]
        · rw [ite_eq_right hti, zero_mul, add_zero]
          by_cases hlt : t.val < i.val
          · rw [ite_eq_left hlt, ite_eq_left (by change t.val < i.val + 1; omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by change ¬ t.val < i.val + 1; omega)])
      refine ⟨out, ?_, cout, vout⟩
      have hbody : f5w24_prover.interpolate_28_f_loop0.body values { start := i, «end» := 28#usize } cur =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := 28#usize }, cur1)) := by
        unfold f5w24_prover.interpolate_28_f_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hup0, bind_ok, hbas_ok, prod_bind_ok, hinv_ok, bind_ok, hunwrap, bind_ok,
            hgv, bind_ok, hwt_ok, bind_ok, hcur1_ok, bind_ok]
      unfold f5w24_prover.interpolate_28_f_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have hrep0_val : (Array.repeat 28#usize Quintic.ZERO).val = List.replicate 28 Quintic.ZERO := rfl
  obtain ⟨out, hok, cout, vout⟩ := houter 28 0#usize (by decide) (Array.repeat 28#usize Quintic.ZERO)
    (fun k => by simp only [hrep0_val, List.getElem_replicate]; exact quintic_zero_canon)
    (fun t => by
      rw [ite_eq_right (by simp)]
      unfold evalPoly28
      apply Finset.sum_eq_zero; intro k _
      simp only [hrep0_val, List.getElem_replicate, quintic_zero_abs, zero_mul])
  exact ⟨out, hok, cout, vout⟩

/-! ### 4. `successor_point_f`, `xor12_point_f`, and multilinear extension helpers -/

/-- Mathematical bitwise-successor map on `Fin 10 → F` (carry from coordinate 9 down to 0). -/
def succCarry (x : Fin 10 → F) : ℕ → F
  | 0 => 1
  | k + 1 => if h : k < 10 then x ⟨9 - k, by omega⟩ * succCarry x k else 0

def succPointF (x : Fin 10 → F) : Fin 10 → F :=
  fun i =>
    let c := succCarry x (9 - i.val)
    x i + c - 2 * (x i * c)

/-- Mathematical `xor12` map on `Fin 10 → F` (flips coordinates 6 and 7: `x ↦ 1 - x`). -/
def xor12PointF (x : Fin 10 → F) : Fin 10 → F :=
  fun i => if i.val = 6 ∨ i.val = 7 then 1 - x i else x i

/-- **Headline `successor_point_f` refinement**: matches `succPointF`. -/
theorem successor_point_f_refines (pt : Array Quintic 10#usize)
    (hpt : ∀ i : Fin 10, CanonF (pt.val[i.val]'(by rw [array10_len]; exact i.isLt))) :
    ∃ out : Array Quintic 10#usize,
      aspis_statement.pool_v1.f5_poseidon.successor_point_f pt = Result.ok out ∧
      (∀ i : Fin 10, CanonF (out.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
      ∀ i : Fin 10, absF (out.val[i.val]'(by rw [array10_len]; exact i.isLt)) =
        succPointF (fun k => absF (pt.val[k.val]'(by rw [array10_len]; exact k.isLt))) i := by
  let xf : Fin 10 → F := fun k => absF (pt.val[k.val]'(by rw [array10_len]; exact k.isLt))
  have hloop : ∀ (c : ℕ) (coord : Usize) (_ : coord.val = c) (_ : c ≤ 10)
      (cur : Array Quintic 10#usize) (carry : Quintic)
      (hcur : ∀ i : Fin 10, CanonF (cur.val[i.val]'(by rw [array10_len]; exact i.isLt)))
      (hcar : CanonF carry) (hcar_v : absF carry = succCarry xf (10 - c))
      (hdone : ∀ i : Fin 10, c ≤ i.val → absF (cur.val[i.val]'(by rw [array10_len]; exact i.isLt)) = succPointF xf i),
      ∃ out : Array Quintic 10#usize,
        aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop pt cur carry coord = Result.ok out ∧
        (∀ i : Fin 10, CanonF (out.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
        ∀ i : Fin 10, absF (out.val[i.val]'(by rw [array10_len]; exact i.isLt)) = succPointF xf i := by
    intro c; induction c with
    | zero =>
      intro coord hcv _ cur _ hcur _ _ hdone
      have hgt : ¬ (coord > 0#usize) := by change ¬ (coord.val > 0); omega
      refine ⟨cur, ?_, hcur, fun i => hdone i (Nat.zero_le _)⟩
      unfold aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop; rw [loop]
      simp only [aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body, hgt, ↓reduceIte, bind_ok]
    | succ c ih =>
      intro coord hcv hc10 cur carry hcur hcar hcar_v hdone
      have hgt : coord > 0#usize := by change coord.val > 0; omega
      let coord1 := Usize.wrapping_sub coord 1#usize
      have hc1_v : coord1.val = c := by
        unfold coord1; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]; have := coord.hBounds
        change (coord.val + (2 ^ UScalarTy.Usize.numBits - 1)) % 2 ^ UScalarTy.Usize.numBits = c
        rw [show coord.val + (2 ^ UScalarTy.Usize.numBits - 1) = c + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hget := array_index_ok pt coord1 (by rw [array10_len]; omega)
      let bit := pt.val[coord1.val]'(by rw [array10_len]; omega)
      obtain ⟨bc, hbc, cbc, abc⟩ := f_mul bit carry (hpt ⟨coord1.val, by omega⟩) hcar
      obtain ⟨q, hq, cq, aq⟩ := f_add bit carry (hpt ⟨coord1.val, by omega⟩) hcar
      obtain ⟨q1, hq1, cq1, aq1⟩ := f_add bc bc cbc cbc
      obtain ⟨q2, hq2, cq2, aq2⟩ := f_sub q q1 cq cq1
      obtain ⟨cur1, hup, hcur1_v⟩ := array_update_ok cur coord1 q2 (by rw [array10_len]; omega)
      have hcur1_at : ∀ (k : ℕ) (hk : k < 10),
          cur1.val[k]'(by rw [array10_len]; exact hk) =
            if k = c then q2 else cur.val[k]'(by rw [array10_len]; exact hk) := by
        intro k hk; by_cases hkc : k = c
        · subst hkc; simp [hcur1_v, hc1_v]
        · rw [ite_eq_right hkc]; simp only [hcur1_v, hc1_v]; exact List.getElem_set_ne (Ne.symm hkc) _
      have hcar1_v : absF bc = succCarry xf (10 - c) := by
        rw [show 10 - c = (10 - (c + 1)) + 1 by omega, succCarry, dite_eq_left (by omega)]
        rw [abc, hcar_v]
        have hidx_eq : coord1.val = 9 - (10 - (c + 1)) := by omega
        exact congrArg (· * succCarry xf (10 - (c + 1))) (by dsimp only [bit, xf]; simp only [hidx_eq])
      obtain ⟨out, hrest, cout, aout⟩ := ih coord1 hc1_v (by omega) cur1 bc
        (fun i => by rw [hcur1_at i.val i.isLt]; split_ifs <;> [exact cq2; exact hcur i])
        cbc hcar1_v
        (fun i hi => by
          rw [hcur1_at i.val i.isLt]
          by_cases hic : i.val = c
          · rw [ite_eq_left hic, aq2, aq, aq1, abc, hcar_v]
            unfold succPointF
            have hbi : absF bit = xf i := by
              have hidx_eq : coord1.val = i.val := by omega
              dsimp only [bit, xf]; simp only [hidx_eq]
            have h9 : 9 - i.val = 10 - (c + 1) := by omega
            rw [hbi, h9]; ring
          · rw [ite_eq_right hic]; exact hdone i (by omega))
      refine ⟨out, ?_, cout, aout⟩
      have hbody : aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body pt cur carry coord =
          Result.ok (ControlFlow.cont (cur1, bc, coord1)) := by
        unfold aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body
        rw [ite_eq_left hgt, bind_lift]; dsimp only [coord1] at hget hup
        rw [hget, bind_ok, hbc, bind_ok, hq, bind_ok, hq1, bind_ok, hq2, bind_ok, hup, bind_ok]
      unfold aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  exact hloop 10 10#usize rfl le_rfl pt Quintic.ONE hpt quintic_one_canon quintic_one_abs (fun i hi => by omega)

/-- **Headline `xor12_point_f` refinement**: flips coordinates 6 and 7 (`1 - x`). -/
theorem xor12_point_f_refines (pt : Array Quintic 10#usize)
    (hpt : ∀ i : Fin 10, CanonF (pt.val[i.val]'(by rw [array10_len]; exact i.isLt))) :
    ∃ out : Array Quintic 10#usize,
      aspis_statement.pool_v1.f5_poseidon.xor12_point_f pt = Result.ok out ∧
      (∀ i : Fin 10, CanonF (out.val[i.val]'(by rw [array10_len]; exact i.isLt))) ∧
      ∀ i : Fin 10, absF (out.val[i.val]'(by rw [array10_len]; exact i.isLt)) =
        xor12PointF (fun k => absF (pt.val[k.val]'(by rw [array10_len]; exact k.isLt))) i := by
  have hg7 : Array.index_usize pt 7#usize = Result.ok (pt.val[7]'(by rw [array10_len]; decide)) :=
    array_index_ok pt 7#usize (by rw [array10_len]; decide)
  obtain ⟨q1, hq1, cq1, aq1⟩ := f_sub Quintic.ONE (pt.val[7]'(by rw [array10_len]; decide)) quintic_one_canon (hpt ⟨7, by decide⟩)
  obtain ⟨pt1, hup1, hpt1_v⟩ := array_update_ok pt 7#usize q1 (by rw [array10_len]; decide)
  have hg6 : Array.index_usize pt1 6#usize = Result.ok (pt1.val[6]'(by rw [array10_len]; decide)) :=
    array_index_ok pt1 6#usize (by rw [array10_len]; decide)
  have hpt1_6 : pt1.val[6]'(by rw [array10_len]; decide) = pt.val[6]'(by rw [array10_len]; decide) := by
    simp only [hpt1_v]; exact List.getElem_set_ne (by decide : (7#usize).val ≠ 6) _
  obtain ⟨q3, hq3, cq3, aq3⟩ := f_sub Quintic.ONE (pt1.val[6]'(by rw [array10_len]; decide)) quintic_one_canon
    (by rw [hpt1_6]; exact hpt ⟨6, by decide⟩)
  obtain ⟨pt2, hup2, hpt2_v⟩ := array_update_ok pt1 6#usize q3 (by rw [array10_len]; decide)
  refine ⟨pt2, ?_, ?_, ?_⟩
  · unfold aspis_statement.pool_v1.f5_poseidon.xor12_point_f
    rw [hg7, bind_ok, hq1, bind_ok, hup1, bind_ok, hg6, bind_ok, hq3, bind_ok, hup2]
  · intro i
    by_cases h6 : i.val = 6
    · have : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = q3 := by simp [hpt2_v, h6]
      rw [this]; exact cq3
    · have h1 : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) := by
        simp [hpt2_v, List.getElem_set_ne (Ne.symm h6)]
      rw [h1]
      by_cases h7 : i.val = 7
      · have : pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) = q1 := by simp [hpt1_v, h7]
        rw [this]; exact cq1
      · have : pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt.val[i.val]'(by rw [array10_len]; exact i.isLt) := by
          simp [hpt1_v, List.getElem_set_ne (Ne.symm h7)]
        rw [this]; exact hpt i
  · intro i; unfold xor12PointF
    by_cases h6 : i.val = 6
    · have : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = q3 := by simp [hpt2_v, h6]
      rw [this, ite_eq_left (Or.inl h6), aq3, quintic_one_abs, hpt1_6]; congr 2; simp [h6]
    · have h1 : pt2.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) := by
        simp [hpt2_v, List.getElem_set_ne (Ne.symm h6)]
      rw [h1]
      by_cases h7 : i.val = 7
      · have : pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) = q1 := by simp [hpt1_v, h7]
        rw [this, ite_eq_left (Or.inr h7), aq1, quintic_one_abs]; congr 2; simp [h7]
      · have : pt1.val[i.val]'(by rw [array10_len]; exact i.isLt) = pt.val[i.val]'(by rw [array10_len]; exact i.isLt) := by
          simp [hpt1_v, List.getElem_set_ne (Ne.symm h7)]
        rw [this, ite_eq_right (by omega)]

/-! ### 5. `ColumnsRef`, `carried_claims_f5`, `point_claims_f5`, `FoldedF5`, and `line_values_into_f5` -/

/-- Canonical invariant on `ColumnsRef`: all 27 base columns and `h1, h2, d` are canonical. -/
def ColumnsRefCanon (cols : f5w24_prover.ColumnsRef) : Prop :=
  (∀ (l : Fin 27) (r : Fin 1024),
    CanonM31 ((cols.base.val[l.val]'(by rw [cols.base.property]; exact l.isLt)).val[r.val]'(by
      rw [array1024_len]; exact r.isLt))) ∧
  (∀ r : Fin 1024, CanonF (cols.h1.val[r.val]'(by rw [array1024_len]; exact r.isLt))) ∧
  (∀ r : Fin 1024, CanonF (cols.h2.val[r.val]'(by rw [array1024_len]; exact r.isLt))) ∧
  (∀ r : Fin 1024, CanonF (cols.d.val[r.val]'(by rw [array1024_len]; exact r.isLt)))

/-- Mathematical `F`-value of column `l : Fin 30` at row `r : Fin 1024`. -/
def colsEval (cols : f5w24_prover.ColumnsRef) (l : Fin 30) (r : Fin 1024) : F :=
  if h27 : l.val < 27 then
    algebraMap M F (absM31 ((cols.base.val[l.val]'(by rw [cols.base.property]; exact h27)).val[r.val]'(by
      rw [array1024_len]; exact r.isLt)))
  else if l.val = 27 then absF (cols.h1.val[r.val]'(by rw [array1024_len]; exact r.isLt))
  else if l.val = 28 then absF (cols.h2.val[r.val]'(by rw [array1024_len]; exact r.isLt))
  else absF (cols.d.val[r.val]'(by rw [array1024_len]; exact r.isLt))

/-- Multilinear Lagrange weight `eq(q, row)` for `q : Fin 10 → F` and `row : Fin 1024` (MSB-first). -/
def mleWeight (q : Fin 10 → F) (row : ℕ) : F :=
  ∏ c : Fin 10, if row.testBit (9 - c.val) then q c else (1 - q c)

/-- Multilinear extension of a 1024-entry table `f` evaluated at `q : Fin 10 → F`. -/
def mleEval (f : Fin 1024 → F) (q : Fin 10 → F) : F :=
  ∑ r : Fin 1024, mleWeight q r.val * f r

/-- Prefix-bit multilinear extension on `k` coordinates (`0 ≤ k ≤ 10`), fixing the low `10 - k`
bits to `idx < 2^(10 - k)`. -/
def mlePartial (f : Fin 1024 → F) (k : ℕ) (_hk : k ≤ 10) (prefixPt : Fin k → F) (idx : ℕ) : F :=
  mleEval f (fun c : Fin 10 =>
    if hc : c.val < k then prefixPt ⟨c.val, hc⟩
    else if idx.testBit (9 - c.val) then 1 else 0)

theorem columns_ref_get_refines (cols : f5w24_prover.ColumnsRef) (hc : ColumnsRefCanon cols)
    (lane row : Usize) (hl : lane.val < 30) (hr : row.val < 1024) :
    ∃ q : Quintic,
      f5w24_prover.ColumnsRef.get cols lane row = Result.ok q ∧
      CanonF q ∧ absF q = colsEval cols ⟨lane.val, hl⟩ ⟨row.val, hr⟩ := by
  unfold f5w24_prover.ColumnsRef.get colsEval
  by_cases h27 : lane.val < 27
  · rw [ite_eq_left (show lane < 27#usize from h27), dite_eq_left h27]
    have hga := array_index_ok cols.base lane (by rw [cols.base.property]; exact h27)
    have hgm := array_index_ok (cols.base.val[lane.val]'(by rw [cols.base.property]; exact h27)) row (by rw [array1024_len]; exact hr)
    obtain ⟨q, hq, cq, aq⟩ := f_from_m31 _ (hc.1 ⟨lane.val, h27⟩ ⟨row.val, hr⟩)
    exact ⟨q, by rw [hga, bind_ok, hgm, bind_ok, hq], cq, aq⟩
  · rw [ite_eq_right (show ¬ lane < 27#usize from h27), dite_eq_right h27]
    by_cases he27 : lane.val = 27
    · have he : lane = 27#usize := UScalar.val_eq_imp _ _ he27
      rw [ite_eq_left he, ite_eq_left he27, array_index_ok cols.h1 row (by rw [array1024_len]; exact hr)]
      exact ⟨_, rfl, hc.2.1 ⟨row.val, hr⟩, rfl⟩
    · have hne : lane ≠ 27#usize := fun h => he27 (congrArg UScalar.val h)
      rw [ite_eq_right hne, ite_eq_right he27]
      by_cases he28 : lane.val = 28
      · have he : lane = 28#usize := UScalar.val_eq_imp _ _ he28
        rw [ite_eq_left he, ite_eq_left he28, array_index_ok cols.h2 row (by rw [array1024_len]; exact hr)]
        exact ⟨_, rfl, hc.2.2.1 ⟨row.val, hr⟩, rfl⟩
      · have hne2 : lane ≠ 28#usize := fun h => he28 (congrArg UScalar.val h)
        rw [ite_eq_right hne2, ite_eq_right he28, array_index_ok cols.d row (by rw [array1024_len]; exact hr)]
        exact ⟨_, rfl, hc.2.2.2 ⟨row.val, hr⟩, rfl⟩

/-- Key identity: `mleEval` at a point whose coordinates `c ≥ k` are boolean bits of `idx`
reduces to summing over the `2^k` prefixes `p < 2^k` with row `(p <<< (10 - k)) ||| idx`. -/
private theorem mleWeight_bool_eq (q : Fin 10 → F) (k : ℕ) (hk : k ≤ 10) (suffix : ℕ)
    (hsuf_lt : suffix < 2 ^ (10 - k))
    (hbool : ∀ c : Fin 10, k ≤ c.val → q c = if suffix.testBit (9 - c.val) then 1 else 0)
    (r : Fin 1024) :
    mleWeight q r.val =
      if r.val % 2 ^ (10 - k) = suffix then
        ∏ c : Fin k, if (r.val / 2 ^ (10 - k)).testBit (k - 1 - c.val) then q ⟨c.val, by omega⟩
                     else (1 - q ⟨c.val, by omega⟩)
      else 0 := by
  unfold mleWeight
  by_cases hmod : r.val % 2 ^ (10 - k) = suffix
  · rw [ite_eq_left hmod]
    have hsplit : (Finset.univ : Finset (Fin 10)) =
        (Finset.univ.filter (fun c : Fin 10 => c.val < k)) ∪
        (Finset.univ.filter (fun c : Fin 10 => ¬ c.val < k)) := by
      ext c; simp; exact lt_or_ge c.val k
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    have hlow_one : ∏ c ∈ Finset.univ.filter (fun c : Fin 10 => ¬ c.val < k),
        (if r.val.testBit (9 - c.val) then q c else 1 - q c) = 1 := by
      apply Finset.prod_eq_one; intro c hc
      have hge : k ≤ c.val := by simp at hc; omega
      rw [hbool c hge]
      have hbit : r.val.testBit (9 - c.val) = suffix.testBit (9 - c.val) := by
        rw [← hmod, Nat.testBit_mod_two_pow]; simp [show 9 - c.val < 10 - k by omega]
      rw [hbit]; cases suffix.testBit (9 - c.val) <;> simp
    rw [hlow_one, mul_one]
    refine Finset.prod_bij (fun c hc => (⟨c.val, (Finset.mem_filter.mp hc).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
      (fun c _ => ⟨⟨c.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩, rfl⟩)
      (fun c hc => ?_)
    have hlt : c.val < k := (Finset.mem_filter.mp hc).2
    have hbit : r.val.testBit (9 - c.val) = (r.val / 2 ^ (10 - k)).testBit (k - 1 - c.val) := by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    rw [hbit]
  · rw [ite_eq_right hmod]
    -- There exists a bit b < 10 - k where r and suffix differ
    have hex : ∃ b < 10 - k, r.val.testBit b ≠ suffix.testBit b := by
      by_contra hall; push Not at hall
      apply hmod; apply Nat.eq_of_testBit_eq; intro b
      by_cases hb : b < 10 - k
      · rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]; exact hall b hb
      · rw [Nat.testBit_mod_two_pow, decide_eq_false hb, Bool.false_and]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hsuf_lt (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    obtain ⟨b, hb, hne⟩ := hex
    let c0 : Fin 10 := ⟨9 - b, by omega⟩
    apply Finset.prod_eq_zero (Finset.mem_univ c0)
    have h9 : 9 - c0.val = b := by dsimp [c0]; omega
    rw [h9, hbool c0 (by dsimp [c0]; omega), h9]
    cases hr : r.val.testBit b <;> cases hs : suffix.testBit b <;> simp_all

/-- **Headline `carried_claims_f5` refinement**: computes `mleEval (colsEval cols l) q` for all `l : Fin 30`. -/
theorem carried_claims_f5_refines (cols : f5w24_prover.ColumnsRef) (hc : ColumnsRefCanon cols)
    (q : Array Quintic 10#usize)
    (hq : ∀ i : Fin 10, CanonF (q.val[i.val]'(by rw [array10_len]; exact i.isLt))) :
    ∃ out : Array Quintic 30#usize,
      f5w24_prover.carried_claims_f5 cols q = Result.ok out ∧
      (∀ l : Fin 30, CanonF (out.val[l.val]'(by rw [array30_len]; exact l.isLt))) ∧
      ∀ l : Fin 30,
        absF (out.val[l.val]'(by rw [array30_len]; exact l.isLt)) =
          mleEval (colsEval cols l) (fun i => absF (q.val[i.val]'(by rw [array10_len]; exact i.isLt))) := by
  let qf : Fin 10 → F := fun i => absF (q.val[i.val]'(by rw [array10_len]; exact i.isLt))
  have hq_eq : ∀ (x y : Quintic), CanonF x → CanonF y →
      Quintic.Insts.CoreCmpPartialEqQuintic.eq x y = Result.ok (decide (absF x = absF y)) :=
    quintic_eq_refines
  -- Loop 0: counts trailing boolean (0 or 1) coordinates from index 9 downwards
  have hloop0 : ∀ (rem : ℕ) (tr : Usize) (_ : tr.val + rem = 10)
      (_ : ∀ c : Fin 10, 10 - tr.val ≤ c.val → qf c = 0 ∨ qf c = 1),
      ∃ tr_out : Usize,
        f5w24_prover.carried_claims_f5_loop0 q tr = Result.ok tr_out ∧
        tr_out.val ≤ 10 ∧
        ∀ c : Fin 10, 10 - tr_out.val ≤ c.val → qf c = 0 ∨ qf c = 1 := by
    intro rem; induction rem with
    | zero =>
      intro tr htr hbool
      have h10 : ¬ (tr < 10#usize) := by change ¬ tr.val < 10; omega
      refine ⟨tr, ?_, by omega, hbool⟩
      unfold f5w24_prover.carried_claims_f5_loop0; rw [loop]
      simp only [f5w24_prover.carried_claims_f5_loop0.body, h10, ↓reduceIte, bind_ok]
    | succ rem ih =>
      intro tr htr hbool
      have hlt : tr < 10#usize := by change tr.val < 10; omega
      let idx := Usize.wrapping_sub 9#usize tr
      have hidx_v : idx.val = 9 - tr.val := by
        unfold idx; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
        have := usize_lt_pow_big 9 (by decide)
        change (9 + (2 ^ UScalarTy.Usize.numBits - tr.val)) % 2 ^ UScalarTy.Usize.numBits = 9 - tr.val
        rw [show 9 + (2 ^ UScalarTy.Usize.numBits - tr.val) = (9 - tr.val) + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hg := array_index_ok q idx (by rw [array10_len]; omega)
      have he0 := hq_eq _ Quintic.ZERO (hq ⟨idx.val, by omega⟩) quintic_zero_canon
      have he1 := hq_eq _ Quintic.ONE (hq ⟨idx.val, by omega⟩) quintic_one_canon
      rw [quintic_zero_abs] at he0; rw [quintic_one_abs] at he1
      let tr1 := Usize.wrapping_add tr 1#usize
      have htr1 : tr1.val = tr.val + 1 := by
        unfold tr1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change tr.val + 1 ≤ 2 ^ 30; omega))
      by_cases hz : qf ⟨idx.val, by omega⟩ = 0
      · have hz_abs : absF (q.val[idx.val]'(by rw [array10_len]; omega)) = 0 := hz
        obtain ⟨tro, hrest, hle, hbo⟩ := ih tr1 (by omega) (fun c hc => by
          rw [htr1] at hc
          by_cases heq : c.val = 9 - tr.val
          · left; have hc_eq : c = ⟨idx.val, by omega⟩ := Fin.ext (by show c.val = idx.val; omega); rw [hc_eq]; exact hz
          · exact hbool c (by omega))
        refine ⟨tro, ?_, hle, hbo⟩
        have hbody : f5w24_prover.carried_claims_f5_loop0.body q tr = Result.ok (ControlFlow.cont tr1) := by
          unfold f5w24_prover.carried_claims_f5_loop0.body
          rw [ite_eq_left hlt, bind_lift]; dsimp only [idx] at hg he0
          rw [hg, bind_ok, he0, bind_ok, decide_eq_true hz_abs, ite_eq_left rfl, bind_lift]
        unfold f5w24_prover.carried_claims_f5_loop0; rw [loop]; rw [hbody, bind_ok]; exact hrest
      · have hz_ne : absF (q.val[idx.val]'(by rw [array10_len]; omega)) ≠ 0 := hz
        by_cases ho : qf ⟨idx.val, by omega⟩ = 1
        · have ho_abs : absF (q.val[idx.val]'(by rw [array10_len]; omega)) = 1 := ho
          obtain ⟨tro, hrest, hle, hbo⟩ := ih tr1 (by omega) (fun c hc => by
            rw [htr1] at hc
            by_cases heq : c.val = 9 - tr.val
            · right; have hc_eq : c = ⟨idx.val, by omega⟩ := Fin.ext (by show c.val = idx.val; omega); rw [hc_eq]; exact ho
            · exact hbool c (by omega))
          refine ⟨tro, ?_, hle, hbo⟩
          have hbody : f5w24_prover.carried_claims_f5_loop0.body q tr = Result.ok (ControlFlow.cont tr1) := by
            unfold f5w24_prover.carried_claims_f5_loop0.body
            rw [ite_eq_left hlt, bind_lift]; dsimp only [idx] at hg he0 he1
            rw [hg, bind_ok, he0, bind_ok, decide_eq_false hz_ne, ite_eq_right Bool.false_ne_true,
                bind_lift, hg, bind_ok, he1, bind_ok, decide_eq_true ho_abs, ite_eq_left rfl, bind_lift]
          unfold f5w24_prover.carried_claims_f5_loop0; rw [loop]; rw [hbody, bind_ok]; exact hrest
        · have ho_ne : absF (q.val[idx.val]'(by rw [array10_len]; omega)) ≠ 1 := ho
          refine ⟨tr, ?_, by omega, hbool⟩
          have hbody : f5w24_prover.carried_claims_f5_loop0.body q tr = Result.ok (ControlFlow.done tr) := by
            unfold f5w24_prover.carried_claims_f5_loop0.body
            rw [ite_eq_left hlt, bind_lift]; dsimp only [idx] at hg he0 he1
            rw [hg, bind_ok, he0, bind_ok, decide_eq_false hz_ne, ite_eq_right Bool.false_ne_true,
                bind_lift, hg, bind_ok, he1, bind_ok, decide_eq_false ho_ne, ite_eq_right Bool.false_ne_true]
          unfold f5w24_prover.carried_claims_f5_loop0; rw [loop]; rw [hbody, bind_ok]
  obtain ⟨tr, htr_ok, htr_le, htr_bool⟩ := hloop0 10 0#usize (by decide) (fun c hc => by change 10 - 0 ≤ c.val at hc; omega)
  let plen := Usize.wrapping_sub 10#usize tr
  have hplen : plen.val = 10 - tr.val := by
    unfold plen; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
    have := usize_lt_pow_big 10 (by decide)
    change (10 + (2 ^ UScalarTy.Usize.numBits - tr.val)) % 2 ^ UScalarTy.Usize.numBits = 10 - tr.val
    rw [show 10 + (2 ^ UScalarTy.Usize.numBits - tr.val) = (10 - tr.val) + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  -- Loop 1: packs trailing boolean coordinates into `suffix < 2^tr`
  have hloop1 : ∀ (rem : ℕ) (c : Usize) (_ : c.val + rem = 10) (_ : plen.val ≤ c.val)
      (suf : Usize) (hsuf_lt : suf.val < 2 ^ (c.val - plen.val))
      (hsuf_b : ∀ k : Fin 10, plen.val ≤ k.val → k.val < c.val →
        qf k = if suf.val.testBit (c.val - 1 - k.val) then 1 else 0),
      ∃ suf_out : Usize,
        f5w24_prover.carried_claims_f5_loop1 { start := c, «end» := 10#usize } q suf = Result.ok suf_out ∧
        suf_out.val < 2 ^ tr.val ∧
        ∀ k : Fin 10, plen.val ≤ k.val → qf k = if suf_out.val.testBit (9 - k.val) then 1 else 0 := by
    intro rem; induction rem with
    | zero =>
      intro c hc _ suf hsuf_lt hsuf_b
      have hce : c = 10#usize := UScalar.val_eq_imp _ _ (by change c.val = 10; omega)
      subst hce
      have htr_eq : (10#usize).val - plen.val = tr.val := by change 10 - plen.val = tr.val; omega
      refine ⟨suf, ?_, by rwa [htr_eq] at hsuf_lt, fun k hk => hsuf_b k hk k.isLt⟩
      unfold f5w24_prover.carried_claims_f5_loop1; rw [loop]; dsimp only
      unfold f5w24_prover.carried_claims_f5_loop1.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro c hc hpc suf hsuf_lt hsuf_b
      have hclt : c.val < 10 := by omega
      let c1 : Usize := UScalar.ofNatCore (c.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt c 10#usize (by change c.val < 10; exact hclt) (by decide)
      have hg := array_index_ok q c (by rw [array10_len]; exact hclt)
      have he1 := hq_eq _ Quintic.ONE (hq ⟨c.val, hclt⟩) quintic_one_canon
      rw [quintic_one_abs] at he1
      let b : Bool := decide (qf ⟨c.val, hclt⟩ = 1)
      let suf1 := Usize.wrapping_shl suf 1#u32 ||| core.convert.num.FromUsizeBool.from b
      have hsuf1_v : suf1.val = 2 * suf.val + if b then 1 else 0 := by
        have hshl : (Usize.wrapping_shl suf 1#u32).val = 2 * suf.val := by
          have hlt2 : suf.bv.toNat * 2 < 2 ^ System.Platform.numBits := by
            have hpow : 2 ^ (c.val - plen.val) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            exact usize_lt_pow_big (suf.val * 2) (by omega)
          change (suf.bv <<< (1 % UScalarTy.Usize.numBits)).toNat = 2 * suf.val
          have h1lt : 1 < UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
          rw [Nat.mod_eq_of_lt h1lt, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, Nat.mod_eq_of_lt hlt2]
          change suf.val * 2 = 2 * suf.val; ring
        have hfb : (core.convert.num.FromUsizeBool.from b).val = if b then 1 else 0 := by
          cases b <;> rfl
        have hor : (2 * suf.val) ||| (if b then 1 else 0) = 2 * suf.val + (if b then 1 else 0) := by
          cases b
          · simp
          · simp only [↓reduceIte]; apply Nat.eq_of_testBit_eq; intro k
            cases k with
            | zero => simp
            | succ k =>
              rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                  Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_add_div (by decide : 0 < 2)]
              simp
        unfold suf1; rw [UScalar.val_or, hshl, hfb, hor]
      have hsuf1_lt : suf1.val < 2 ^ (c1.val - plen.val) := by
        have : c1.val - plen.val = (c.val - plen.val) + 1 := by change c.val + 1 - plen.val = _; omega
        rw [this, pow_succ, hsuf1_v]; split_ifs <;> omega
      obtain ⟨so, hrest, hso_lt, hso_b⟩ := ih c1 (by change c.val + 1 + rem = 10; omega) (by change plen.val ≤ c.val + 1; omega)
        suf1 hsuf1_lt (fun k hpk hkc1 => by
          have htb : ∀ m : ℕ, suf1.val.testBit m = if m = 0 then b else suf.val.testBit (m - 1) := by
            intro m; rw [hsuf1_v]; cases m with
            | zero => cases b <;> simp [Nat.testBit_zero]
            | succ m => cases b <;> simp [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
          by_cases hkc : k.val = c.val
          · have h0 : c1.val - 1 - k.val = 0 := by change c.val + 1 - 1 - k.val = 0; omega
            rw [h0, htb 0]; simp only [↓reduceIte, b]
            have hk_eq : k = ⟨c.val, hclt⟩ := Fin.ext hkc
            rcases htr_bool k (by rw [← hplen]; exact hpk) with h0' | h1'
            · rw [hk_eq] at h0'; rw [hk_eq, h0', decide_eq_false zero_ne_one]; rfl
            · rw [hk_eq] at h1'; rw [hk_eq, h1', decide_eq_true rfl]; rfl
          · have hc1v : c1.val = c.val + 1 := rfl
            have hpos : c1.val - 1 - k.val ≠ 0 := by omega
            have hsub : c1.val - 1 - k.val - 1 = c.val - 1 - k.val := by omega
            rw [htb _, ite_eq_right hpos, hsub]
            exact hsuf_b k hpk (by rw [hc1v] at hkc1; omega))
      refine ⟨so, ?_, hso_lt, hso_b⟩
      have hbody : f5w24_prover.carried_claims_f5_loop1.body q { start := c, «end» := 10#usize } suf =
          Result.ok (ControlFlow.cont ({ start := c1, «end» := 10#usize }, suf1)) := by
        unfold f5w24_prover.carried_claims_f5_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hg, bind_ok, he1, bind_ok, bind_lift, bind_lift]
      unfold f5w24_prover.carried_claims_f5_loop1; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨suf, hsuf_ok, hsuf_lt, hsuf_b⟩ := hloop1 tr.val plen (by omega) le_rfl 0#usize (by simp) (fun _ h1 h2 => by omega)
  -- Loop 2: builds prefix Lagrange weights `weights[p] = ∏_{c < plen} (if p.testBit (plen - 1 - c) then qf c else 1 - qf c)`
  have hloop2 : ∀ (rem : ℕ) (c : Usize) (_ : c.val + rem = plen.val)
      (wcur : alloc.vec.Vec Quintic) (hwlen : wcur.val.length = 2 ^ c.val)
      (hwc : ∀ p (hp : p < wcur.val.length), CanonF (wcur.val[p]'hp))
      (hwv : ∀ p (hp : p < wcur.val.length),
        absF (wcur.val[p]'hp) = ∏ k : Fin c.val,
          if p.testBit (c.val - 1 - k.val) then qf ⟨k.val, by omega⟩ else (1 - qf ⟨k.val, by omega⟩)),
      ∃ wout : alloc.vec.Vec Quintic,
        f5w24_prover.carried_claims_f5_loop2 { start := c, «end» := plen } q wcur = Result.ok wout ∧
        wout.val.length = 2 ^ plen.val ∧
        (∀ p (hp : p < wout.val.length), CanonF (wout.val[p]'hp)) ∧
        ∀ p (hp : p < wout.val.length),
          absF (wout.val[p]'hp) = ∏ k : Fin plen.val,
            if p.testBit (plen.val - 1 - k.val) then qf ⟨k.val, by omega⟩ else (1 - qf ⟨k.val, by omega⟩) := by
    intro rem; induction rem with
    | zero =>
      intro c hc wcur hwlen hwc hwv
      have hce : c = plen := UScalar.val_eq_imp _ _ (by omega)
      subst hce
      refine ⟨wcur, ?_, hwlen, hwc, hwv⟩
      unfold f5w24_prover.carried_claims_f5_loop2; rw [loop]; dsimp only
      unfold f5w24_prover.carried_claims_f5_loop2.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro c hc wcur hwlen hwc hwv
      have hclt : c.val < plen.val := by omega
      let c1 : Usize := UScalar.ofNatCore (c.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt c plen hclt (by omega)
      -- Inner loop 2_0: pushes `(wcur[j] - wcur[j]*q[c], wcur[j]*q[c])` for `j = 0..wcur.len-1`
      have hinner2 : ∀ (r2 : ℕ) (j : Usize) (_ : j.val + r2 = wcur.val.length)
          (nxt : alloc.vec.Vec Quintic) (hnlen : nxt.val.length = 2 * j.val)
          (hnc : ∀ p (hp : p < nxt.val.length), CanonF (nxt.val[p]'hp))
          (hnv : ∀ p (hp : p < nxt.val.length),
            absF (nxt.val[p]'hp) = ∏ k : Fin (c.val + 1),
              if p.testBit (c.val - k.val) then qf ⟨k.val, by omega⟩ else (1 - qf ⟨k.val, by omega⟩)),
          ∃ nout : alloc.vec.Vec Quintic,
            f5w24_prover.carried_claims_f5_loop2_loop0 { start := j, «end» := alloc.vec.Vec.len wcur } q wcur c nxt =
              Result.ok nout ∧
            nout.val.length = 2 * wcur.val.length ∧
            (∀ p (hp : p < nout.val.length), CanonF (nout.val[p]'hp)) ∧
            ∀ p (hp : p < nout.val.length),
              absF (nout.val[p]'hp) = ∏ k : Fin (c.val + 1),
                if p.testBit (c.val - k.val) then qf ⟨k.val, by omega⟩ else (1 - qf ⟨k.val, by omega⟩) := by
        intro r2; induction r2 with
        | zero =>
          intro j hj nxt hnlen hnc hnv
          have hje : j = alloc.vec.Vec.len wcur := UScalar.val_eq_imp _ _ (by change j.val = wcur.val.length; omega)
          refine ⟨nxt, ?_, by omega, hnc, hnv⟩
          rw [hje]; unfold f5w24_prover.carried_claims_f5_loop2_loop0; rw [loop]; dsimp only
          unfold f5w24_prover.carried_claims_f5_loop2_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
        | succ r2 ih2 =>
          intro j hj nxt hnlen hnc hnv
          have hjlt : j.val < wcur.val.length := by omega
          have hw_bd : wcur.val.length ≤ 1024 := by
            rw [hwlen]; have : 2 ^ c.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
          let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
          have hnext2 := usize_range_next_lt j (alloc.vec.Vec.len wcur) (by change j.val < wcur.val.length; exact hjlt)
            (by change wcur.val.length ≤ 2 ^ 30; omega)
          have hgw := vec_index_ok wcur j hjlt
          have hgq := array_index_ok q c (by rw [array10_len]; omega)
          obtain ⟨hi_v, hhi_ok, chi_v, ahi_v⟩ := f_mul (wcur.val[j.val]'hjlt) (q.val[c.val]'(by rw [array10_len]; omega))
            (hwc j.val hjlt) (hq ⟨c.val, by omega⟩)
          obtain ⟨lo_v, hlo_ok, clo_v, alo_v⟩ := f_sub (wcur.val[j.val]'hjlt) hi_v (hwc j.val hjlt) chi_v
          obtain ⟨nxt1, hpush1, hn1_v⟩ := vec_push_ok nxt lo_v (by omega)
          obtain ⟨nxt2, hpush2, hn2_v⟩ := vec_push_ok nxt1 hi_v (by rw [hn1_v, List.length_append, List.length_singleton]; omega)
          have hn2_len : nxt2.val.length = 2 * j1.val := by
            rw [hn2_v, hn1_v, List.length_append, List.length_append]; simp [hnlen, j1]; omega
          have hprod_step : ∀ (bit : Bool),
              ∏ k : Fin (c.val + 1), (if (2 * j.val + if bit then 1 else 0).testBit (c.val - k.val)
                then qf ⟨k.val, by omega⟩ else 1 - qf ⟨k.val, by omega⟩) =
              absF (wcur.val[j.val]'hjlt) * (if bit then qf ⟨c.val, by omega⟩ else 1 - qf ⟨c.val, by omega⟩) := by
            intro bit
            rw [Fin.prod_univ_castSucc, hwv j.val hjlt]
            have hlast : (2 * j.val + if bit then 1 else 0).testBit (c.val - (Fin.last c.val).val) = bit := by
              simp only [Fin.val_last, Nat.sub_self]; cases bit <;> simp [Nat.testBit_zero]
            rw [hlast]; congr 1
            apply Finset.prod_congr rfl; intro k _
            have htb : (2 * j.val + if bit then 1 else 0).testBit (c.val - k.castSucc.val) = j.val.testBit (c.val - 1 - k.val) := by
              rw [show c.val - k.castSucc.val = (c.val - 1 - k.val) + 1 by simp; omega]
              cases bit <;> simp [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
            rw [htb]; rfl
          obtain ⟨nout, hrest2, hnol, hnoc, hnov⟩ := ih2 j1 (by change j.val + 1 + r2 = wcur.val.length; omega)
            nxt2 hn2_len
            (fun p hp => by
              have hsp : nxt2.val = nxt.val ++ [lo_v, hi_v] := by rw [hn2_v, hn1_v, List.append_assoc]; rfl
              have hp_bd : p < 2 * (j.val + 1) := by rw [hn2_len] at hp; exact hp
              by_cases hlt' : p < nxt.val.length
              · have : nxt2.val[p]'hp = nxt.val[p]'hlt' := by simp only [hsp]; exact List.getElem_append_left hlt'
                rw [this]; exact hnc p hlt'
              · by_cases h0 : p = nxt.val.length
                · have : nxt2.val[p]'hp = lo_v := by simp only [hsp, h0]; rw [List.getElem_append_right le_rfl]; simp
                  rw [this]; exact clo_v
                · have h1 : p = nxt.val.length + 1 := by omega
                  have : nxt2.val[p]'hp = hi_v := by simp only [hsp, h1]; rw [List.getElem_append_right (by omega)]; simp
                  rw [this]; exact chi_v)
            (fun p hp => by
              have hsp : nxt2.val = nxt.val ++ [lo_v, hi_v] := by rw [hn2_v, hn1_v, List.append_assoc]; rfl
              have hp_bd : p < 2 * (j.val + 1) := by rw [hn2_len] at hp; exact hp
              by_cases hlt' : p < nxt.val.length
              · have : nxt2.val[p]'hp = nxt.val[p]'hlt' := by simp only [hsp]; exact List.getElem_append_left hlt'
                rw [this]; exact hnv p hlt'
              · by_cases h0 : p = nxt.val.length
                · have : nxt2.val[p]'hp = lo_v := by simp only [hsp, h0]; rw [List.getElem_append_right le_rfl]; simp
                  rw [this, alo_v, ahi_v]
                  have hp_eq : p = 2 * j.val + if false then 1 else 0 := by simp; omega
                  rw [hp_eq, hprod_step false]; simp [qf]; ring
                · have h1 : p = nxt.val.length + 1 := by omega
                  have : nxt2.val[p]'hp = hi_v := by simp only [hsp, h1]; rw [List.getElem_append_right (by omega)]; simp
                  rw [this, ahi_v]
                  have hp_eq : p = 2 * j.val + if true then 1 else 0 := by simp; omega
                  rw [hp_eq, hprod_step true]; simp [qf])
          refine ⟨nout, ?_, hnol, hnoc, hnov⟩
          have hbody2 : f5w24_prover.carried_claims_f5_loop2_loop0.body q wcur c
              { start := j, «end» := alloc.vec.Vec.len wcur } nxt =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := alloc.vec.Vec.len wcur }, nxt2)) := by
            unfold f5w24_prover.carried_claims_f5_loop2_loop0.body
            rw [hnext2, prod_bind_ok]; dsimp only
            rw [hgw, bind_ok, hgq, bind_ok, hhi_ok, bind_ok, hlo_ok, bind_ok, hpush1, bind_ok, hpush2, bind_ok]
          unfold f5w24_prover.carried_claims_f5_loop2_loop0; rw [loop]; dsimp only
          rw [hbody2, bind_ok]; exact hrest2
      obtain ⟨wcur1, hw1_ok, hw1_len, hw1_c, hw1_v⟩ := hinner2 wcur.val.length 0#usize (by simp)
        (alloc.vec.Vec.with_capacity Quintic (Usize.wrapping_mul 2#usize (alloc.vec.Vec.len wcur)))
        (by simp [alloc.vec.Vec.with_capacity]) (fun p hp => by simp [alloc.vec.Vec.with_capacity] at hp)
        (fun p hp => by simp [alloc.vec.Vec.with_capacity] at hp)
      obtain ⟨wout, hrest, hwl, hwc_o, hwv_o⟩ := ih c1 (by change c.val + 1 + rem = plen.val; omega) wcur1
        (by rw [hw1_len, hwlen]; change 2 * 2 ^ c.val = 2 ^ (c.val + 1); ring) hw1_c (fun p hp => by
          rw [hw1_v p hp]; apply Finset.prod_congr rfl; intro k _
          have hc1 : c1.val - 1 - k.val = c.val - k.val := by change c.val + 1 - 1 - k.val = c.val - k.val; omega
          simp only [hc1])
      refine ⟨wout, ?_, hwl, hwc_o, hwv_o⟩
      have hbody : f5w24_prover.carried_claims_f5_loop2.body q { start := c, «end» := plen } wcur =
          Result.ok (ControlFlow.cont ({ start := c1, «end» := plen }, wcur1)) := by
        unfold f5w24_prover.carried_claims_f5_loop2.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [bind_lift, hw1_ok, bind_ok]
      unfold f5w24_prover.carried_claims_f5_loop2; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  let cap := Usize.wrapping_shl 1#usize (UScalar.cast .U32 plen)
  obtain ⟨w1, hw1_push, hw1_v⟩ := vec_push_ok (alloc.vec.Vec.with_capacity Quintic cap) Quintic.ONE
    (by simp [alloc.vec.Vec.with_capacity])
  obtain ⟨w2, hw2_ok, hw2_len, hw2_c, hw2_v⟩ := hloop2 plen.val 0#usize (by simp) w1
    (by rw [hw1_v]; simp [alloc.vec.Vec.with_capacity])
    (fun p hp => by simp only [hw1_v, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hp ⊢
                    have hp0 : p = 0 := by simp at hp; omega
                    subst hp0; exact quintic_one_canon)
    (fun p hp => by simp only [hw1_v, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hp ⊢
                    have hp0 : p = 0 := by simp at hp; omega
                    subst hp0; simp [quintic_one_abs])
  -- Loop 3: dot product over p < 2^plen for each lane < 30
  have hloop3_in : ∀ (lane : Usize) (hl : lane.val < 30),
      ∃ sum : Quintic,
        f5w24_prover.carried_claims_f5_loop3_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len w2 }
          cols tr suf w2 lane Quintic.ZERO = Result.ok (cols, sum) ∧
        CanonF sum ∧ absF sum = mleEval (colsEval cols ⟨lane.val, hl⟩) qf := by
    intro lane hl
    have hinner3 : ∀ (rem : ℕ) (p : Usize) (_ : p.val + rem = w2.val.length) (acc : Quintic) (hacc : CanonF acc),
        ∃ sum : Quintic,
          f5w24_prover.carried_claims_f5_loop3_loop0 { start := p, «end» := alloc.vec.Vec.len w2 }
            cols tr suf w2 lane acc = Result.ok (cols, sum) ∧
          CanonF sum ∧
          absF sum = absF acc + ∑ d ∈ Finset.range rem,
            if hlt : p.val + d < w2.val.length then
              absF (w2.val[p.val + d]'hlt) *
                colsEval cols ⟨lane.val, hl⟩ ⟨(p.val + d) * 2 ^ tr.val + suf.val, by
                  have h1 : (p.val + d) < 2 ^ plen.val := by omega
                  have h2 : 2 ^ plen.val * 2 ^ tr.val = 1024 := by rw [← pow_add, show plen.val + tr.val = 10 by omega]; decide
                  have h3 : (p.val + d + 1) * 2 ^ tr.val ≤ 2 ^ plen.val * 2 ^ tr.val := Nat.mul_le_mul_right _ (by omega)
                  linarith⟩
            else 0 := by
      intro rem; induction rem with
      | zero =>
        intro p hp acc hacc
        have hpe : p = alloc.vec.Vec.len w2 := UScalar.val_eq_imp _ _ (by change p.val = w2.val.length; omega)
        refine ⟨acc, ?_, hacc, by simp⟩
        rw [hpe]; unfold f5w24_prover.carried_claims_f5_loop3_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.carried_claims_f5_loop3_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
      | succ rem ih3 =>
        intro p hp acc hacc
        have hplt : p.val < w2.val.length := by omega
        have hw2_bd : w2.val.length ≤ 1024 := by
          rw [hw2_len]; have : 2 ^ plen.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
        let p1 : Usize := UScalar.ofNatCore (p.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext3 := usize_range_next_lt p (alloc.vec.Vec.len w2) (by change p.val < w2.val.length; exact hplt)
          (by change w2.val.length ≤ 2 ^ 30; omega)
        let tr32 := UScalar.cast .U32 tr
        have htr32 : tr32.val = tr.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change tr.val < 2 ^ 32; omega)
        let row := Usize.wrapping_shl p tr32 ||| suf
        have hrow_v : row.val = p.val * 2 ^ tr.val + suf.val := by
          have hpow10 : 2 ^ plen.val * 2 ^ tr.val = 1024 := by rw [← pow_add, show plen.val + tr.val = 10 by omega]; decide
          have hmul_lt : p.val * 2 ^ tr.val < 1024 := by
            have : p.val < 2 ^ plen.val := by omega
            have hle : (p.val + 1) * 2 ^ tr.val ≤ 2 ^ plen.val * 2 ^ tr.val := Nat.mul_le_mul_right _ (by omega)
            have : 0 < 2 ^ tr.val := Nat.pos_of_ne_zero (by positivity)
            nlinarith
          have hshl : (Usize.wrapping_shl p tr32).val = p.val * 2 ^ tr.val := by
            have htr_lt_bits : tr32.val < UScalarTy.Usize.numBits := by
              rw [htr32]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
            have hlt_sys : p.bv.toNat * 2 ^ tr.val < 2 ^ System.Platform.numBits :=
              usize_lt_pow_big (p.val * 2 ^ tr.val) (by omega)
            change (p.bv <<< (tr32.val % UScalarTy.Usize.numBits)).toNat = p.val * 2 ^ tr.val
            rw [Nat.mod_eq_of_lt htr_lt_bits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, htr32,
                Nat.mod_eq_of_lt hlt_sys]; rfl
          have hor : (p.val * 2 ^ tr.val) ||| suf.val = p.val * 2 ^ tr.val + suf.val := by
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_or]
            by_cases hb : b < tr.val
            · have h1 : (p.val * 2 ^ tr.val).testBit b = false := by
                rw [mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ tr.val ≤ b by omega]
              have h2 : (p.val * 2 ^ tr.val + suf.val).testBit b = suf.val.testBit b := by
                rw [mul_comm, Nat.testBit_two_pow_mul_add _ hsuf_lt]; simp [hb]
              rw [h1, h2, Bool.false_or]
            · have h1 : suf.val.testBit b = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hsuf_lt (Nat.pow_le_pow_right (by decide) (by omega)))
              have h2 : (p.val * 2 ^ tr.val + suf.val).testBit b = (p.val * 2 ^ tr.val).testBit b := by
                rw [mul_comm, Nat.testBit_two_pow_mul_add _ hsuf_lt, Nat.testBit_two_pow_mul]
                simp [show ¬ b < tr.val by omega, show tr.val ≤ b by omega]
              rw [h1, h2, Bool.or_false]
          unfold row; rw [UScalar.val_or, hshl, hor]
        have hrow_lt : row.val < 1024 := by
          rw [hrow_v]; have : p.val < 2 ^ plen.val := by omega
          have h2 : 2 ^ plen.val * 2 ^ tr.val = 1024 := by rw [← pow_add, show plen.val + tr.val = 10 by omega]; decide
          have h3 : (p.val + 1) * 2 ^ tr.val ≤ 2 ^ plen.val * 2 ^ tr.val := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have hgw := vec_index_ok w2 p hplt
        have hstep_v : ∃ v : Quintic,
            (if lane < 27#usize then
              do let q' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) w2 p
                 let a ← Array.index_usize cols.base lane
                 let m ← Array.index_usize a row
                 let v1 ← Quintic.mul_m31 q' m
                 Result.ok (cols, v1)
             else
              do let q' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) w2 p
                 let q1 ← f5w24_prover.ColumnsRef.get cols lane row
                 let v1 ← Quintic.mul q' q1
                 Result.ok (cols, v1)) = Result.ok (cols, v) ∧
            CanonF v ∧ absF v = absF (w2.val[p.val]'hplt) * colsEval cols ⟨lane.val, hl⟩ ⟨row.val, hrow_lt⟩ := by
          by_cases h27 : lane.val < 27
          · rw [ite_eq_left (show lane < 27#usize from h27)]
            have hga := array_index_ok cols.base lane (by rw [cols.base.property]; exact h27)
            have hgm := array_index_ok (cols.base.val[lane.val]'(by rw [cols.base.property]; exact h27)) row (by rw [array1024_len]; exact hrow_lt)
            obtain ⟨v1, hv1, cv1, av1⟩ := f_mul_m31 (w2.val[p.val]'hplt) _ (hw2_c p.val hplt) (hc.1 ⟨lane.val, h27⟩ ⟨row.val, hrow_lt⟩)
            refine ⟨v1, by rw [hgw, bind_ok, hga, bind_ok, hgm, bind_ok, hv1, bind_ok], cv1, ?_⟩
            rw [av1]; unfold colsEval; rw [dite_eq_left h27]
          · rw [ite_eq_right (show ¬ lane < 27#usize from h27)]
            obtain ⟨q1, hq1, cq1, aq1⟩ := columns_ref_get_refines cols hc lane row hl hrow_lt
            obtain ⟨v1, hv1, cv1, av1⟩ := f_mul (w2.val[p.val]'hplt) q1 (hw2_c p.val hplt) cq1
            exact ⟨v1, by rw [hgw, bind_ok, hq1, bind_ok, hv1, bind_ok], cv1, by rw [av1, aq1]⟩
        obtain ⟨v, hv_ok, cv, av⟩ := hstep_v
        obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := f_add acc v hacc cv
        obtain ⟨sum, hrest3, csum, asum⟩ := ih3 p1 (by change p.val + 1 + rem = w2.val.length; omega) acc1 cacc1
        refine ⟨sum, ?_, csum, ?_⟩
        · have hbody3 : f5w24_prover.carried_claims_f5_loop3_loop0.body tr suf w2 lane
              { start := p, «end» := alloc.vec.Vec.len w2 } cols acc =
              Result.ok (ControlFlow.cont ({ start := p1, «end» := alloc.vec.Vec.len w2 }, cols, acc1)) := by
            unfold f5w24_prover.carried_claims_f5_loop3_loop0.body
            rw [hnext3, prod_bind_ok]; dsimp only
            rw [bind_lift, bind_lift, bind_lift]; dsimp only [row, tr32] at hv_ok
            rw [hv_ok, prod_bind_ok, hacc1, bind_ok]
          unfold f5w24_prover.carried_claims_f5_loop3_loop0; rw [loop]; dsimp only
          rw [hbody3, bind_ok]; exact hrest3
        · rw [asum, aacc1, av, Finset.sum_range_succ', dite_eq_left (by omega : p.val + 0 < w2.val.length)]
          have h0 : colsEval cols ⟨lane.val, hl⟩ ⟨row.val, hrow_lt⟩ =
              colsEval cols ⟨lane.val, hl⟩ ⟨(p.val + 0) * 2 ^ tr.val + suf.val, by rw [Nat.add_zero, ← hrow_v]; exact hrow_lt⟩ := by
            congr 1; apply Fin.ext; simp [hrow_v]
          rw [h0]
          have hsum_eq : ∑ d ∈ Finset.range rem,
                (if hlt : p1.val + d < w2.val.length then
                  absF (w2.val[p1.val + d]'hlt) *
                    colsEval cols ⟨lane.val, hl⟩ ⟨(p1.val + d) * 2 ^ tr.val + suf.val, by
                      have h1 : p1.val + d < 2 ^ plen.val := by omega
                      have h2 : 2 ^ plen.val * 2 ^ tr.val = 1024 := by rw [← pow_add, show plen.val + tr.val = 10 by omega]; decide
                      have h3 : (p1.val + d + 1) * 2 ^ tr.val ≤ 2 ^ plen.val * 2 ^ tr.val := Nat.mul_le_mul_right _ (by omega)
                      linarith⟩ else 0) =
              ∑ d ∈ Finset.range rem,
                (if hlt : p.val + (d + 1) < w2.val.length then
                  absF (w2.val[p.val + (d + 1)]'hlt) *
                    colsEval cols ⟨lane.val, hl⟩ ⟨(p.val + (d + 1)) * 2 ^ tr.val + suf.val, by
                      have h1 : p.val + (d + 1) < 2 ^ plen.val := by omega
                      have h2 : 2 ^ plen.val * 2 ^ tr.val = 1024 := by rw [← pow_add, show plen.val + tr.val = 10 by omega]; decide
                      have h3 : (p.val + (d + 1) + 1) * 2 ^ tr.val ≤ 2 ^ plen.val * 2 ^ tr.val := Nat.mul_le_mul_right _ (by omega)
                      linarith⟩ else 0) := by
            apply Finset.sum_congr rfl; intro d _
            have : p1.val + d = p.val + (d + 1) := by change p.val + 1 + d = p.val + (d + 1); omega
            simp only [this]
          rw [hsum_eq]; simp only [Nat.add_zero]; ring
    obtain ⟨sum, hok, csum, asum⟩ := hinner3 w2.val.length 0#usize (by simp) Quintic.ZERO quintic_zero_canon
    refine ⟨sum, hok, csum, ?_⟩
    rw [asum, quintic_zero_abs, zero_add, mleEval]
    -- Bijection between p ∈ Finset.range (2^plen) and r ∈ Fin 1024 with r % 2^tr = suf
    have h10k : 10 - plen.val = tr.val := by omega
    have hsplit_mle : ∑ r : Fin 1024, mleWeight qf r.val * colsEval cols ⟨lane.val, hl⟩ r =
        ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => r.val % 2 ^ tr.val = suf.val),
          (∏ k : Fin plen.val, if (r.val / 2 ^ tr.val).testBit (plen.val - 1 - k.val)
            then qf ⟨k.val, by omega⟩ else 1 - qf ⟨k.val, by omega⟩) * colsEval cols ⟨lane.val, hl⟩ r := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin 1024 => r.val % 2 ^ tr.val = suf.val)]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => ¬ r.val % 2 ^ tr.val = suf.val),
          mleWeight qf r.val * colsEval cols ⟨lane.val, hl⟩ r = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        rw [mleWeight_bool_eq qf plen.val (by omega) suf.val (by rw [h10k]; exact hsuf_lt) hsuf_b r]
        rw [h10k, ite_eq_right (by simp at hr; exact hr), zero_mul]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro r hr
      rw [mleWeight_bool_eq qf plen.val (by omega) suf.val (by rw [h10k]; exact hsuf_lt) hsuf_b r]
      rw [h10k, ite_eq_left (by simp at hr; exact hr)]
    rw [hsplit_mle]
    refine Finset.sum_bij (fun p hp => (⟨p * 2 ^ tr.val + suf.val, by
        have h1 : p < 2 ^ plen.val := by simp [hw2_len] at hp; exact hp
        have h2 : 2 ^ plen.val * 2 ^ tr.val = 1024 := by rw [← pow_add, show plen.val + tr.val = 10 by omega]; decide
        have h3 : (p + 1) * 2 ^ tr.val ≤ 2 ^ plen.val * 2 ^ tr.val := Nat.mul_le_mul_right _ (by omega)
        nlinarith⟩ : Fin 1024))
      (fun p _ => by simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsuf_lt])
      (fun p1 _ p2 _ heq => by
        have hv : p1 * 2 ^ tr.val + suf.val = p2 * 2 ^ tr.val + suf.val := congrArg Fin.val heq
        have hpos : 0 < 2 ^ tr.val := by positivity
        exact Nat.eq_of_mul_eq_mul_right hpos (by omega))
      (fun r hr => by
        have hmod : r.val % 2 ^ tr.val = suf.val := (Finset.mem_filter.mp hr).2
        have hdiv_lt : r.val / 2 ^ tr.val < 2 ^ plen.val := by
          have h2 : 2 ^ plen.val * 2 ^ tr.val = 1024 := by rw [← pow_add, show plen.val + tr.val = 10 by omega]; decide
          exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [h2]; exact r.isLt)
        refine ⟨r.val / 2 ^ tr.val, by rw [Finset.mem_range, hw2_len]; exact hdiv_lt, ?_⟩
        apply Fin.ext; change r.val / 2 ^ tr.val * 2 ^ tr.val + suf.val = r.val
        rw [← hmod, mul_comm]; exact Nat.div_add_mod r.val (2 ^ tr.val))
      (fun p hp => by
        have hp_lt : p < w2.val.length := Finset.mem_range.mp hp
        have hdiv : (p * 2 ^ tr.val + suf.val) / 2 ^ tr.val = p := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hsuf_lt, zero_add]
        simp only [Nat.zero_add, UScalar.ofNatCore_val_eq, dite_eq_left hp_lt, hw2_v p hp_lt, hdiv])
  -- Loop 3 outer: l = 0..29
  have hloop3 : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 30) (cur : Array Quintic 30#usize)
      (hcur_c : ∀ k : Fin 30, CanonF (cur.val[k.val]'(by rw [array30_len]; exact k.isLt)))
      (hcur_v : ∀ k : Fin 30, k.val < l.val →
        absF (cur.val[k.val]'(by rw [array30_len]; exact k.isLt)) = mleEval (colsEval cols k) qf),
      ∃ out : Array Quintic 30#usize,
        f5w24_prover.carried_claims_f5_loop3 { start := l, «end» := COLS } cols tr suf w2 cur = Result.ok out ∧
        (∀ k : Fin 30, CanonF (out.val[k.val]'(by rw [array30_len]; exact k.isLt))) ∧
        ∀ k : Fin 30, absF (out.val[k.val]'(by rw [array30_len]; exact k.isLt)) = mleEval (colsEval cols k) qf := by
    intro rem; induction rem with
    | zero =>
      intro l hl cur hcur_c hcur_v
      have hle : l = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change l.val = 30; omega)
      subst hle
      refine ⟨cur, ?_, hcur_c, fun k => hcur_v k (by rw [COLS]; exact k.isLt)⟩
      unfold f5w24_prover.carried_claims_f5_loop3; rw [loop]; dsimp only
      unfold f5w24_prover.carried_claims_f5_loop3.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro l hl cur hcur_c hcur_v
      have hllt : l.val < 30 := by omega
      let l1 : Usize := UScalar.ofNatCore (l.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt l COLS (by rw [COLS]; exact hllt) (by rw [COLS]; decide)
      obtain ⟨sum, hsum_ok, csum, asum⟩ := hloop3_in l hllt
      obtain ⟨cur1, hup, hcur1_v⟩ := array_update_ok cur l sum (by rw [array30_len]; exact hllt)
      have hcur1_at : ∀ (k : ℕ) (hk : k < 30),
          cur1.val[k]'(by rw [array30_len]; exact hk) = if k = l.val then sum else cur.val[k]'(by rw [array30_len]; exact hk) := by
        intro k hk; by_cases hkl : k = l.val
        · subst hkl; simp [hcur1_v]
        · rw [ite_eq_right hkl]; simp only [hcur1_v]; exact List.getElem_set_ne (Ne.symm hkl) _
      obtain ⟨out, hrest, cout, vout⟩ := ih l1 (by change l.val + 1 + rem = 30; omega) cur1
        (fun k => by rw [hcur1_at k.val k.isLt]; split_ifs <;> [exact csum; exact hcur_c k])
        (fun k hk => by
          rw [hcur1_at k.val k.isLt]
          by_cases hkl : k.val = l.val
          · rw [ite_eq_left hkl, asum]; have hke : k = ⟨l.val, hllt⟩ := Fin.ext hkl; rw [hke]
          · rw [ite_eq_right hkl]; exact hcur_v k (by change k.val < l.val + 1 at hk; omega))
      refine ⟨out, ?_, cout, vout⟩
      have hbody : f5w24_prover.carried_claims_f5_loop3.body tr suf w2 { start := l, «end» := COLS } cols cur =
          Result.ok (ControlFlow.cont ({ start := l1, «end» := COLS }, cols, cur1)) := by
        unfold f5w24_prover.carried_claims_f5_loop3.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hsum_ok, prod_bind_ok, hup, bind_ok]
      unfold f5w24_prover.carried_claims_f5_loop3; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have hrep30_val : (Array.repeat 30#usize Quintic.ZERO).val = List.replicate 30 Quintic.ZERO := rfl
  obtain ⟨out, hout, cout, vout⟩ := hloop3 30 0#usize (by decide) (Array.repeat 30#usize Quintic.ZERO)
    (fun k => by simp only [hrep30_val, List.getElem_replicate]; exact quintic_zero_canon) (fun k hk => by simp at hk)
  refine ⟨out, ?_, cout, vout⟩
  unfold f5w24_prover.carried_claims_f5
  rw [htr_ok, bind_ok, bind_lift]; dsimp only [plen] at hsuf_ok hw2_ok cap
  rw [hsuf_ok, bind_ok, bind_lift, bind_lift]; dsimp only [cap] at hw1_push; dsimp only
  rw [hw1_push, bind_ok, hw2_ok, bind_ok]; exact hout

/-- **Headline `point_claims_f5` refinement**: evaluates all 30 columns' MLE at
`(alpha, succPointF alpha, xor12PointF alpha)`. -/
theorem point_claims_f5_refines (cols : f5w24_prover.ColumnsRef) (hc : ColumnsRefCanon cols)
    (alpha : Array Quintic 10#usize)
    (ha : ∀ i : Fin 10, CanonF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))) :
    let af : Fin 10 → F := fun i => absF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))
    ∃ out : Array (Array Quintic 30#usize) 3#usize,
      f5w24_prover.point_claims_f5 cols alpha = Result.ok out ∧
      (∀ (p : Fin 3) (l : Fin 30),
        CanonF ((out.val[p.val]'(by rw [out.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt))) ∧
      ∀ (p : Fin 3) (l : Fin 30),
        absF ((out.val[p.val]'(by rw [out.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt)) =
          mleEval (colsEval cols l)
            (if p.val = 0 then af else if p.val = 1 then succPointF af else xor12PointF af) := by
  dsimp only
  let af : Fin 10 → F := fun i => absF (alpha.val[i.val]'(by rw [array10_len]; exact i.isLt))
  obtain ⟨sp, hsp_ok, csp, asp⟩ := successor_point_f_refines alpha ha
  obtain ⟨xp, hxp_ok, cxp, axp⟩ := xor12_point_f_refines alpha ha
  obtain ⟨c0, hc0_ok, cc0, vc0⟩ := carried_claims_f5_refines cols hc alpha ha
  obtain ⟨c1, hc1_ok, cc1, vc1⟩ := carried_claims_f5_refines cols hc sp csp
  obtain ⟨c2, hc2_ok, cc2, vc2⟩ := carried_claims_f5_refines cols hc xp cxp
  refine ⟨Array.make 3#usize [c0, c1, c2], ?_, ?_, ?_⟩
  · unfold f5w24_prover.point_claims_f5
    rw [hsp_ok, bind_ok, hxp_ok, bind_ok]
    have h0 : Array.index_usize (Array.make 3#usize [alpha, sp, xp]) 0#usize = Result.ok alpha := rfl
    have h1 : Array.index_usize (Array.make 3#usize [alpha, sp, xp]) 1#usize = Result.ok sp := rfl
    have h2 : Array.index_usize (Array.make 3#usize [alpha, sp, xp]) 2#usize = Result.ok xp := rfl
    rw [h0, bind_ok, hc0_ok, bind_ok, h1, bind_ok, hc1_ok, bind_ok, h2, bind_ok, hc2_ok, bind_ok]
  · intro p l; fin_cases p
    · exact cc0 l
    · exact cc1 l
    · exact cc2 l
  · intro p l; fin_cases p
    · simp only [Array.make_val, List.getElem_cons_zero, ↓reduceIte]; exact vc0 l
    · have hfn : (fun i => absF (sp.val[i.val]'(by rw [array10_len]; exact i.isLt))) = succPointF af := funext asp
      simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, one_ne_zero, ↓reduceIte]
      rw [← hfn]; exact vc1 l
    · have hfn : (fun i => absF (xp.val[i.val]'(by rw [array10_len]; exact i.isLt))) = xor12PointF af := funext axp
      simp only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [← hfn]; exact vc2 l

/-! ### 6. `TerminalF5W24Spec` and `prove_sumcheck_f5` refinement -/

/-- Exact specification of `aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24` on canonical
3×30 claims, point `pt`, and 17 `wide` challenges, matching `Payment.terminalAt` (discharged on
the verifier side in `docs/v2-128/refine/TerminalRefine.lean`). -/
def TerminalF5W24Spec (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F) : Prop :=
  ∀ (claims : Array (Array Quintic 30#usize) 3#usize)
    (pt : Array Quintic 10#usize) (wide : Array Quintic 17#usize),
    (∀ (p : Fin 3) (l : Fin 30),
      CanonF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt))) →
    (∀ i : Fin 10, CanonF (pt.val[i.val]'(by rw [array10_len]; exact i.isLt))) →
    (∀ j : Fin 17, CanonF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt))) →
    ∃ out : Quintic,
      aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims pt wide =
        Result.ok (core.result.Result.Ok out) ∧
      CanonF out ∧
      absF out = termFn
        (fun p l => absF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by rw [array30_len]; exact l.isLt)))
        (fun i => absF (pt.val[i.val]'(by rw [array10_len]; exact i.isLt)))
        (fun j => absF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt)))

/-- Sumcheck integrand at `x : Fin 10 → F`: `maskEval d x + wide[11] * termFn (mle cols at (x, succ x, xor12 x)) x wide`. -/
def sumcheckIntegrand (cols : f5w24_prover.ColumnsRef) (d : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wide : Fin 17 → F) (x : Fin 10 → F) : F :=
  maskEval d x + wide 11 * termFn
    (fun p l => mleEval (colsEval cols l)
      (if p.val = 0 then x else if p.val = 1 then succPointF x else xor12PointF x))
    x wide

/-- Round-`r` univariate sumcheck polynomial evaluated at `t : F`, given prefix `pref : Fin r → F`. -/
def sumcheckRoundEval (cols : f5w24_prover.ColumnsRef) (d : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wide : Fin 17 → F) (r : ℕ) (_ : r < 10) (pref : Fin r → F) (t : F) : F :=
  ∑ a ∈ Finset.range (2 ^ (9 - r)),
    sumcheckIntegrand cols d termFn wide (fun c : Fin 10 =>
      if h1 : c.val < r then pref ⟨c.val, h1⟩
      else if c.val = r then t
      else if a.testBit (9 - c.val) then 1 else 0)

/-- Degree-27 low-degree hypothesis for the sumcheck integrand in each variable `r < 10`:
the univariate function `sumcheckRoundEval ... r pref` agrees with its degree-27 Lagrange
interpolant on `{0, ..., 27}` at every `x : F`. (True for `Payment.terminalAt` because the
constraints have degree `≤ 27` in every multilinear coordinate.) -/
def SumcheckDeg27 (cols : f5w24_prover.ColumnsRef) (d : Fin 1024 → F)
    (termFn : (Fin 3 → Fin 30 → F) → (Fin 10 → F) → (Fin 17 → F) → F)
    (wide : Fin 17 → F) : Prop :=
  ∀ (r : ℕ) (hr : r < 10) (pref : Fin r → F) (c : Fin 28 → F),
    (∀ t : Fin 28, evalPoly28 c (t.val : F) = sumcheckRoundEval cols d termFn wide r hr pref (t.val : F)) →
    ∀ x : F, evalPoly28 c x = sumcheckRoundEval cols d termFn wide r hr pref x

/-- Pure transcript transition for one sumcheck round `r < 10` (row `17 + r`):
absorbs the 540-byte encoded record (`poly[0], poly[2..27]`), draws challenge `x_r`,
and advances the transcript state. -/
def sumcheckRoundRecord (poly : Fin 28 → Quintic) : Bytes :=
  [18] ++ le32 540 ++ quinticBytes (poly 0) ++
    (List.ofFn (fun k : Fin 26 => quinticBytes (poly ⟨k.val + 2, by omega⟩))).flatten

/-- `FoldedF5` invariant at round `r ≤ 10` with fixed prefix `pref : Fin r → F`. -/
def FoldedF5Inv (cols : f5w24_prover.ColumnsRef) (r : ℕ) (hr : r ≤ 10) (pref : Fin r → F)
    (t : f5w24_prover.FoldedF5) : Prop :=
  t.size.val = 2 ^ (10 - r) ∧
  t.plain.val.length = 30 * 2 ^ (10 - r) ∧
  (∀ idx (hidx : idx < t.plain.val.length), CanonF (t.plain.val[idx]'hidx)) ∧
  (∀ (l : Fin 30) (a : ℕ) (_ : a < 2 ^ (10 - r)) (hlt : l.val * 2 ^ (10 - r) + a < t.plain.val.length),
    absF (t.plain.val[l.val * 2 ^ (10 - r) + a]'hlt) =
      mlePartial (colsEval cols l) r hr pref a) ∧
  (if r ≤ 6 then t.absorbed = none
   else ∃ absV : alloc.vec.Vec Quintic, t.absorbed = some absV ∧
     absV.val.length = 30 * 2 ^ (10 - r) ∧
     (∀ idx (hidx : idx < absV.val.length), CanonF (absV.val[idx]'hidx)) ∧
     ∀ (l : Fin 30) (a : ℕ) (_ : a < 2 ^ (10 - r)) (hlt : l.val * 2 ^ (10 - r) + a < absV.val.length),
       absF (absV.val[l.val * 2 ^ (10 - r) + a]'hlt) =
         mlePartial (colsEval cols l) r hr
           (fun c : Fin r => if c.val = 6 ∨ c.val = 7 then 1 - pref c else pref c) a)

private theorem mlePartial_linear (f : Fin 1024 → F) (r : ℕ) (hr : r < 10)
    (pref : Fin r → F) (x : F) (a : ℕ) (ha : a < 2 ^ (9 - r)) :
    mlePartial f (r + 1) (by omega)
      (fun c : Fin (r + 1) => if hc : c.val < r then pref ⟨c.val, hc⟩ else x) a =
    mlePartial f r (by omega) pref a +
      x * (mlePartial f r (by omega) pref (a + 2 ^ (9 - r)) - mlePartial f r (by omega) pref a) := by
  unfold mlePartial mleEval
  have hterm : ∀ row : Fin 1024,
      mleWeight (fun c : Fin 10 =>
        if hc : c.val < r + 1 then (if h1 : c.val < r then pref ⟨c.val, h1⟩ else x)
        else if a.testBit (9 - c.val) then 1 else 0) row.val =
      (1 - x) * mleWeight (fun c : Fin 10 =>
        if hc : c.val < r then pref ⟨c.val, hc⟩
        else if a.testBit (9 - c.val) then 1 else 0) row.val +
      x * mleWeight (fun c : Fin 10 =>
        if hc : c.val < r then pref ⟨c.val, hc⟩
        else if (a + 2 ^ (9 - r)).testBit (9 - c.val) then 1 else 0) row.val := by
    intro row
    let c_r : Fin 10 := ⟨r, hr⟩
    have hsplit : ∀ (q : Fin 10 → F),
        mleWeight q row.val =
          (if row.val.testBit (9 - r) then q c_r else 1 - q c_r) *
          ∏ c ∈ Finset.univ.erase c_r, if row.val.testBit (9 - c.val) then q c else 1 - q c := by
      intro q; unfold mleWeight; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ c_r)).symm
    rw [hsplit, hsplit, hsplit]
    have hbit_a : a.testBit (9 - r) = false := Nat.testBit_lt_two_pow ha
    have hbit_a1 : (a + 2 ^ (9 - r)).testBit (9 - r) = true := by
      rw [add_comm, show 2 ^ (9 - r) + a = 2 ^ (9 - r) * 1 + a by ring,
          Nat.testBit_two_pow_mul_add 1 ha]; simp
    have hrest_eq : ∀ (a' : ℕ), (∀ c : Fin 10, r < c.val → a'.testBit (9 - c.val) = a.testBit (9 - c.val)) →
        ∏ c ∈ Finset.univ.erase c_r,
          (if row.val.testBit (9 - c.val) then
            (if hc : c.val < r then pref ⟨c.val, hc⟩ else if a'.testBit (9 - c.val) then 1 else 0)
           else 1 - (if hc : c.val < r then pref ⟨c.val, hc⟩ else if a'.testBit (9 - c.val) then 1 else 0)) =
        ∏ c ∈ Finset.univ.erase c_r,
          (if row.val.testBit (9 - c.val) then
            (if hc : c.val < r + 1 then (if h1 : c.val < r then pref ⟨c.val, h1⟩ else x)
             else if a.testBit (9 - c.val) then 1 else 0)
           else 1 - (if hc : c.val < r + 1 then (if h1 : c.val < r then pref ⟨c.val, h1⟩ else x)
             else if a.testBit (9 - c.val) then 1 else 0)) := by
      intro a' ha'; apply Finset.prod_congr rfl; intro c hc
      have hne : c.val ≠ r := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
      by_cases hlt : c.val < r
      · simp [hlt, show c.val < r + 1 by omega]
      · have hgt : r < c.val := by omega
        simp [hlt, show ¬ c.val < r + 1 by omega, ha' c hgt]
    have h1 := hrest_eq a (fun _ _ => rfl)
    have h2 := hrest_eq (a + 2 ^ (9 - r)) (fun c hgt => by
      rw [add_comm, show 2 ^ (9 - r) + a = 2 ^ (9 - r) * 1 + a by ring,
          Nat.testBit_two_pow_mul_add 1 ha]; simp [show 9 - c.val < 9 - r by omega])
    rw [h1, h2]
    simp only [c_r, lt_self_iff_false, ↓reduceDIte, show r < r + 1 by omega, hbit_a, hbit_a1,
      Bool.false_eq_true, ↓reduceIte]
    cases row.val.testBit (9 - r) <;> simp
  simp_rw [hterm, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ (q : Fin 10 → F), ∑ row : Fin 1024, (1 - x) * mleWeight q row.val * f row =
      (1 - x) * ∑ row : Fin 1024, mleWeight q row.val * f row := by
    intro q; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro row _; ring
  have h2 : ∀ (q : Fin 10 → F), ∑ row : Fin 1024, x * mleWeight q row.val * f row =
      x * ∑ row : Fin 1024, mleWeight q row.val * f row := by
    intro q; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro row _; ring
  rw [h1, h2]; ring

/-- Refinement of `FoldedF5.new` to `FoldedF5Inv cols 0`. -/
theorem folded_f5_new_refines (cols : f5w24_prover.ColumnsRef) (hc : ColumnsRefCanon cols) :
    ∃ t : f5w24_prover.FoldedF5,
      f5w24_prover.FoldedF5.new cols = Result.ok t ∧
      FoldedF5Inv cols 0 (by decide) Fin.elim0 t := by
  have hinner : ∀ (l : Usize) (hl : l.val < 30) (rem : ℕ) (r : Usize) (_ : r.val + rem = 1024)
      (acc : alloc.vec.Vec Quintic) (halen : acc.val.length = l.val * 1024 + r.val)
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ (li : Fin 30) (a : ℕ) (ha : a < 1024) (hlt : li.val * 1024 + a < acc.val.length),
        absF (acc.val[li.val * 1024 + a]'hlt) = colsEval cols li ⟨a, ha⟩),
      ∃ out : alloc.vec.Vec Quintic,
        f5w24_prover.FoldedF5.new_loop0_loop0 { start := r, «end» := 1024#usize } cols acc l = Result.ok out ∧
        out.val.length = (l.val + 1) * 1024 ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ (li : Fin 30) (a : ℕ) (ha : a < 1024) (hlt : li.val * 1024 + a < out.val.length),
          absF (out.val[li.val * 1024 + a]'hlt) = colsEval cols li ⟨a, ha⟩ := by
    intro l hl rem; induction rem with
    | zero =>
      intro r hr acc halen hac hav
      have hre : r = 1024#usize := UScalar.val_eq_imp _ _ (by change r.val = 1024; omega)
      subst hre
      refine ⟨acc, ?_, by change acc.val.length = l.val * 1024 + 1024 at halen; omega, hac, hav⟩
      unfold f5w24_prover.FoldedF5.new_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.FoldedF5.new_loop0_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro r hr acc halen hac hav
      have hrlt : r.val < 1024 := by omega
      let r1 : Usize := UScalar.ofNatCore (r.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt r 1024#usize (by change r.val < 1024; exact hrlt) (by decide)
      obtain ⟨q, hq, cq, aq⟩ := columns_ref_get_refines cols hc l r hl hrlt
      obtain ⟨acc1, hpush, hacc1_v⟩ := vec_push_ok acc q (by omega)
      have hacc1_len : acc1.val.length = l.val * 1024 + r1.val := by
        rw [hacc1_v, List.length_append, List.length_singleton]; change acc.val.length + 1 = l.val * 1024 + (r.val + 1); omega
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih r1 (by change r.val + 1 + rem = 1024; omega) acc1 hacc1_len
        (fun idx hidx => by
          by_cases hlt' : idx < acc.val.length
          · have : acc1.val[idx]'hidx = acc.val[idx]'hlt' := by simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hac idx hlt'
          · have heq : idx = acc.val.length := by rw [hacc1_len] at hidx; change idx < l.val * 1024 + (r.val + 1) at hidx; omega
            have : acc1.val[idx]'hidx = q := by simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this]; exact cq)
        (fun li a ha hlt1 => by
          by_cases hlt' : li.val * 1024 + a < acc.val.length
          · have : acc1.val[li.val * 1024 + a]'hlt1 = acc.val[li.val * 1024 + a]'hlt' := by
              simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hav li a ha hlt'
          · have heq : li.val * 1024 + a = acc.val.length := by
              rw [hacc1_len] at hlt1; change li.val * 1024 + a < l.val * 1024 + (r.val + 1) at hlt1; omega
            have : acc1.val[li.val * 1024 + a]'hlt1 = q := by
              simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this, aq]
            have hli : li.val = l.val := by omega
            have ha_eq : a = r.val := by omega
            congr 1 <;> [exact Fin.ext hli.symm; exact Fin.ext ha_eq.symm])
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : f5w24_prover.FoldedF5.new_loop0_loop0.body cols l { start := r, «end» := 1024#usize } acc =
          Result.ok (ControlFlow.cont ({ start := r1, «end» := 1024#usize }, acc1)) := by
        unfold f5w24_prover.FoldedF5.new_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hq, bind_ok, hpush, bind_ok]
      unfold f5w24_prover.FoldedF5.new_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have houter : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 30) (acc : alloc.vec.Vec Quintic)
      (halen : acc.val.length = l.val * 1024)
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ (li : Fin 30) (a : ℕ) (ha : a < 1024) (hlt : li.val * 1024 + a < acc.val.length),
        absF (acc.val[li.val * 1024 + a]'hlt) = colsEval cols li ⟨a, ha⟩),
      ∃ out : alloc.vec.Vec Quintic,
        f5w24_prover.FoldedF5.new_loop0 { start := l, «end» := COLS } cols acc = Result.ok out ∧
        out.val.length = 30 * 1024 ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ (li : Fin 30) (a : ℕ) (ha : a < 1024) (hlt : li.val * 1024 + a < out.val.length),
          absF (out.val[li.val * 1024 + a]'hlt) = colsEval cols li ⟨a, ha⟩ := by
    intro rem; induction rem with
    | zero =>
      intro l hl acc halen hac hav
      have hle : l = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change l.val = 30; omega)
      subst hle
      refine ⟨acc, ?_, by rw [COLS] at halen; exact halen, hac, hav⟩
      unfold f5w24_prover.FoldedF5.new_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.FoldedF5.new_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro l hl acc halen hac hav
      have hllt : l.val < 30 := by omega
      let l1 : Usize := UScalar.ofNatCore (l.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt l COLS (by rw [COLS]; exact hllt) (by rw [COLS]; decide)
      obtain ⟨acc1, hin, h1l, h1c, h1v⟩ := hinner l hllt 1024 0#usize (by decide) acc (by simpa using halen) hac hav
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih l1 (by change l.val + 1 + rem = 30; omega) acc1 h1l h1c h1v
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : f5w24_prover.FoldedF5.new_loop0.body cols { start := l, «end» := COLS } acc =
          Result.ok (ControlFlow.cont ({ start := l1, «end» := COLS }, acc1)) := by
        unfold f5w24_prover.FoldedF5.new_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hin, bind_ok]
      unfold f5w24_prover.FoldedF5.new_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨plain, hpl, hpll, hplc, hplv⟩ := houter 30 0#usize (by decide)
    (alloc.vec.Vec.with_capacity Quintic (Usize.wrapping_mul COLS 1024#usize))
    (by simp [alloc.vec.Vec.with_capacity])
    (fun idx hidx => by simp [alloc.vec.Vec.with_capacity] at hidx)
    (fun _ _ _ h => by simp [alloc.vec.Vec.with_capacity] at h)
  refine ⟨{ plain := plain, absorbed := none, size := 1024#usize }, ?_, ?_⟩
  · unfold f5w24_prover.FoldedF5.new; rw [bind_lift]; dsimp only; rw [hpl, bind_ok]
  · refine ⟨rfl, hpll, hplc, fun l a ha hlt => ?_, by simp⟩
    change absF (plain.val[l.val * 1024 + a]'hlt) = _
    rw [hplv l a ha hlt]
    unfold mlePartial mleEval
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · have h1 : mleWeight (fun c : Fin 10 => if hc : c.val < 0 then Fin.elim0 ⟨c.val, hc⟩ else if a.testBit (9 - c.val) then 1 else 0) a = 1 := by
        unfold mleWeight; apply Finset.prod_eq_one; intro c _
        simp only [Nat.not_lt_zero, ↓reduceDIte]; cases a.testBit (9 - c.val) <;> simp
      rw [h1, one_mul]
    · intro r _ hne
      have h0 : mleWeight (fun c : Fin 10 => if hc : c.val < 0 then Fin.elim0 ⟨c.val, hc⟩ else if a.testBit (9 - c.val) then 1 else 0) r.val = 0 := by
        have := mleWeight_bool_eq (fun c : Fin 10 => if hc : c.val < 0 then Fin.elim0 ⟨c.val, hc⟩ else if a.testBit (9 - c.val) then 1 else 0)
          0 (by decide) a ha (fun c _ => by simp) r
        rw [this, ite_eq_right (by rw [show 2 ^ (10 - 0) = 1024 from rfl, Nat.mod_eq_of_lt r.isLt]; exact fun h => hne (Fin.ext h))]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Refinement of `FoldedF5.fold.fold_one` on any 30-lane table of size `2^(10 - r)`. -/
private theorem fold_one_refines (table : Slice Quintic) (r : ℕ) (hr : r < 10)
    (sz : Usize) (hsz : sz.val = 2 ^ (10 - r))
    (htlen : table.val.length = 30 * 2 ^ (10 - r))
    (htc : ∀ idx (hidx : idx < table.val.length), CanonF (table.val[idx]'hidx))
    (ch : Quintic) (hch : CanonF ch) :
    ∃ out : alloc.vec.Vec Quintic,
      f5w24_prover.FoldedF5.fold.fold_one table sz ch = Result.ok out ∧
      out.val.length = 30 * 2 ^ (9 - r) ∧
      (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
      ∀ (l : Fin 30) (a : ℕ) (ha : a < 2 ^ (9 - r)) (hlt : l.val * 2 ^ (9 - r) + a < out.val.length),
        absF (out.val[l.val * 2 ^ (9 - r) + a]'hlt) =
          absF (table.val[l.val * 2 ^ (10 - r) + a]'(by
            have := l.isLt; have h2 : 2 ^ (10 - r) = 2 * 2 ^ (9 - r) := by
              rw [show 10 - r = (9 - r) + 1 by omega, pow_succ]; ring
            rw [htlen]; nlinarith)) +
          absF ch *
            (absF (table.val[l.val * 2 ^ (10 - r) + 2 ^ (9 - r) + a]'(by
              have := l.isLt; have h2 : 2 ^ (10 - r) = 2 * 2 ^ (9 - r) := by
                rw [show 10 - r = (9 - r) + 1 by omega, pow_succ]; ring
              rw [htlen]; nlinarith)) -
             absF (table.val[l.val * 2 ^ (10 - r) + a]'(by
              have := l.isLt; have h2 : 2 ^ (10 - r) = 2 * 2 ^ (9 - r) := by
                rw [show 10 - r = (9 - r) + 1 by omega, pow_succ]; ring
              rw [htlen]; nlinarith))) := by
  have h2pow : 2 ^ (10 - r) = 2 * 2 ^ (9 - r) := by rw [show 10 - r = (9 - r) + 1 by omega, pow_succ]; ring
  have hpow_bd : 2 ^ (9 - r) ≤ 512 := by
    have : 2 ^ (9 - r) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
  let half : Usize := UScalar.ofNatCore (2 ^ (9 - r)) (usize_lt_pow_big _ (by omega))
  have hhalf_ok : sz / 2#usize = Result.ok half :=
    usize_div_eq sz 2#usize half (by decide) (by
      change sz.val / 2 = 2 ^ (9 - r); rw [hsz, h2pow, Nat.mul_div_right _ (by decide)])
  have hinner : ∀ (l : Usize) (hl : l.val < 30) (base : Usize) (hbase : base.val = l.val * 2 ^ (10 - r))
      (rem : ℕ) (a : Usize) (_ : a.val + rem = half.val) (acc : alloc.vec.Vec Quintic)
      (halen : acc.val.length = l.val * 2 ^ (9 - r) + a.val)
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < acc.val.length),
        absF (acc.val[li.val * 2 ^ (9 - r) + i]'hlt) =
          absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
          absF ch * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                     absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)))),
      ∃ out : alloc.vec.Vec Quintic,
        f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0 { start := a, «end» := half } table ch half acc base = Result.ok out ∧
        out.val.length = (l.val + 1) * 2 ^ (9 - r) ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < out.val.length),
          absF (out.val[li.val * 2 ^ (9 - r) + i]'hlt) =
            absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
            absF ch * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                       absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith))) := by
    intro l hl base hbase rem; induction rem with
    | zero =>
      intro a ha acc halen hac hav
      have hae : a = half := UScalar.val_eq_imp _ _ (by omega)
      subst hae
      refine ⟨acc, ?_, by have hhv : half.val = 2 ^ (9 - r) := rfl; rw [hhv] at halen; nlinarith, hac, hav⟩
      unfold f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro a ha acc halen hac hav
      have halt : a.val < half.val := by omega
      let a1 : Usize := UScalar.ofNatCore (a.val + 1) (usize_lt_pow_big _ (by simp [half] at halt; omega))
      have hnext := usize_range_next_lt a half halt (by simp [half]; omega)
      let i1 := Usize.wrapping_add base a
      have hi1 : i1.val = l.val * 2 ^ (10 - r) + a.val := by
        unfold i1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by simp [half] at halt; nlinarith))
      let i3 := Usize.wrapping_add (Usize.wrapping_add base half) a
      have hi3 : i3.val = l.val * 2 ^ (10 - r) + 2 ^ (9 - r) + a.val := by
        unfold i3
        have hbh : (Usize.wrapping_add base half).val = l.val * 2 ^ (10 - r) + 2 ^ (9 - r) := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase]
          have hhv : half.val = 2 ^ (9 - r) := rfl
          rw [hhv]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by nlinarith))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbh]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by simp [half] at halt; nlinarith))
      have hlo_lt : i1.val < table.val.length := by rw [htlen, hi1]; simp [half] at halt; nlinarith
      have hhi_lt : i3.val < table.val.length := by rw [htlen, hi3]; simp [half] at halt; nlinarith
      have hglo := slice_index_ok table i1 hlo_lt
      have hghi := slice_index_ok table i3 hhi_lt
      obtain ⟨q, hq, cq, aq⟩ := f_sub (table.val[i3.val]'hhi_lt) (table.val[i1.val]'hlo_lt) (htc _ hhi_lt) (htc _ hlo_lt)
      obtain ⟨q1, hq1, cq1, aq1⟩ := f_mul ch q hch cq
      obtain ⟨q2, hq2, cq2, aq2⟩ := f_add (table.val[i1.val]'hlo_lt) q1 (htc _ hlo_lt) cq1
      obtain ⟨acc1, hpush, hacc1_v⟩ := vec_push_ok acc q2 (by rw [halen]; simp [half] at halt; nlinarith)
      have hacc1_len : acc1.val.length = l.val * 2 ^ (9 - r) + a1.val := by
        rw [hacc1_v, List.length_append, List.length_singleton]; change acc.val.length + 1 = l.val * 2 ^ (9 - r) + (a.val + 1); omega
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih a1 (by change a.val + 1 + rem = half.val; omega) acc1 hacc1_len
        (fun idx hidx => by
          by_cases hlt' : idx < acc.val.length
          · have : acc1.val[idx]'hidx = acc.val[idx]'hlt' := by simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hac idx hlt'
          · have heq : idx = acc.val.length := by rw [hacc1_len] at hidx; change idx < l.val * 2 ^ (9 - r) + (a.val + 1) at hidx; omega
            have : acc1.val[idx]'hidx = q2 := by simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this]; exact cq2)
        (fun li i hi hlt1 => by
          by_cases hlt' : li.val * 2 ^ (9 - r) + i < acc.val.length
          · have : acc1.val[li.val * 2 ^ (9 - r) + i]'hlt1 = acc.val[li.val * 2 ^ (9 - r) + i]'hlt' := by
              simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hav li i hi hlt'
          · have heq : li.val * 2 ^ (9 - r) + i = acc.val.length := by
              rw [hacc1_len] at hlt1; change li.val * 2 ^ (9 - r) + i < l.val * 2 ^ (9 - r) + (a.val + 1) at hlt1; omega
            have : acc1.val[li.val * 2 ^ (9 - r) + i]'hlt1 = q2 := by
              simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this, aq2, aq1, aq]
            have hpos : 0 < 2 ^ (9 - r) := by positivity
            have hli_eq : li.val = l.val := by
              have hdiv1 : (li.val * 2 ^ (9 - r) + i) / 2 ^ (9 - r) = li.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hi, zero_add]
              have hdiv2 : (l.val * 2 ^ (9 - r) + a.val) / 2 ^ (9 - r) = l.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by simpa [half] using halt), zero_add]
              rw [← hdiv1, ← hdiv2, heq, halen]
            have hi_eq : i = a.val := by nlinarith
            simp only [hi1, hi3, hli_eq, hi_eq])
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0.body table ch half base { start := a, «end» := half } acc =
          Result.ok (ControlFlow.cont ({ start := a1, «end» := half }, acc1)) := by
        unfold f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift]; dsimp only [i1] at hglo
        rw [hglo, bind_ok, bind_lift, bind_lift]; dsimp only [i3] at hghi
        rw [hghi, bind_ok, hq, bind_ok, hq1, bind_ok, hq2, bind_ok, hpush, bind_ok]
      unfold f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have houter : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 30) (acc : alloc.vec.Vec Quintic)
      (halen : acc.val.length = l.val * 2 ^ (9 - r))
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < acc.val.length),
        absF (acc.val[li.val * 2 ^ (9 - r) + i]'hlt) =
          absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
          absF ch * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                     absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)))),
      ∃ out : alloc.vec.Vec Quintic,
        f5w24_prover.FoldedF5.fold.fold_one_loop0 { start := l, «end» := COLS } table sz ch half acc = Result.ok out ∧
        out.val.length = 30 * 2 ^ (9 - r) ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < out.val.length),
          absF (out.val[li.val * 2 ^ (9 - r) + i]'hlt) =
            absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
            absF ch * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                       absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith))) := by
    intro rem; induction rem with
    | zero =>
      intro l hl acc halen hac hav
      have hle : l = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change l.val = 30; omega)
      subst hle
      refine ⟨acc, ?_, by rw [COLS] at halen; exact halen, hac, hav⟩
      unfold f5w24_prover.FoldedF5.fold.fold_one_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.FoldedF5.fold.fold_one_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro l hl acc halen hac hav
      have hllt : l.val < 30 := by omega
      let l1 : Usize := UScalar.ofNatCore (l.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt l COLS (by rw [COLS]; exact hllt) (by rw [COLS]; decide)
      let base := Usize.wrapping_mul l sz
      have hbase : base.val = l.val * 2 ^ (10 - r) := by
        unfold base; rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hsz]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by nlinarith))
      obtain ⟨acc1, hin, h1l, h1c, h1v⟩ := hinner l hllt base hbase half.val 0#usize (by simp) acc (by simpa using halen) hac hav
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih l1 (by change l.val + 1 + rem = 30; omega) acc1 h1l h1c h1v
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : f5w24_prover.FoldedF5.fold.fold_one_loop0.body table sz ch half { start := l, «end» := COLS } acc =
          Result.ok (ControlFlow.cont ({ start := l1, «end» := COLS }, acc1)) := by
        unfold f5w24_prover.FoldedF5.fold.fold_one_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [bind_lift]; dsimp only [base] at hin; rw [hin, bind_ok]
      unfold f5w24_prover.FoldedF5.fold.fold_one_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨out, hout, hol, hoc, hov⟩ := houter 30 0#usize (by decide)
    (alloc.vec.Vec.with_capacity Quintic (Usize.wrapping_mul COLS half))
    (by simp [alloc.vec.Vec.with_capacity])
    (fun idx hidx => by simp [alloc.vec.Vec.with_capacity] at hidx)
    (fun _ _ _ h => by simp [alloc.vec.Vec.with_capacity] at h)
  refine ⟨out, ?_, hol, hoc, hov⟩
  unfold f5w24_prover.FoldedF5.fold.fold_one
  rw [hhalf_ok, bind_ok, bind_lift]; dsimp only; exact hout

/-- Refinement of `FoldedF5.fold` from round `r < 10` to `r + 1`. -/
theorem folded_f5_fold_refines (cols : f5w24_prover.ColumnsRef) (r : U32) (hr : r.val < 10)
    (pref : Fin r.val → F) (t : f5w24_prover.FoldedF5) (ht : FoldedF5Inv cols r.val (by omega) pref t)
    (ch : Quintic) (hch : CanonF ch) :
    ∃ t1 : f5w24_prover.FoldedF5,
      f5w24_prover.FoldedF5.fold t r ch = Result.ok t1 ∧
      FoldedF5Inv cols (r.val + 1) (by omega)
        (fun c : Fin (r.val + 1) => if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF ch) t1 := by
  obtain ⟨hsz, hplen, hpc, hpv, habs⟩ := ht
  have h2pow : 2 ^ (10 - r.val) = 2 * 2 ^ (9 - r.val) := by
    rw [show 10 - r.val = (9 - r.val) + 1 by omega, pow_succ]; ring
  have hpow_bd : 2 ^ (9 - r.val) ≤ 512 := by
    have : 2 ^ (9 - r.val) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
  let half : Usize := UScalar.ofNatCore (2 ^ (9 - r.val)) (usize_lt_pow_big _ (by omega))
  have hhalf_ok : t.size / 2#usize = Result.ok half :=
    usize_div_eq t.size 2#usize half (by decide) (by
      change t.size.val / 2 = 2 ^ (9 - r.val); rw [hsz, h2pow, Nat.mul_div_right _ (by decide)])
  obtain ⟨new_plain, hnp_ok, hnp_len, hnp_c, hnp_v⟩ :=
    fold_one_refines (alloc.vec.Vec.deref t.plain) r.val hr t.size hsz (by simpa [alloc.vec.Vec.deref] using hplen)
      (fun idx hidx => by have hdv : (alloc.vec.Vec.deref t.plain).val = t.plain.val := Slice.from_val _ _; simp only [hdv]; exact hpc idx (by rwa [hdv] at hidx)) ch hch
  have hnp_mle : ∀ (l : Fin 30) (a : ℕ) (ha : a < 2 ^ (10 - (r.val + 1)))
      (hlt : l.val * 2 ^ (10 - (r.val + 1)) + a < new_plain.val.length),
      absF (new_plain.val[l.val * 2 ^ (10 - (r.val + 1)) + a]'hlt) =
      mlePartial (colsEval cols l) (r.val + 1) (by omega)
        (fun c : Fin (r.val + 1) => if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF ch) a := by
    intro l a ha hlt
    have h9 : 10 - (r.val + 1) = 9 - r.val := by omega
    have ha9 : a < 2 ^ (9 - r.val) := by rwa [← h9]
    have hlt' : l.val * 2 ^ (9 - r.val) + a < new_plain.val.length := by rwa [← h9]
    have heq_idx : l.val * 2 ^ (10 - (r.val + 1)) + a = l.val * 2 ^ (9 - r.val) + a := by rw [h9]
    simp only [heq_idx]
    rw [hnp_v l a ha9 hlt', mlePartial_linear (colsEval cols l) r.val hr pref (absF ch) a ha9]
    have hp1 : absF ((alloc.vec.Vec.deref t.plain).val[l.val * 2 ^ (10 - r.val) + a]'(by
        have := l.isLt; rw [show (alloc.vec.Vec.deref t.plain).val = t.plain.val from Slice.from_val _ _, hplen]; nlinarith)) =
        mlePartial (colsEval cols l) r.val (by omega) pref a := by
      simpa [alloc.vec.Vec.deref] using hpv l a (by omega) (by have := l.isLt; rw [hplen]; nlinarith)
    have hp2 : absF ((alloc.vec.Vec.deref t.plain).val[l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a]'(by
        have := l.isLt; rw [show (alloc.vec.Vec.deref t.plain).val = t.plain.val from Slice.from_val _ _, hplen]; nlinarith)) =
        mlePartial (colsEval cols l) r.val (by omega) pref (a + 2 ^ (9 - r.val)) := by
      have hidx2 : l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a = l.val * 2 ^ (10 - r.val) + (a + 2 ^ (9 - r.val)) := by omega
      simp only [hidx2]
      simpa [alloc.vec.Vec.deref] using hpv l (a + 2 ^ (9 - r.val)) (by omega) (by have := l.isLt; rw [hplen]; nlinarith)
    rw [hp1, hp2]
  by_cases hr6 : r.val < 6
  · refine ⟨{ plain := new_plain, absorbed := none, size := half }, ?_, ?_⟩
    · unfold f5w24_prover.FoldedF5.fold
      rw [hhalf_ok, bind_ok]; dsimp only; rw [hnp_ok, bind_ok, ite_eq_left (show r < 6#u32 from hr6)]
    · refine ⟨by change 2 ^ (9 - r.val) = 2 ^ (10 - (r.val + 1)); congr 1; omega,
              by rw [hnp_len]; congr 2; omega, hnp_c, hnp_mle, by rw [ite_eq_left (by omega)]⟩
  · have hr_ge6 : 6 ≤ r.val := by omega
    have hnot6 : ¬ r < 6#u32 := hr6
    have habs_ch : ∃ abs_r : Quintic,
        (if r = 6#u32 then Quintic.sub Quintic.ONE ch else if r = 7#u32 then Quintic.sub Quintic.ONE ch else Result.ok ch) =
          Result.ok abs_r ∧
        CanonF abs_r ∧ absF abs_r = if r.val = 6 ∨ r.val = 7 then 1 - absF ch else absF ch := by
      by_cases h6 : r.val = 6
      · have he : r = 6#u32 := UScalar.val_eq_imp _ _ h6
        obtain ⟨q, hq, cq, aq⟩ := f_sub Quintic.ONE ch quintic_one_canon hch
        exact ⟨q, by rw [ite_eq_left he, hq], cq, by rw [ite_eq_left (Or.inl h6), aq, quintic_one_abs]⟩
      · have hne6 : r ≠ 6#u32 := fun h => h6 (congrArg UScalar.val h)
        by_cases h7 : r.val = 7
        · have he : r = 7#u32 := UScalar.val_eq_imp _ _ h7
          obtain ⟨q, hq, cq, aq⟩ := f_sub Quintic.ONE ch quintic_one_canon hch
          exact ⟨q, by rw [ite_eq_right hne6, ite_eq_left he, hq], cq, by rw [ite_eq_left (Or.inr h7), aq, quintic_one_abs]⟩
        · have hne7 : r ≠ 7#u32 := fun h => h7 (congrArg UScalar.val h)
          exact ⟨ch, by rw [ite_eq_right hne6, ite_eq_right hne7], hch, by rw [ite_eq_right (by omega)]⟩
    obtain ⟨abs_r, habs_r_ok, cabs_r, aabs_r⟩ := habs_ch
    by_cases he6 : r.val = 6
    · rw [ite_eq_left (by omega : r.val ≤ 6)] at habs
      obtain ⟨v, hv_ok, hv_len, hv_c, hv_v⟩ :=
        fold_one_refines (alloc.vec.Vec.deref t.plain) r.val hr t.size hsz (by simpa [alloc.vec.Vec.deref] using hplen)
          (fun idx hidx => by have hdv : (alloc.vec.Vec.deref t.plain).val = t.plain.val := Slice.from_val _ _; simp only [hdv]; exact hpc idx (by rwa [hdv] at hidx)) abs_r cabs_r
      refine ⟨{ plain := new_plain, absorbed := some v, size := half }, ?_, ?_⟩
      · unfold f5w24_prover.FoldedF5.fold
        rw [hhalf_ok, bind_ok]; dsimp only; rw [hnp_ok, bind_ok, ite_eq_right hnot6, habs_r_ok, bind_ok, habs]; dsimp only; rw [hv_ok, bind_ok]
      · refine ⟨by change 2 ^ (9 - r.val) = 2 ^ (10 - (r.val + 1)); congr 1; omega,
                by rw [hnp_len]; congr 2; omega, hnp_c, hnp_mle, ?_⟩
        rw [ite_eq_right (by omega : ¬ r.val + 1 ≤ 6)]
        refine ⟨v, rfl, by rw [hv_len]; congr 2; omega, hv_c, fun l a ha hlt => ?_⟩
        have h9 : 10 - (r.val + 1) = 9 - r.val := by omega
        have ha9 : a < 2 ^ (9 - r.val) := by rwa [← h9]
        have hlt' : l.val * 2 ^ (9 - r.val) + a < v.val.length := by rwa [← h9]
        have heq_idx : l.val * 2 ^ (10 - (r.val + 1)) + a = l.val * 2 ^ (9 - r.val) + a := by rw [h9]
        simp only [heq_idx]
        rw [hv_v l a ha9 hlt']
        have hpref_eq : (fun c : Fin (r.val + 1) =>
            if c.val = 6 ∨ c.val = 7 then 1 - (if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF ch)
            else if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF ch) =
          (fun c : Fin (r.val + 1) => if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF abs_r) := by
          funext c; by_cases hlt : c.val < r.val
          · simp [hlt, show ¬ (c.val = 6 ∨ c.val = 7) by omega]
          · have hc6 : c.val = 6 := by omega
            simp [hc6, aabs_r, he6]
        rw [hpref_eq, mlePartial_linear (colsEval cols l) r.val hr pref (absF abs_r) a ha9]
        have hp1 : absF ((alloc.vec.Vec.deref t.plain).val[l.val * 2 ^ (10 - r.val) + a]'(by
            have := l.isLt; rw [show (alloc.vec.Vec.deref t.plain).val = t.plain.val from Slice.from_val _ _, hplen]; nlinarith)) =
            mlePartial (colsEval cols l) r.val (by omega) pref a := by
          simpa [alloc.vec.Vec.deref] using hpv l a (by omega) (by have := l.isLt; rw [hplen]; nlinarith)
        have hp2 : absF ((alloc.vec.Vec.deref t.plain).val[l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a]'(by
            have := l.isLt; rw [show (alloc.vec.Vec.deref t.plain).val = t.plain.val from Slice.from_val _ _, hplen]; nlinarith)) =
            mlePartial (colsEval cols l) r.val (by omega) pref (a + 2 ^ (9 - r.val)) := by
          have hidx2 : l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a = l.val * 2 ^ (10 - r.val) + (a + 2 ^ (9 - r.val)) := by omega
          simp only [hidx2]
          simpa [alloc.vec.Vec.deref] using hpv l (a + 2 ^ (9 - r.val)) (by omega) (by have := l.isLt; rw [hplen]; nlinarith)
        rw [hp1, hp2]
    · rw [ite_eq_right (by omega : ¬ r.val ≤ 6)] at habs
      obtain ⟨src, hsrc_eq, hsrc_len, hsrc_c, hsrc_v⟩ := habs
      obtain ⟨v, hv_ok, hv_len, hv_c, hv_v⟩ :=
        fold_one_refines (alloc.vec.Vec.deref src) r.val hr t.size hsz (by simpa [alloc.vec.Vec.deref] using hsrc_len)
          (fun idx hidx => by have hdv : (alloc.vec.Vec.deref src).val = src.val := Slice.from_val _ _; simp only [hdv]; exact hsrc_c idx (by rwa [hdv] at hidx)) abs_r cabs_r
      refine ⟨{ plain := new_plain, absorbed := some v, size := half }, ?_, ?_⟩
      · unfold f5w24_prover.FoldedF5.fold
        rw [hhalf_ok, bind_ok]; dsimp only; rw [hnp_ok, bind_ok, ite_eq_right hnot6, habs_r_ok, bind_ok, hsrc_eq]; dsimp only; rw [hv_ok, bind_ok]
      · refine ⟨by change 2 ^ (9 - r.val) = 2 ^ (10 - (r.val + 1)); congr 1; omega,
                by rw [hnp_len]; congr 2; omega, hnp_c, hnp_mle, ?_⟩
        rw [ite_eq_right (by omega : ¬ r.val + 1 ≤ 6)]
        refine ⟨v, rfl, by rw [hv_len]; congr 2; omega, hv_c, fun l a ha hlt => ?_⟩
        have h9 : 10 - (r.val + 1) = 9 - r.val := by omega
        have ha9 : a < 2 ^ (9 - r.val) := by rwa [← h9]
        have hlt' : l.val * 2 ^ (9 - r.val) + a < v.val.length := by rwa [← h9]
        have heq_idx : l.val * 2 ^ (10 - (r.val + 1)) + a = l.val * 2 ^ (9 - r.val) + a := by rw [h9]
        simp only [heq_idx]
        rw [hv_v l a ha9 hlt']
        let pref_x : Fin r.val → F := fun c => if c.val = 6 ∨ c.val = 7 then 1 - pref c else pref c
        have hpref_eq : (fun c : Fin (r.val + 1) =>
            if c.val = 6 ∨ c.val = 7 then 1 - (if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF ch)
            else if hc : c.val < r.val then pref ⟨c.val, hc⟩ else absF ch) =
          (fun c : Fin (r.val + 1) => if hc : c.val < r.val then pref_x ⟨c.val, hc⟩ else absF abs_r) := by
          funext c; by_cases hlt : c.val < r.val
          · simp [hlt, pref_x]
          · have hcr : c.val = r.val := by omega
            simp [hcr, aabs_r]
        rw [hpref_eq, mlePartial_linear (colsEval cols l) r.val hr pref_x (absF abs_r) a ha9]
        have hp1 : absF ((alloc.vec.Vec.deref src).val[l.val * 2 ^ (10 - r.val) + a]'(by
            have := l.isLt; rw [show (alloc.vec.Vec.deref src).val = src.val from Slice.from_val _ _, hsrc_len]; nlinarith)) =
            mlePartial (colsEval cols l) r.val (by omega) pref_x a := by
          simpa [alloc.vec.Vec.deref] using hsrc_v l a (by omega) (by have := l.isLt; rw [hsrc_len]; nlinarith)
        have hp2 : absF ((alloc.vec.Vec.deref src).val[l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a]'(by
            have := l.isLt; rw [show (alloc.vec.Vec.deref src).val = src.val from Slice.from_val _ _, hsrc_len]; nlinarith)) =
            mlePartial (colsEval cols l) r.val (by omega) pref_x (a + 2 ^ (9 - r.val)) := by
          have hidx2 : l.val * 2 ^ (10 - r.val) + 2 ^ (9 - r.val) + a = l.val * 2 ^ (10 - r.val) + (a + 2 ^ (9 - r.val)) := by omega
          simp only [hidx2]
          simpa [alloc.vec.Vec.deref] using hsrc_v l (a + 2 ^ (9 - r.val)) (by omega) (by have := l.isLt; rw [hsrc_len]; nlinarith)
        rw [hp1, hp2]

/-- Refinement of `line_values_into_f5` (evaluates all 30 lanes along `t = sample` or `1 - sample`). -/
theorem line_values_into_f5_refines (hclr : VecClearSpec)
    (table : Slice Quintic) (r : ℕ) (hr : r < 10) (sz : Usize) (hsz : sz.val = 2 ^ (10 - r))
    (htlen : table.val.length = 30 * 2 ^ (10 - r))
    (htc : ∀ idx (hidx : idx < table.val.length), CanonF (table.val[idx]'hidx))
    (sample : U32) (hsamp : CanonM31 sample) (flip : Bool) (out_in : alloc.vec.Vec Quintic) :
    ∃ out : alloc.vec.Vec Quintic,
      f5w24_prover.line_values_into_f5 table sz sample flip out_in = Result.ok out ∧
      out.val.length = 30 * 2 ^ (9 - r) ∧
      (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
      ∀ (l : Fin 30) (a : ℕ) (ha : a < 2 ^ (9 - r)) (hlt : l.val * 2 ^ (9 - r) + a < out.val.length),
        let tF : F := if flip then 1 - algebraMap M F (absM31 sample) else algebraMap M F (absM31 sample)
        let lo := absF (table.val[l.val * 2 ^ (10 - r) + a]'(by
          have := l.isLt; have h2 : 2 ^ (10 - r) = 2 * 2 ^ (9 - r) := by
            rw [show 10 - r = (9 - r) + 1 by omega, pow_succ]; ring
          rw [htlen]; nlinarith))
        let hi := absF (table.val[l.val * 2 ^ (10 - r) + 2 ^ (9 - r) + a]'(by
          have := l.isLt; have h2 : 2 ^ (10 - r) = 2 * 2 ^ (9 - r) := by
            rw [show 10 - r = (9 - r) + 1 by omega, pow_succ]; ring
          rw [htlen]; nlinarith))
        absF (out.val[l.val * 2 ^ (9 - r) + a]'hlt) = lo + tF * (hi - lo) := by
  have h2pow : 2 ^ (10 - r) = 2 * 2 ^ (9 - r) := by rw [show 10 - r = (9 - r) + 1 by omega, pow_succ]; ring
  have hpow_bd : 2 ^ (9 - r) ≤ 512 := by
    have : 2 ^ (9 - r) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
  let half : Usize := UScalar.ofNatCore (2 ^ (9 - r)) (usize_lt_pow_big _ (by omega))
  have hhalf_ok : sz / 2#usize = Result.ok half :=
    usize_div_eq sz 2#usize half (by decide) (by
      change sz.val / 2 = 2 ^ (9 - r); rw [hsz, h2pow, Nat.mul_div_right _ (by decide)])
  let tF : F := if flip then 1 - algebraMap M F (absM31 sample) else algebraMap M F (absM31 sample)
  have hinner : ∀ (l : Usize) (hl : l.val < 30) (base : Usize) (hbase : base.val = l.val * 2 ^ (10 - r))
      (rem : ℕ) (a : Usize) (_ : a.val + rem = half.val) (acc : alloc.vec.Vec Quintic)
      (halen : acc.val.length = l.val * 2 ^ (9 - r) + a.val)
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < acc.val.length),
        absF (acc.val[li.val * 2 ^ (9 - r) + i]'hlt) =
          absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
          tF * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)))),
      ∃ out : alloc.vec.Vec Quintic,
        f5w24_prover.line_values_into_f5_loop0_loop0 { start := a, «end» := half } table flip acc half sample base = Result.ok out ∧
        out.val.length = (l.val + 1) * 2 ^ (9 - r) ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < out.val.length),
          absF (out.val[li.val * 2 ^ (9 - r) + i]'hlt) =
            absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
            tF * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                  absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith))) := by
    intro l hl base hbase rem; induction rem with
    | zero =>
      intro a ha acc halen hac hav
      have hae : a = half := UScalar.val_eq_imp _ _ (by omega)
      subst hae
      refine ⟨acc, ?_, by have hhv : half.val = 2 ^ (9 - r) := rfl; rw [hhv] at halen; nlinarith, hac, hav⟩
      unfold f5w24_prover.line_values_into_f5_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.line_values_into_f5_loop0_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro a ha acc halen hac hav
      have halt : a.val < half.val := by omega
      let a1 : Usize := UScalar.ofNatCore (a.val + 1) (usize_lt_pow_big _ (by simp [half] at halt; omega))
      have hnext := usize_range_next_lt a half halt (by simp [half]; omega)
      let i1 := Usize.wrapping_add base a
      have hi1 : i1.val = l.val * 2 ^ (10 - r) + a.val := by
        unfold i1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by simp [half] at halt; nlinarith))
      let i3 := Usize.wrapping_add (Usize.wrapping_add base half) a
      have hi3 : i3.val = l.val * 2 ^ (10 - r) + 2 ^ (9 - r) + a.val := by
        unfold i3
        have hbh : (Usize.wrapping_add base half).val = l.val * 2 ^ (10 - r) + 2 ^ (9 - r) := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase]
          have hhv : half.val = 2 ^ (9 - r) := rfl
          rw [hhv]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by nlinarith))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbh]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by simp [half] at halt; nlinarith))
      have hlo_lt : i1.val < table.val.length := by rw [htlen, hi1]; simp [half] at halt; nlinarith
      have hhi_lt : i3.val < table.val.length := by rw [htlen, hi3]; simp [half] at halt; nlinarith
      have hglo := slice_index_ok table i1 hlo_lt
      have hghi := slice_index_ok table i3 hhi_lt
      obtain ⟨q, hq, cq, aq⟩ := f_sub (table.val[i3.val]'hhi_lt) (table.val[i1.val]'hlo_lt) (htc _ hhi_lt) (htc _ hlo_lt)
      obtain ⟨st, hst, cst, ast⟩ := f_mul_m31 q sample cq hsamp
      have hval_step : ∃ q1 : Quintic,
          (if flip then Quintic.sub (table.val[i3.val]'hhi_lt) st else Quintic.add (table.val[i1.val]'hlo_lt) st) =
            Result.ok q1 ∧
          CanonF q1 ∧ absF q1 = absF (table.val[i1.val]'hlo_lt) +
            tF * (absF (table.val[i3.val]'hhi_lt) - absF (table.val[i1.val]'hlo_lt)) := by
        cases flip with
        | true =>
          obtain ⟨q1, hq1, cq1, aq1⟩ := f_sub (table.val[i3.val]'hhi_lt) st (htc _ hhi_lt) cst
          exact ⟨q1, hq1, cq1, by simp only [tF, ↓reduceIte, aq1, ast, aq]; ring⟩
        | false =>
          obtain ⟨q1, hq1, cq1, aq1⟩ := f_add (table.val[i1.val]'hlo_lt) st (htc _ hlo_lt) cst
          exact ⟨q1, hq1, cq1, by simp only [tF, Bool.false_eq_true, ↓reduceIte, aq1, ast, aq]; ring⟩
      obtain ⟨q1, hq1_ok, cq1, aq1⟩ := hval_step
      obtain ⟨acc1, hpush, hacc1_v⟩ := vec_push_ok acc q1 (by rw [halen]; simp [half] at halt; nlinarith)
      have hacc1_len : acc1.val.length = l.val * 2 ^ (9 - r) + a1.val := by
        rw [hacc1_v, List.length_append, List.length_singleton]; change acc.val.length + 1 = l.val * 2 ^ (9 - r) + (a.val + 1); omega
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih a1 (by change a.val + 1 + rem = half.val; omega) acc1 hacc1_len
        (fun idx hidx => by
          by_cases hlt' : idx < acc.val.length
          · have : acc1.val[idx]'hidx = acc.val[idx]'hlt' := by simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hac idx hlt'
          · have heq : idx = acc.val.length := by rw [hacc1_len] at hidx; change idx < l.val * 2 ^ (9 - r) + (a.val + 1) at hidx; omega
            have : acc1.val[idx]'hidx = q1 := by simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this]; exact cq1)
        (fun li i hi hlt1 => by
          by_cases hlt' : li.val * 2 ^ (9 - r) + i < acc.val.length
          · have : acc1.val[li.val * 2 ^ (9 - r) + i]'hlt1 = acc.val[li.val * 2 ^ (9 - r) + i]'hlt' := by
              simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hav li i hi hlt'
          · have heq : li.val * 2 ^ (9 - r) + i = acc.val.length := by
              rw [hacc1_len] at hlt1; change li.val * 2 ^ (9 - r) + i < l.val * 2 ^ (9 - r) + (a.val + 1) at hlt1; omega
            have : acc1.val[li.val * 2 ^ (9 - r) + i]'hlt1 = q1 := by
              simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this, aq1]
            have hpos : 0 < 2 ^ (9 - r) := by positivity
            have hli_eq : li.val = l.val := by
              have hdiv1 : (li.val * 2 ^ (9 - r) + i) / 2 ^ (9 - r) = li.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hi, zero_add]
              have hdiv2 : (l.val * 2 ^ (9 - r) + a.val) / 2 ^ (9 - r) = l.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by simpa [half] using halt), zero_add]
              rw [← hdiv1, ← hdiv2, heq, halen]
            have hi_eq : i = a.val := by nlinarith
            simp only [hi1, hi3, hli_eq, hi_eq])
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : f5w24_prover.line_values_into_f5_loop0_loop0.body table flip half sample base
          { start := a, «end» := half } acc = Result.ok (ControlFlow.cont ({ start := a1, «end» := half }, acc1)) := by
        unfold f5w24_prover.line_values_into_f5_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift]; dsimp only [i1] at hglo
        rw [hglo, bind_ok, bind_lift, bind_lift]; dsimp only [i3] at hghi
        rw [hghi, bind_ok, hq, bind_ok, hst, bind_ok]
        cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq1_ok ⊢ <;>
          rw [hq1_ok, bind_ok, hpush, bind_ok]
      unfold f5w24_prover.line_values_into_f5_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have houter : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 30) (acc : alloc.vec.Vec Quintic)
      (halen : acc.val.length = l.val * 2 ^ (9 - r))
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < acc.val.length),
        absF (acc.val[li.val * 2 ^ (9 - r) + i]'hlt) =
          absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
          tF * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)))),
      ∃ out : alloc.vec.Vec Quintic,
        f5w24_prover.line_values_into_f5_loop0 { start := l, «end» := COLS } table sz flip acc half sample = Result.ok out ∧
        out.val.length = 30 * 2 ^ (9 - r) ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ (li : Fin 30) (i : ℕ) (hi : i < 2 ^ (9 - r)) (hlt : li.val * 2 ^ (9 - r) + i < out.val.length),
          absF (out.val[li.val * 2 ^ (9 - r) + i]'hlt) =
            absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) +
            tF * (absF (table.val[li.val * 2 ^ (10 - r) + 2 ^ (9 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith)) -
                  absF (table.val[li.val * 2 ^ (10 - r) + i]'(by have := li.isLt; rw [htlen]; nlinarith))) := by
    intro rem; induction rem with
    | zero =>
      intro l hl acc halen hac hav
      have hle : l = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change l.val = 30; omega)
      subst hle
      refine ⟨acc, ?_, by rw [COLS] at halen; exact halen, hac, hav⟩
      unfold f5w24_prover.line_values_into_f5_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.line_values_into_f5_loop0.body; rw [usize_range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro l hl acc halen hac hav
      have hllt : l.val < 30 := by omega
      let l1 : Usize := UScalar.ofNatCore (l.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt l COLS (by rw [COLS]; exact hllt) (by rw [COLS]; decide)
      let base := Usize.wrapping_mul l sz
      have hbase : base.val = l.val * 2 ^ (10 - r) := by
        unfold base; rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hsz]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by nlinarith))
      obtain ⟨acc1, hin, h1l, h1c, h1v⟩ := hinner l hllt base hbase half.val 0#usize (by simp) acc (by simpa using halen) hac hav
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih l1 (by change l.val + 1 + rem = 30; omega) acc1 h1l h1c h1v
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : f5w24_prover.line_values_into_f5_loop0.body table sz flip half sample { start := l, «end» := COLS } acc =
          Result.ok (ControlFlow.cont ({ start := l1, «end» := COLS }, acc1)) := by
        unfold f5w24_prover.line_values_into_f5_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [bind_lift]; dsimp only [base] at hin; rw [hin, bind_ok]
      unfold f5w24_prover.line_values_into_f5_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨out, hout, hol, hoc, hov⟩ := houter 30 0#usize (by decide) (alloc.vec.Vec.new Quintic)
    (by simp [alloc.vec.Vec.new]) (fun _ h => by simp [alloc.vec.Vec.new] at h) (fun _ _ _ h => by simp [alloc.vec.Vec.new] at h)
  refine ⟨out, ?_, hol, hoc, hov⟩
  unfold f5w24_prover.line_values_into_f5
  rw [hhalf_ok, bind_ok, hclr out_in, bind_ok]; exact hout

/-- Refinement of `gather_lane_claims_f5` via `core.array.from_fn.spec`. -/
theorem gather_lane_claims_f5_refines (table : Slice Quintic) (half idx : Usize)
    (hhalf : half.val ≤ 512) (hidx : idx.val < half.val)
    (htlen : table.val.length = 30 * half.val) :
    ∃ out : Array Quintic 30#usize,
      f5w24_prover.gather_lane_claims_f5 table half idx = Result.ok out ∧
      ∀ l : Fin 30,
        out.val[l.val]'(by rw [array30_len]; exact l.isLt) =
          table.val[l.val * half.val + idx.val]'(by have := l.isLt; rw [htlen]; nlinarith) := by
  have hspec := core.array.from_fn.spec (T := Quintic) (F := f5w24_prover.gather_lane_claims_f5.closure)
    30#usize f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
    (table, half, idx) (fun _ g => g = (table, half, idx))
    (fun l v => ∀ hl : l < 30, v = table.val[l * half.val + idx.val]'(by rw [htlen]; nlinarith))
    rfl
    (fun l g hl hg => by
      subst hg
      have hl30 : l.val < 30 := hl
      let i3 := Usize.wrapping_add (Usize.wrapping_mul l half) idx
      have hi3 : i3.val = l.val * half.val + idx.val := by
        unfold i3
        have hm : (Usize.wrapping_mul l half).val = l.val * half.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by nlinarith))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by nlinarith))
      have hlt : i3.val < table.val.length := by rw [htlen, hi3]; nlinarith
      have hget := slice_index_ok table i3 hlt
      have hcall : f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut (table, half, idx) l =
          Result.ok (table.val[i3.val]'hlt, (table, half, idx)) := by
        unfold f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
        refine Eq.trans (bind_lift _ _) (Eq.trans (bind_lift _ _) ?_)
        dsimp only [i3] at hget; rw [hget]; exact bind_ok _ _
      change Aeneas.Std.WP.spec (f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut (table, half, idx) l) _
      rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
      exact ⟨fun _ => by simp only [hi3], rfl⟩)
  have helim : ∀ {α : Type} {x : Result α} {P : α → Prop}, Aeneas.Std.WP.spec x P → ∃ a, x = Result.ok a ∧ P a := by
    intro α x P h; cases x with
    | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
    | vis e k => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
    | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])
  obtain ⟨out, hok, hinv⟩ := helim hspec
  refine ⟨out, hok, fun l => ?_⟩
  exact hinv l.val (by rw [array30_len]; exact l.isLt) l.isLt

#print axioms m31_pow_refines
#print axioms m31_try_inv_refines
#print axioms cube_sum_f_refines
#print axioms mask_at_refines
#print axioms eval_poly_28_f_refines
#print axioms boundary_sum_28_f_refines
#print axioms interpolate_28_f_refines
#print axioms successor_point_f_refines
#print axioms xor12_point_f_refines
#print axioms carried_claims_f5_refines
#print axioms point_claims_f5_refines
#print axioms folded_f5_new_refines
#print axioms folded_f5_fold_refines
#print axioms line_values_into_f5_refines
#print axioms gather_lane_claims_f5_refines

end
end V2.ProverRefine4
