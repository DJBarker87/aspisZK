import Prover4Base
import TranscriptAndOodRefine
import SumcheckRefine

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Module 5: `eval_at_ood`, `combine`, `PointWeightsF5W24`, `inactive_sum_g`,
`round_poly_gf`, `round_poly_gg`, `fold_g`, and `fold_f_to_g_dual`

Refines every polynomial evaluation, affine combination, weight materialization, folding
round-polynomial, and 4-to-1 fold routine in `prove_opening` against `AspisV2Prover/Funs.lean`
(`4dced9af`), matching `Priv/P12/Folds.lean` (`full`, `dualAt`, `dualPair`) and
`refine/FoldedWeightMath.lean` (`circleOodWeight`).
-/

private theorem len3 {α : Type} (a : Array α 3#usize) : a.val.length = 3 := a.property
private theorem len4 {α : Type} (a : Array α 4#usize) : a.val.length = 4 := a.property
private theorem len7 {α : Type} (a : Array α 7#usize) : a.val.length = 7 := a.property
private theorem len8 {α : Type} (a : Array α 8#usize) : a.val.length = 8 := a.property
private theorem len10 {α : Type} (a : Array α 10#usize) : a.val.length = 10 := a.property
private theorem len27 {α : Type} (a : Array α 27#usize) : a.val.length = 27 := a.property
private theorem len30 {α : Type} (a : Array α 30#usize) : a.val.length = 30 := a.property
private theorem len512 {α : Type} (a : Array α 512#usize) : a.val.length = 512 := a.property
private theorem len1024 {α : Type} (a : Array α 1024#usize) : a.val.length = 1024 := a.property

private theorem q_one_c : CanonF Quintic.ONE := by rw [Quintic.ONE]; unfold CanonF CanonM31; decide
private theorem q_one_a : absF Quintic.ONE = 1 := by rw [Quintic.ONE]; simp [absF, limb, absM31, eval5]
private theorem q_zero_c : CanonF Quintic.ZERO := quintic_zero_canon
private theorem q_zero_a : absF Quintic.ZERO = 0 := quintic_zero_abs

private theorem g_zero_c : CanonG Decic.ZERO := by
  refine ⟨?_, ?_⟩ <;> (unfold Decic.ZERO Quintic.ZERO CanonF CanonM31; decide)
private theorem g_zero_a : absG Decic.ZERO = 0 := by
  simp [absG, Decic.ZERO, Quintic.ZERO, absF, limb, absM31, eval5]

private theorem quarter_c : CanonM31 weights.QUARTER := by
  rw [weights.QUARTER]; unfold CanonM31; decide

private theorem quarter_a : absM31 weights.QUARTER = (4 : M)⁻¹ := by
  have hm : (4 : M) * absM31 weights.QUARTER = 1 := by
    rw [weights.QUARTER, absM31]; decide
  exact eq_inv_of_mul_eq_one_right hm

private theorem quarter_g : algebraMap M G (absM31 weights.QUARTER) = (4 : G)⁻¹ := by
  rw [quarter_a, map_inv₀, map_ofNat]

def permVal (t : ℕ) : ℕ := (4 - t) % 4

private theorem perm_val (t : ℕ) (ht : t < 4) :
    (weights.PERM.val[t]'(by rw [len4]; exact ht)).val = permVal t := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;>
    (simp only [weights.PERM, permVal]; rfl)

private theorem range_next_lt (i b : Usize) (hlt : i.val < b.val) (hb : b.val ≤ 2 ^ 30) :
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

private theorem range_next_eq (b : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := b, «end» := b } =
      Result.ok (none, { start := b, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt b b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem arr_idx {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem arr_upd {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x :=
  ⟨Aeneas.Std.Array.set a i x, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem sl_idx {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]'hi) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

private theorem vec_idx {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (v.val[i.val]'hi) := by
  have hsv : v.slice.val = v.val := rfl
  simp [alloc.vec.Vec.index, Slice.index_usize, hsv, List.getElem?_eq_getElem hi]

private theorem vec_idx_mut {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok (v.val[i.val]'hi, fun x => alloc.vec.Vec.set v i x) := by
  unfold alloc.vec.Vec.index_mut
  dsimp only [core.slice.index.SliceIndexUsizeSlice]
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize Slice.index_usize alloc.vec.Vec.set
  rw [show v.slice[i]? = some (v.val[i.val]'hi) from List.getElem?_eq_getElem hi]
  simp only [Bind.bind, Pure.pure, bind_ok]
  refine congrArg (fun f => Result.ok (v.val[i.val]'hi, f)) (funext fun y => ?_)
  cases v; dsimp only [alloc.vec.Vec.from, Slice.set, Slice.setAtNat]; congr 1

private theorem vec_push {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 30) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push; simp [show v.length < Usize.max from hlt]

private theorem usize_div_eq' (x y q : Usize) (hy : y.val ≠ 0) (hq : x.val / y.val = q.val) :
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

private theorem spec_elim' {α : Type} {x : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec x P) : ∃ a, x = Result.ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
  | vis e k => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

private theorem vec_from_elem_decic_ok (x : Decic) (n : Usize) :
    ∃ v : alloc.vec.Vec Decic,
      alloc.vec.from_elem Decic.Insts.CoreCloneClone x n = Result.ok v ∧
      v.val = List.replicate n.val x := by
  have hx : Decic.Insts.CoreCloneClone.clone x = Result.ok x := rfl
  obtain ⟨v, hv, hrep⟩ := spec_elim' (alloc.vec.from_elem_spec Decic.Insts.CoreCloneClone x n hx)
  exact ⟨v, hv, hrep.1⟩

/-! ### 1. Circle OOD basis, `double_x_f`, `Quintic.pow`, and `eval_at_ood` -/

/-- Iterated circle squaring map `x ↦ 2x^2 - 1`. -/
def iterDoubleF : ℕ → F → F
  | 0, x => x
  | k + 1, x => 2 * (iterDoubleF k x) ^ 2 - 1

/-- Circle basis function on `(x, y)` for `j : ℕ` (`j < 1024`), matching `V2.ZK3.Concrete.line`
and `refine/FoldedWeightMath.lean`'s `circleOodWeight`. -/
def circleBasisF (x y : F) (j : ℕ) : F :=
  (if j % 2 = 0 then 1 else y) * ∏ b : Fin 9, if (j / 2).testBit b.val then iterDoubleF b.val x else 1

theorem double_x_f_refines (x : Quintic) (hx : CanonF x) :
    ∃ z : Quintic, double_x_f x = Result.ok z ∧ CanonF z ∧ absF z = 2 * (absF x) ^ 2 - 1 := by
  obtain ⟨sq, hsq, csq, asq⟩ := f_square x hx
  obtain ⟨d, hd, cd, ad⟩ := f_add sq sq csq csq
  obtain ⟨z, hz, cz, az⟩ := f_sub d Quintic.ONE cd q_one_c
  refine ⟨z, ?_, cz, ?_⟩
  · unfold double_x_f; rw [hsq, bind_ok, hd, bind_ok, hz]
  · rw [az, ad, asq, q_one_a]; ring

theorem quintic_pow_refines (x : Quintic) (hx : CanonF x) (exp : U64) :
    ∃ z : Quintic, Quintic.pow x exp = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ exp.val := by
  have hloop : ∀ (n : ℕ) (e : U64) (he : e.val < 2 ^ n) (base acc : Quintic)
      (hb : CanonF base) (ha : CanonF acc),
      ∃ z : Quintic, Quintic.pow_loop e base acc = Result.ok z ∧
        CanonF z ∧ absF z = absF acc * absF base ^ e.val := by
    intro n; induction n with
    | zero =>
      intro e he base acc hb ha
      have he0 : e.val = 0 := by omega
      have hgt : ¬ (e > 0#u64) := by change ¬ (e.val > 0); omega
      refine ⟨acc, ?_, ha, by rw [he0, pow_zero, mul_one]⟩
      unfold Quintic.pow_loop; rw [loop]; simp only [Quintic.pow_loop.body, hgt, ↓reduceIte, bind_ok]
    | succ n ih =>
      intro e he base acc hb ha
      by_cases hpos : e.val = 0
      · have hgt : ¬ (e > 0#u64) := by change ¬ (e.val > 0); omega
        refine ⟨acc, ?_, ha, by rw [hpos, pow_zero, mul_one]⟩
        unfold Quintic.pow_loop; rw [loop]; simp only [Quintic.pow_loop.body, hgt, ↓reduceIte, bind_ok]
      · have hgt : e > 0#u64 := by change e.val > 0; omega
        have hand : (e &&& 1#u64).val = e.val % 2 := by
          rw [UScalar.val_and]; change e.val &&& (2 ^ 1 - 1) = e.val % 2 ^ 1
          exact Nat.and_two_pow_sub_one_eq_mod e.val 1
        have hshr : (U64.wrapping_shr e 1#u32).val = e.val / 2 := by
          rw [u64_shr_val e 1#u32 (by decide), Nat.shiftRight_eq_div_pow]; rfl
        have hstep_acc : ∃ acc1 : Quintic,
            (if (e &&& 1#u64) = 1#u64 then Quintic.mul acc base else Result.ok acc) = Result.ok acc1 ∧
            CanonF acc1 ∧ absF acc1 = absF acc * absF base ^ (e.val % 2) := by
          by_cases hodd : e.val % 2 = 1
          · have h1 : (e &&& 1#u64) = 1#u64 := UScalar.val_eq_imp _ _ (by rw [hand, hodd]; rfl)
            obtain ⟨a1, ha1, ca1, aa1⟩ := f_mul acc base ha hb
            exact ⟨a1, by rw [ite_eq_left h1, ha1], ca1, by rw [hodd, pow_one, aa1]⟩
          · have h0 : e.val % 2 = 0 := by omega
            have h1 : (e &&& 1#u64) ≠ 1#u64 := fun h => by
              have := congrArg UScalar.val h; rw [hand] at this; change e.val % 2 = 1 at this; omega
            exact ⟨acc, by rw [ite_eq_right h1], ha, by rw [h0, pow_zero, mul_one]⟩
        obtain ⟨acc1, hacc1, ca1, aa1⟩ := hstep_acc
        by_cases hp : U64.wrapping_shr e 1#u32 > 0#u64
        · obtain ⟨base1, hbase1, cb1, ab1⟩ := f_square base hb
          have hbody : Quintic.pow_loop.body e base acc =
              Result.ok (ControlFlow.cont (U64.wrapping_shr e 1#u32, base1, acc1)) := by
            unfold Quintic.pow_loop.body
            rw [ite_eq_left hgt, bind_lift, hacc1, bind_ok, bind_lift, ite_eq_left hp, hbase1, bind_ok]
          obtain ⟨z, hz, cz, az⟩ := ih (U64.wrapping_shr e 1#u32) (by rw [hshr]; omega) base1 acc1 cb1 ca1
          refine ⟨z, ?_, cz, ?_⟩
          · unfold Quintic.pow_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hz
          · rw [az, aa1, ab1, hshr, mul_assoc, ← pow_mul, ← pow_add]; congr 2; omega
        · have he1 : (U64.wrapping_shr e 1#u32).val = 0 := by
            change ¬ (0 < (U64.wrapping_shr e 1#u32).val) at hp; omega
          have he_val : e.val = 1 := by omega
          have hbody : Quintic.pow_loop.body e base acc =
              Result.ok (ControlFlow.cont (U64.wrapping_shr e 1#u32, base, acc1)) := by
            unfold Quintic.pow_loop.body
            rw [ite_eq_left hgt, bind_lift, hacc1, bind_ok, bind_lift, ite_eq_right hp]
          obtain ⟨z, hz, cz, az⟩ := ih (U64.wrapping_shr e 1#u32) (by rw [he1]; positivity) base acc1 hb ca1
          refine ⟨z, ?_, cz, ?_⟩
          · unfold Quintic.pow_loop; rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hz
          · rw [az, aa1, he1, he_val]; simp
  obtain ⟨z, hz, cz, az⟩ := hloop 64 exp (u64_val_lt exp) x Quintic.ONE hx q_one_c
  refine ⟨z, hz, cz, ?_⟩
  rw [az, q_one_a, one_mul]

/-- **Headline `eval_at_ood` refinement**: evaluates all 30 S2 polynomials at a circle point `pt`,
matching `∑ j : Fin 1024, coeffF l j * circleBasisF (absF pt.x) (absF pt.y) j.val`. -/
theorem eval_at_ood_refines
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[l.val]'(by rw [len27]; exact l.isLt)).val[j.val]'(by rw [len1024]; exact j.isLt)))
    (hh1 : ∀ j : Fin 1024, CanonF (h1_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, CanonF (h2_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt)))
    (pt : QuinticCirclePoint) (hx : CanonF pt.x) (hy : CanonF pt.y) :
    let coeffF : Fin 30 → Fin 1024 → F := fun l j =>
      if h27 : l.val < 27 then
        algebraMap M F (absM31 ((base_coeffs.val[l.val]'(by rw [len27]; exact h27)).val[j.val]'(by rw [len1024]; exact j.isLt)))
      else if l.val = 27 then absF (h1_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
      else if l.val = 28 then absF (h2_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
      else absF (d_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
    ∃ out : Array Quintic 30#usize,
      f5w24_prover.eval_at_ood base_coeffs h1_coeffs h2_coeffs d_coeffs pt = Result.ok out ∧
      (∀ l : Fin 30, CanonF (out.val[l.val]'(by rw [len30]; exact l.isLt))) ∧
      ∀ l : Fin 30, absF (out.val[l.val]'(by rw [len30]; exact l.isLt)) =
        ∑ j : Fin 1024, coeffF l j * circleBasisF (absF pt.x) (absF pt.y) j.val := by
  dsimp only
  let coeffF : Fin 30 → Fin 1024 → F := fun l j =>
    if h27 : l.val < 27 then
      algebraMap M F (absM31 ((base_coeffs.val[l.val]'(by rw [len27]; exact h27)).val[j.val]'(by rw [len1024]; exact j.isLt)))
    else if l.val = 27 then absF (h1_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
    else if l.val = 28 then absF (h2_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
    else absF (d_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
  -- Loop 0: build the 512-entry x-tensor basis
  have hbasis_inner : ∀ (rem : ℕ) (j width : Usize) (hw : width.val ≤ 256) (_ : j.val + rem = width.val)
      (fac : Quintic) (hfac : CanonF fac) (b : Array Quintic 512#usize)
      (hb_c : ∀ k : Fin 512, CanonF (b.val[k.val]'(by rw [len512]; exact k.isLt)))
      (hb_hi : ∀ k : ℕ, (hk : k < j.val) →
        absF (b.val[width.val + k]'(by rw [len512]; omega)) = absF (b.val[k]'(by rw [len512]; omega)) * absF fac),
      ∃ b1 : Array Quintic 512#usize,
        f5w24_prover.eval_at_ood_loop0_loop0 { start := j, «end» := width } b width fac = Result.ok b1 ∧
        (∀ k : Fin 512, CanonF (b1.val[k.val]'(by rw [len512]; exact k.isLt))) ∧
        (∀ k : ℕ, (hk : k < width.val) →
          b1.val[k]'(by rw [len512]; omega) = b.val[k]'(by rw [len512]; omega) ∧
          absF (b1.val[width.val + k]'(by rw [len512]; omega)) = absF (b.val[k]'(by rw [len512]; omega)) * absF fac) := by
    intro rem; induction rem with
    | zero =>
      intro j width hw hj fac hfac b hb_c hb_hi
      have hje : j = width := UScalar.val_eq_imp _ _ (by omega)
      subst hje
      refine ⟨b, ?_, hb_c, fun k hk => ⟨rfl, hb_hi k hk⟩⟩
      unfold f5w24_prover.eval_at_ood_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.eval_at_ood_loop0_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j width hw hj fac hfac b hb_c hb_hi
      have hjlt : j.val < width.val := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt j width hjlt (by omega)
      have hgj := arr_idx b j (by rw [len512]; omega)
      obtain ⟨q1, hq1, cq1, aq1⟩ := f_mul (b.val[j.val]'(by rw [len512]; omega)) fac (hb_c ⟨j.val, by omega⟩) hfac
      let idx := Usize.wrapping_add width j
      have hidx : idx.val = width.val + j.val := by
        unfold idx; rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      obtain ⟨b_m, hup, hbm_v⟩ := arr_upd b idx q1 (by rw [len512, hidx]; omega)
      have hbm_at : ∀ (k : ℕ) (hk : k < 512), b_m.val[k]'(by rw [len512]; exact hk) =
          if k = width.val + j.val then q1 else b.val[k]'(by rw [len512]; exact hk) := fun k hk => by
        by_cases hke : k = width.val + j.val
        · rw [ite_eq_left hke]; simp [hbm_v, hidx, hke]
        · rw [ite_eq_right hke]; simp [hbm_v, hidx, List.getElem_set_ne (Ne.symm hke)]
      obtain ⟨b_o, hrest, hbo_c, hbo_v⟩ := ih j1 width hw (by change j.val + 1 + rem = width.val; omega) fac hfac b_m
        (fun k => by rw [hbm_at k.val k.isLt]; split_ifs <;> [exact cq1; exact hb_c k])
        (fun k hk => by
          have hk' : k < j.val + 1 := hk
          have hk_lt_w : k < width.val := by omega
          rw [hbm_at (width.val + k) (by omega), hbm_at k (by omega), ite_eq_right (show k ≠ width.val + j.val by omega)]
          by_cases hkj : k = j.val
          · subst hkj; rw [ite_eq_left rfl, aq1]
          · rw [ite_eq_right (show width.val + k ≠ width.val + j.val by omega)]; exact hb_hi k (by omega))
      refine ⟨b_o, ?_, hbo_c, fun k hk => ?_⟩
      · have hbody : f5w24_prover.eval_at_ood_loop0_loop0.body width fac { start := j, «end» := width } b =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := width }, b_m)) := by
          unfold f5w24_prover.eval_at_ood_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgj, bind_ok, hq1, bind_ok, bind_lift]; dsimp only [idx] at hup; rw [hup, bind_ok]
        unfold f5w24_prover.eval_at_ood_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · obtain ⟨hlo, hhi⟩ := hbo_v k hk
        rw [hbm_at k (by omega), ite_eq_right (by omega)] at hlo hhi
        exact ⟨hlo, hhi⟩
  have hbasis_outer : ∀ (rem step : ℕ) (_ : step + rem = 9) (width : Usize) (hw : width.val = 2 ^ step)
      (fac : Quintic) (hfac_c : CanonF fac) (hfac_a : absF fac = iterDoubleF step (absF pt.x))
      (b : Array Quintic 512#usize)
      (hb_c : ∀ k : Fin 512, CanonF (b.val[k.val]'(by rw [len512]; exact k.isLt)))
      (hb_v : ∀ k : ℕ, (hk : k < 2 ^ step) →
        absF (b.val[k]'(by rw [len512]; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : step ≤ 9); omega)) =
          ∏ c ∈ Finset.range step, if k.testBit c then iterDoubleF c (absF pt.x) else 1),
      ∃ b1 : Array Quintic 512#usize,
        f5w24_prover.eval_at_ood_loop0 b width fac = Result.ok b1 ∧
        (∀ k : Fin 512, CanonF (b1.val[k.val]'(by rw [len512]; exact k.isLt))) ∧
        ∀ k : Fin 512, absF (b1.val[k.val]'(by rw [len512]; exact k.isLt)) =
          ∏ c : Fin 9, if k.val.testBit c.val then iterDoubleF c.val (absF pt.x) else 1 := by
    intro rem; induction rem with
    | zero =>
      intro step hs width hw fac _ _ b hb_c hb_v
      have hs9 : step = 9 := by omega
      subst hs9
      have hw512 : ¬ width < 512#usize := by change ¬ width.val < 512; rw [hw]; decide
      refine ⟨b, ?_, hb_c, fun k => ?_⟩
      · unfold f5w24_prover.eval_at_ood_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.eval_at_ood_loop0.body; rw [ite_eq_right hw512, bind_ok]
      · rw [hb_v k.val k.isLt, ← Fin.prod_univ_eq_prod_range]
    | succ rem ih =>
      intro step hs width hw fac hfac_c hfac_a b hb_c hb_v
      have hpow_le : 2 ^ step ≤ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show step ≤ 8 by omega)
      have hwlt : width < 512#usize := by change width.val < 512; omega
      obtain ⟨b_m, hbm_ok, hbm_c, hbm_v⟩ := hbasis_inner width.val 0#usize width (by omega) (by simp) fac hfac_c b hb_c (fun _ h => by simp at h)
      let width1 := Usize.wrapping_mul width 2#usize
      have hw1 : width1.val = 2 ^ (step + 1) := by
        unfold width1; rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hw]
        rw [Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 ^ step * 2 ≤ 2 ^ 30; omega)), pow_succ]; rfl
      obtain ⟨sq, hsq, csq, asq⟩ := f_mul fac fac hfac_c hfac_c
      obtain ⟨q2, hq2, cq2, aq2⟩ := f_add sq sq csq csq
      obtain ⟨fac1, hfac1, cfac1, afac1⟩ := f_sub q2 Quintic.ONE cq2 q_one_c
      have hfac1_a : absF fac1 = iterDoubleF (step + 1) (absF pt.x) := by
        rw [afac1, aq2, asq, q_one_a, hfac_a, iterDoubleF]; ring
      obtain ⟨b_o, hrest, hbo_c, hbo_v⟩ := ih (step + 1) (by omega) width1 hw1 fac1 cfac1 hfac1_a b_m hbm_c (fun k hk => by
        have h2s : 2 ^ (step + 1) = 2 ^ step + 2 ^ step := by rw [pow_succ]; ring
        by_cases hlt : k < 2 ^ step
        · rw [(hbm_v k (by omega)).1, hb_v k hlt, Finset.prod_range_succ, Nat.testBit_lt_two_pow hlt]; simp
        · let k0 := k - 2 ^ step
          have hk0 : k0 < 2 ^ step := by omega
          have hkeq : width.val + k0 = k := by omega
          have hhi := (hbm_v k0 (by omega)).2
          simp only [hkeq] at hhi
          rw [hhi, hb_v k0 hk0, hfac_a, Finset.prod_range_succ]
          have htb_s : k.testBit step = true := by
            rw [show k = 2 ^ step * 1 + k0 by omega, Nat.testBit_two_pow_mul_add 1 hk0]; simp
          rw [htb_s]; simp only [↓reduceIte]
          congr 1; apply Finset.prod_congr rfl; intro c hc
          have hclt : c < step := Finset.mem_range.mp hc
          have htb_c : k.testBit c = k0.testBit c := by
            rw [show k = 2 ^ step * 1 + k0 by omega, Nat.testBit_two_pow_mul_add 1 hk0]; simp [hclt]
          rw [htb_c])
      refine ⟨b_o, ?_, hbo_c, hbo_v⟩
      have hbody : f5w24_prover.eval_at_ood_loop0.body b width fac =
          Result.ok (ControlFlow.cont (b_m, width1, fac1)) := by
        unfold f5w24_prover.eval_at_ood_loop0.body
        rw [ite_eq_left hwlt, hbm_ok, bind_ok, bind_lift, hsq, bind_ok, hq2, bind_ok, hfac1, bind_ok]
      unfold f5w24_prover.eval_at_ood_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have hrep1_get : ∀ (k : ℕ) (hk : k < (Array.repeat 512#usize Quintic.ONE).val.length),
      (Array.repeat 512#usize Quintic.ONE).val[k]'hk = Quintic.ONE := fun k hk => by
    have : (Array.repeat 512#usize Quintic.ONE).val = List.replicate 512 Quintic.ONE := by
      simp [Array.repeat_val]
    exact (List.getElem_of_eq this hk).trans (List.getElem_replicate _)
  obtain ⟨basis, hbas_ok, hbas_c, hbas_v⟩ := hbasis_outer 9 0 (by decide) 1#usize rfl pt.x hx rfl
    (Array.repeat 512#usize Quintic.ONE)
    (fun k => by rw [hrep1_get]; exact q_one_c)
    (fun k hk => by rw [hrep1_get]; simp [q_one_a])
  -- Helper: split ∑ j : Fin 1024 into even (2k) and odd (2k+1)
  have hsplit1024 : ∀ (g : Fin 1024 → F),
      (∑ k : Fin 512, g ⟨2 * k.val, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val)) +
      (∑ k : Fin 512, g ⟨2 * k.val + 1, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val + 1)) =
      ∑ j : Fin 1024, g j * circleBasisF (absF pt.x) (absF pt.y) j.val := by
    intro g
    rw [← Finset.sum_add_distrib]
    let f : ℕ → F := fun j => if hj : j < 1024 then g ⟨j, hj⟩ * circleBasisF (absF pt.x) (absF pt.y) j else 0
    have hL : ∑ k : Fin 512,
        (g ⟨2 * k.val, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val) +
         g ⟨2 * k.val + 1, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val + 1)) =
        ∑ k ∈ Finset.range 512, (f (2 * k) + f (2 * k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by
        simp [f, show 2 * k.val < 1024 by omega, show 2 * k.val + 1 < 1024 by omega]
    have hR : ∑ j : Fin 1024, g j * circleBasisF (absF pt.x) (absF pt.y) j.val =
        ∑ j ∈ Finset.range 1024, f j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by simp [f, j.isLt]
    have hpair : ∀ n : ℕ, ∀ f : ℕ → F,
        ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) = ∑ j ∈ Finset.range (2 * n), f j := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro f; rw [Finset.sum_range_succ, ihn, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    rw [hL, hR, hpair 512 f]
  -- Inner dot-product loops for base (< 27) and ext (27, 28, 29)
  have hdot_base : ∀ (l : Fin 27),
      ∃ p0 p1 : Quintic,
        f5w24_prover.eval_at_ood_loop1_loop0 { start := 0#usize, «end» := 512#usize } basis
          Quintic.ZERO Quintic.ZERO (base_coeffs.val[l.val]'(by rw [len27]; exact l.isLt)) = Result.ok (p0, p1) ∧
        CanonF p0 ∧ CanonF p1 ∧
        absF p0 + absF pt.y * absF p1 =
          ∑ j : Fin 1024, coeffF ⟨l.val, by omega⟩ j * circleBasisF (absF pt.x) (absF pt.y) j.val := by
    intro l
    let col := base_coeffs.val[l.val]'(by rw [len27]; exact l.isLt)
    have hloop : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 512) (p0 p1 : Quintic) (cp0 : CanonF p0) (cp1 : CanonF p1),
        ∃ o0 o1 : Quintic,
          f5w24_prover.eval_at_ood_loop1_loop0 { start := k, «end» := 512#usize } basis p0 p1 col = Result.ok (o0, o1) ∧
          CanonF o0 ∧ CanonF o1 ∧
          absF o0 = absF p0 + ∑ d ∈ Finset.range rem,
            (if hk : k.val + d < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * (k.val + d), by omega⟩ * absF (basis.val[k.val + d]'(by rw [len512]; exact hk)) else 0) ∧
          absF o1 = absF p1 + ∑ d ∈ Finset.range rem,
            (if hk : k.val + d < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * (k.val + d) + 1, by omega⟩ * absF (basis.val[k.val + d]'(by rw [len512]; exact hk)) else 0) := by
      intro rem; induction rem with
      | zero =>
        intro k hk p0 p1 cp0 cp1
        have hke : k = 512#usize := UScalar.val_eq_imp _ _ (by change k.val = 512; omega)
        subst hke; refine ⟨p0, p1, ?_, cp0, cp1, by simp, by simp⟩
        unfold f5w24_prover.eval_at_ood_loop1_loop0; rw [loop]; dsimp only
        unfold f5w24_prover.eval_at_ood_loop1_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro k hk p0 p1 cp0 cp1
        have hklt : k.val < 512 := by omega
        let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := range_next_lt k 512#usize (by change k.val < 512; exact hklt) (by decide)
        have hgb := arr_idx basis k (by rw [len512]; exact hklt)
        let i0 := Usize.wrapping_mul 2#usize k
        have hi0 : i0.val = 2 * k.val := by
          unfold i0; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 * k.val ≤ 2 ^ 30; omega))
        let i1 := Usize.wrapping_add i0 1#usize
        have hi1 : i1.val = 2 * k.val + 1 := by
          unfold i1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi0]
          exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 * k.val + 1 ≤ 2 ^ 30; omega))
        have hgm0 := arr_idx col i0 (by rw [len1024, hi0]; omega)
        have hgm1 := arr_idx col i1 (by rw [len1024, hi1]; omega)
        obtain ⟨q1, hq1, cq1, aq1⟩ := f_mul_m31 _ _ (hbas_c ⟨k.val, hklt⟩) (hbase l ⟨i0.val, by omega⟩)
        obtain ⟨p01, hp01, cp01, ap01⟩ := f_add p0 q1 cp0 cq1
        obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul_m31 _ _ (hbas_c ⟨k.val, hklt⟩) (hbase l ⟨i1.val, by omega⟩)
        obtain ⟨p11, hp11, cp11, ap11⟩ := f_add p1 q2 cp1 cq2
        obtain ⟨o0, o1, hrest, co0, co1, ao0, ao1⟩ := ih k1 (by change k.val + 1 + rem = 512; omega) p01 p11 cp01 cp11
        refine ⟨o0, o1, ?_, co0, co1, ?_, ?_⟩
        · have hbody : f5w24_prover.eval_at_ood_loop1_loop0.body basis col { start := k, «end» := 512#usize } p0 p1 =
              Result.ok (ControlFlow.cont ({ start := k1, «end» := 512#usize }, p01, p11)) := by
            unfold f5w24_prover.eval_at_ood_loop1_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hgb, bind_ok, bind_lift]; dsimp only [i0, i1] at hgm0 hgm1
            rw [hgm0, bind_ok, hq1, bind_ok, hp01, bind_ok, bind_lift, bind_lift, hgm1, bind_ok, hq2, bind_ok, hp11, bind_ok]
          unfold f5w24_prover.eval_at_ood_loop1_loop0; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [ao0, ap01, aq1, Finset.sum_range_succ', dite_eq_left (by omega)]
          have hc0 : coeffF ⟨l.val, by omega⟩ ⟨2 * (k.val + 0), by omega⟩ =
              algebraMap M F (absM31 (col.val[i0.val]'(by rw [len1024, hi0]; omega))) := by
            unfold coeffF; rw [dite_eq_left l.isLt]; simp only [col, hi0, Nat.add_zero]
          have hsum_eq : ∑ d ∈ Finset.range rem,
                (if hk : k1.val + d < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * (k1.val + d), by omega⟩ * absF (basis.val[k1.val + d]'(by rw [len512]; exact hk)) else 0) =
              ∑ d ∈ Finset.range rem,
                (if hk : k.val + (d + 1) < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * (k.val + (d + 1)), by omega⟩ * absF (basis.val[k.val + (d + 1)]'(by rw [len512]; exact hk)) else 0) := by
            apply Finset.sum_congr rfl; intro d _
            have heq : k1.val + d = k.val + (d + 1) := by change k.val + 1 + d = k.val + (d + 1); omega
            simp only [heq]
          rw [hc0, hsum_eq]; simp only [col, Nat.add_zero]; ring
        · rw [ao1, ap11, aq2, Finset.sum_range_succ', dite_eq_left (by omega)]
          have hc1 : coeffF ⟨l.val, by omega⟩ ⟨2 * (k.val + 0) + 1, by omega⟩ =
              algebraMap M F (absM31 (col.val[i1.val]'(by rw [len1024, hi1]; omega))) := by
            unfold coeffF; rw [dite_eq_left l.isLt]; simp only [col, hi1, Nat.add_zero]
          have hsum_eq : ∑ d ∈ Finset.range rem,
                (if hk : k1.val + d < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * (k1.val + d) + 1, by omega⟩ * absF (basis.val[k1.val + d]'(by rw [len512]; exact hk)) else 0) =
              ∑ d ∈ Finset.range rem,
                (if hk : k.val + (d + 1) < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * (k.val + (d + 1)) + 1, by omega⟩ * absF (basis.val[k.val + (d + 1)]'(by rw [len512]; exact hk)) else 0) := by
            apply Finset.sum_congr rfl; intro d _
            have heq : k1.val + d = k.val + (d + 1) := by change k.val + 1 + d = k.val + (d + 1); omega
            simp only [heq]
          rw [hc1, hsum_eq]; simp only [col, Nat.add_zero]; ring
    obtain ⟨p0, p1, hok, cp0, cp1, ap0, ap1⟩ := hloop 512 0#usize (by decide) Quintic.ZERO Quintic.ZERO q_zero_c q_zero_c
    refine ⟨p0, p1, hok, cp0, cp1, ?_⟩
    have h0' : ∑ k : Fin 512,
        coeffF ⟨l.val, by omega⟩ ⟨2 * k.val, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) =
      ∑ k : Fin 512,
        coeffF ⟨l.val, by omega⟩ ⟨2 * k.val, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val) := by
      apply Finset.sum_congr rfl; intro k _
      have hmod : (2 * k.val) % 2 = 0 := by omega
      have hdiv : (2 * k.val) / 2 = k.val := by omega
      rw [hbas_v k, circleBasisF, hmod, hdiv]; simp
    have h1' : absF pt.y * ∑ k : Fin 512,
        coeffF ⟨l.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) =
      ∑ k : Fin 512,
        coeffF ⟨l.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val + 1) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
      rw [hbas_v k, circleBasisF, ite_eq_right hmod, hdiv]; ring
    rw [ap0, ap1, q_zero_a, zero_add, zero_add, ← hsplit1024 (coeffF ⟨l.val, by omega⟩), ← h0', ← h1']
    have hl0 : ∑ x ∈ Finset.range 512,
        (if hk : (0#usize).val + x < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * ((0#usize).val + x), by omega⟩ * absF (basis.val[(0#usize).val + x]'(by rw [len512]; exact hk)) else 0) =
      ∑ k : Fin 512, coeffF ⟨l.val, by omega⟩ ⟨2 * k.val, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro k _
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, dite_eq_left k.isLt]
    have hl1 : ∑ x ∈ Finset.range 512,
        (if hk : (0#usize).val + x < 512 then coeffF ⟨l.val, by omega⟩ ⟨2 * ((0#usize).val + x) + 1, by omega⟩ * absF (basis.val[(0#usize).val + x]'(by rw [len512]; exact hk)) else 0) =
      ∑ k : Fin 512, coeffF ⟨l.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro k _
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, dite_eq_left k.isLt]
    rw [hl0, hl1]
  have hdot_ext : ∀ (l : Usize) (hl1 : 27 ≤ l.val) (hl2 : l.val < 30),
      ∃ p0 p1 : Quintic,
        f5w24_prover.eval_at_ood_loop1_loop1 { start := 0#usize, «end» := 512#usize }
          h1_coeffs h2_coeffs d_coeffs basis l Quintic.ZERO Quintic.ZERO = Result.ok (p0, p1) ∧
        CanonF p0 ∧ CanonF p1 ∧
        absF p0 + absF pt.y * absF p1 =
          ∑ j : Fin 1024, coeffF ⟨l.val, hl2⟩ j * circleBasisF (absF pt.x) (absF pt.y) j.val := by
    intro l hl1 hl2
    have hloop : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 512) (p0 p1 : Quintic) (cp0 : CanonF p0) (cp1 : CanonF p1),
        ∃ o0 o1 : Quintic,
          f5w24_prover.eval_at_ood_loop1_loop1 { start := k, «end» := 512#usize }
            h1_coeffs h2_coeffs d_coeffs basis l p0 p1 = Result.ok (o0, o1) ∧
          CanonF o0 ∧ CanonF o1 ∧
          absF o0 = absF p0 + ∑ d ∈ Finset.range rem,
            (if hk : k.val + d < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * (k.val + d), by omega⟩ * absF (basis.val[k.val + d]'(by rw [len512]; exact hk)) else 0) ∧
          absF o1 = absF p1 + ∑ d ∈ Finset.range rem,
            (if hk : k.val + d < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * (k.val + d) + 1, by omega⟩ * absF (basis.val[k.val + d]'(by rw [len512]; exact hk)) else 0) := by
      intro rem; induction rem with
      | zero =>
        intro k hk p0 p1 cp0 cp1
        have hke : k = 512#usize := UScalar.val_eq_imp _ _ (by change k.val = 512; omega)
        subst hke; refine ⟨p0, p1, ?_, cp0, cp1, by simp, by simp⟩
        unfold f5w24_prover.eval_at_ood_loop1_loop1; rw [loop]; dsimp only
        unfold f5w24_prover.eval_at_ood_loop1_loop1.body; rw [range_next_eq, prod_bind_ok, bind_ok]
      | succ rem ih =>
        intro k hk p0 p1 cp0 cp1
        have hklt : k.val < 512 := by omega
        let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
        have hnext := range_next_lt k 512#usize (by change k.val < 512; exact hklt) (by decide)
        let i0 := Usize.wrapping_mul 2#usize k
        have hi0 : i0.val = 2 * k.val := by
          unfold i0; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 * k.val ≤ 2 ^ 30; omega))
        let i1 := Usize.wrapping_add i0 1#usize
        have hi1 : i1.val = 2 * k.val + 1 := by
          unfold i1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi0]
          exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 * k.val + 1 ≤ 2 ^ 30; omega))
        let c0 : Quintic :=
          if l.val = 27 then h1_coeffs.val[i0.val]'(by rw [len1024, hi0]; omega)
          else if l.val = 28 then h2_coeffs.val[i0.val]'(by rw [len1024, hi0]; omega)
          else d_coeffs.val[i0.val]'(by rw [len1024, hi0]; omega)
        let c1 : Quintic :=
          if l.val = 27 then h1_coeffs.val[i1.val]'(by rw [len1024, hi1]; omega)
          else if l.val = 28 then h2_coeffs.val[i1.val]'(by rw [len1024, hi1]; omega)
          else d_coeffs.val[i1.val]'(by rw [len1024, hi1]; omega)
        have hc0_c : CanonF c0 := by unfold c0; split_ifs <;> [exact hh1 ⟨i0.val, by omega⟩; exact hh2 ⟨i0.val, by omega⟩; exact hd ⟨i0.val, by omega⟩]
        have hc1_c : CanonF c1 := by unfold c1; split_ifs <;> [exact hh1 ⟨i1.val, by omega⟩; exact hh2 ⟨i1.val, by omega⟩; exact hd ⟨i1.val, by omega⟩]
        have hgb := arr_idx basis k (by rw [len512]; exact hklt)
        obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul c0 (basis.val[k.val]'(by rw [len512]; exact hklt)) hc0_c (hbas_c ⟨k.val, hklt⟩)
        obtain ⟨p01, hp01, cp01, ap01⟩ := f_add p0 q2 cp0 cq2
        obtain ⟨q4, hq4, cq4, aq4⟩ := f_mul c1 (basis.val[k.val]'(by rw [len512]; exact hklt)) hc1_c (hbas_c ⟨k.val, hklt⟩)
        obtain ⟨p11, hp11, cp11, ap11⟩ := f_add p1 q4 cp1 cq4
        obtain ⟨o0, o1, hrest, co0, co1, ao0, ao1⟩ := ih k1 (by change k.val + 1 + rem = 512; omega) p01 p11 cp01 cp11
        refine ⟨o0, o1, ?_, co0, co1, ?_, ?_⟩
        · have hbody : f5w24_prover.eval_at_ood_loop1_loop1.body h1_coeffs h2_coeffs d_coeffs basis l
              { start := k, «end» := 512#usize } p0 p1 =
              Result.ok (ControlFlow.cont ({ start := k1, «end» := 512#usize }, p01, p11)) := by
            unfold f5w24_prover.eval_at_ood_loop1_loop1.body
            rw [hnext, prod_bind_ok]; dsimp only
            by_cases h27 : l.val = 27
            · have he27 : l = 27#usize := UScalar.val_eq_imp _ _ h27
              have hg0 := arr_idx h1_coeffs i0 (by rw [len1024, hi0]; omega)
              have hg1 := arr_idx h1_coeffs i1 (by rw [len1024, hi1]; omega)
              dsimp only [c0, c1] at hq2 hq4; simp only [h27, ↓reduceIte] at hq2 hq4
              dsimp only [i0, i1] at hg0 hg1 hq2 hq4
              rw [ite_eq_left he27, bind_lift, hg0, bind_ok, prod_bind_ok, hgb, bind_ok, hq2, bind_ok, hp01, bind_ok,
                  ite_eq_left he27, bind_lift, bind_lift, hg1, bind_ok, hq4, bind_ok, hp11, bind_ok]
            · have hne27 : l ≠ 27#usize := fun h => h27 (congrArg UScalar.val h)
              by_cases h28 : l.val = 28
              · have he28 : l = 28#usize := UScalar.val_eq_imp _ _ h28
                have hg0 := arr_idx h2_coeffs i0 (by rw [len1024, hi0]; omega)
                have hg1 := arr_idx h2_coeffs i1 (by rw [len1024, hi1]; omega)
                dsimp only [c0, c1] at hq2 hq4; simp only [h28, ↓reduceIte, show ¬ (28 = 27) by decide] at hq2 hq4
                dsimp only [i0, i1] at hg0 hg1 hq2 hq4
                rw [ite_eq_right hne27, ite_eq_left he28, bind_lift, hg0, bind_ok, prod_bind_ok, hgb, bind_ok, hq2, bind_ok, hp01, bind_ok,
                    ite_eq_right hne27, ite_eq_left he28, bind_lift, bind_lift, hg1, bind_ok, hq4, bind_ok, hp11, bind_ok]
              · have hne28 : l ≠ 28#usize := fun h => h28 (congrArg UScalar.val h)
                have hg0 := arr_idx d_coeffs i0 (by rw [len1024, hi0]; omega)
                have hg1 := arr_idx d_coeffs i1 (by rw [len1024, hi1]; omega)
                dsimp only [c0, c1] at hq2 hq4; simp only [h27, h28, ↓reduceIte] at hq2 hq4
                dsimp only [i0, i1] at hg0 hg1 hq2 hq4
                rw [ite_eq_right hne27, ite_eq_right hne28, bind_lift, hg0, bind_ok, prod_bind_ok, hgb, bind_ok, hq2, bind_ok, hp01, bind_ok,
                    ite_eq_right hne27, ite_eq_right hne28, bind_lift, bind_lift, hg1, bind_ok, hq4, bind_ok, hp11, bind_ok]
          unfold f5w24_prover.eval_at_ood_loop1_loop1; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · rw [ao0, ap01, aq2, Finset.sum_range_succ', dite_eq_left (by omega)]
          have hc0_eq : coeffF ⟨l.val, hl2⟩ ⟨2 * (k.val + 0), by omega⟩ = absF c0 := by
            unfold coeffF c0; rw [dite_eq_right (by omega : ¬ l.val < 27)]
            split_ifs <;> simp only [hi0, Nat.add_zero]
          have hsum_eq : ∑ d ∈ Finset.range rem,
                (if hk : k1.val + d < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * (k1.val + d), by omega⟩ * absF (basis.val[k1.val + d]'(by rw [len512]; exact hk)) else 0) =
              ∑ d ∈ Finset.range rem,
                (if hk : k.val + (d + 1) < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * (k.val + (d + 1)), by omega⟩ * absF (basis.val[k.val + (d + 1)]'(by rw [len512]; exact hk)) else 0) := by
            apply Finset.sum_congr rfl; intro d _
            have heq : k1.val + d = k.val + (d + 1) := by change k.val + 1 + d = k.val + (d + 1); omega
            simp only [heq]
          rw [hc0_eq, hsum_eq]; simp only [Nat.add_zero]; ring
        · rw [ao1, ap11, aq4, Finset.sum_range_succ', dite_eq_left (by omega)]
          have hc1_eq : coeffF ⟨l.val, hl2⟩ ⟨2 * (k.val + 0) + 1, by omega⟩ = absF c1 := by
            unfold coeffF c1; rw [dite_eq_right (by omega : ¬ l.val < 27)]
            split_ifs <;> simp only [hi1, Nat.add_zero]
          have hsum_eq : ∑ d ∈ Finset.range rem,
                (if hk : k1.val + d < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * (k1.val + d) + 1, by omega⟩ * absF (basis.val[k1.val + d]'(by rw [len512]; exact hk)) else 0) =
              ∑ d ∈ Finset.range rem,
                (if hk : k.val + (d + 1) < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * (k.val + (d + 1)) + 1, by omega⟩ * absF (basis.val[k.val + (d + 1)]'(by rw [len512]; exact hk)) else 0) := by
            apply Finset.sum_congr rfl; intro d _
            have heq : k1.val + d = k.val + (d + 1) := by change k.val + 1 + d = k.val + (d + 1); omega
            simp only [heq]
          rw [hc1_eq, hsum_eq]; simp only [Nat.add_zero]; ring
    obtain ⟨p0, p1, hok, cp0, cp1, ap0, ap1⟩ := hloop 512 0#usize (by decide) Quintic.ZERO Quintic.ZERO q_zero_c q_zero_c
    refine ⟨p0, p1, hok, cp0, cp1, ?_⟩
    have h0' : ∑ k : Fin 512,
        coeffF ⟨l.val, hl2⟩ ⟨2 * k.val, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) =
      ∑ k : Fin 512,
        coeffF ⟨l.val, hl2⟩ ⟨2 * k.val, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val) := by
      apply Finset.sum_congr rfl; intro k _
      have hmod : (2 * k.val) % 2 = 0 := by omega
      have hdiv : (2 * k.val) / 2 = k.val := by omega
      rw [hbas_v k, circleBasisF, hmod, hdiv]; simp
    have h1' : absF pt.y * ∑ k : Fin 512,
        coeffF ⟨l.val, hl2⟩ ⟨2 * k.val + 1, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) =
      ∑ k : Fin 512,
        coeffF ⟨l.val, hl2⟩ ⟨2 * k.val + 1, by omega⟩ * circleBasisF (absF pt.x) (absF pt.y) (2 * k.val + 1) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
      rw [hbas_v k, circleBasisF, ite_eq_right hmod, hdiv]; ring
    rw [ap0, ap1, q_zero_a, zero_add, zero_add, ← hsplit1024 (coeffF ⟨l.val, hl2⟩), ← h0', ← h1']
    have hl0 : ∑ x ∈ Finset.range 512,
        (if hk : (0#usize).val + x < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * ((0#usize).val + x), by omega⟩ * absF (basis.val[(0#usize).val + x]'(by rw [len512]; exact hk)) else 0) =
      ∑ k : Fin 512, coeffF ⟨l.val, hl2⟩ ⟨2 * k.val, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro k _
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, dite_eq_left k.isLt]
    have hl1 : ∑ x ∈ Finset.range 512,
        (if hk : (0#usize).val + x < 512 then coeffF ⟨l.val, hl2⟩ ⟨2 * ((0#usize).val + x) + 1, by omega⟩ * absF (basis.val[(0#usize).val + x]'(by rw [len512]; exact hk)) else 0) =
      ∑ k : Fin 512, coeffF ⟨l.val, hl2⟩ ⟨2 * k.val + 1, by omega⟩ * absF (basis.val[k.val]'(by rw [len512]; exact k.isLt)) := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro k _
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, dite_eq_left k.isLt]
    rw [hl0, hl1]
  -- Outer loop over l = 0..29
  have houter : ∀ (rem : ℕ) (l : Usize) (_ : l.val + rem = 30) (out : Array Quintic 30#usize)
      (ho_c : ∀ k : Fin 30, CanonF (out.val[k.val]'(by rw [len30]; exact k.isLt)))
      (ho_v : ∀ k : Fin 30, k.val < l.val → absF (out.val[k.val]'(by rw [len30]; exact k.isLt)) =
        ∑ j : Fin 1024, coeffF k j * circleBasisF (absF pt.x) (absF pt.y) j.val),
      ∃ out1 : Array Quintic 30#usize,
        f5w24_prover.eval_at_ood_loop1 { start := l, «end» := COLS } base_coeffs h1_coeffs h2_coeffs d_coeffs
          pt.y basis out = Result.ok out1 ∧
        (∀ k : Fin 30, CanonF (out1.val[k.val]'(by rw [len30]; exact k.isLt))) ∧
        ∀ k : Fin 30, absF (out1.val[k.val]'(by rw [len30]; exact k.isLt)) =
          ∑ j : Fin 1024, coeffF k j * circleBasisF (absF pt.x) (absF pt.y) j.val := by
    intro rem; induction rem with
    | zero =>
      intro l hl out ho_c ho_v
      have hle : l = COLS := UScalar.val_eq_imp _ _ (by rw [COLS]; change l.val = 30; omega)
      subst hle; refine ⟨out, ?_, ho_c, fun k => ho_v k (by rw [COLS]; exact k.isLt)⟩
      unfold f5w24_prover.eval_at_ood_loop1; rw [loop]; dsimp only
      unfold f5w24_prover.eval_at_ood_loop1.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro l hl out ho_c ho_v
      have hllt : l.val < 30 := by omega
      let l1 : Usize := UScalar.ofNatCore (l.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt l COLS (by rw [COLS]; exact hllt) (by rw [COLS]; decide)
      have hstep : ∃ (val : Quintic) (out_m : Array Quintic 30#usize),
          f5w24_prover.eval_at_ood_loop1.body base_coeffs h1_coeffs h2_coeffs d_coeffs pt.y basis
            { start := l, «end» := COLS } out = Result.ok (ControlFlow.cont ({ start := l1, «end» := COLS }, out_m)) ∧
          out_m.val = out.val.set l.val val ∧ CanonF val ∧
          absF val = ∑ j : Fin 1024, coeffF ⟨l.val, hllt⟩ j * circleBasisF (absF pt.x) (absF pt.y) j.val := by
        by_cases h27 : l.val < 27
        · have hgb := arr_idx base_coeffs l (by rw [len27]; exact h27)
          obtain ⟨p0, p1, hdp, cp0, cp1, adp⟩ := hdot_base ⟨l.val, h27⟩
          obtain ⟨q1, hq1, cq1, aq1⟩ := f_mul pt.y p1 hy cp1
          obtain ⟨q2, hq2, cq2, aq2⟩ := f_add p0 q1 cp0 cq1
          obtain ⟨out_m, hup, hom_v⟩ := arr_upd out l q2 (by rw [len30]; exact hllt)
          refine ⟨q2, out_m, ?_, hom_v, cq2, by rw [aq2, aq1, adp]⟩
          unfold f5w24_prover.eval_at_ood_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [ite_eq_left (show l < 27#usize from h27), hgb, bind_ok, hdp, prod_bind_ok, hq1, bind_ok, hq2, bind_ok, hup, bind_ok]
        · obtain ⟨p0, p1, hdp, cp0, cp1, adp⟩ := hdot_ext l (by omega) hllt
          obtain ⟨q1, hq1, cq1, aq1⟩ := f_mul pt.y p1 hy cp1
          obtain ⟨q2, hq2, cq2, aq2⟩ := f_add p0 q1 cp0 cq1
          obtain ⟨out_m, hup, hom_v⟩ := arr_upd out l q2 (by rw [len30]; exact hllt)
          refine ⟨q2, out_m, ?_, hom_v, cq2, by rw [aq2, aq1, adp]⟩
          unfold f5w24_prover.eval_at_ood_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [ite_eq_right (show ¬ l < 27#usize from h27), hdp, prod_bind_ok, hq1, bind_ok, hq2, bind_ok, hup, bind_ok]
      obtain ⟨val, out_m, hbody, hom_v, cval, aval⟩ := hstep
      have hom_at : ∀ k : Fin 30, out_m.val[k.val]'(by rw [len30]; exact k.isLt) =
          if k.val = l.val then val else out.val[k.val]'(by rw [len30]; exact k.isLt) := fun k => by
        by_cases hkl : k.val = l.val
        · rw [ite_eq_left hkl]; simp [hom_v, hkl]
        · rw [ite_eq_right hkl]; simp [hom_v, List.getElem_set_ne (Ne.symm hkl)]
      obtain ⟨out1, hrest, ho1_c, ho1_v⟩ := ih l1 (by change l.val + 1 + rem = 30; omega) out_m
        (fun k => by rw [hom_at k]; split_ifs <;> [exact cval; exact ho_c k])
        (fun k hk => by
          rw [hom_at k]; by_cases hkl : k.val = l.val
          · rw [ite_eq_left hkl, aval]; congr 1; funext j
            congr 1; congr 1; exact Fin.ext hkl.symm
          · rw [ite_eq_right hkl]; exact ho_v k (by change k.val < l.val + 1 at hk; omega))
      refine ⟨out1, ?_, ho1_c, ho1_v⟩
      unfold f5w24_prover.eval_at_ood_loop1; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have hrep0_get : ∀ (k : ℕ) (hk : k < (Array.repeat 30#usize Quintic.ZERO).val.length),
      (Array.repeat 30#usize Quintic.ZERO).val[k]'hk = Quintic.ZERO := fun k hk => by
    have : (Array.repeat 30#usize Quintic.ZERO).val = List.replicate 30 Quintic.ZERO := by
      simp [Array.repeat_val]
    exact (List.getElem_of_eq this hk).trans (List.getElem_replicate _)
  obtain ⟨out, hout, hoc, hov⟩ := houter 30 0#usize (by decide) (Array.repeat 30#usize Quintic.ZERO)
    (fun k => by rw [hrep0_get]; exact q_zero_c) (fun _ h => by simp at h)
  refine ⟨out, ?_, hoc, hov⟩
  unfold f5w24_prover.eval_at_ood; dsimp only; rw [hbas_ok, bind_ok, hout]

/-! ### 2. `combine` refinement -/

/-- **Headline `combine` refinement**: computes `q[j] = ∑ l : Fin 30, gp[l] * coeff[l][j]`
assuming `absG gp[0] = 1` (as guaranteed by `TranscriptF5.sample_affine_g`). -/
theorem combine_refines
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (l : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[l.val]'(by rw [len27]; exact l.isLt)).val[j.val]'(by rw [len1024]; exact j.isLt)))
    (hh1 : ∀ j : Fin 1024, CanonF (h1_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt)))
    (hh2 : ∀ j : Fin 1024, CanonF (h2_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt)))
    (hd : ∀ j : Fin 1024, CanonF (d_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt)))
    (gp : Array Decic 30#usize)
    (hgp : ∀ l : Fin 30, CanonG (gp.val[l.val]'(by rw [len30]; exact l.isLt)))
    (hgp0 : absG (gp.val[0]'(by rw [len30]; decide)) = 1) :
    let coeffF : Fin 30 → Fin 1024 → F := fun l j =>
      if h27 : l.val < 27 then
        algebraMap M F (absM31 ((base_coeffs.val[l.val]'(by rw [len27]; exact h27)).val[j.val]'(by rw [len1024]; exact j.isLt)))
      else if l.val = 27 then absF (h1_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
      else if l.val = 28 then absF (h2_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
      else absF (d_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
    ∃ q : alloc.vec.Vec Decic,
      f5w24_prover.combine base_coeffs h1_coeffs h2_coeffs d_coeffs gp = Result.ok q ∧
      ∃ (hq_len : q.val.length = 1024),
        (∀ j : Fin 1024, CanonG (q.val[j.val]'(by have := j.isLt; omega))) ∧
        ∀ j : Fin 1024, absG (q.val[j.val]'(by have := j.isLt; omega)) =
          ∑ l : Fin 30, absG (gp.val[l.val]'(by rw [len30]; exact l.isLt)) * algebraMap F G (coeffF l j) := by
  dsimp only
  let coeffF : Fin 30 → Fin 1024 → F := fun l j =>
    if h27 : l.val < 27 then
      algebraMap M F (absM31 ((base_coeffs.val[l.val]'(by rw [len27]; exact h27)).val[j.val]'(by rw [len1024]; exact j.isLt)))
    else if l.val = 27 then absF (h1_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
    else if l.val = 28 then absF (h2_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
    else absF (d_coeffs.val[j.val]'(by rw [len1024]; exact j.isLt))
  have hinner : ∀ (j : Usize) (hj : j.val < 1024) (rem : ℕ) (l : Usize) (_ : l.val + rem = 27)
      (acc : Decic) (cacc : CanonG acc),
      ∃ out : Decic,
        f5w24_prover.combine_loop0_loop0 { start := l, «end» := 27#usize } base_coeffs gp j acc = Result.ok out ∧
        CanonG out ∧
        absG out = absG acc + ∑ d ∈ Finset.range rem,
          if hlt : l.val + d < 27 then
            absG (gp.val[l.val + d]'(by rw [len30]; omega)) * algebraMap F G (coeffF ⟨l.val + d, by omega⟩ ⟨j.val, hj⟩)
          else 0 := by
    intro j hj rem; induction rem with
    | zero =>
      intro l hl acc cacc
      have hle : l = 27#usize := UScalar.val_eq_imp _ _ (by change l.val = 27; omega)
      subst hle; refine ⟨acc, ?_, cacc, by simp⟩
      unfold f5w24_prover.combine_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.combine_loop0_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro l hl acc cacc
      have hllt : l.val < 27 := by omega
      let l1 : Usize := UScalar.ofNatCore (l.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt l 27#usize (by change l.val < 27; exact hllt) (by decide)
      have hgg := arr_idx gp l (by rw [len30]; omega)
      have hgb := arr_idx base_coeffs l (by rw [len27]; exact hllt)
      have hgm := arr_idx (base_coeffs.val[l.val]'(by rw [len27]; exact hllt)) j (by rw [len1024]; exact hj)
      obtain ⟨d1, hd1, cd1, ad1⟩ := g_mul_m31 _ _ (hgp ⟨l.val, by omega⟩) (hbase ⟨l.val, hllt⟩ ⟨j.val, hj⟩)
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := g_add acc d1 cacc cd1
      obtain ⟨out, hrest, cout, aout⟩ := ih l1 (by change l.val + 1 + rem = 27; omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.combine_loop0_loop0.body base_coeffs gp j { start := l, «end» := 27#usize } acc =
            Result.ok (ControlFlow.cont ({ start := l1, «end» := 27#usize }, acc1)) := by
          unfold f5w24_prover.combine_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgg, bind_ok, hgb, bind_ok, hgm, bind_ok, hd1, bind_ok, hacc1, bind_ok]
        unfold f5w24_prover.combine_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, ad1, Finset.sum_range_succ', dite_eq_left (by omega)]
        have hterm0 : algebraMap F G (coeffF ⟨l.val + 0, by omega⟩ ⟨j.val, hj⟩) =
            algebraMap M G (absM31 ((base_coeffs.val[l.val]'(by rw [len27]; exact hllt)).val[j.val]'(by rw [len1024]; exact hj))) := by
          unfold coeffF; rw [dite_eq_left (by omega)]; simp [IsScalarTower.algebraMap_apply M F G]
        have hrest_eq : ∑ d ∈ Finset.range rem,
              (if hlt : l1.val + d < 27 then
                absG (gp.val[l1.val + d]'(by rw [len30]; omega)) * algebraMap F G (coeffF ⟨l1.val + d, by omega⟩ ⟨j.val, hj⟩) else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : l.val + (d + 1) < 27 then
                absG (gp.val[l.val + (d + 1)]'(by rw [len30]; omega)) * algebraMap F G (coeffF ⟨l.val + (d + 1), by omega⟩ ⟨j.val, hj⟩) else 0) := by
          apply Finset.sum_congr rfl; intro d _
          have heq : l1.val + d = l.val + (d + 1) := by change l.val + 1 + d = l.val + (d + 1); omega
          simp only [heq]
        rw [hterm0, hrest_eq]; simp only [Nat.add_zero, IsScalarTower.algebraMap_apply M F G]; ring
  have houter : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024) (q : alloc.vec.Vec Decic)
      (hq_len : q.val.length = 1024)
      (hq_c : ∀ k : Fin 1024, CanonG (q.val[k.val]'(by omega)))
      (hq_v : ∀ k : Fin 1024, k.val < j.val → absG (q.val[k.val]'(by omega)) =
        ∑ l : Fin 30, absG (gp.val[l.val]'(by rw [len30]; exact l.isLt)) * algebraMap F G (coeffF l k)),
      ∃ q1 : alloc.vec.Vec Decic,
        f5w24_prover.combine_loop0 { start := j, «end» := 1024#usize } base_coeffs h1_coeffs h2_coeffs d_coeffs gp q = Result.ok q1 ∧
        ∃ (hq1_len : q1.val.length = 1024),
          (∀ k : Fin 1024, CanonG (q1.val[k.val]'(by have := k.isLt; omega))) ∧
          ∀ k : Fin 1024, absG (q1.val[k.val]'(by have := k.isLt; omega)) =
            ∑ l : Fin 30, absG (gp.val[l.val]'(by rw [len30]; exact l.isLt)) * algebraMap F G (coeffF l k) := by
    intro rem; induction rem with
    | zero =>
      intro j hj q hq_len hq_c hq_v
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje; refine ⟨q, ?_, hq_len, hq_c, fun k => hq_v k k.isLt⟩
      unfold f5w24_prover.combine_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.combine_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj q hq_len hq_c hq_v
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      have hgb0 := arr_idx base_coeffs 0#usize (by rw [len27]; decide)
      have hgm0 := arr_idx (base_coeffs.val[(0#usize).val]'(by rw [len27]; decide)) j (by rw [len1024]; exact hjlt)
      have g_from_m31 : ∀ m : M31, CanonM31 m →
          ∃ d : Decic, Decic.from_m31 m = Result.ok d ∧ CanonG d ∧ absG d = algebraMap M G (absM31 m) := by
        intro m hm
        obtain ⟨q, hq_ok, cq, aq⟩ := f_from_m31 m hm
        refine ⟨{ lo := q, hi := Quintic.ZERO }, ?_, ⟨cq, q_zero_c⟩, ?_⟩
        · unfold Decic.from_m31; rw [hq_ok, bind_ok]
        · simp [absG, q_zero_a, aq, IsScalarTower.algebraMap_apply M F G]
      obtain ⟨acc0, hacc0, cacc0, aacc0⟩ := g_from_m31 ((base_coeffs.val[(0#usize).val]'(by rw [len27]; decide)).val[j.val]'(by rw [len1024]; exact hjlt)) (hbase ⟨0, by decide⟩ ⟨j.val, hjlt⟩)
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := hinner j hjlt 26 1#usize (by decide) acc0 cacc0
      have hgp27 := arr_idx gp 27#usize (by rw [len30]; decide)
      have hgh1 := arr_idx h1_coeffs j (by rw [len1024]; exact hjlt)
      obtain ⟨d1, hd1, cd1, ad1⟩ := g_mul_f (gp.val[(27#usize).val]'(by rw [len30]; decide)) (h1_coeffs.val[j.val]'(by rw [len1024]; exact hjlt)) (hgp ⟨27, by decide⟩) (hh1 ⟨j.val, hjlt⟩)
      obtain ⟨acc2, hacc2, cacc2, aacc2⟩ := g_add acc1 d1 cacc1 cd1
      have hgp28 := arr_idx gp 28#usize (by rw [len30]; decide)
      have hgh2 := arr_idx h2_coeffs j (by rw [len1024]; exact hjlt)
      obtain ⟨d3, hd3, cd3, ad3⟩ := g_mul_f (gp.val[(28#usize).val]'(by rw [len30]; decide)) (h2_coeffs.val[j.val]'(by rw [len1024]; exact hjlt)) (hgp ⟨28, by decide⟩) (hh2 ⟨j.val, hjlt⟩)
      obtain ⟨acc3, hacc3, cacc3, aacc3⟩ := g_add acc2 d3 cacc2 cd3
      have hgp29 := arr_idx gp 29#usize (by rw [len30]; decide)
      have hgd := arr_idx d_coeffs j (by rw [len1024]; exact hjlt)
      obtain ⟨d5, hd5, cd5, ad5⟩ := g_mul_f (gp.val[(29#usize).val]'(by rw [len30]; decide)) (d_coeffs.val[j.val]'(by rw [len1024]; exact hjlt)) (hgp ⟨29, by decide⟩) (hd ⟨j.val, hjlt⟩)
      obtain ⟨acc4, hacc4, cacc4, aacc4⟩ := g_add acc3 d5 cacc3 cd5
      have hmut := vec_idx_mut q j (by omega)
      let q_m := alloc.vec.Vec.set q j acc4
      have hqm_len : q_m.val.length = 1024 := by simp [q_m, hq_len]
      have hqm_at : ∀ k : Fin 1024, q_m.val[k.val]'(by omega) =
          if k.val = j.val then acc4 else q.val[k.val]'(by omega) := fun k => by
        by_cases hkj : k.val = j.val
        · rw [ite_eq_left hkj]; simp [q_m, hkj]
        · rw [ite_eq_right hkj]; simp [q_m, List.getElem_set_ne (Ne.symm hkj)]
      have hacc4_eq : absG acc4 = ∑ l : Fin 30, absG (gp.val[l.val]'(by rw [len30]; exact l.isLt)) *
          algebraMap F G (coeffF l ⟨j.val, hjlt⟩) := by
        rw [aacc4, aacc3, aacc2, aacc1, aacc0, ad1, ad3, ad5]
        -- Partition Fin 30 into 0, 1..26, 27, 28, 29
        have hpart : ∑ l : Fin 30, absG (gp.val[l.val]'(by rw [len30]; exact l.isLt)) * algebraMap F G (coeffF l ⟨j.val, hjlt⟩) =
            (absG (gp.val[0]'(by rw [len30]; decide)) * algebraMap F G (coeffF ⟨0, by decide⟩ ⟨j.val, hjlt⟩)) +
            (∑ d ∈ Finset.range 26, if hlt : 1 + d < 27 then absG (gp.val[1 + d]'(by rw [len30]; omega)) * algebraMap F G (coeffF ⟨1 + d, by omega⟩ ⟨j.val, hjlt⟩) else 0) +
            (absG (gp.val[27]'(by rw [len30]; decide)) * algebraMap F G (coeffF ⟨27, by decide⟩ ⟨j.val, hjlt⟩)) +
            (absG (gp.val[28]'(by rw [len30]; decide)) * algebraMap F G (coeffF ⟨28, by decide⟩ ⟨j.val, hjlt⟩)) +
            (absG (gp.val[29]'(by rw [len30]; decide)) * algebraMap F G (coeffF ⟨29, by decide⟩ ⟨j.val, hjlt⟩)) := by
          have hlhs : ∑ l : Fin 30, absG (gp.val[l.val]'(by rw [len30]; exact l.isLt)) * algebraMap F G (coeffF l ⟨j.val, hjlt⟩) =
              ∑ l ∈ Finset.range 30, if hl : l < 30 then absG (gp.val[l]'(by rw [len30]; exact hl)) * algebraMap F G (coeffF ⟨l, hl⟩ ⟨j.val, hjlt⟩) else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun l _ => by rw [dite_eq_left l.isLt]
          let g30 : ℕ → G := fun l => if hl : l < 30 then absG (gp.val[l]'(by rw [len30]; exact hl)) * algebraMap F G (coeffF ⟨l, hl⟩ ⟨j.val, hjlt⟩) else 0
          have h30 : ∑ l ∈ Finset.range 30, g30 l =
              (g30 0 + ∑ d ∈ Finset.range 26, g30 (1 + d)) + g30 27 + g30 28 + g30 29 := by
            have h1 : ∑ l ∈ Finset.range 30, g30 l = ∑ l ∈ Finset.range 27, g30 l + g30 27 + g30 28 + g30 29 := by
              rw [show (30 : ℕ) = 29 + 1 from rfl, Finset.sum_range_succ,
                  show (29 : ℕ) = 28 + 1 from rfl, Finset.sum_range_succ,
                  show (28 : ℕ) = 27 + 1 from rfl, Finset.sum_range_succ]
            have h2 : ∑ l ∈ Finset.range 27, g30 l = g30 0 + ∑ d ∈ Finset.range 26, g30 (1 + d) := by
              rw [show (27 : ℕ) = 1 + 26 from rfl, Finset.sum_range_add, Finset.sum_range_one]
            rw [h1, h2]
          have hmid : ∑ d ∈ Finset.range 26, g30 (1 + d) =
              ∑ d ∈ Finset.range 26,
                if hlt : 1 + d < 27 then absG (gp.val[1 + d]'(by rw [len30]; omega)) * algebraMap F G (coeffF ⟨1 + d, by omega⟩ ⟨j.val, hjlt⟩) else 0 :=
            Finset.sum_congr rfl fun d hd => by
              have hd' : d < 26 := Finset.mem_range.mp hd
              simp [g30, show 1 + d < 27 by omega, show 1 + d < 30 by omega]
          rw [hlhs]; change ∑ l ∈ Finset.range 30, g30 l = _
          rw [h30, hmid]
          simp only [g30, show (0 : ℕ) < 30 by decide, show (27 : ℕ) < 30 by decide, show (28 : ℕ) < 30 by decide, show (29 : ℕ) < 30 by decide, ↓reduceDIte]
        rw [hpart, hgp0, one_mul]
        have h0 : algebraMap F G (coeffF ⟨0, by decide⟩ ⟨j.val, hjlt⟩) =
            algebraMap M G (absM31 ((base_coeffs.val[0]'(by rw [len27]; decide)).val[j.val]'(by rw [len1024]; exact hjlt))) := by
          unfold coeffF; simp [IsScalarTower.algebraMap_apply M F G]
        have h27 : coeffF ⟨27, by decide⟩ ⟨j.val, hjlt⟩ = absF (h1_coeffs.val[j.val]'(by rw [len1024]; exact hjlt)) := by unfold coeffF; simp
        have h28 : coeffF ⟨28, by decide⟩ ⟨j.val, hjlt⟩ = absF (h2_coeffs.val[j.val]'(by rw [len1024]; exact hjlt)) := by unfold coeffF; simp
        have h29 : coeffF ⟨29, by decide⟩ ⟨j.val, hjlt⟩ = absF (d_coeffs.val[j.val]'(by rw [len1024]; exact hjlt)) := by unfold coeffF; simp
        have h0_eq : absG acc0 = algebraMap M G (absM31 ((base_coeffs.val[0]'(by rw [len27]; decide)).val[j.val]'(by rw [len1024]; exact hjlt))) := aacc0
        rw [h0, h27, h28, h29]
        have hsum1 : ∑ x ∈ Finset.range 26,
            (if h : (1#usize).val + x < 27 then absG (gp.val[(1#usize).val + x]'(by rw [len30]; omega)) * algebraMap F G (coeffF ⟨(1#usize).val + x, by omega⟩ ⟨j.val, hjlt⟩) else 0) =
          ∑ x ∈ Finset.range 26,
            (if h : 1 + x < 27 then absG (gp.val[1 + x]'(by rw [len30]; omega)) * algebraMap F G (coeffF ⟨1 + x, by omega⟩ ⟨j.val, hjlt⟩) else 0) :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [hsum1]
        have heq0 : (0#usize).val = 0 := rfl
        have heq27 : (27#usize).val = 27 := rfl
        have heq28 : (28#usize).val = 28 := rfl
        have heq29 : (29#usize).val = 29 := rfl
        simp only [heq0, heq27, heq28, heq29]
      obtain ⟨q1, hrest, hq1_l, hq1_c, hq1_v⟩ := ih j1 (by change j.val + 1 + rem = 1024; omega) q_m hqm_len
        (fun k => by rw [hqm_at k]; split_ifs <;> [exact cacc4; exact hq_c k])
        (fun k hk => by
          rw [hqm_at k]; by_cases hkj : k.val = j.val
          · rw [ite_eq_left hkj, hacc4_eq]
            have hk_eq : k = ⟨j.val, hjlt⟩ := Fin.ext hkj
            rw [hk_eq]
          · rw [ite_eq_right hkj]; exact hq_v k (by change k.val < j.val + 1 at hk; omega))
      refine ⟨q1, ?_, hq1_l, hq1_c, hq1_v⟩
      have hbody : f5w24_prover.combine_loop0.body base_coeffs h1_coeffs h2_coeffs d_coeffs gp
          { start := j, «end» := 1024#usize } q = Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, q_m)) := by
        unfold f5w24_prover.combine_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgb0, bind_ok, hgm0, bind_ok, hacc0, bind_ok, hacc1, bind_ok,
            hgp27, bind_ok, hgh1, bind_ok, hd1, bind_ok, hacc2, bind_ok,
            hgp28, bind_ok, hgh2, bind_ok, hd3, bind_ok, hacc3, bind_ok,
            hgp29, bind_ok, hgd, bind_ok, hd5, bind_ok, hacc4, bind_ok, hmut, prod_bind_ok]
      unfold f5w24_prover.combine_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨q0, hq0_ok, hq0_v⟩ := vec_from_elem_decic_ok Decic.ZERO 1024#usize
  have hq0_len : q0.val.length = 1024 := by rw [hq0_v]; simp
  obtain ⟨q1, hq1_ok, hq1_l, hq1_c, hq1_v⟩ := houter 1024 0#usize (by decide) q0 hq0_len
    (fun k => by simp only [hq0_v, List.getElem_replicate]; exact g_zero_canon)
    (fun _ hk => by simp at hk)
  refine ⟨q1, ?_, hq1_l, hq1_c, hq1_v⟩
  unfold f5w24_prover.combine; rw [hq0_ok, bind_ok]; exact hq1_ok

/-! ### 3. `PointWeightsF5W24.{new, raw, materialize, dual_raw_g}` and `inactive_sum_g` -/

/-- Exact boolean indicator for S2 inactive coefficient slots (`kind = 0` in `PointWeightsF5W24.raw`). -/
def s2InactiveBit (j : ℕ) : Bool :=
  if h : j < 1024 then
    let g := (f5w24_weights.S2_INACTIVE_GROUPS.val[j / 16]'(by
      rw [f5w24_weights.S2_INACTIVE_GROUPS.property]; change j / 16 < 64; omega)).val
    let m := f5w24_weights.S2_INACTIVE_MASKS.val[g % 12]'(by
      rw [f5w24_weights.S2_INACTIVE_MASKS.property]; change g % 12 < 12; omega)
    ((m.val / 2 ^ (j % 16)) % 2) != 0
  else false

/-- Pure mathematical raw weight `W(kind, j)` for `kind ∈ Fin 8` and `j < 1024` at sumcheck point `alpha`
and 3 OOD circle points `zs`. Matches `Priv/P12/Folds.lean`'s `full` and `V2.ZK3.Concrete.weights`. -/
def rawWeightF (alpha : Fin 10 → F) (zs : Fin 3 → F × F) (kind j : ℕ) : F :=
  if kind = 0 then if s2InactiveBit j then 1 else 0
  else if kind = 1 then mleWeight alpha (tauRowNat j)
  else if kind = 2 then mleWeight (succPointF alpha) (tauRowNat j)
  else if kind = 3 then mleWeight (xor12PointF alpha) (tauRowNat j)
  else if kind = 4 then
    if hc : j % 16 < 14 ∧ ((64 ≤ j ∧ j ≤ 319) ∨ (960 ≤ j ∧ j ≤ 1023)) then
      let coord : Fin 10 := ⟨if j < 320 then (j - 64) / 32 else 8 + (j - 960) / 32, by split_ifs <;> rcases hc.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩
      alpha coord ^ (j % 16 + 14 * ((j / 16) % 2))
    else 0
  else if hk : 5 ≤ kind ∧ kind ≤ 7 then
    let p := zs ⟨kind - 5, by omega⟩
    circleBasisF p.1 p.2 j
  else 0

/-- Combined kappa-polynomial weight `∑_{k=0}^7 kappa^k * rawWeightF alpha zs k j`. -/
def combinedWeightF (alpha : Fin 10 → F) (zs : Fin 3 → F × F) (kappa : F) (j : ℕ) : F :=
  ∑ k : Fin 8, rawWeightF alpha zs k.val j * kappa ^ k.val

/-- Invariant on a constructed `PointWeightsF5W24`. -/
def PointWeightsInv (alpha : Fin 10 → F) (zs : Fin 3 → F × F) (w : f5w24_weights.PointWeightsF5W24) : Prop :=
  w.wide_factors.val.length = 60 ∧
  (∀ idx (hidx : idx < w.wide_factors.val.length), CanonF (w.wide_factors.val[idx]'hidx)) ∧
  (∀ (k : Fin 3) (d : Fin 5) (c : Fin 4) (hlt : 20 * k.val + 4 * d.val + c.val < w.wide_factors.val.length),
    let p := zs k
    absF (w.wide_factors.val[20 * k.val + 4 * d.val + c.val]'hlt) =
      if d.val = 0 then
        (if c.val % 2 = 0 then 1 else p.2) * (if c.val / 2 = 0 then 1 else p.1)
      else
        (if c.val % 2 = 0 then 1 else iterDoubleF (2 * d.val - 1) p.1) *
        (if c.val / 2 = 0 then 1 else iterDoubleF (2 * d.val) p.1)) ∧
  (∀ (p : Fin 3) (i : Fin 10),
    CanonF ((w.points.val[p.val]'(by rw [len3]; exact p.isLt)).val[i.val]'(by rw [len10]; exact i.isLt))) ∧
  (∀ (p : Fin 3) (i : Fin 10),
    absF ((w.points.val[p.val]'(by rw [len3]; exact p.isLt)).val[i.val]'(by rw [len10]; exact i.isLt)) =
      if p.val = 0 then alpha i else if p.val = 1 then succPointF alpha i else xor12PointF alpha i)

/-- **Headline `PointWeightsF5W24.new` refinement**: discharges `Err Allocation` using
`TryReserveExactSpec` and establishes `PointWeightsInv`. -/
theorem point_weights_new_refines (htr : TryReserveExactSpec)
    (alpha : Array Quintic 10#usize) (ha : ∀ i : Fin 10, CanonF (alpha.val[i.val]'(by rw [len10]; exact i.isLt)))
    (z : Array QuinticCirclePoint 3#usize)
    (hz : ∀ k : Fin 3, CanonF (z.val[k.val]'(by rw [len3]; exact k.isLt)).x ∧
                       CanonF (z.val[k.val]'(by rw [len3]; exact k.isLt)).y) :
    let af : Fin 10 → F := fun i => absF (alpha.val[i.val]'(by rw [len10]; exact i.isLt))
    let zs : Fin 3 → F × F := fun k => (absF (z.val[k.val]'(by rw [len3]; exact k.isLt)).x,
                                        absF (z.val[k.val]'(by rw [len3]; exact k.isLt)).y)
    ∃ w : f5w24_weights.PointWeightsF5W24,
      f5w24_weights.PointWeightsF5W24.new alpha z = Result.ok (core.result.Result.Ok w) ∧
      PointWeightsInv af zs w := by
  dsimp only
  let af : Fin 10 → F := fun i => absF (alpha.val[i.val]'(by rw [len10]; exact i.isLt))
  let zs : Fin 3 → F × F := fun k => (absF (z.val[k.val]'(by rw [len3]; exact k.isLt)).x,
                                      absF (z.val[k.val]'(by rw [len3]; exact k.isLt)).y)
  obtain ⟨wf0, hwf0_ok, hwf0_v⟩ := heap_filled_ok Quintic.Insts.CoreMarkerCopy htr .quintic 60#usize (by decide) Quintic.ZERO rfl
  have hwf0_len : wf0.val.length = 60 := by rw [hwf0_v, List.length_replicate]; rfl
  -- Inner loop d = 1..4 for fixed k < 3
  have hinner : ∀ (k : Fin 3) (base : Usize) (hbase : base.val = 20 * k.val)
      (rem : ℕ) (d : Usize) (_ : 1 ≤ d.val) (_ : d.val + rem = 5)
      (x : Quintic) (hx_c : CanonF x) (hx_a : absF x = iterDoubleF (2 * d.val - 1) (zs k).1)
      (wf : alloc.vec.Vec Quintic) (hwf_l : wf.val.length = 60)
      (hwf_c : ∀ idx (hidx : idx < 60), CanonF (wf.val[idx]'(by omega)))
      (hwf_prev : ∀ (k' : Fin 3) (d' : Fin 5) (c : Fin 4),
        (k'.val < k.val ∨ (k'.val = k.val ∧ d'.val < d.val)) →
        absF (wf.val[20 * k'.val + 4 * d'.val + c.val]'(by have := k'.isLt; have := d'.isLt; have := c.isLt; omega)) =
          if d'.val = 0 then (if c.val % 2 = 0 then 1 else (zs k').2) * (if c.val / 2 = 0 then 1 else (zs k').1)
          else (if c.val % 2 = 0 then 1 else iterDoubleF (2 * d'.val - 1) (zs k').1) *
               (if c.val / 2 = 0 then 1 else iterDoubleF (2 * d'.val) (zs k').1)),
      ∃ wf1 : alloc.vec.Vec Quintic,
        f5w24_weights.PointWeightsF5W24.new_loop0_loop0 wf base x d = Result.ok wf1 ∧
        ∃ (hwf1_l : wf1.val.length = 60),
          (∀ idx (hidx : idx < 60), CanonF (wf1.val[idx]'(by omega))) ∧
          ∀ (k' : Fin 3) (d' : Fin 5) (c : Fin 4), (k'.val < k.val ∨ k'.val = k.val) →
            absF (wf1.val[20 * k'.val + 4 * d'.val + c.val]'(by have := k'.isLt; have := d'.isLt; have := c.isLt; omega)) =
            if d'.val = 0 then (if c.val % 2 = 0 then 1 else (zs k').2) * (if c.val / 2 = 0 then 1 else (zs k').1)
            else (if c.val % 2 = 0 then 1 else iterDoubleF (2 * d'.val - 1) (zs k').1) *
                 (if c.val / 2 = 0 then 1 else iterDoubleF (2 * d'.val) (zs k').1) := by
    intro k base hbase rem; induction rem with
    | zero =>
      intro d hd1 hd5 x _ _ wf hwf_l hwf_c hwf_prev
      have hge : ¬ d < 5#usize := by change ¬ d.val < 5; omega
      refine ⟨wf, ?_, hwf_l, hwf_c, fun k' d' c h => hwf_prev k' d' c (by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr ⟨h2, by omega⟩)⟩
      unfold f5w24_weights.PointWeightsF5W24.new_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body; rw [ite_eq_right hge, bind_ok]
    | succ rem ih =>
      intro d hd1 hd5 x hx_c hx_a wf hwf_l hwf_c hwf_prev
      have hdlt : d.val < 5 := by omega
      obtain ⟨y, hy_ok, cy, ay⟩ := double_x_f_refines x hx_c
      have ay_eq : absF y = iterDoubleF (2 * d.val) (zs k).1 := by
        rw [ay, hx_a]
        conv_rhs => rw [show 2 * d.val = (2 * d.val - 1) + 1 by omega]; unfold iterDoubleF
      let off := Usize.wrapping_add base (Usize.wrapping_mul 4#usize d)
      have hoff : off.val = 20 * k.val + 4 * d.val := by
        have h4 : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * d.val ≤ 2 ^ 30; omega))
        unfold off; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hbase, h4]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by have := k.isLt; change 20 * k.val + 4 * d.val ≤ 2 ^ 30; omega))
      let off1 := Usize.wrapping_add off 1#usize
      let off2 := Usize.wrapping_add off 2#usize
      let off3 := Usize.wrapping_add off 3#usize
      have hoff1 : off1.val = off.val + 1 := by unfold off1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by have := k.isLt; change off.val + 1 ≤ 2 ^ 30; omega))
      have hoff2 : off2.val = off.val + 2 := by unfold off2; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by have := k.isLt; change off.val + 2 ≤ 2 ^ 30; omega))
      have hoff3 : off3.val = off.val + 3 := by unfold off3; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by have := k.isLt; change off.val + 3 ≤ 2 ^ 30; omega))
      obtain ⟨xy, hxy_ok, cxy, axy⟩ := f_mul x y hx_c cy
      obtain ⟨x1, hx1_ok, cx1, ax1⟩ := double_x_f_refines y cy
      let d1 := Usize.wrapping_add d 1#usize
      have hd1_v : d1.val = d.val + 1 := by unfold d1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change d.val + 1 ≤ 2 ^ 30; omega))
      have hax1_eq : absF x1 = iterDoubleF (2 * d1.val - 1) (zs k).1 := by
        rw [ax1, ay_eq, show 2 * d1.val - 1 = 2 * d.val + 1 by omega, iterDoubleF]
      have hm0 := vec_idx_mut wf off (by have := k.isLt; omega)
      let wf1 := alloc.vec.Vec.set wf off Quintic.ONE
      have hm1 := vec_idx_mut wf1 off1 (by simp [wf1]; have := k.isLt; omega)
      let wf2 := alloc.vec.Vec.set wf1 off1 x
      have hm2 := vec_idx_mut wf2 off2 (by simp [wf2, wf1]; have := k.isLt; omega)
      let wf3 := alloc.vec.Vec.set wf2 off2 y
      have hm3 := vec_idx_mut wf3 off3 (by simp [wf3, wf2, wf1]; have := k.isLt; omega)
      let wf4 := alloc.vec.Vec.set wf3 off3 xy
      have hwf4_l : wf4.val.length = 60 := by simp [wf4, wf3, wf2, wf1, hwf_l]
      have hwf4_at : ∀ idx (hidx : idx < 60), wf4.val[idx]'(by omega) =
          if idx = off.val then Quintic.ONE
          else if idx = off.val + 1 then x
          else if idx = off.val + 2 then y
          else if idx = off.val + 3 then xy
          else wf.val[idx]'(by omega) := fun idx hidx => by
        by_cases h3 : idx = off.val + 3
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]
          simp [wf4, hoff3, h3]
        · have e3 : wf4.val[idx]'(by omega) = wf3.val[idx]'(by simp [wf3, wf2, wf1, hwf_l]; omega) := by
            simp [wf4, hoff3, List.getElem_set_ne (Ne.symm h3)]
          rw [e3]; by_cases h2 : idx = off.val + 2
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]; simp [wf3, hoff2, h2]
          · have e2 : wf3.val[idx]'(by simp [wf3, wf2, wf1, hwf_l]; omega) = wf2.val[idx]'(by simp [wf2, wf1, hwf_l]; omega) := by
              simp [wf3, hoff2, List.getElem_set_ne (Ne.symm h2)]
            rw [e2]; by_cases h1 : idx = off.val + 1
            · rw [ite_eq_right (by omega), ite_eq_left h1]; simp [wf2, hoff1, h1]
            · have e1 : wf2.val[idx]'(by simp [wf2, wf1, hwf_l]; omega) = wf1.val[idx]'(by simp [wf1, hwf_l]; omega) := by
                simp [wf2, hoff1, List.getElem_set_ne (Ne.symm h1)]
              rw [e1]; by_cases h0 : idx = off.val
              · rw [ite_eq_left h0]; simp [wf1, h0]
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
                simp [wf1, List.getElem_set_ne (Ne.symm h0)]
      obtain ⟨wfo, hrest, hwfo_l, hwfo_c, hwfo_v⟩ := ih d1 (by omega) (by omega) x1 cx1 hax1_eq wf4 hwf4_l
        (fun idx hidx => by rw [hwf4_at idx hidx]; split_ifs <;> [exact q_one_c; exact hx_c; exact cy; exact cxy; exact hwf_c idx hidx])
        (fun k' d' c hcond => by
          have hidx_lt : 20 * k'.val + 4 * d'.val + c.val < 60 := by have := k'.isLt; have := d'.isLt; have := c.isLt; omega
          rw [hwf4_at _ hidx_lt]
          by_cases hkd : k'.val = k.val ∧ d'.val = d.val
          · have hk'e : k' = k := Fin.ext hkd.1
            subst hk'e
            have hd0 : d'.val ≠ 0 := by omega
            rw [ite_eq_right hd0]
            have hc4 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
            rcases hc4 with hc0 | hc1 | hc2 | hc3
            · rw [ite_eq_left (by omega), q_one_a]; simp [hc0]
            · rw [ite_eq_right (by omega), ite_eq_left (by omega), hx_a, hkd.2]; simp [hc1]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ay_eq, hkd.2]; simp [hc2]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), axy, hx_a, ay_eq, hkd.2]; simp [hc3]
          · have hne_all : ∀ r < 4, 20 * k'.val + 4 * d'.val + c.val ≠ off.val + r := fun r hr heq => by
              have : k'.val = k.val ∧ d'.val = d.val := by have := c.isLt; have := d'.isLt; omega
              exact hkd this
            rw [ite_eq_right (by simpa using hne_all 0 (by decide)),
                ite_eq_right (hne_all 1 (by decide)),
                ite_eq_right (hne_all 2 (by decide)),
                ite_eq_right (hne_all 3 (by decide))]
            exact hwf_prev k' d' c (by rcases hcond with h1 | ⟨h2, h3⟩; exact Or.inl h1; exact Or.inr ⟨h2, by omega⟩))
      refine ⟨wfo, ?_, hwfo_l, hwfo_c, hwfo_v⟩
      have hbody : f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body base wf x d =
          Result.ok (ControlFlow.cont (wf4, x1, d1)) := by
        unfold f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body
        rw [ite_eq_left (show d < 5#usize from hdlt), hy_ok, bind_ok, bind_lift, bind_lift]
        dsimp only [off, off1, off2, off3] at hm0 hm1 hm2 hm3
        rw [hm0, prod_bind_ok, bind_lift, hm1, prod_bind_ok, bind_lift, hm2, prod_bind_ok,
            hxy_ok, bind_ok, bind_lift, hm3, prod_bind_ok, hx1_ok, bind_ok, bind_lift]
      unfold f5w24_weights.PointWeightsF5W24.new_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  -- Outer loop k = 0..2
  have houter : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = 3) (wf : alloc.vec.Vec Quintic)
      (hwf_l : wf.val.length = 60)
      (hwf_c : ∀ idx (hidx : idx < 60), CanonF (wf.val[idx]'(by omega)))
      (hwf_prev : ∀ (k' : Fin 3) (d' : Fin 5) (c : Fin 4), k'.val < k.val →
        absF (wf.val[20 * k'.val + 4 * d'.val + c.val]'(by have := k'.isLt; have := d'.isLt; have := c.isLt; omega)) =
          if d'.val = 0 then (if c.val % 2 = 0 then 1 else (zs k').2) * (if c.val / 2 = 0 then 1 else (zs k').1)
          else (if c.val % 2 = 0 then 1 else iterDoubleF (2 * d'.val - 1) (zs k').1) *
               (if c.val / 2 = 0 then 1 else iterDoubleF (2 * d'.val) (zs k').1)),
      ∃ wf1 : alloc.vec.Vec Quintic,
        f5w24_weights.PointWeightsF5W24.new_loop0 z wf k = Result.ok wf1 ∧
        ∃ (hwf1_l : wf1.val.length = 60),
          (∀ idx (hidx : idx < 60), CanonF (wf1.val[idx]'(by omega))) ∧
          ∀ (k' : Fin 3) (d' : Fin 5) (c : Fin 4),
            absF (wf1.val[20 * k'.val + 4 * d'.val + c.val]'(by have := k'.isLt; have := d'.isLt; have := c.isLt; omega)) =
            if d'.val = 0 then (if c.val % 2 = 0 then 1 else (zs k').2) * (if c.val / 2 = 0 then 1 else (zs k').1)
            else (if c.val % 2 = 0 then 1 else iterDoubleF (2 * d'.val - 1) (zs k').1) *
                 (if c.val / 2 = 0 then 1 else iterDoubleF (2 * d'.val) (zs k').1) := by
    intro rem; induction rem with
    | zero =>
      intro k hk wf hwf_l hwf_c hwf_prev
      have hge : ¬ k < 3#usize := by change ¬ k.val < 3; omega
      refine ⟨wf, ?_, hwf_l, hwf_c, fun k' d' c => hwf_prev k' d' c (by omega)⟩
      unfold f5w24_weights.PointWeightsF5W24.new_loop0; rw [loop]; dsimp only
      unfold f5w24_weights.PointWeightsF5W24.new_loop0.body; rw [ite_eq_right hge, bind_ok]
    | succ rem ih =>
      intro k hk wf hwf_l hwf_c hwf_prev
      have hklt : k.val < 3 := by omega
      let base := Usize.wrapping_mul 20#usize k
      have hbase : base.val = 20 * k.val := by
        unfold base; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 20 * k.val ≤ 2 ^ 30; omega))
      let b1 := Usize.wrapping_add base 1#usize
      let b2 := Usize.wrapping_add base 2#usize
      let b3 := Usize.wrapping_add base 3#usize
      have hb1 : b1.val = base.val + 1 := by unfold b1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change base.val + 1 ≤ 2 ^ 30; omega))
      have hb2 : b2.val = base.val + 2 := by unfold b2; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change base.val + 2 ≤ 2 ^ 30; omega))
      have hb3 : b3.val = base.val + 3 := by unfold b3; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change base.val + 3 ≤ 2 ^ 30; omega))
      have hgz := arr_idx z k (by rw [len3]; exact hklt)
      let qcp := z.val[k.val]'(by rw [len3]; exact hklt)
      obtain ⟨cqx, cqy⟩ := hz ⟨k.val, hklt⟩
      obtain ⟨qxy, hqxy, cqxy, aqxy⟩ := f_mul qcp.x qcp.y cqx cqy
      obtain ⟨x1, hx1, cx1, ax1⟩ := double_x_f_refines qcp.x cqx
      have hm0 := vec_idx_mut wf base (by omega)
      let wf1 := alloc.vec.Vec.set wf base Quintic.ONE
      have hm1 := vec_idx_mut wf1 b1 (by simp [wf1]; omega)
      let wf2 := alloc.vec.Vec.set wf1 b1 qcp.y
      have hm2 := vec_idx_mut wf2 b2 (by simp [wf2, wf1]; omega)
      let wf3 := alloc.vec.Vec.set wf2 b2 qcp.x
      have hm3 := vec_idx_mut wf3 b3 (by simp [wf3, wf2, wf1]; omega)
      let wf4 := alloc.vec.Vec.set wf3 b3 qxy
      have hwf4_l : wf4.val.length = 60 := by simp [wf4, wf3, wf2, wf1, hwf_l]
      have hwf4_at : ∀ idx (hidx : idx < 60), wf4.val[idx]'(by omega) =
          if idx = base.val then Quintic.ONE
          else if idx = base.val + 1 then qcp.y
          else if idx = base.val + 2 then qcp.x
          else if idx = base.val + 3 then qxy
          else wf.val[idx]'(by omega) := fun idx hidx => by
        by_cases h3 : idx = base.val + 3
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]; simp [wf4, hb3, h3]
        · have e3 : wf4.val[idx]'(by omega) = wf3.val[idx]'(by simp [wf3, wf2, wf1, hwf_l]; omega) := by
            simp [wf4, hb3, List.getElem_set_ne (Ne.symm h3)]
          rw [e3]; by_cases h2 : idx = base.val + 2
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]; simp [wf3, hb2, h2]
          · have e2 : wf3.val[idx]'(by simp [wf3, wf2, wf1, hwf_l]; omega) = wf2.val[idx]'(by simp [wf2, wf1, hwf_l]; omega) := by
              simp [wf3, hb2, List.getElem_set_ne (Ne.symm h2)]
            rw [e2]; by_cases h1 : idx = base.val + 1
            · rw [ite_eq_right (by omega), ite_eq_left h1]; simp [wf2, hb1, h1]
            · have e1 : wf2.val[idx]'(by simp [wf2, wf1, hwf_l]; omega) = wf1.val[idx]'(by simp [wf1, hwf_l]; omega) := by
                simp [wf2, hb1, List.getElem_set_ne (Ne.symm h1)]
              rw [e1]; by_cases h0 : idx = base.val
              · rw [ite_eq_left h0]; simp [wf1, h0]
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
                simp [wf1, List.getElem_set_ne (Ne.symm h0)]
      obtain ⟨wf5, hwf5_ok, hwf5_l, hwf5_c, hwf5_v⟩ :=
        hinner ⟨k.val, hklt⟩ base hbase 4 1#usize (by decide) (by decide) x1 cx1
          (by rw [ax1]; simp [iterDoubleF, zs, qcp]) wf4 hwf4_l
          (fun idx hidx => by rw [hwf4_at idx hidx]; split_ifs <;> [exact q_one_c; exact cqy; exact cqx; exact cqxy; exact hwf_c idx hidx])
          (fun k' d' c hcond => by
            have hidx_lt : 20 * k'.val + 4 * d'.val + c.val < 60 := by have := k'.isLt; have := d'.isLt; have := c.isLt; omega
            rw [hwf4_at _ hidx_lt]
            rcases hcond with hlt | ⟨heq, hd0⟩
            · have hne : ∀ r < 4, 20 * k'.val + 4 * d'.val + c.val ≠ base.val + r := fun r hr h => by
                have hc4 : c.val < 4 := c.isLt
                have hd5 : d'.val < 5 := d'.isLt
                have h20 : 20 * k'.val + 20 ≤ 20 * k.val := by
                  have h' : k'.val + 1 ≤ k.val := Nat.succ_le_of_lt hlt
                  have h'' := Nat.mul_le_mul_left 20 h'; linarith
                rw [hbase] at h; linarith
              rw [ite_eq_right (by have := hne 0 (by decide); omega), ite_eq_right (hne 1 (by decide)),
                  ite_eq_right (hne 2 (by decide)), ite_eq_right (hne 3 (by decide))]
              exact hwf_prev k' d' c hlt
            · have hd_z : d'.val = 0 := by change d'.val < 1 at hd0; omega
              have hk'e : k' = ⟨k.val, hklt⟩ := Fin.ext heq
              subst hk'e; rw [ite_eq_left hd_z]
              have hc4 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
              rcases hc4 with hc0 | hc1 | hc2 | hc3
              · rw [ite_eq_left (by simp only [hc0, hbase]; omega), q_one_a]; simp [hc0]
              · rw [ite_eq_right (by simp only [hc1, hbase]; omega), ite_eq_left (by simp only [hc1, hbase]; omega)]; simp [hc1, zs, qcp]
              · rw [ite_eq_right (by simp only [hc2, hbase]; omega), ite_eq_right (by simp only [hc2, hbase]; omega), ite_eq_left (by simp only [hc2, hbase]; omega)]; simp [hc2, zs, qcp]
              · rw [ite_eq_right (by simp only [hc3, hbase]; omega), ite_eq_right (by simp only [hc3, hbase]; omega), ite_eq_right (by simp only [hc3, hbase]; omega), ite_eq_left (by simp only [hc3, hbase]; omega), aqxy]; simp [hc3, zs, qcp, mul_comm])
      let k1 := Usize.wrapping_add k 1#usize
      have hk1 : k1.val = k.val + 1 := by unfold k1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change k.val + 1 ≤ 2 ^ 30; omega))
      obtain ⟨wfo, hrest, hwfo_l, hwfo_c, hwfo_v⟩ := ih k1 (by rw [hk1]; omega) wf5 hwf5_l hwf5_c
        (fun k' d' c hlt => hwf5_v k' d' c (by rw [hk1] at hlt; change k'.val < k.val ∨ k'.val = k.val; omega))
      refine ⟨wfo, ?_, hwfo_l, hwfo_c, hwfo_v⟩
      have hbody : f5w24_weights.PointWeightsF5W24.new_loop0.body z wf k =
          Result.ok (ControlFlow.cont (wf5, k1)) := by
        unfold f5w24_weights.PointWeightsF5W24.new_loop0.body
        rw [ite_eq_left (show k < 3#usize from hklt), bind_lift]
        dsimp only [base, b1, b2, b3, qcp] at hm0 hm1 hm2 hm3 hqxy hx1 hwf5_ok
        rw [hm0, prod_bind_ok, hgz, bind_ok, bind_lift, hm1, prod_bind_ok, bind_lift, hm2, prod_bind_ok,
            hqxy, bind_ok, bind_lift, hm3, prod_bind_ok, hx1, bind_ok]
        dsimp only [wf4, wf3, wf2, wf1] at hwf5_ok
        dsimp only
        rw [hwf5_ok, bind_ok, bind_lift]
      unfold f5w24_weights.PointWeightsF5W24.new_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨wf, hwf_ok, hwf_l, hwf_c, hwf_v⟩ := houter 3 0#usize (by decide) wf0 hwf0_len
    (fun idx hidx => (List.getElem_of_eq hwf0_v (by rw [hwf0_v, List.length_replicate]; exact hidx)).trans (List.getElem_replicate _) ▸ q_zero_c) (fun _ _ _ h => by simp at h)
  obtain ⟨sp, hsp_ok, csp, asp⟩ := successor_point_f_refines alpha ha
  obtain ⟨xp, hxp_ok, cxp, axp⟩ := xor12_point_f_refines alpha ha
  let w : f5w24_weights.PointWeightsF5W24 := { wide_factors := wf, points := Array.make 3#usize [alpha, sp, xp] }
  refine ⟨w, ?_, hwf_l, fun idx hidx => hwf_c idx (by change idx < wf.val.length at hidx; omega), fun k d c _ => hwf_v k d c, fun p i => ?_, fun p i => ?_⟩
  · unfold f5w24_weights.PointWeightsF5W24.new
    rw [hwf0_ok, bind_ok]
    have hmap : core.result.Result.map_err f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
        (core.result.Result.Ok wf0) () = Result.ok (core.result.Result.Ok wf0) := rfl
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := verifier.Error) wf0) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue wf0) := rfl
    rw [hmap, bind_ok, hbr, bind_ok]; dsimp only
    rw [hwf_ok, bind_ok, hsp_ok, bind_ok, hxp_ok, bind_ok]
  · fin_cases p
    · exact ha i
    · exact csp i
    · exact cxp i
  · fin_cases p
    · simp [w]
    · simp [w, asp i]
    · simp [w, axp i]

/-! ### 4. `round_poly_gf`, `round_poly_gg`, `fold_g`, and `fold_f_to_g_dual` refinements -/

/-- Exact degree-6 folding round polynomial for a `Decic` vector `q` and weight vector `w`
of common length `4 * m`: `c[k] = 4⁻¹ * ∑ d < m, ∑ s < 4, ∑ t < 4, [s + (4 - t) % 4 = k] * q[4d+s] * w[4d+t]`. -/
def roundPolyG (m : ℕ) (q w : ℕ → G) (k : ℕ) : G :=
  (4 : G)⁻¹ * ∑ d ∈ Finset.range m, ∑ s : Fin 4, ∑ t : Fin 4,
    if s.val + (4 - t.val) % 4 = k then q (4 * d + s.val) * w (4 * d + t.val) else 0

/-- Exact 4-to-1 Horner fold (when `dual = false`) or dual fold (when `dual = true`). -/
def foldGVal (q : ℕ → G) (alpha : G) (dual : Bool) (i : ℕ) : G :=
  if dual then
    (4 : G)⁻¹ * (q (4 * i) + alpha * (q (4 * i + 3) + alpha * (q (4 * i + 2) + alpha * q (4 * i + 1))))
  else
    q (4 * i) + alpha * (q (4 * i + 1) + alpha * (q (4 * i + 2) + alpha * q (4 * i + 3)))

/-- **Headline `fold_g` refinement**: refines `f5w24_rank.fold_g` for any `4 * m`-element
canonical `Decic` slice and either `dual = false` or `dual = true`. -/
theorem fold_g_refines (q : Slice Decic) (m : ℕ) (hm : m ≤ 256) (hlen : q.val.length = 4 * m)
    (hq : ∀ idx (hidx : idx < q.val.length), CanonG (q.val[idx]'hidx))
    (alpha : Decic) (ha : CanonG alpha) (dual : Bool) :
    let qf : ℕ → G := fun idx => if h : idx < q.val.length then absG (q.val[idx]'h) else 0
    ∃ out : alloc.vec.Vec Decic,
      f5w24_rank.fold_g q alpha dual = Result.ok out ∧
      ∃ (hol : out.val.length = m),
        (∀ i (hi : i < m), CanonG (out.val[i]'(by omega))) ∧
        ∀ i (hi : i < m), absG (out.val[i]'(by omega)) = foldGVal qf (absG alpha) dual i := by
  dsimp only
  let qf : ℕ → G := fun idx => if h : idx < q.val.length then absG (q.val[idx]'h) else 0
  let count : Usize := UScalar.ofNatCore m (usize_lt_pow_big m (by omega))
  have hdiv : Slice.len q / 4#usize = Result.ok count :=
    usize_div_eq' (Slice.len q) 4#usize count (by decide) (by
      have hlen_s : (Slice.len q).val = 4 * m := by simpa [Slice.len] using hlen
      rw [hlen_s]; change 4 * m / 4 = m; omega)
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = m) (out : alloc.vec.Vec Decic)
      (hol : out.val.length = i.val)
      (hoc : ∀ k (hk : k < i.val), CanonG (out.val[k]'(by omega)))
      (hov : ∀ k (hk : k < i.val), absG (out.val[k]'(by omega)) = foldGVal qf (absG alpha) dual k),
      ∃ out1 : alloc.vec.Vec Decic,
        f5w24_rank.fold_g_loop { start := i, «end» := count } q alpha dual out = Result.ok out1 ∧
        ∃ (ho1 : out1.val.length = m),
          (∀ k (hk : k < m), CanonG (out1.val[k]'(by omega))) ∧
          ∀ k (hk : k < m), absG (out1.val[k]'(by omega)) = foldGVal qf (absG alpha) dual k := by
    intro rem; induction rem with
    | zero =>
      intro i hi out hol hoc hov
      have hie : i = count := UScalar.val_eq_imp _ _ (by simp [count]; omega)
      subst hie; refine ⟨out, ?_, by simpa [count] using hol, fun k hk => hoc k (by simp [count]; exact hk), fun k hk => hov k (by simp [count]; exact hk)⟩
      unfold f5w24_rank.fold_g_loop; rw [loop]; dsimp only
      unfold f5w24_rank.fold_g_loop.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi out hol hoc hov
      have hilt : i.val < m := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt i count (by simp [count]; exact hilt) (by simp [count]; omega)
      let at_u := Usize.wrapping_mul 4#usize i
      have hat : at_u.val = 4 * i.val := by
        unfold at_u; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val ≤ 2 ^ 30; omega))
      let a1 := Usize.wrapping_add at_u 1#usize
      let a2 := Usize.wrapping_add at_u 2#usize
      let a3 := Usize.wrapping_add at_u 3#usize
      have ha1 : a1.val = 4 * i.val + 1 := by unfold a1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hat]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 1 ≤ 2 ^ 30; omega))
      have ha2 : a2.val = 4 * i.val + 2 := by unfold a2; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hat]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 2 ≤ 2 ^ 30; omega))
      have ha3 : a3.val = 4 * i.val + 3 := by unfold a3; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hat]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 3 ≤ 2 ^ 30; omega))
      have hg0 := sl_idx q at_u (by omega)
      have hg1 := sl_idx q a1 (by omega)
      have hg2 := sl_idx q a2 (by omega)
      have hg3 := sl_idx q a3 (by omega)
      have hval_step : ∃ val : Decic,
          (if dual then
            do let d ← Slice.index_usize q at_u
               let i1 ← lift (Usize.wrapping_add at_u 3#usize); let d1 ← Slice.index_usize q i1
               let i2 ← lift (Usize.wrapping_add at_u 2#usize); let d2 ← Slice.index_usize q i2
               let i3 ← lift (Usize.wrapping_add at_u 1#usize); let d3 ← Slice.index_usize q i3
               let d4 ← Decic.mul alpha d3; let d5 ← Decic.add d2 d4
               let d6 ← Decic.mul alpha d5; let d7 ← Decic.add d1 d6
               let d8 ← Decic.mul alpha d7; let d9 ← Decic.add d d8
               Decic.mul_m31 d9 weights.QUARTER
           else
            do let d ← Slice.index_usize q at_u
               let i1 ← lift (Usize.wrapping_add at_u 1#usize); let d1 ← Slice.index_usize q i1
               let i2 ← lift (Usize.wrapping_add at_u 2#usize); let d2 ← Slice.index_usize q i2
               let i3 ← lift (Usize.wrapping_add at_u 3#usize); let d3 ← Slice.index_usize q i3
               let d4 ← Decic.mul alpha d3; let d5 ← Decic.add d2 d4
               let d6 ← Decic.mul alpha d5; let d7 ← Decic.add d1 d6
               let d8 ← Decic.mul alpha d7; Decic.add d d8) = Result.ok val ∧
          CanonG val ∧ absG val = foldGVal qf (absG alpha) dual i.val := by
        cases dual with
        | true =>
          obtain ⟨d4, hd4, cd4, ad4⟩ := g_mul alpha _ ha (hq a1.val (by omega))
          obtain ⟨d5, hd5, cd5, ad5⟩ := g_add _ d4 (hq a2.val (by omega)) cd4
          obtain ⟨d6, hd6, cd6, ad6⟩ := g_mul alpha d5 ha cd5
          obtain ⟨d7, hd7, cd7, ad7⟩ := g_add _ d6 (hq a3.val (by omega)) cd6
          obtain ⟨d8, hd8, cd8, ad8⟩ := g_mul alpha d7 ha cd7
          obtain ⟨d9, hd9, cd9, ad9⟩ := g_add _ d8 (hq at_u.val (by omega)) cd8
          obtain ⟨val, hval, cval, aval⟩ := g_mul_m31 d9 weights.QUARTER cd9 quarter_c
          refine ⟨val, ?_, cval, ?_⟩
          · simp only [↓reduceIte]; dsimp only [a1, a2, a3] at hg1 hg2 hg3 hd4 hd5 hd7
            rw [hg0, bind_ok, bind_lift, hg3, bind_ok, bind_lift, hg2, bind_ok, bind_lift, hg1, bind_ok,
                hd4, bind_ok, hd5, bind_ok, hd6, bind_ok, hd7, bind_ok, hd8, bind_ok, hd9, bind_ok, hval]
          · rw [aval, ← IsScalarTower.algebraMap_apply M F G, quarter_g, ad9, ad8, ad7, ad6, ad5, ad4]; unfold foldGVal qf
            simp only [↓reduceIte, dite_eq_left (by omega : 4 * i.val < q.val.length),
              dite_eq_left (by omega : 4 * i.val + 1 < q.val.length),
              dite_eq_left (by omega : 4 * i.val + 2 < q.val.length),
              dite_eq_left (by omega : 4 * i.val + 3 < q.val.length), hat, ha1, ha2, ha3]
            ring
        | false =>
          obtain ⟨d4, hd4, cd4, ad4⟩ := g_mul alpha _ ha (hq a3.val (by omega))
          obtain ⟨d5, hd5, cd5, ad5⟩ := g_add _ d4 (hq a2.val (by omega)) cd4
          obtain ⟨d6, hd6, cd6, ad6⟩ := g_mul alpha d5 ha cd5
          obtain ⟨d7, hd7, cd7, ad7⟩ := g_add _ d6 (hq a1.val (by omega)) cd6
          obtain ⟨d8, hd8, cd8, ad8⟩ := g_mul alpha d7 ha cd7
          obtain ⟨val, hval, cval, aval⟩ := g_add _ d8 (hq at_u.val (by omega)) cd8
          refine ⟨val, ?_, cval, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [a1, a2, a3] at hg1 hg2 hg3 hd4 hd5 hd7
            rw [hg0, bind_ok, bind_lift, hg1, bind_ok, bind_lift, hg2, bind_ok, bind_lift, hg3, bind_ok,
                hd4, bind_ok, hd5, bind_ok, hd6, bind_ok, hd7, bind_ok, hd8, bind_ok, hval]
          · rw [aval, ad8, ad7, ad6, ad5, ad4]; unfold foldGVal qf
            simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left (by omega : 4 * i.val < q.val.length),
              dite_eq_left (by omega : 4 * i.val + 1 < q.val.length),
              dite_eq_left (by omega : 4 * i.val + 2 < q.val.length),
              dite_eq_left (by omega : 4 * i.val + 3 < q.val.length), hat, ha1, ha2, ha3]
      obtain ⟨val, hval_ok, cval, aval⟩ := hval_step
      obtain ⟨out_m, hpush, hom_v⟩ := vec_push out val (by omega)
      have hom_len : out_m.val.length = i1.val := by rw [hom_v, List.length_append, List.length_singleton, hol]; rfl
      obtain ⟨out1, hrest, ho1_l, ho1_c, ho1_v⟩ := ih i1 (by change i.val + 1 + rem = m; omega) out_m hom_len
        (fun k hk => by
          have hk' : k < i.val + 1 := hk
          by_cases hki : k = i.val
          · subst hki; simp [hom_v, hol, cval]
          · simp [hom_v, List.getElem_append_left (by omega : k < out.val.length), hoc k (by omega)])
        (fun k hk => by
          have hk' : k < i.val + 1 := hk
          by_cases hki : k = i.val
          · subst hki; simp [hom_v, hol, aval]
          · simp [hom_v, List.getElem_append_left (by omega : k < out.val.length), hov k (by omega)])
      refine ⟨out1, ?_, ho1_l, ho1_c, ho1_v⟩
      have hbody : f5w24_rank.fold_g_loop.body q alpha dual { start := i, «end» := count } out =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := count }, out_m)) := by
        unfold f5w24_rank.fold_g_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift]; dsimp only [at_u] at hval_ok; rw [hval_ok, bind_ok, hpush, bind_ok]
      unfold f5w24_rank.fold_g_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨out, hout, hol, hoc, hov⟩ := hloop m 0#usize (by simp)
    (alloc.vec.Vec.with_capacity Decic count) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  refine ⟨out, ?_, hol, hoc, hov⟩
  unfold f5w24_rank.fold_g; dsimp only; rw [hdiv, bind_ok, hout]

/-- **Headline `fold_f_to_g_dual` refinement**: refines `f5w24_rank.fold_f_to_g_dual` for any
`4 * m`-element canonical `Quintic` slice to `foldGVal (algebraMap F G ∘ qf) (absG alpha) true`. -/
theorem fold_f_to_g_dual_refines (q : Slice Quintic) (m : ℕ) (hm : m ≤ 256) (hlen : q.val.length = 4 * m)
    (hq : ∀ idx (hidx : idx < q.val.length), CanonF (q.val[idx]'hidx))
    (alpha : Decic) (ha : CanonG alpha) :
    let qg : ℕ → G := fun idx => if h : idx < q.val.length then algebraMap F G (absF (q.val[idx]'h)) else 0
    ∃ out : alloc.vec.Vec Decic,
      f5w24_rank.fold_f_to_g_dual q alpha = Result.ok out ∧
      ∃ (hol : out.val.length = m),
        (∀ i (hi : i < m), CanonG (out.val[i]'(by omega))) ∧
        ∀ i (hi : i < m), absG (out.val[i]'(by omega)) = foldGVal qg (absG alpha) true i := by
  dsimp only
  let qg : ℕ → G := fun idx => if h : idx < q.val.length then algebraMap F G (absF (q.val[idx]'h)) else 0
  let count : Usize := UScalar.ofNatCore m (usize_lt_pow_big m (by omega))
  have hdiv : Slice.len q / 4#usize = Result.ok count :=
    usize_div_eq' (Slice.len q) 4#usize count (by decide) (by
      have hlen_s : (Slice.len q).val = 4 * m := by simpa [Slice.len] using hlen
      rw [hlen_s]; change 4 * m / 4 = m; omega)
  have hloop : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = m) (out : alloc.vec.Vec Decic)
      (hol : out.val.length = i.val)
      (hoc : ∀ k (hk : k < i.val), CanonG (out.val[k]'(by omega)))
      (hov : ∀ k (hk : k < i.val), absG (out.val[k]'(by omega)) = foldGVal qg (absG alpha) true k),
      ∃ out1 : alloc.vec.Vec Decic,
        f5w24_rank.fold_f_to_g_dual_loop { start := i, «end» := count } q alpha out = Result.ok out1 ∧
        ∃ (ho1 : out1.val.length = m),
          (∀ k (hk : k < m), CanonG (out1.val[k]'(by omega))) ∧
          ∀ k (hk : k < m), absG (out1.val[k]'(by omega)) = foldGVal qg (absG alpha) true k := by
    intro rem; induction rem with
    | zero =>
      intro i hi out hol hoc hov
      have hie : i = count := UScalar.val_eq_imp _ _ (by simp [count]; omega)
      subst hie; refine ⟨out, ?_, by simpa [count] using hol, fun k hk => hoc k (by simp [count]; exact hk), fun k hk => hov k (by simp [count]; exact hk)⟩
      unfold f5w24_rank.fold_f_to_g_dual_loop; rw [loop]; dsimp only
      unfold f5w24_rank.fold_f_to_g_dual_loop.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi out hol hoc hov
      have hilt : i.val < m := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt i count (by simp [count]; exact hilt) (by simp [count]; omega)
      let at_u := Usize.wrapping_mul 4#usize i
      have hat : at_u.val = 4 * i.val := by
        unfold at_u; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val ≤ 2 ^ 30; omega))
      let a1 := Usize.wrapping_add at_u 1#usize
      let a2 := Usize.wrapping_add at_u 2#usize
      let a3 := Usize.wrapping_add at_u 3#usize
      have ha1 : a1.val = 4 * i.val + 1 := by unfold a1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hat]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 1 ≤ 2 ^ 30; omega))
      have ha2 : a2.val = 4 * i.val + 2 := by unfold a2; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hat]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 2 ≤ 2 ^ 30; omega))
      have ha3 : a3.val = 4 * i.val + 3 := by unfold a3; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hat]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * i.val + 3 ≤ 2 ^ 30; omega))
      have hg0 := sl_idx q at_u (by omega)
      have hg1 := sl_idx q a1 (by omega)
      have hg2 := sl_idx q a2 (by omega)
      have hg3 := sl_idx q a3 (by omega)
      obtain ⟨d, hd, cd, ad⟩ := g_mul_f alpha _ ha (hq a1.val (by omega))
      obtain ⟨t1, ht1, ct1, at1⟩ := g_add_f d _ cd (hq a2.val (by omega))
      obtain ⟨d1, hd1, cd1, ad1⟩ := g_mul alpha t1 ha ct1
      obtain ⟨t2, ht2, ct2, at2⟩ := g_add_f d1 _ cd1 (hq a3.val (by omega))
      obtain ⟨d2, hd2, cd2, ad2⟩ := g_mul alpha t2 ha ct2
      obtain ⟨d3, hd3, cd3, ad3⟩ := g_add_f d2 _ cd2 (hq at_u.val (by omega))
      obtain ⟨val, hval, cval, aval⟩ := g_mul_m31 d3 weights.QUARTER cd3 quarter_c
      obtain ⟨out_m, hpush, hom_v⟩ := vec_push out val (by omega)
      have hom_len : out_m.val.length = i1.val := by rw [hom_v, List.length_append, List.length_singleton, hol]; rfl
      have hval_eq : absG val = foldGVal qg (absG alpha) true i.val := by
        rw [aval, ← IsScalarTower.algebraMap_apply M F G, quarter_g, ad3, ad2, at2, ad1, at1, ad]; unfold foldGVal qg
        simp only [↓reduceIte, dite_eq_left (by omega : 4 * i.val < q.val.length),
          dite_eq_left (by omega : 4 * i.val + 1 < q.val.length),
          dite_eq_left (by omega : 4 * i.val + 2 < q.val.length),
          dite_eq_left (by omega : 4 * i.val + 3 < q.val.length), hat, ha1, ha2, ha3]
        ring
      obtain ⟨out1, hrest, ho1_l, ho1_c, ho1_v⟩ := ih i1 (by change i.val + 1 + rem = m; omega) out_m hom_len
        (fun k hk => by
          have hk' : k < i.val + 1 := hk
          by_cases hki : k = i.val
          · subst hki; simp [hom_v, hol, cval]
          · simp [hom_v, List.getElem_append_left (by omega : k < out.val.length), hoc k (by omega)])
        (fun k hk => by
          have hk' : k < i.val + 1 := hk
          by_cases hki : k = i.val
          · subst hki; simp [hom_v, hol, hval_eq]
          · simp [hom_v, List.getElem_append_left (by omega : k < out.val.length), hov k (by omega)])
      refine ⟨out1, ?_, ho1_l, ho1_c, ho1_v⟩
      have hbody : f5w24_rank.fold_f_to_g_dual_loop.body q alpha { start := i, «end» := count } out =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := count }, out_m)) := by
        unfold f5w24_rank.fold_f_to_g_dual_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift]; dsimp only [at_u, a1, a2, a3] at hg0 hg1 hg2 hg3 hd ht1 ht2 hd3
        rw [bind_lift, hg1, bind_ok, hd, bind_ok, bind_lift, hg2, bind_ok, ht1, bind_ok, hd1, bind_ok,
            bind_lift, hg3, bind_ok, ht2, bind_ok, hd2, bind_ok, hg0, bind_ok, hd3, bind_ok, hval, bind_ok, hpush, bind_ok]
      unfold f5w24_rank.fold_f_to_g_dual_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨out, hout, hol, hoc, hov⟩ := hloop m 0#usize (by simp)
    (alloc.vec.Vec.with_capacity Decic count) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  refine ⟨out, ?_, hol, hoc, hov⟩
  unfold f5w24_rank.fold_f_to_g_dual; dsimp only; rw [hdiv, bind_ok, hout]

/-! ### 5. `PointWeightsF5W24.{raw, materialize, dual_raw_g}`, `inactive_sum_g`, and `round_poly_{gf, gg}` -/

private theorem usize_rem_eq' (x y r : Usize) (hy : y.val ≠ 0) (hr : x.val % y.val = r.val) :
    (x % y : Result Usize) = Result.ok r := by
  change UScalar.rem x y = Result.ok r
  unfold UScalar.rem
  have hne : (y.val != 0) = true := bne_iff_ne.mpr hy
  rw [ite_eq_left hne]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change (x.bv % y.bv).toNat = r.val
  rw [BitVec.toNat_umod]
  exact hr

private theorem s2_inactive_groups_lt14 (i : Fin 64) :
    (f5w24_weights.S2_INACTIVE_GROUPS.val[i.val]'(by rw [f5w24_weights.S2_INACTIVE_GROUPS.property]; exact i.isLt)).val < 12 := by
  have hall : f5w24_weights.S2_INACTIVE_GROUPS.val.all (fun x => decide (x.val < 12)) = true := by
    simp only [f5w24_weights.S2_INACTIVE_GROUPS]; rfl
  exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem _))

private theorem usize_shr_val_small (x : Usize) (s : U32) (hs : s.val < 32) :
    (Usize.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  have hlt : s.val < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [UScalarTy.numBits, h] <;> omega
  change (x.bv >>> (s.val % UScalarTy.Usize.numBits)).toNat = x.val / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hlt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem u16_shr_val_small (x : U16) (s : U32) (hs : s.val < 16) :
    (U16.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  change (x.bv >>> (s.val % 16)).toNat = x.val / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem circleBasisF_eq_prod5 (x y : F) (j : ℕ) (_hj : j < 1024) :
    circleBasisF x y j =
      ∏ d : Fin 5,
        let c := (j / 2 ^ (2 * d.val)) % 4
        if d.val = 0 then (if c % 2 = 0 then 1 else y) * (if c / 2 = 0 then 1 else x)
        else (if c % 2 = 0 then 1 else iterDoubleF (2 * d.val - 1) x) *
             (if c / 2 = 0 then 1 else iterDoubleF (2 * d.val) x) := by
  unfold circleBasisF
  have hbit : ∀ (b : ℕ), (j / 2).testBit b = decide (((j / 2 ^ (b + 1)) % 2) = 1) := by
    intro b; rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← pow_succ']
  have hmod2 : ∀ (n : ℕ), (n % 4) % 2 = n % 2 := fun n => by omega
  have hdiv2 : ∀ (n : ℕ), (n % 4) / 2 = (n / 2) % 2 := fun n => by omega
  have h5 : (∏ d : Fin 5,
        let c := (j / 2 ^ (2 * d.val)) % 4
        if d.val = 0 then (if c % 2 = 0 then 1 else y) * (if c / 2 = 0 then 1 else x)
        else (if c % 2 = 0 then 1 else iterDoubleF (2 * d.val - 1) x) *
             (if c / 2 = 0 then 1 else iterDoubleF (2 * d.val) x)) =
      ((if j % 2 = 0 then 1 else y) * (if (j / 2) % 2 = 0 then 1 else iterDoubleF 0 x)) *
      ((if (j / 4) % 2 = 0 then 1 else iterDoubleF 1 x) * (if (j / 8) % 2 = 0 then 1 else iterDoubleF 2 x)) *
      ((if (j / 16) % 2 = 0 then 1 else iterDoubleF 3 x) * (if (j / 32) % 2 = 0 then 1 else iterDoubleF 4 x)) *
      ((if (j / 64) % 2 = 0 then 1 else iterDoubleF 5 x) * (if (j / 128) % 2 = 0 then 1 else iterDoubleF 6 x)) *
      ((if (j / 256) % 2 = 0 then 1 else iterDoubleF 7 x) * (if (j / 512) % 2 = 0 then 1 else iterDoubleF 8 x)) := by
    simp only [Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, hmod2, hdiv2, Nat.div_div_eq_div_mul]
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, iterDoubleF]
    rfl
  rw [h5]
  simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Fin.isValue, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, hbit]
  have hpair : ∀ (n : ℕ) (v : F), (if decide (n % 2 = 1) = true then v else 1) = if n % 2 = 0 then 1 else v := by
    intro n v; by_cases h : n % 2 = 0
    · simp [h]
    · have h1 : n % 2 = 1 := by omega
      simp [h1]
  simp only [hpair]
  have hp : (2 : ℕ) ^ 1 = 2 ∧ (2 : ℕ) ^ 2 = 4 ∧ (2 : ℕ) ^ 3 = 8 ∧ (2 : ℕ) ^ 4 = 16 ∧
      (2 : ℕ) ^ 5 = 32 ∧ (2 : ℕ) ^ 6 = 64 ∧ (2 : ℕ) ^ 7 = 128 ∧ (2 : ℕ) ^ 8 = 256 ∧ (2 : ℕ) ^ 9 = 512 := by
    decide
  simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, iterDoubleF]
  ring

/-- **Headline `PointWeightsF5W24.raw` refinement**: computes `rawWeightF alpha zs kind j`
for every `kind < 8` and `j < 1024`. -/
theorem point_weights_raw_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (kind j : Usize) (hk : kind.val < 8) (hj : j.val < 1024) :
    ∃ res : Quintic,
      f5w24_weights.PointWeightsF5W24.raw w kind j = Result.ok res ∧
      CanonF res ∧
      absF res = rawWeightF alpha zs kind.val j.val := by
  obtain ⟨hwl, hwc, hwv, hpc, hpv⟩ := hw
  -- Helper for wide circle factor loops (kinds 5, 6, 7)
  have hwide_body : ∀ (k : Fin 3) (base : Usize) (hb : base.val = 20 * k.val),
      let stepFn : ℕ → F := fun d =>
        let c := (j.val / 2 ^ (2 * d)) % 4
        if d = 0 then (if c % 2 = 0 then 1 else (zs k).2) * (if c / 2 = 0 then 1 else (zs k).1)
        else (if c % 2 = 0 then 1 else iterDoubleF (2 * d - 1) (zs k).1) *
             (if c / 2 = 0 then 1 else iterDoubleF (2 * d) (zs k).1)
      ∀ (rem : ℕ) (d : Usize) (_ : d.val + rem = 5) (prod : Quintic) (hp_c : CanonF prod)
        (hp_a : absF prod = ∏ m ∈ Finset.range d.val, stepFn m),
        (∃ out : Quintic, f5w24_weights.PointWeightsF5W24.raw_loop0 w.wide_factors j base prod d = Result.ok out ∧
          CanonF out ∧ absF out = circleBasisF (zs k).1 (zs k).2 j.val) ∧
        (∃ out : Quintic, f5w24_weights.PointWeightsF5W24.raw_loop1 w.wide_factors j base prod d = Result.ok out ∧
          CanonF out ∧ absF out = circleBasisF (zs k).1 (zs k).2 j.val) ∧
        (∃ out : Quintic, f5w24_weights.PointWeightsF5W24.raw_loop2 w.wide_factors j base prod d = Result.ok out ∧
          CanonF out ∧ absF out = circleBasisF (zs k).1 (zs k).2 j.val) := by
    intro k base hb stepFn rem; induction rem with
    | zero =>
      intro d hd prod hp_c hp_a
      have hge : ¬ (d < 5#usize) := by change ¬ d.val < 5; omega
      have hd5 : d.val = 5 := by omega
      have heq : absF prod = circleBasisF (zs k).1 (zs k).2 j.val := by
        rw [hp_a, hd5, circleBasisF_eq_prod5 _ _ j.val hj, ← Fin.prod_univ_eq_prod_range]
      refine ⟨⟨prod, ?_, hp_c, heq⟩, ⟨prod, ?_, hp_c, heq⟩, ⟨prod, ?_, hp_c, heq⟩⟩
      · unfold f5w24_weights.PointWeightsF5W24.raw_loop0; rw [loop]
        simp only [f5w24_weights.PointWeightsF5W24.raw_loop0.body, hge, ↓reduceIte, bind_ok]
      · unfold f5w24_weights.PointWeightsF5W24.raw_loop1; rw [loop]
        simp only [f5w24_weights.PointWeightsF5W24.raw_loop1.body, hge, ↓reduceIte, bind_ok]
      · unfold f5w24_weights.PointWeightsF5W24.raw_loop2; rw [loop]
        simp only [f5w24_weights.PointWeightsF5W24.raw_loop2.body, hge, ↓reduceIte, bind_ok]
    | succ rem ih =>
      intro d hd prod hp_c hp_a
      have hdlt : d.val < 5 := by omega
      have hlt : d < 5#usize := hdlt
      let i := Usize.wrapping_mul 4#usize d
      let i1 := Usize.wrapping_add base i
      let i2 := Usize.wrapping_mul 2#usize d
      let i3 := UScalar.cast .U32 i2
      let i4 := Usize.wrapping_shr j i3
      let i5 := i4 &&& 3#usize
      let i6 := Usize.wrapping_add i1 i5
      have hi : i.val = 4 * d.val := by
        unfold i; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * d.val ≤ 2 ^ 30; omega))
      have hi1 : i1.val = 20 * k.val + 4 * d.val := by
        unfold i1; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hb, hi]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by have := k.isLt; change 20 * k.val + 4 * d.val ≤ 2 ^ 30; omega))
      have hi2 : i2.val = 2 * d.val := by
        unfold i2; rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 2 * d.val ≤ 2 ^ 30; omega))
      have hi3 : i3.val = 2 * d.val := by
        unfold i3; rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi2]; change _ < 2 ^ 32; omega), hi2]
      have hi4 : i4.val = j.val / 2 ^ (2 * d.val) := by
        unfold i4; rw [usize_shr_val_small j i3 (by omega), hi3]
      have hi5 : i5.val = (j.val / 2 ^ (2 * d.val)) % 4 := by
        unfold i5; rw [UScalar.val_and, hi4, show (3#usize).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have hi6 : i6.val = 20 * k.val + 4 * d.val + (j.val / 2 ^ (2 * d.val)) % 4 := by
        unfold i6; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi1, hi5]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by have := k.isLt; change 20 * k.val + 4 * d.val + _ ≤ 2 ^ 30; omega))
      have hi6_lt : i6.val < w.wide_factors.val.length := by rw [hwl, hi6]; have := k.isLt; omega
      have hgw := vec_idx w.wide_factors i6 hi6_lt
      obtain ⟨prod1, hmul, cprod1, aprod1⟩ := f_mul prod (w.wide_factors.val[i6.val]'hi6_lt) hp_c (hwc i6.val hi6_lt)
      let d1 := Usize.wrapping_add d 1#usize
      have hd1 : d1.val = d.val + 1 := by
        unfold d1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change d.val + 1 ≤ 2 ^ 30; omega))
      have ha1 : absF prod1 = ∏ m ∈ Finset.range d1.val, stepFn m := by
        have hstep_eq : absF (w.wide_factors.val[i6.val]'hi6_lt) = stepFn d.val := by
          have hv := hwv k ⟨d.val, hdlt⟩ ⟨(j.val / 2 ^ (2 * d.val)) % 4, by omega⟩ (by rw [hwl]; have := k.isLt; omega)
          simp only [hi6]; exact hv
        rw [hd1, Finset.prod_range_succ, aprod1, hp_a, hstep_eq]
      obtain ⟨⟨o0, ho0, co0, ao0⟩, ⟨o1, ho1, co1, ao1⟩, ⟨o2, ho2, co2, ao2⟩⟩ := ih d1 (by omega) prod1 cprod1 ha1
      refine ⟨⟨o0, ?_, co0, ao0⟩, ⟨o1, ?_, co1, ao1⟩, ⟨o2, ?_, co2, ao2⟩⟩
      · unfold f5w24_weights.PointWeightsF5W24.raw_loop0; rw [loop]; dsimp only
        have hbd : f5w24_weights.PointWeightsF5W24.raw_loop0.body w.wide_factors j base prod d =
            Result.ok (ControlFlow.cont (prod1, d1)) := by
          unfold f5w24_weights.PointWeightsF5W24.raw_loop0.body
          rw [ite_eq_left hlt, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift]
          dsimp only [i6, i5, i4, i3, i2, i1, i] at hgw hmul
          rw [hgw, bind_ok, hmul, bind_ok, bind_lift]
        rw [hbd, bind_ok]; exact ho0
      · unfold f5w24_weights.PointWeightsF5W24.raw_loop1; rw [loop]; dsimp only
        have hbd : f5w24_weights.PointWeightsF5W24.raw_loop1.body w.wide_factors j base prod d =
            Result.ok (ControlFlow.cont (prod1, d1)) := by
          unfold f5w24_weights.PointWeightsF5W24.raw_loop1.body
          rw [ite_eq_left hlt, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift]
          dsimp only [i6, i5, i4, i3, i2, i1, i] at hgw hmul
          rw [hgw, bind_ok, hmul, bind_ok, bind_lift]
        rw [hbd, bind_ok]; exact ho1
      · unfold f5w24_weights.PointWeightsF5W24.raw_loop2; rw [loop]; dsimp only
        have hbd : f5w24_weights.PointWeightsF5W24.raw_loop2.body w.wide_factors j base prod d =
            Result.ok (ControlFlow.cont (prod1, d1)) := by
          unfold f5w24_weights.PointWeightsF5W24.raw_loop2.body
          rw [ite_eq_left hlt, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift]
          dsimp only [i6, i5, i4, i3, i2, i1, i] at hgw hmul
          rw [hgw, bind_ok, hmul, bind_ok, bind_lift]
        rw [hbd, bind_ok]; exact ho2
  -- Helper for MLE branches (kinds 1, 2, 3)
  have hmle_branch : ∀ (p_idx : Fin 3), kind.val = p_idx.val + 1 →
      ∃ res : Quintic,
        f5w24_weights.PointWeightsF5W24.raw w kind j = Result.ok res ∧
        CanonF res ∧
        absF res = rawWeightF alpha zs kind.val j.val := by
    intro p_idx hkp
    have hge1 : 1#usize ≤ kind := by change 1 ≤ kind.val; omega
    have hle3 : kind ≤ 3#usize := by change kind.val ≤ 3; omega
    let row : Usize := UScalar.ofNatCore (IOP.Payment.swapDigits ⟨j.val, hj⟩).val
      (usize_lt_pow_big _ (by have := (IOP.Payment.swapDigits ⟨j.val, hj⟩).isLt; omega))
    have hrow_v : row.val = tauRowNat j.val := (tauRowNat_eq_swapDigits ⟨j.val, hj⟩).symm
    have hrow_ok : transport.Variant.row transport.Variant.S2 j = Result.ok row := by
      have h1 := ProverRefine3.variant_row_s2_refines ⟨j.val, hj⟩
      have hjl : UScalar.ofNatCore j.val (usize_lt_pow_big j.val (by omega)) = j :=
        UScalar.val_eq_imp _ _ rfl
      have hrow_eq : UScalar.ofNatCore (IOP.Payment.swapDigits ⟨j.val, hj⟩).val
          (usize_lt_pow_big _ (by have := (IOP.Payment.swapDigits ⟨j.val, hj⟩).isLt; omega)) = row :=
        UScalar.val_eq_imp _ _ rfl
      calc transport.Variant.row transport.Variant.S2 j
          = transport.Variant.row transport.Variant.S2 (UScalar.ofNatCore j.val _) := congrArg _ hjl.symm
        _ = Result.ok _ := h1
        _ = Result.ok row := congrArg Result.ok hrow_eq
    let sub_k := Usize.wrapping_sub kind 1#usize
    have hsub_k : sub_k.val = p_idx.val := by
      unfold sub_k; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
      have := kind.hBounds
      change (kind.val + (2 ^ UScalarTy.Usize.numBits - 1)) % 2 ^ UScalarTy.Usize.numBits = p_idx.val
      rw [show kind.val + (2 ^ UScalarTy.Usize.numBits - 1) = p_idx.val + 2 ^ UScalarTy.Usize.numBits by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by have := p_idx.isLt; omega)]
    have hgpt := arr_idx w.points sub_k (by rw [len3, hsub_k]; exact p_idx.isLt)
    let pt := w.points.val[sub_k.val]'(by rw [len3, hsub_k]; exact p_idx.isLt)
    have hpt_c : ∀ c : Fin 10, CanonF (pt.val[c.val]'(by rw [len10]; exact c.isLt)) := fun c => by
      dsimp only [pt]; simp only [hsub_k]; exact hpc p_idx c
    let ptf : Fin 10 → F := fun c => absF (pt.val[c.val]'(by rw [len10]; exact c.isLt))
    have hloop3 : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = 10) (prod : Quintic) (hpr : CanonF prod)
        (hpra : absF prod = ∏ c ∈ Finset.range i.val,
          if hc : c < 10 then (if row.val.testBit (9 - c) then ptf ⟨c, hc⟩ else 1 - ptf ⟨c, hc⟩) else 1),
        ∃ out : Quintic,
          f5w24_weights.PointWeightsF5W24.raw_loop3 row pt prod i = Result.ok out ∧
          CanonF out ∧ absF out = mleWeight ptf row.val := by
      intro rem; induction rem with
      | zero =>
        intro i hi prod hpr hpra
        have hge : ¬ (i < 10#usize) := by change ¬ i.val < 10; omega
        have hi10 : i.val = 10 := by omega
        refine ⟨prod, ?_, hpr, ?_⟩
        · unfold f5w24_weights.PointWeightsF5W24.raw_loop3; rw [loop]
          simp only [f5w24_weights.PointWeightsF5W24.raw_loop3.body, hge, ↓reduceIte, bind_ok]
        · rw [hpra, hi10, mleWeight, ← Fin.prod_univ_eq_prod_range]
          apply Finset.prod_congr rfl; intro c _; rw [dite_eq_left c.isLt]
      | succ rem ih =>
        intro i hi prod hpr hpra
        have hilt : i.val < 10 := by omega
        let i1 := UScalar.cast .U32 i
        have hi1 : i1.val = i.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change i.val < 2 ^ 32; omega)
        let i2 := Usize.wrapping_shr 512#usize i1
        have hi2 : i2.val = 2 ^ (9 - i.val) := by
          unfold i2; rw [usize_shr_val_small 512#usize i1 (by rw [hi1]; omega), hi1]
          change 2 ^ 9 / 2 ^ i.val = 2 ^ (9 - i.val)
          rw [show (9 : ℕ) = (9 - i.val) + i.val by omega, pow_add, Nat.mul_div_cancel _ (by positivity)]
          congr 1; omega
        let i3 := row &&& i2
        have hi3_zero : i3 = 0#usize ↔ row.val.testBit (9 - i.val) = false := by
          have hv : i3.val = row.val &&& 2 ^ (9 - i.val) := by unfold i3; rw [UScalar.val_and, hi2]
          constructor
          · intro hz
            have h0 : (row.val &&& 2 ^ (9 - i.val)).testBit (9 - i.val) = false := by
              rw [← hv, hz]; change (0 : ℕ).testBit _ = false; exact Nat.zero_testBit _
            simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using h0
          · intro hf
            apply UScalar.val_eq_imp; change i3.val = 0; rw [hv]
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hb : 9 - i.val = b
            · subst hb; simp [hf]
            · simp [hb]
        have hgq := arr_idx pt i (by rw [len10]; exact hilt)
        have hfac : ∃ fac : Quintic,
            (if i3 = 0#usize then do let q ← Array.index_usize pt i; Quintic.sub Quintic.ONE q
             else Array.index_usize pt i) = Result.ok fac ∧
            CanonF fac ∧
            absF fac = if row.val.testBit (9 - i.val) then ptf ⟨i.val, hilt⟩ else 1 - ptf ⟨i.val, hilt⟩ := by
          by_cases htb : row.val.testBit (9 - i.val) = true
          · have hne : i3 ≠ 0#usize := fun h => by rw [hi3_zero.mp h] at htb; cases htb
            exact ⟨pt.val[i.val]'(by rw [len10]; exact hilt), by rw [ite_eq_right hne, hgq],
              hpt_c ⟨i.val, hilt⟩, by rw [ite_eq_left htb]⟩
          · have hf : row.val.testBit (9 - i.val) = false := Bool.eq_false_iff.mpr htb
            have hz : i3 = 0#usize := hi3_zero.mpr hf
            obtain ⟨fac, hsub, cfac, afac⟩ := f_sub Quintic.ONE (pt.val[i.val]'(by rw [len10]; exact hilt))
              q_one_c (hpt_c ⟨i.val, hilt⟩)
            exact ⟨fac, by rw [ite_eq_left hz, hgq, bind_ok, hsub], cfac,
              by rw [ite_eq_right htb, afac, q_one_a]⟩
        obtain ⟨fac, hfac_ok, cfac, afac⟩ := hfac
        obtain ⟨prod1, hmul, cprod1, aprod1⟩ := f_mul prod fac hpr cfac
        let i4 := Usize.wrapping_add i 1#usize
        have hi4 : i4.val = i.val + 1 := by
          unfold i4; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change i.val + 1 ≤ 2 ^ 30; omega))
        have hpra1 : absF prod1 = ∏ c ∈ Finset.range i4.val,
            if hc : c < 10 then (if row.val.testBit (9 - c) then ptf ⟨c, hc⟩ else 1 - ptf ⟨c, hc⟩) else 1 := by
          rw [hi4, Finset.prod_range_succ, aprod1, hpra, afac, dite_eq_left hilt]
        obtain ⟨out, hrest, cout, aout⟩ := ih i4 (by omega) prod1 cprod1 hpra1
        refine ⟨out, ?_, cout, aout⟩
        have hbody : f5w24_weights.PointWeightsF5W24.raw_loop3.body row pt prod i =
            Result.ok (ControlFlow.cont (prod1, i4)) := by
          unfold f5w24_weights.PointWeightsF5W24.raw_loop3.body
          rw [ite_eq_left (show i < 10#usize from hilt), bind_lift, bind_lift, bind_lift]
          dsimp only [i3, i2, i1] at hfac_ok
          rw [hfac_ok, bind_ok, hmul, bind_ok, bind_lift]
        unfold f5w24_weights.PointWeightsF5W24.raw_loop3; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
    obtain ⟨out, hout, cout, aout⟩ := hloop3 10 0#usize (by decide) Quintic.ONE q_one_c (by simp [q_one_a])
    refine ⟨out, ?_, cout, ?_⟩
    · have hraw_mle : f5w24_weights.PointWeightsF5W24.raw w kind j = (do
          let row ← transport.Variant.row transport.Variant.S2 j
          let i ← lift (Std.Usize.wrapping_sub kind 1#usize)
          let pt ← Array.index_usize w.points i
          f5w24_weights.PointWeightsF5W24.raw_loop3 row pt Quintic.ONE 0#usize) := by
        unfold f5w24_weights.PointWeightsF5W24.raw
        rcases (by have := p_idx.isLt; omega : kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3) with h1' | h2' | h3' <;>
          (first | rw [h1'] | rw [h2'] | rw [h3']) <;>
          (show (if 1#usize ≤ kind then if kind ≤ 3#usize then _ else _ else _) = _; rw [ite_eq_left hge1, ite_eq_left hle3])
      rw [hraw_mle, hrow_ok, bind_ok, bind_lift]; dsimp only [sub_k] at hgpt; rw [hgpt, bind_ok]; exact hout
    · rw [aout, hrow_v]; unfold rawWeightF
      have hptf_eq : ptf = (if p_idx.val = 0 then alpha else if p_idx.val = 1 then succPointF alpha else xor12PointF alpha) := by
        funext c; dsimp only [ptf, pt]; simp only [hsub_k]
        have hv := hpv p_idx c
        rw [hv]; fin_cases p_idx <;> simp
      rw [hptf_eq]; fin_cases p_idx <;> simp [hkp]

  -- Dispatch on kind.val ∈ {0..7}
  have hk_cases : kind.val = 0 ∨ kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3 ∨
                  kind.val = 4 ∨ kind.val = 5 ∨ kind.val = 6 ∨ kind.val = 7 := by omega
  rcases hk_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · -- kind = 0 (s2InactiveBit)
    let i := Usize.wrapping_shr j 4#u32
    have hi : i.val = j.val / 16 := by unfold i; rw [usize_shr_val_small j 4#u32 (by decide)]; rfl
    have hg_lt64 : i.val < 64 := by rw [hi]; omega
    have hg_idx := arr_idx f5w24_weights.S2_INACTIVE_GROUPS i (by rw [f5w24_weights.S2_INACTIVE_GROUPS.property]; exact hg_lt64)
    let g_u8 := f5w24_weights.S2_INACTIVE_GROUPS.val[i.val]'(by rw [f5w24_weights.S2_INACTIVE_GROUPS.property]; exact hg_lt64)
    have hg_lt14 : g_u8.val < 12 := by simpa [g_u8, hi] using s2_inactive_groups_lt14 ⟨j.val / 16, by omega⟩
    let g := UScalar.cast .Usize g_u8
    have hg_v : g.val = g_u8.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by omega))
    have hm_idx := arr_idx f5w24_weights.S2_INACTIVE_MASKS g (by rw [f5w24_weights.S2_INACTIVE_MASKS.property, hg_v]; exact hg_lt14)
    let m := f5w24_weights.S2_INACTIVE_MASKS.val[g.val]'(by rw [f5w24_weights.S2_INACTIVE_MASKS.property, hg_v]; exact hg_lt14)
    let i3 := j &&& 15#usize
    have hi3 : i3.val = j.val % 16 := by
      unfold i3; rw [UScalar.val_and, show (15#usize).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    let i4 := UScalar.cast .U32 i3
    have hi4 : i4.val = j.val % 16 := by unfold i4; rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hi3]; change _ < 2 ^ 32; omega), hi3]
    let i5 := U16.wrapping_shr m i4
    have hi5 : i5.val = m.val / 2 ^ (j.val % 16) := by unfold i5; rw [u16_shr_val_small m i4 (by omega), hi4]
    let i6 := i5 &&& 1#u16
    have hi6 : i6.val = (m.val / 2 ^ (j.val % 16)) % 2 := by
      unfold i6; rw [UScalar.val_and, hi5, show (1#u16).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hbit_eq : (i6 != 0#u16) = s2InactiveBit j.val := by
      unfold s2InactiveBit; rw [dite_eq_left hj]
      have hgm : g.val = g_u8.val % 12 := by rw [hg_v, Nat.mod_eq_of_lt hg_lt14]
      have hne_iff : (i6 != 0#u16) = (i6.val != 0) := by
        by_cases hz : i6.val = 0
        · have heq : i6 = 0#u16 := UScalar.val_eq_imp _ _ hz
          rw [heq]; simp only [bne_self_eq_false, show (0#u16).val = 0 from rfl]
        · have hne : i6 ≠ 0#u16 := fun h => hz (congrArg UScalar.val h)
          rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hz]
      rw [hne_iff, hi6]; simp only [m, hgm, g_u8, hi]
    refine ⟨if i6 != 0#u16 then Quintic.ONE else Quintic.ZERO, ?_, ?_, ?_⟩
    · unfold f5w24_weights.PointWeightsF5W24.raw; rw [h0]
      rw [bind_lift]; dsimp only [i] at hg_idx
      rw [hg_idx, bind_ok, bind_lift]; dsimp only [g, g_u8] at hm_idx
      rw [hm_idx, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
      dsimp only [i6, i5, i4, i3, m]; split_ifs <;> rfl
    · split_ifs <;> [exact q_one_c; exact q_zero_c]
    · rw [rawWeightF, ite_eq_left h0, ← hbit_eq]; split_ifs <;> [exact q_one_a; exact q_zero_a]
  · exact hmle_branch ⟨0, by decide⟩ h1
  · exact hmle_branch ⟨1, by decide⟩ h2
  · exact hmle_branch ⟨2, by decide⟩ h3
  · -- kind = 4 (mask polynomial powers)
    have hraw4 : f5w24_weights.PointWeightsF5W24.raw w kind j = (do
        let i ← j % 16#usize
        if i >= 14#usize then Result.ok Quintic.ZERO
        else if 64#usize ≤ j then
          if j ≤ 319#usize then
            let i1 ← lift (Std.Usize.wrapping_sub j 64#usize)
            let i2 ← i1 / 32#usize
            let a ← Array.index_usize w.points 0#usize
            let q ← Array.index_usize a i2
            let i3 ← j / 16#usize
            let i4 ← i3 % 2#usize
            let i5 ← lift (Std.Usize.wrapping_mul 14#usize i4)
            let i6 ← lift (Std.Usize.wrapping_add i i5)
            let i7 ← lift (UScalar.cast .U64 i6)
            Quintic.pow q i7
          else if 960#usize ≤ j then
            if j ≤ 1023#usize then
              let i1 ← lift (Std.Usize.wrapping_sub j 960#usize)
              let i2 ← i1 / 32#usize
              let i3 ← lift (Std.Usize.wrapping_add 8#usize i2)
              let a ← Array.index_usize w.points 0#usize
              let q ← Array.index_usize a i3
              let i4 ← j / 16#usize
              let i5 ← i4 % 2#usize
              let i6 ← lift (Std.Usize.wrapping_mul 14#usize i5)
              let i7 ← lift (Std.Usize.wrapping_add i i6)
              let i8 ← lift (UScalar.cast .U64 i7)
              Quintic.pow q i8
            else Result.ok Quintic.ZERO
          else Result.ok Quintic.ZERO
        else if 960#usize ≤ j then
          if j ≤ 1023#usize then
            let i1 ← lift (Std.Usize.wrapping_sub j 960#usize)
            let i2 ← i1 / 32#usize
            let i3 ← lift (Std.Usize.wrapping_add 8#usize i2)
            let a ← Array.index_usize w.points 0#usize
            let q ← Array.index_usize a i3
            let i4 ← j / 16#usize
            let i5 ← i4 % 2#usize
            let i6 ← lift (Std.Usize.wrapping_mul 14#usize i5)
            let i7 ← lift (Std.Usize.wrapping_add i i6)
            let i8 ← lift (UScalar.cast .U64 i7)
            Quintic.pow q i8
          else Result.ok Quintic.ZERO
        else Result.ok Quintic.ZERO) := by
      unfold f5w24_weights.PointWeightsF5W24.raw; rw [h4]; rfl
    let rem16 : Usize := UScalar.ofNatCore (j.val % 16) (usize_lt_pow_big _ (by omega))
    have hrem16 : j % 16#usize = Result.ok rem16 := usize_rem_eq' j 16#usize rem16 (by decide) rfl
    by_cases h14 : j.val % 16 ≥ 14
    · refine ⟨Quintic.ZERO, ?_, q_zero_c, ?_⟩
      · rw [hraw4, hrem16, bind_ok, ite_eq_left (show rem16 ≥ 14#usize from h14)]
      · rw [q_zero_a]; unfold rawWeightF; simp [h4, show ¬ (j.val % 16 < 14) by omega]
    · have hlt14 : j.val % 16 < 14 := by omega
      have hnot14 : ¬ (rem16 ≥ 14#usize) := by change ¬ j.val % 16 ≥ 14; omega
      let q16 : Usize := UScalar.ofNatCore (j.val / 16) (usize_lt_pow_big _ (by omega))
      have hdiv16 : j / 16#usize = Result.ok q16 := usize_div_eq' j 16#usize q16 (by decide) rfl
      let par : Usize := UScalar.ofNatCore ((j.val / 16) % 2) (usize_lt_pow_big _ (by omega))
      have hpar : q16 % 2#usize = Result.ok par := usize_rem_eq' q16 2#usize par (by decide) rfl
      let exp_u := Usize.wrapping_add rem16 (Usize.wrapping_mul 14#usize par)
      have hexp_v : exp_u.val = j.val % 16 + 14 * ((j.val / 16) % 2) := by
        unfold exp_u
        have hm : (Usize.wrapping_mul 14#usize par).val = 14 * ((j.val / 16) % 2) := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 14 * ((j.val / 16) % 2) ≤ 2 ^ 30; omega))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]
        exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change j.val % 16 + 14 * ((j.val / 16) % 2) ≤ 2 ^ 30; omega))
      let exp64 := UScalar.cast .U64 exp_u
      have hexp64 : exp64.val = j.val % 16 + 14 * ((j.val / 16) % 2) := by
        unfold exp64; rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hexp_v]; change _ < 2 ^ 64; omega), hexp_v]
      have hg0 := arr_idx w.points 0#usize (by rw [len3]; decide)
      by_cases hband1 : 64 ≤ j.val ∧ j.val ≤ 319
      · let jsub := Usize.wrapping_sub j 64#usize
        have hjsub : jsub.val = j.val - 64 := by
          unfold jsub; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]; have := j.hBounds
          change (j.val + (2 ^ UScalarTy.Usize.numBits - 64)) % 2 ^ UScalarTy.Usize.numBits = j.val - 64
          rw [show j.val + (2 ^ UScalarTy.Usize.numBits - 64) = (j.val - 64) + 2 ^ UScalarTy.Usize.numBits by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        let coord : Usize := UScalar.ofNatCore ((j.val - 64) / 32) (usize_lt_pow_big _ (by omega))
        have hdiv32 : jsub / 32#usize = Result.ok coord := usize_div_eq' jsub 32#usize coord (by decide) (by rw [hjsub]; rfl)
        have hcoord_lt : coord.val < 10 := by change (j.val - 64) / 32 < 10; omega
        have hgc := arr_idx (w.points.val[0]'(by rw [len3]; decide)) coord (by rw [len10]; exact hcoord_lt)
        obtain ⟨res, hpow, cres, ares⟩ := quintic_pow_refines _ (hpc ⟨0, by decide⟩ ⟨coord.val, hcoord_lt⟩) exp64
        refine ⟨res, ?_, cres, ?_⟩
        · rw [hraw4, hrem16, bind_ok, ite_eq_right hnot14, ite_eq_left (show 64#usize ≤ j from hband1.1),
              ite_eq_left (show j ≤ 319#usize from hband1.2), bind_lift]
          dsimp only [jsub] at hdiv32; rw [hdiv32, bind_ok, hg0, bind_ok]
          change (do let q ← (w.points.val[0]'(by rw [len3]; decide)).index_usize coord; _) = _
          rw [hgc]; simp only [bind_ok, hdiv16, hpar, bind_lift]
          exact (bind_ok _ _).trans hpow
        · rw [ares, hexp64]; unfold rawWeightF
          have hcond : j.val % 16 < 14 ∧ ((64 ≤ j.val ∧ j.val ≤ 319) ∨ (960 ≤ j.val ∧ j.val ≤ 1023)) := ⟨hlt14, Or.inl hband1⟩
          simp only [h4, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hcond, show j.val < 320 by omega]
          have hpt0 := hpv ⟨0, by decide⟩ ⟨coord.val, hcoord_lt⟩
          simp only [↓reduceIte] at hpt0
          rw [hpt0]; rfl
      · by_cases hband2 : 960 ≤ j.val ∧ j.val ≤ 1023
        · let jsub := Usize.wrapping_sub j 960#usize
          have hjsub : jsub.val = j.val - 960 := by
            unfold jsub; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]; have := j.hBounds
            change (j.val + (2 ^ UScalarTy.Usize.numBits - 960)) % 2 ^ UScalarTy.Usize.numBits = j.val - 960
            rw [show j.val + (2 ^ UScalarTy.Usize.numBits - 960) = (j.val - 960) + 2 ^ UScalarTy.Usize.numBits by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          let q32 : Usize := UScalar.ofNatCore ((j.val - 960) / 32) (usize_lt_pow_big _ (by omega))
          have hdiv32 : jsub / 32#usize = Result.ok q32 := usize_div_eq' jsub 32#usize q32 (by decide) (by rw [hjsub]; rfl)
          let coord := Usize.wrapping_add 8#usize q32
          have hcoord_v : coord.val = 8 + (j.val - 960) / 32 := by
            unfold coord; rw [Usize.wrapping_add_val_eq, UScalar.size_def]
            exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 8 + (j.val - 960) / 32 ≤ 2 ^ 30; omega))
          have hcoord_lt : coord.val < 10 := by omega
          have hgc := arr_idx (w.points.val[0]'(by rw [len3]; decide)) coord (by rw [len10]; exact hcoord_lt)
          obtain ⟨res, hpow, cres, ares⟩ := quintic_pow_refines _ (hpc ⟨0, by decide⟩ ⟨coord.val, hcoord_lt⟩) exp64
          refine ⟨res, ?_, cres, ?_⟩
          · rw [hraw4, hrem16, bind_ok, ite_eq_right hnot14, ite_eq_left (show 64#usize ≤ j by change 64 ≤ j.val; omega),
                ite_eq_right (show ¬ j ≤ 319#usize by change ¬ j.val ≤ 319; omega),
                ite_eq_left (show 960#usize ≤ j from hband2.1), ite_eq_left (show j ≤ 1023#usize from hband2.2), bind_lift]
            dsimp only [jsub] at hdiv32; rw [hdiv32, bind_ok, bind_lift]
            dsimp only [coord] at hgc hpow; rw [hg0, bind_ok]
            change (do let q ← (w.points.val[0]'(by rw [len3]; decide)).index_usize (Usize.wrapping_add 8#usize q32); _) = _
            rw [hgc]; simp only [bind_ok, hdiv16, hpar, bind_lift]
            exact (bind_ok _ _).trans hpow
          · rw [ares, hexp64]; unfold rawWeightF
            have hcond : j.val % 16 < 14 ∧ ((64 ≤ j.val ∧ j.val ≤ 319) ∨ (960 ≤ j.val ∧ j.val ≤ 1023)) := ⟨hlt14, Or.inr hband2⟩
            simp only [h4, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hcond, show ¬ j.val < 320 by omega]
            have hpt0 := hpv ⟨0, by decide⟩ ⟨coord.val, hcoord_lt⟩
            simp only [↓reduceIte] at hpt0
            rw [hpt0]; congr 2; apply Fin.ext; exact hcoord_v
        · refine ⟨Quintic.ZERO, ?_, q_zero_c, ?_⟩
          · rw [hraw4, hrem16, bind_ok, ite_eq_right hnot14]
            by_cases h64 : 64 ≤ j.val
            · rw [ite_eq_left (show 64#usize ≤ j from h64),
                  ite_eq_right (show ¬ j ≤ 319#usize by change ¬ j.val ≤ 319; omega),
                  ite_eq_right (show ¬ 960#usize ≤ j by change ¬ 960 ≤ j.val; omega)]
            · rw [ite_eq_right (show ¬ 64#usize ≤ j from h64),
                  ite_eq_right (show ¬ 960#usize ≤ j by change ¬ 960 ≤ j.val; omega)]
          · rw [q_zero_a]; unfold rawWeightF
            have hnot : ¬ (j.val % 16 < 14 ∧ ((64 ≤ j.val ∧ j.val ≤ 319) ∨ (960 ≤ j.val ∧ j.val ≤ 1023))) := by omega
            simp [h4, hnot]
  · -- kind = 5, 6, 7: wide circle basis
    have hraw5 : f5w24_weights.PointWeightsF5W24.raw w kind j = (do
        let i ← lift (Std.Usize.wrapping_sub kind 5#usize)
        let base ← lift (Std.Usize.wrapping_mul 20#usize i)
        let i1 ← lift (j &&& 3#usize)
        let i2 ← lift (Std.Usize.wrapping_add base i1)
        let prod ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) w.wide_factors i2
        f5w24_weights.PointWeightsF5W24.raw_loop0 w.wide_factors j base prod 1#usize) := by
      unfold f5w24_weights.PointWeightsF5W24.raw; rw [h5]; rfl
    let k : Fin 3 := ⟨0, by decide⟩
    let i := Usize.wrapping_sub kind 5#usize
    have hi : i.val = 0 := by
      unfold i; rw [Usize.wrapping_sub_val_eq, UScalar.size_def, h5]
      change (5 + (2 ^ UScalarTy.Usize.numBits - 5)) % 2 ^ UScalarTy.Usize.numBits = 0
      have := usize_lt_pow_big 5 (by decide)
      rw [show 5 + (2 ^ UScalarTy.Usize.numBits - 5) = 2 ^ UScalarTy.Usize.numBits by omega, Nat.mod_self]
    let base := Usize.wrapping_mul 20#usize i
    have hb : base.val = 20 * k.val := by unfold base; rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hi]; simp [k]
    let i1 := j &&& 3#usize
    have hi1 : i1.val = j.val % 4 := by
      unfold i1; rw [UScalar.val_and, show (3#usize).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    let i2 := Usize.wrapping_add base i1
    have hi2 : i2.val = 20 * k.val + j.val % 4 := by
      unfold i2; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hb, hi1]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by simp [k]; omega))
    have hgw := vec_idx w.wide_factors i2 (by rw [hwl, hi2]; simp [k]; omega)
    have hprod0 : absF (w.wide_factors.val[i2.val]'(by rw [hwl, hi2]; simp [k]; omega)) =
        ∏ m ∈ Finset.range (1#usize).val,
          let c := (j.val / 2 ^ (2 * m)) % 4
          if m = 0 then (if c % 2 = 0 then 1 else (zs k).2) * (if c / 2 = 0 then 1 else (zs k).1)
          else (if c % 2 = 0 then 1 else iterDoubleF (2 * m - 1) (zs k).1) *
               (if c / 2 = 0 then 1 else iterDoubleF (2 * m) (zs k).1) := by
      have hv := hwv k ⟨0, by decide⟩ ⟨j.val % 4, by omega⟩ (by rw [hwl]; simp [k]; omega)
      change absF _ = ∏ m ∈ Finset.range 1, _
      rw [Finset.prod_range_one]
      simpa only [hi2, Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte, Nat.add_zero] using hv
    obtain ⟨⟨out, hout, cout, aout⟩, _, _⟩ := hwide_body k base hb 4 1#usize (by decide) _ (hwc _ _) hprod0
    refine ⟨out, ?_, cout, ?_⟩
    · rw [hraw5, bind_lift, bind_lift, bind_lift, bind_lift]; dsimp only [i2, i1, base, i] at hgw hout
      rw [hgw, bind_ok]; exact hout
    · rw [aout]; unfold rawWeightF; simp [h5, k]
  · have hraw6 : f5w24_weights.PointWeightsF5W24.raw w kind j = (do
        let i ← lift (Std.Usize.wrapping_sub kind 5#usize)
        let base ← lift (Std.Usize.wrapping_mul 20#usize i)
        let i1 ← lift (j &&& 3#usize)
        let i2 ← lift (Std.Usize.wrapping_add base i1)
        let prod ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) w.wide_factors i2
        f5w24_weights.PointWeightsF5W24.raw_loop1 w.wide_factors j base prod 1#usize) := by
      unfold f5w24_weights.PointWeightsF5W24.raw; rw [h6]; rfl
    let k : Fin 3 := ⟨1, by decide⟩
    let i := Usize.wrapping_sub kind 5#usize
    have hi : i.val = 1 := by
      unfold i; rw [Usize.wrapping_sub_val_eq, UScalar.size_def, h6]; have := usize_lt_pow_big 6 (by decide)
      change (6 + (2 ^ UScalarTy.Usize.numBits - 5)) % 2 ^ UScalarTy.Usize.numBits = 1
      rw [show 6 + (2 ^ UScalarTy.Usize.numBits - 5) = 1 + 2 ^ UScalarTy.Usize.numBits by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let base := Usize.wrapping_mul 20#usize i
    have hb : base.val = 20 * k.val := by
      unfold base; rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hi]; exact Nat.mod_eq_of_lt (usize_lt_pow_big 20 (by decide))
    let i1 := j &&& 3#usize
    have hi1 : i1.val = j.val % 4 := by
      unfold i1; rw [UScalar.val_and, show (3#usize).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    let i2 := Usize.wrapping_add base i1
    have hi2 : i2.val = 20 * k.val + j.val % 4 := by
      unfold i2; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hb, hi1]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by simp [k]; omega))
    have hgw := vec_idx w.wide_factors i2 (by rw [hwl, hi2]; simp [k]; omega)
    have hprod0 : absF (w.wide_factors.val[i2.val]'(by rw [hwl, hi2]; simp [k]; omega)) =
        ∏ m ∈ Finset.range (1#usize).val,
          let c := (j.val / 2 ^ (2 * m)) % 4
          if m = 0 then (if c % 2 = 0 then 1 else (zs k).2) * (if c / 2 = 0 then 1 else (zs k).1)
          else (if c % 2 = 0 then 1 else iterDoubleF (2 * m - 1) (zs k).1) *
               (if c / 2 = 0 then 1 else iterDoubleF (2 * m) (zs k).1) := by
      have hv := hwv k ⟨0, by decide⟩ ⟨j.val % 4, by omega⟩ (by rw [hwl]; simp [k]; omega)
      change absF _ = ∏ m ∈ Finset.range 1, _
      rw [Finset.prod_range_one]
      simpa only [hi2, Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte, Nat.add_zero] using hv
    obtain ⟨_, ⟨out, hout, cout, aout⟩, _⟩ := hwide_body k base hb 4 1#usize (by decide) _ (hwc _ _) hprod0
    refine ⟨out, ?_, cout, ?_⟩
    · rw [hraw6, bind_lift, bind_lift, bind_lift, bind_lift]; dsimp only [i2, i1, base, i] at hgw hout
      rw [hgw, bind_ok]; exact hout
    · rw [aout]; unfold rawWeightF; simp [h6, k]
  · have hraw7 : f5w24_weights.PointWeightsF5W24.raw w kind j = (do
        let i ← lift (Std.Usize.wrapping_sub kind 5#usize)
        let base ← lift (Std.Usize.wrapping_mul 20#usize i)
        let i1 ← lift (j &&& 3#usize)
        let i2 ← lift (Std.Usize.wrapping_add base i1)
        let prod ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) w.wide_factors i2
        f5w24_weights.PointWeightsF5W24.raw_loop2 w.wide_factors j base prod 1#usize) := by
      unfold f5w24_weights.PointWeightsF5W24.raw; rw [h7]; rfl
    let k : Fin 3 := ⟨2, by decide⟩
    let i := Usize.wrapping_sub kind 5#usize
    have hi : i.val = 2 := by
      unfold i; rw [Usize.wrapping_sub_val_eq, UScalar.size_def, h7]; have := usize_lt_pow_big 7 (by decide)
      change (7 + (2 ^ UScalarTy.Usize.numBits - 5)) % 2 ^ UScalarTy.Usize.numBits = 2
      rw [show 7 + (2 ^ UScalarTy.Usize.numBits - 5) = 2 + 2 ^ UScalarTy.Usize.numBits by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let base := Usize.wrapping_mul 20#usize i
    have hb : base.val = 20 * k.val := by
      unfold base; rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hi]; exact Nat.mod_eq_of_lt (usize_lt_pow_big 40 (by decide))
    let i1 := j &&& 3#usize
    have hi1 : i1.val = j.val % 4 := by
      unfold i1; rw [UScalar.val_and, show (3#usize).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    let i2 := Usize.wrapping_add base i1
    have hi2 : i2.val = 20 * k.val + j.val % 4 := by
      unfold i2; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hb, hi1]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by simp [k]; omega))
    have hgw := vec_idx w.wide_factors i2 (by rw [hwl, hi2]; simp [k]; omega)
    have hprod0 : absF (w.wide_factors.val[i2.val]'(by rw [hwl, hi2]; simp [k]; omega)) =
        ∏ m ∈ Finset.range (1#usize).val,
          let c := (j.val / 2 ^ (2 * m)) % 4
          if m = 0 then (if c % 2 = 0 then 1 else (zs k).2) * (if c / 2 = 0 then 1 else (zs k).1)
          else (if c % 2 = 0 then 1 else iterDoubleF (2 * m - 1) (zs k).1) *
               (if c / 2 = 0 then 1 else iterDoubleF (2 * m) (zs k).1) := by
      have hv := hwv k ⟨0, by decide⟩ ⟨j.val % 4, by omega⟩ (by rw [hwl]; simp [k]; omega)
      change absF _ = ∏ m ∈ Finset.range 1, _
      rw [Finset.prod_range_one]
      simpa only [hi2, Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte, Nat.add_zero] using hv
    obtain ⟨_, _, ⟨out, hout, cout, aout⟩⟩ := hwide_body k base hb 4 1#usize (by decide) _ (hwc _ _) hprod0
    refine ⟨out, ?_, cout, ?_⟩
    · rw [hraw7, bind_lift, bind_lift, bind_lift, bind_lift]; dsimp only [i2, i1, base, i] at hgw hout
      rw [hgw, bind_ok]; exact hout
    · rw [aout]; unfold rawWeightF; simp [h7, k]

/-- Refinement of `f5w24_weights.kappa_sum_f`: Horner evaluation of `∑_{k < 8} parts[k] * kappa^k`. -/
theorem kappa_sum_f_refines (kappa : Quintic) (hkap : CanonF kappa)
    (parts : Array Quintic 8#usize)
    (hp : ∀ k : Fin 8, CanonF (parts.val[k.val]'(by rw [parts.property]; exact k.isLt))) :
    ∃ res : Quintic,
      f5w24_weights.kappa_sum_f kappa parts = Result.ok res ∧
      CanonF res ∧
      absF res = ∑ k : Fin 8, absF (parts.val[k.val]'(by rw [parts.property]; exact k.isLt)) * (absF kappa) ^ k.val := by
  have hloop : ∀ (c : ℕ) (kind : Usize) (_ : kind.val = c) (_ : c ≤ 7)
      (acc : Quintic) (hacc : CanonF acc),
      ∃ out : Quintic,
        f5w24_weights.kappa_sum_f_loop kappa parts acc kind = Result.ok out ∧
        CanonF out ∧
        absF out = absF acc * (absF kappa) ^ c +
          ∑ m ∈ Finset.range c, if hm : m < 8 then absF (parts.val[m]'(by rw [parts.property]; exact hm)) * (absF kappa) ^ m else 0 := by
    intro c; induction c with
    | zero =>
      intro kind hkv _ acc hacc
      have hgt : ¬ (kind > 0#usize) := by change ¬ kind.val > 0; omega
      refine ⟨acc, ?_, hacc, by simp⟩
      unfold f5w24_weights.kappa_sum_f_loop; rw [loop]
      simp only [f5w24_weights.kappa_sum_f_loop.body, hgt, ↓reduceIte, bind_ok]
    | succ c ih =>
      intro kind hkv hc7 acc hacc
      have hgt : kind > 0#usize := by change kind.val > 0; omega
      let kind1 := Usize.wrapping_sub kind 1#usize
      have hk1 : kind1.val = c := by
        unfold kind1; rw [Usize.wrapping_sub_val_eq, UScalar.size_def]; have := kind.hBounds
        change (kind.val + (2 ^ UScalarTy.Usize.numBits - 1)) % 2 ^ UScalarTy.Usize.numBits = c
        rw [show kind.val + (2 ^ UScalarTy.Usize.numBits - 1) = c + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hg := arr_idx parts kind1 (by rw [parts.property]; change kind1.val < 8; omega)
      obtain ⟨acc1, hma, cacc1, aacc1⟩ := f_mul_add acc kappa (parts.val[kind1.val]'(by rw [parts.property]; change kind1.val < 8; omega))
        hacc hkap (hp ⟨kind1.val, by omega⟩)
      obtain ⟨out, hrest, cout, aout⟩ := ih kind1 hk1 (by omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_weights.kappa_sum_f_loop.body kappa parts acc kind =
            Result.ok (ControlFlow.cont (acc1, kind1)) := by
          unfold f5w24_weights.kappa_sum_f_loop.body
          rw [ite_eq_left hgt, bind_lift]; dsimp only [kind1] at hg hma
          rw [hg, bind_ok, hma, bind_ok]
        unfold f5w24_weights.kappa_sum_f_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, Finset.sum_range_succ, dite_eq_left (by omega : c < 8)]
        simp only [hk1]; ring
  have hg7 := arr_idx parts 7#usize (by rw [parts.property]; decide)
  obtain ⟨out, hout, cout, aout⟩ := hloop 7 7#usize rfl le_rfl (parts.val[7]'(by rw [parts.property]; decide)) (hp ⟨7, by decide⟩)
  refine ⟨out, ?_, cout, ?_⟩
  · unfold f5w24_weights.kappa_sum_f; rw [hg7, bind_ok]; exact hout
  · rw [aout, Fin.sum_univ_castSucc]
    have h7 : ∑ m ∈ Finset.range 7, (if hm : m < 8 then absF (parts.val[m]'(by rw [parts.property]; exact hm)) * absF kappa ^ m else 0) =
        ∑ k : Fin 7, absF (parts.val[k.castSucc.val]'(by rw [parts.property]; exact k.castSucc.isLt)) * absF kappa ^ k.castSucc.val := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro k _; rw [dite_eq_left (by omega)]; rfl
    rw [h7]; simp only [Fin.val_last]; ring

/-- **Headline `PointWeightsF5W24.materialize` refinement**: returns a 1,024-element canonical
`Vec Quintic` matching `combinedWeightF alpha zs (absF kappa) j` for every `j < 1024`. -/
theorem point_weights_materialize_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (kappa : Quintic) (hkap : CanonF kappa) :
    ∃ out : alloc.vec.Vec Quintic,
      f5w24_weights.PointWeightsF5W24.materialize w kappa = Result.ok out ∧
      out.val.length = 1024 ∧
      (∀ j (hj : j < out.val.length), CanonF (out.val[j]'hj)) ∧
      ∀ j (hj : j < out.val.length),
        absF (out.val[j]'hj) = combinedWeightF alpha zs (absF kappa) j := by
  have hloop : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024) (acc : alloc.vec.Vec Quintic)
      (hal : acc.val.length = j.val)
      (hac : ∀ idx (hidx : idx < acc.val.length), CanonF (acc.val[idx]'hidx))
      (hav : ∀ idx (hidx : idx < acc.val.length), absF (acc.val[idx]'hidx) = combinedWeightF alpha zs (absF kappa) idx),
      ∃ out : alloc.vec.Vec Quintic,
        f5w24_weights.PointWeightsF5W24.materialize_loop { start := j, «end» := 1024#usize } w kappa acc = Result.ok out ∧
        out.val.length = 1024 ∧
        (∀ idx (hidx : idx < out.val.length), CanonF (out.val[idx]'hidx)) ∧
        ∀ idx (hidx : idx < out.val.length), absF (out.val[idx]'hidx) = combinedWeightF alpha zs (absF kappa) idx := by
    intro rem; induction rem with
    | zero =>
      intro j hj acc hal hac hav
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje; refine ⟨acc, ?_, hal, hac, hav⟩
      unfold f5w24_weights.PointWeightsF5W24.materialize_loop; rw [loop]; dsimp only
      unfold f5w24_weights.PointWeightsF5W24.materialize_loop.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj acc hal hac hav
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      have hspec := core.array.from_fn.spec (T := Quintic) (F := f5w24_weights.PointWeightsF5W24.materialize.closure)
        8#usize f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
        (w, j) (fun _ st => st = (w, j))
        (fun k v => CanonF v ∧ absF v = rawWeightF alpha zs k j.val)
        rfl
        (fun k st hk hst => by
          subst hst
          obtain ⟨q, hq, cq, aq⟩ := point_weights_raw_refines alpha zs w hw k j hk hjlt
          have hcall : f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut (w, j) k =
              Result.ok (q, (w, j)) := by
            unfold f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
            change (w.raw k j >>= fun q' => Result.ok (q', (w, j))) = _
            rw [hq]; exact bind_ok q _
          change Aeneas.Std.WP.spec (f5w24_weights.PointWeightsF5W24.materialize.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut (w, j) k) _
          rw [hcall]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨⟨cq, aq⟩, rfl⟩)
      obtain ⟨parts, hparts_ok, hparts_inv⟩ := spec_elim' hspec
      obtain ⟨q, hq_ok, cq, aq⟩ := kappa_sum_f_refines kappa hkap parts (fun k => (hparts_inv k.val (by rw [parts.property]; exact k.isLt)).1)
      have aq_comb : absF q = combinedWeightF alpha zs (absF kappa) j.val := by
        rw [aq]; unfold combinedWeightF; apply Finset.sum_congr rfl; intro k _
        rw [(hparts_inv k.val (by rw [parts.property]; exact k.isLt)).2]
      obtain ⟨acc1, hpush, hacc1_v⟩ := vec_push acc q (by omega)
      have hacc1_len : acc1.val.length = j1.val := by rw [hacc1_v, List.length_append, List.length_singleton, hal]; rfl
      obtain ⟨out, hrest, hol, hoc, hov⟩ := ih j1 (by change j.val + 1 + rem = 1024; omega) acc1 hacc1_len
        (fun idx hidx => by
          by_cases hlt' : idx < acc.val.length
          · have : acc1.val[idx]'hidx = acc.val[idx]'hlt' := by simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hac idx hlt'
          · have heq : idx = acc.val.length := by rw [hacc1_len] at hidx; change idx < j.val + 1 at hidx; omega
            have : acc1.val[idx]'hidx = q := by simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this]; exact cq)
        (fun idx hidx => by
          by_cases hlt' : idx < acc.val.length
          · have : acc1.val[idx]'hidx = acc.val[idx]'hlt' := by simp only [hacc1_v]; exact List.getElem_append_left hlt'
            rw [this]; exact hav idx hlt'
          · have heq : idx = acc.val.length := by rw [hacc1_len] at hidx; change idx < j.val + 1 at hidx; omega
            have : acc1.val[idx]'hidx = q := by simp only [hacc1_v, heq]; rw [List.getElem_append_right le_rfl]; simp
            rw [this, aq_comb, heq, hal])
      refine ⟨out, ?_, hol, hoc, hov⟩
      have hbody : f5w24_weights.PointWeightsF5W24.materialize_loop.body w kappa { start := j, «end» := 1024#usize } acc =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, acc1)) := by
        unfold f5w24_weights.PointWeightsF5W24.materialize_loop.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [hparts_ok, bind_ok, hq_ok, bind_ok, hpush, bind_ok]
      unfold f5w24_weights.PointWeightsF5W24.materialize_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨out, hout, hol, hoc, hov⟩ := hloop 1024 0#usize (by decide)
    (alloc.vec.Vec.with_capacity Quintic 1024#usize) (by simp [alloc.vec.Vec.with_capacity])
    (fun _ h => by simp [alloc.vec.Vec.with_capacity] at h) (fun _ h => by simp [alloc.vec.Vec.with_capacity] at h)
  refine ⟨out, ?_, hol, hoc, hov⟩
  unfold f5w24_weights.PointWeightsF5W24.materialize; dsimp only; exact hout

/-- Refinement of `f5w24_weights.powers_g 4#usize x`: computes `[1, x, x^2, x^3]` in `G`. -/
theorem powers_g_4_refines (x : Decic) (hx : CanonG x) :
    ∃ out : Array Decic 4#usize,
      f5w24_weights.powers_g 4#usize x = Result.ok out ∧
      (∀ k : Fin 4, CanonG (out.val[k.val]'(by rw [out.property]; exact k.isLt))) ∧
      ∀ k : Fin 4, absG (out.val[k.val]'(by rw [out.property]; exact k.isLt)) = (absG x) ^ k.val := by
  let a0 := Array.repeat 4#usize Decic.ZERO
  let a1 := Aeneas.Std.Array.set a0 0#usize Decic.ONE
  let a2 := Aeneas.Std.Array.set a1 1#usize x
  obtain ⟨x2, hx2, cx2, ax2⟩ := g_mul x x hx hx
  let a3 := Aeneas.Std.Array.set a2 2#usize x2
  obtain ⟨x3, hx3, cx3, ax3⟩ := g_mul x2 x cx2 hx
  let a4 := Aeneas.Std.Array.set a3 3#usize x3
  have hm0 : Array.index_mut_usize a0 0#usize = Result.ok (a0.val[0]'(by rw [a0.property]; decide), fun v => Aeneas.Std.Array.set a0 0#usize v) := by
    rw [Array.index_mut_usize, arr_idx a0 0#usize (by rw [a0.property]; decide)]; exact bind_ok _ _
  have hm1 : Array.index_mut_usize a1 1#usize = Result.ok (a1.val[1]'(by rw [a1.property]; decide), fun v => Aeneas.Std.Array.set a1 1#usize v) := by
    rw [Array.index_mut_usize, arr_idx a1 1#usize (by rw [a1.property]; decide)]; exact bind_ok _ _
  have hm2 : Array.index_mut_usize a2 2#usize = Result.ok (a2.val[2]'(by rw [a2.property]; decide), fun v => Aeneas.Std.Array.set a2 2#usize v) := by
    rw [Array.index_mut_usize, arr_idx a2 2#usize (by rw [a2.property]; decide)]; exact bind_ok _ _
  have hm3 : Array.index_mut_usize a3 3#usize = Result.ok (a3.val[3]'(by rw [a3.property]; decide), fun v => Aeneas.Std.Array.set a3 3#usize v) := by
    rw [Array.index_mut_usize, arr_idx a3 3#usize (by rw [a3.property]; decide)]; exact bind_ok _ _
  have hstep3 : f5w24_weights.powers_g_loop x a3 x3 3#usize = Result.ok a4 := by
    unfold f5w24_weights.powers_g_loop; rw [loop]; dsimp only
    unfold f5w24_weights.powers_g_loop.body
    rw [ite_eq_left (by decide : 3#usize < 4#usize), hm3, prod_bind_ok, bind_lift]
    have h4 : Usize.wrapping_add 3#usize 1#usize = 4#usize := UScalar.val_eq_imp _ _ (by rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big 4 (by decide)))
    rw [h4, ite_eq_left rfl, bind_ok]
  have hstep2 : f5w24_weights.powers_g_loop x a2 x2 2#usize = Result.ok a4 := by
    unfold f5w24_weights.powers_g_loop; rw [loop]; dsimp only
    unfold f5w24_weights.powers_g_loop.body
    rw [ite_eq_left (by decide : 2#usize < 4#usize), hm2, prod_bind_ok, bind_lift]
    have h3 : Usize.wrapping_add 2#usize 1#usize = 3#usize := UScalar.val_eq_imp _ _ (by rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big 3 (by decide)))
    rw [h3, ite_eq_right (by decide : 3#usize ≠ 4#usize), ite_eq_right (by decide : 3#usize ≠ 1#usize), hx3, bind_ok, bind_ok]
    exact hstep3
  have hstep1 : f5w24_weights.powers_g_loop x a1 x 1#usize = Result.ok a4 := by
    unfold f5w24_weights.powers_g_loop; rw [loop]; dsimp only
    unfold f5w24_weights.powers_g_loop.body
    rw [ite_eq_left (by decide : 1#usize < 4#usize), hm1, prod_bind_ok, bind_lift]
    have h2 : Usize.wrapping_add 1#usize 1#usize = 2#usize := UScalar.val_eq_imp _ _ (by rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big 2 (by decide)))
    rw [h2, ite_eq_right (by decide : 2#usize ≠ 4#usize), ite_eq_right (by decide : 2#usize ≠ 1#usize), hx2, bind_ok, bind_ok]
    exact hstep2
  have hstep0 : f5w24_weights.powers_g_loop x a0 Decic.ONE 0#usize = Result.ok a4 := by
    unfold f5w24_weights.powers_g_loop; rw [loop]; dsimp only
    unfold f5w24_weights.powers_g_loop.body
    rw [ite_eq_left (by decide : 0#usize < 4#usize), hm0, prod_bind_ok, bind_lift]
    have h1 : Usize.wrapping_add 0#usize 1#usize = 1#usize := UScalar.val_eq_imp _ _ (by rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big 1 (by decide)))
    rw [h1, ite_eq_right (by decide : 1#usize ≠ 4#usize), ite_eq_left rfl, bind_ok]
    exact hstep1
  have ha4_val : a4.val = [Decic.ONE, x, x2, x3] := by
    simp [a4, a3, a2, a1, a0, Aeneas.Std.Array.set_val_eq, Array.repeat, List.replicate]
  refine ⟨a4, ?_, ?_, ?_⟩
  · unfold f5w24_weights.powers_g; exact hstep0
  · intro k; fin_cases k <;> simp [ha4_val, g_one_canon, hx, cx2, cx3]
  · intro k; fin_cases k
    · simp [ha4_val, g_one_abs]
    · simp [ha4_val]
    · simp [ha4_val, ax2]; ring
    · simp [ha4_val, ax3, ax2]; ring

/-- Mathematical 2-round dual-folded weight over `G` for `kind < 8` and `j < 64`. -/
def dualRawWeightG (alpha : Fin 10 → F) (zs : Fin 3 → F × F) (kind j : ℕ) (a0 a1 : G) : G :=
  ((1 / 16 : G)) * ∑ s : Fin 16,
    a0 ^ permVal (s.val % 4) * a1 ^ permVal (s.val / 4) *
      algebraMap F G (rawWeightF alpha zs kind (16 * j + s.val))

/-- **Headline `PointWeightsF5W24.dual_raw_g` refinement**: matches `dualRawWeightG`. -/
theorem point_weights_dual_raw_g_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (kind j : Usize) (hk : kind.val < 8) (hj : j.val < 64)
    (fold : Array Decic 2#usize)
    (hf0 : CanonG (fold.val[0]'(by rw [fold.property]; decide)))
    (hf1 : CanonG (fold.val[1]'(by rw [fold.property]; decide))) :
    let a0 := absG (fold.val[0]'(by rw [fold.property]; decide))
    let a1 := absG (fold.val[1]'(by rw [fold.property]; decide))
    ∃ res : Decic,
      f5w24_weights.PointWeightsF5W24.dual_raw_g w kind j fold = Result.ok res ∧
      CanonG res ∧ absG res = dualRawWeightG alpha zs kind.val j.val a0 a1 := by
  dsimp only
  let a0 := absG (fold.val[0]'(by rw [fold.property]; decide))
  let a1 := absG (fold.val[1]'(by rw [fold.property]; decide))
  have hg0 := arr_idx fold 0#usize (by rw [fold.property]; decide)
  have hg1 := arr_idx fold 1#usize (by rw [fold.property]; decide)
  obtain ⟨pa, hpa_ok, cpa, apa⟩ := powers_g_4_refines _ hf0
  obtain ⟨pb, hpb_ok, cpb, apb⟩ := powers_g_4_refines _ hf1
  have hloop : ∀ (rem : ℕ) (s : Usize) (_ : s.val + rem = 16) (acc : Decic) (hacc : CanonG acc),
      ∃ out : Decic,
        f5w24_weights.PointWeightsF5W24.dual_raw_g_loop w kind j pa pb acc s = Result.ok out ∧
        CanonG out ∧
        absG out = absG acc + ∑ d ∈ Finset.range rem,
          if hlt : s.val + d < 16 then
            a0 ^ permVal ((s.val + d) % 4) * a1 ^ permVal ((s.val + d) / 4) *
              algebraMap F G (rawWeightF alpha zs kind.val (16 * j.val + (s.val + d)))
          else 0 := by
    intro rem; induction rem with
    | zero =>
      intro s hs acc hacc
      have hge : ¬ (s < 16#usize) := by change ¬ s.val < 16; omega
      refine ⟨acc, ?_, hacc, by simp⟩
      unfold f5w24_weights.PointWeightsF5W24.dual_raw_g_loop; rw [loop]
      simp only [f5w24_weights.PointWeightsF5W24.dual_raw_g_loop.body, hge, ↓reduceIte, bind_ok]
    | succ rem ih =>
      intro s hs acc hacc
      have hslt : s.val < 16 := by omega
      let r4 : Usize := UScalar.ofNatCore (s.val % 4) (usize_lt_pow_big _ (by omega))
      let q4 : Usize := UScalar.ofNatCore (s.val / 4) (usize_lt_pow_big _ (by omega))
      have hr4 : s % 4#usize = Result.ok r4 := usize_rem_eq' s 4#usize r4 (by decide) rfl
      have hq4 : s / 4#usize = Result.ok q4 := usize_div_eq' s 4#usize q4 (by decide) rfl
      have hgp0 := arr_idx weights.PERM r4 (by rw [weights.PERM.property]; change s.val % 4 < 4; omega)
      have hgp1 := arr_idx weights.PERM q4 (by rw [weights.PERM.property]; change s.val / 4 < 4; omega)
      let p0 := weights.PERM.val[r4.val]'(by rw [weights.PERM.property]; change s.val % 4 < 4; omega)
      let p1 := weights.PERM.val[q4.val]'(by rw [weights.PERM.property]; change s.val / 4 < 4; omega)
      have hp0_v : p0.val = permVal (s.val % 4) := perm_val (s.val % 4) (by omega)
      have hp1_v : p1.val = permVal (s.val / 4) := perm_val (s.val / 4) (by omega)
      have hp0_lt : p0.val < 4 := by rw [hp0_v]; unfold permVal; omega
      have hp1_lt : p1.val < 4 := by rw [hp1_v]; unfold permVal; omega
      have hga := arr_idx pa p0 (by rw [pa.property]; exact hp0_lt)
      have hgb := arr_idx pb p1 (by rw [pb.property]; exact hp1_lt)
      obtain ⟨ab, hab_ok, cab, aab⟩ := g_mul _ _ (cpa ⟨p0.val, hp0_lt⟩) (cpb ⟨p1.val, hp1_lt⟩)
      let i5 := Usize.wrapping_add (Usize.wrapping_mul 16#usize j) s
      have hi5 : i5.val = 16 * j.val + s.val := by
        unfold i5
        have hm : (Usize.wrapping_mul 16#usize j).val = 16 * j.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 16 * j.val ≤ 2 ^ 30; omega))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      obtain ⟨rq, hrq_ok, crq, arq⟩ := point_weights_raw_refines alpha zs w hw kind i5 hk (by omega)
      obtain ⟨d2, hd2_ok, cd2, ad2⟩ := g_mul_f ab rq cab crq
      obtain ⟨acc1, hacc1, cacc1, aacc1⟩ := g_add acc d2 hacc cd2
      let s1 := Usize.wrapping_add s 1#usize
      have hs1 : s1.val = s.val + 1 := by
        unfold s1; rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change s.val + 1 ≤ 2 ^ 30; omega))
      obtain ⟨out, hrest, cout, aout⟩ := ih s1 (by omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_weights.PointWeightsF5W24.dual_raw_g_loop.body w kind j pa pb acc s =
            Result.ok (ControlFlow.cont (acc1, s1)) := by
          unfold f5w24_weights.PointWeightsF5W24.dual_raw_g_loop.body
          rw [ite_eq_left (show s < 16#usize from hslt), hr4, bind_ok, hgp0, bind_ok]
          dsimp only [p0] at hga hab_ok; rw [hga, bind_ok, hq4, bind_ok, hgp1, bind_ok]
          dsimp only [p1] at hgb hab_ok; rw [hgb, bind_ok, hab_ok, bind_ok, bind_lift, bind_lift]
          dsimp only [i5] at hrq_ok; rw [hrq_ok, bind_ok, hd2_ok, bind_ok, hacc1, bind_ok, bind_lift]
        unfold f5w24_weights.PointWeightsF5W24.dual_raw_g_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1, ad2, aab, apa ⟨p0.val, hp0_lt⟩, apb ⟨p1.val, hp1_lt⟩, arq, hi5]
        simp only [hp0_v, hp1_v]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [dite_eq_left (by omega : s.val + 0 < 16), Nat.add_zero]
        have hrest_eq : ∑ d ∈ Finset.range rem,
              (if hlt : s1.val + d < 16 then
                a0 ^ permVal ((s1.val + d) % 4) * a1 ^ permVal ((s1.val + d) / 4) *
                  algebraMap F G (rawWeightF alpha zs kind.val (16 * j.val + (s1.val + d))) else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : s.val + (d + 1) < 16 then
                a0 ^ permVal ((s.val + (d + 1)) % 4) * a1 ^ permVal ((s.val + (d + 1)) / 4) *
                  algebraMap F G (rawWeightF alpha zs kind.val (16 * j.val + (s.val + (d + 1)))) else 0) := by
          apply Finset.sum_congr rfl; intro d _; simp only [hs1, show s.val + 1 + d = s.val + (d + 1) by omega]
        rw [hrest_eq]; ring
  obtain ⟨sum, hsum_ok, csum, asum⟩ := hloop 16 0#usize (by decide) Decic.ZERO g_zero_canon
  obtain ⟨m, hm_ok, cm, am⟩ := m31_mul_refines weights.QUARTER weights.QUARTER quarter_c quarter_c
  obtain ⟨res, hres_ok, cres, ares⟩ := g_mul_m31 sum m csum cm
  refine ⟨res, ?_, cres, ?_⟩
  · unfold f5w24_weights.PointWeightsF5W24.dual_raw_g
    have hpa' : f5w24_weights.powers_g 4#usize (fold.val[(0#usize).val]'(by rw [fold.property]; decide)) = Result.ok pa := hpa_ok
    have hpb' : f5w24_weights.powers_g 4#usize (fold.val[(1#usize).val]'(by rw [fold.property]; decide)) = Result.ok pb := hpb_ok
    rw [hg0, bind_ok, hpa', bind_ok, hg1, bind_ok, hpb', bind_ok, hsum_ok, bind_ok, hm_ok, bind_ok, hres_ok]
  · rw [ares, am, map_mul, map_mul, ← IsScalarTower.algebraMap_apply M F G, quarter_g, asum, g_zero_abs, zero_add, dualRawWeightG, ← Fin.sum_univ_eq_sum_range]
    have h16 : (4⁻¹ : G) * (4⁻¹ : G) = (1 / 16 : G) := by rw [← mul_inv]; norm_num
    rw [h16, mul_comm]
    refine congrArg (fun t => (1 / 16 : G) * t) (Finset.sum_congr rfl fun s _ => ?_)
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, s.isLt, ↓reduceDIte]; rfl

/-- **Headline `inactive_sum_g` refinement**: sums `q[j]` over all `j < 1024` with `s2InactiveBit j = true`. -/
theorem inactive_sum_g_refines (alpha : Fin 10 → F) (zs : Fin 3 → F × F)
    (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv alpha zs w)
    (q : Slice Decic) (hq_len : q.val.length = 1024)
    (hq : ∀ j : Fin 1024, CanonG (q.val[j.val]'(by rw [hq_len]; exact j.isLt))) :
    ∃ res : Decic,
      f5w24_prover.inactive_sum_g w q = Result.ok res ∧
      CanonG res ∧
      absG res = ∑ j : Fin 1024, if s2InactiveBit j.val then absG (q.val[j.val]'(by rw [hq_len]; exact j.isLt)) else 0 := by
  have hloop : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024) (acc : Decic) (hacc : CanonG acc),
      ∃ out : Decic,
        f5w24_prover.inactive_sum_g_loop { start := j, «end» := 1024#usize } w q acc = Result.ok out ∧
        CanonG out ∧
        absG out = absG acc + ∑ d ∈ Finset.range rem,
          if hlt : j.val + d < 1024 then
            if s2InactiveBit (j.val + d) then absG (q.val[j.val + d]'(by rw [hq_len]; exact hlt)) else 0
          else 0 := by
    intro rem; induction rem with
    | zero =>
      intro j hj acc hacc
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje; refine ⟨acc, ?_, hacc, by simp⟩
      unfold f5w24_prover.inactive_sum_g_loop; rw [loop]; dsimp only
      unfold f5w24_prover.inactive_sum_g_loop.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj acc hacc
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      obtain ⟨w0, hw0_ok, cw0, aw0⟩ := point_weights_raw_refines alpha zs w hw 0#usize j (by decide) hjlt
      have hne_ok : core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic w0 Quintic.ZERO =
          Result.ok (s2InactiveBit j.val) := by
        unfold core.cmp.PartialEq.ne.trait_default
        change (Quintic.Insts.CoreCmpPartialEqQuintic.eq w0 Quintic.ZERO >>= fun b => Result.ok (!b)) = _
        rw [quintic_eq_refines w0 Quintic.ZERO cw0 q_zero_c]; simp only [aw0]
        rw [q_zero_a]; unfold rawWeightF
        cases s2InactiveBit j.val
        · simp
        · simp [one_ne_zero]
      have hstep : ∃ acc1 : Decic,
          (if s2InactiveBit j.val then do let d ← Slice.index_usize q j; Decic.add acc d else Result.ok acc) = Result.ok acc1 ∧
          CanonG acc1 ∧
          absG acc1 = absG acc + if s2InactiveBit j.val then absG (q.val[j.val]'(by rw [hq_len]; exact hjlt)) else 0 := by
        cases hbit : s2InactiveBit j.val with
        | false => exact ⟨acc, rfl, hacc, by simp⟩
        | true =>
          have hgq := sl_idx q j (by rw [hq_len]; exact hjlt)
          obtain ⟨acc1, hadd, cacc1, aacc1⟩ := g_add acc (q.val[j.val]'(by rw [hq_len]; exact hjlt)) hacc (hq ⟨j.val, hjlt⟩)
          exact ⟨acc1, by simp only [↓reduceIte]; rw [hgq, bind_ok, hadd], cacc1, by simp [aacc1]⟩
      obtain ⟨acc1, hstep_ok, cacc1, aacc1⟩ := hstep
      obtain ⟨out, hrest, cout, aout⟩ := ih j1 (by change j.val + 1 + rem = 1024; omega) acc1 cacc1
      refine ⟨out, ?_, cout, ?_⟩
      · have hbody : f5w24_prover.inactive_sum_g_loop.body w q { start := j, «end» := 1024#usize } acc =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, acc1)) := by
          unfold f5w24_prover.inactive_sum_g_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hw0_ok, bind_ok, hne_ok, bind_ok]
          cases hbit : s2InactiveBit j.val <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hstep_ok ⊢
          · have heq : acc = acc1 := by
              simpa [Aeneas.Std.WP.spec_ok] using congrArg (fun r => Aeneas.Std.WP.spec r (fun x => x = acc1)) hstep_ok
            rw [← heq]
          · have hgq := sl_idx q j (by rw [hq_len]; exact hjlt)
            rw [hgq, bind_ok] at hstep_ok ⊢; rw [hstep_ok, bind_ok]
        unfold f5w24_prover.inactive_sum_g_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [aout, aacc1]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [dite_eq_left (by omega : j.val + 0 < 1024)]
        simp only [Nat.add_zero]
        have hrest_eq : ∑ d ∈ Finset.range rem,
              (if hlt : j1.val + d < 1024 then
                if s2InactiveBit (j1.val + d) then absG (q.val[j1.val + d]'(by rw [hq_len]; exact hlt)) else 0 else 0) =
            ∑ d ∈ Finset.range rem,
              (if hlt : j.val + (d + 1) < 1024 then
                if s2InactiveBit (j.val + (d + 1)) then absG (q.val[j.val + (d + 1)]'(by rw [hq_len]; exact hlt)) else 0 else 0) := by
          apply Finset.sum_congr rfl; intro d _
          have heq : j1.val + d = j.val + (d + 1) := by change j.val + 1 + d = j.val + (d + 1); omega
          simp only [heq]
        rw [hrest_eq]; ring
  obtain ⟨out, hout, cout, aout⟩ := hloop 1024 0#usize (by decide) Decic.ZERO g_zero_canon
  refine ⟨out, hout, cout, ?_⟩
  rw [aout, g_zero_abs, zero_add, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro j _; simp [j.isLt]

/-- Mathematical degree-6 folding round polynomial coefficient `k : Fin 7` for `4*m`-element
vectors `q : ℕ → G` and `w : ℕ → G`: `(1/4) * ∑_{d < m} ∑_{s < 4} ∑_{t < 4, s + PERM[t] = k} q[4d+s] * w[4d+t]`. -/
def roundPolyCoeff (q w : ℕ → G) (m : ℕ) (k : Fin 7) : G :=
  (1 / 4 : G) * ∑ d ∈ Finset.range m, ∑ s : Fin 4, ∑ t : Fin 4,
    if s.val + permVal t.val = k.val then q (4 * d + s.val) * w (4 * d + t.val) else 0

/-- Shared `IterMut` quarter-scaling helper for `round_poly_gf_loop1` and `round_poly_gg_loop1`. -/
private theorem quarter_scale_iter_mut (c1 : Array Decic 7#usize)
    (hc1 : ∀ k : Fin 7, CanonG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) :
    ∃ c2 : Array Decic 7#usize,
      (do let (iter, into_iter_back) ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter c1
          let (im, back) ← f5w24_prover.round_poly_gf_loop1 iter (fun im1 => im1)
          let im1 := back im
          Result.ok (into_iter_back im1)) = Result.ok c2 ∧
      (do let (iter, into_iter_back) ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter c1
          let (im, back) ← f5w24_prover.round_poly_gg_loop1 iter (fun im1 => im1)
          let im1 := back im
          Result.ok (into_iter_back im1)) = Result.ok c2 ∧
      (∀ k : Fin 7, CanonG (c2.val[k.val]'(by rw [c2.property]; exact k.isLt))) ∧
      ∀ k : Fin 7, absG (c2.val[k.val]'(by rw [c2.property]; exact k.isLt)) =
        (1 / 4 : G) * absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) := by
  let sl0 := Array.to_slice c1
  have hsl0_v : sl0.val = c1.val := Array.val_to_slice c1
  have hsl0_l : sl0.val.length = 7 := by rw [hsl0_v, c1.property]; rfl
  have hiter : ∀ (rem idx : ℕ) (_ : idx + rem = 7)
      (back : core.slice.iter.IterMut Decic → core.slice.iter.IterMut Decic),
      ∃ (im_end : core.slice.iter.IterMut Decic) (back_out : core.slice.iter.IterMut Decic → core.slice.iter.IterMut Decic)
        (sl_out : Slice Decic),
        f5w24_prover.round_poly_gf_loop1 { slice := sl0, i := idx } back = Result.ok (im_end, back_out) ∧
        f5w24_prover.round_poly_gg_loop1 { slice := sl0, i := idx } back = Result.ok (im_end, back_out) ∧
        back_out im_end = back { im_end with slice := sl_out } ∧
        ∃ (hsl_out_l : sl_out.val.length = 7),
          (∀ k : Fin 7, k.val < idx → sl_out.val[k.val]'(by omega) = c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) ∧
          (∀ k : Fin 7, idx ≤ k.val → CanonG (sl_out.val[k.val]'(by omega)) ∧
            absG (sl_out.val[k.val]'(by omega)) = (1 / 4 : G) * absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) := by
    intro rem; induction rem with
    | zero =>
      intro idx hidx back
      have hge : ¬ (idx < sl0.val.length) := by omega
      have hnext0 : core.slice.iter.IteratorIterMut.next { slice := sl0, i := idx } =
          Result.ok (none, { slice := sl0, i := idx }, fun it _ => it) := by
        unfold core.slice.iter.IteratorIterMut.next
        exact dite_eq_right (by simpa [Slice.len] using hge)
      refine ⟨{ slice := sl0, i := idx }, fun im => back im, sl0, ?_, ?_, rfl, hsl0_l,
        fun k _ => by simp [hsl0_v], fun k hk => by omega⟩
      · unfold f5w24_prover.round_poly_gf_loop1; rw [loop]; dsimp only
        unfold f5w24_prover.round_poly_gf_loop1.body
        rw [hnext0, prod_bind_ok]; exact bind_ok _ _
      · unfold f5w24_prover.round_poly_gg_loop1; rw [loop]; dsimp only
        unfold f5w24_prover.round_poly_gg_loop1.body
        rw [hnext0, prod_bind_ok]; exact bind_ok _ _
    | succ rem ih =>
      intro idx hidx back
      have hlt_nat : idx < sl0.val.length := by omega
      have hlt : idx < sl0.len := by simpa [Slice.len] using hlt_nat
      let x := sl0.val[idx]'hlt_nat
      have hx_eq : x = c1.val[idx]'(by rw [c1.property]; change idx < 7; omega) := by
        simp only [x, hsl0_v]
      obtain ⟨x1, hx1_ok, cx1, ax1⟩ := g_mul_m31 x weights.QUARTER (hx_eq ▸ hc1 ⟨idx, by omega⟩) quarter_c
      let next_back : core.slice.iter.IterMut Decic → Option Decic → core.slice.iter.IterMut Decic :=
        fun it' o => match o with | none => it' | some v => { it' with slice := it'.slice.setAtNat idx v }
      have hnext : core.slice.iter.IteratorIterMut.next { slice := sl0, i := idx } =
          Result.ok (some x, { slice := sl0, i := idx + 1 }, next_back) := by
        unfold core.slice.iter.IteratorIterMut.next
        dsimp only
        rw [dite_eq_left hlt]
        refine congrArg Result.ok (Prod.ext (congrArg some ?_) (Prod.ext rfl ?_))
        · exact List.get_eq_getElem
        · funext it' o; cases o <;> rfl
      let back1 : core.slice.iter.IterMut Decic → core.slice.iter.IterMut Decic := fun im => back (next_back im (some x1))
      obtain ⟨im_end, back_out, sl_mid, hgf, hgg, hbo, hmid_l, hmid_lo, hmid_hi⟩ := ih (idx + 1) (by omega) back1
      let sl_out := sl_mid.setAtNat idx x1
      have hsl_out_v : sl_out.val = sl_mid.val.set idx x1 := by simp [sl_out, Slice.setAtNat]
      have hsl_out_l : sl_out.val.length = 7 := by rw [hsl_out_v, List.length_set, hmid_l]
      refine ⟨im_end, back_out, sl_out, ?_, ?_, hbo, hsl_out_l, ?_, ?_⟩
      · unfold f5w24_prover.round_poly_gf_loop1; rw [loop]; dsimp only
        have hbd : f5w24_prover.round_poly_gf_loop1.body { slice := sl0, i := idx } back =
            Result.ok (ControlFlow.cont ({ slice := sl0, i := idx + 1 }, back1)) := by
          unfold f5w24_prover.round_poly_gf_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hx1_ok]; simp only [bind_ok]; rfl
        rw [hbd, bind_ok]; exact hgf
      · unfold f5w24_prover.round_poly_gg_loop1; rw [loop]; dsimp only
        have hbd : f5w24_prover.round_poly_gg_loop1.body { slice := sl0, i := idx } back =
            Result.ok (ControlFlow.cont ({ slice := sl0, i := idx + 1 }, back1)) := by
          unfold f5w24_prover.round_poly_gg_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hx1_ok]; simp only [bind_ok]; rfl
        rw [hbd, bind_ok]; exact hgg
      · intro k hk
        have hne : idx ≠ k.val := by omega
        have : sl_out.val[k.val]'(by omega) = sl_mid.val[k.val]'(by omega) := by
          simp only [hsl_out_v]; exact List.getElem_set_ne hne _
        rw [this]; exact hmid_lo k (by omega)
      · intro k hk
        by_cases hke : k.val = idx
        · have : sl_out.val[k.val]'(by omega) = x1 := by simp [hsl_out_v, hke]
          rw [this]; refine ⟨cx1, ?_⟩
          rw [ax1, ← IsScalarTower.algebraMap_apply M F G, quarter_g, hx_eq]; simp only [hke]; ring
        · have : sl_out.val[k.val]'(by omega) = sl_mid.val[k.val]'(by omega) := by
            simp only [hsl_out_v]; exact List.getElem_set_ne (Ne.symm hke) _
          rw [this]; exact hmid_hi k (by omega)
  obtain ⟨im_end, back_out, sl_out, hgf, hgg, hbo, hsl_l, _, hsl_hi⟩ := hiter 7 0 rfl (fun im => im)
  let c2 := Array.from_slice c1 sl_out
  have hc2_v : c2.val = sl_out.val := Array.from_slice_val c1 sl_out (by simpa [c1.property] using hsl_l)
  refine ⟨c2, ?_, ?_, fun k => ?_, fun k => ?_⟩
  · unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    rw [prod_bind_ok, hgf, prod_bind_ok, hbo]
  · unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    rw [prod_bind_ok, hgg, prod_bind_ok, hbo]
  · simp only [hc2_v]; exact (hsl_hi k (Nat.zero_le _)).1
  · simp only [hc2_v]; exact (hsl_hi k (Nat.zero_le _)).2

/-- **Headline `round_poly_gf` refinement**: computes `roundPolyCoeff qf (algebraMap F G ∘ wf) m`. -/
theorem round_poly_gf_refines (q : Slice Decic) (w : Slice Quintic) (m : ℕ) (hm : m ≤ 256)
    (hq_len : q.val.length = 4 * m) (hw_len : w.val.length = 4 * m)
    (hq : ∀ idx (hidx : idx < q.val.length), CanonG (q.val[idx]'hidx))
    (hw : ∀ idx (hidx : idx < w.val.length), CanonF (w.val[idx]'hidx)) :
    let qf : ℕ → G := fun idx => if h : idx < q.val.length then absG (q.val[idx]'h) else 0
    let wf : ℕ → G := fun idx => if h : idx < w.val.length then algebraMap F G (absF (w.val[idx]'h)) else 0
    ∃ c : Array Decic 7#usize,
      f5w24_prover.round_poly_gf q w = Result.ok c ∧
      (∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))) ∧
      ∀ k : Fin 7, absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) = roundPolyCoeff qf wf m k := by
  dsimp only
  let qf : ℕ → G := fun idx => if h : idx < q.val.length then absG (q.val[idx]'h) else 0
  let wf : ℕ → G := fun idx => if h : idx < w.val.length then algebraMap F G (absF (w.val[idx]'h)) else 0
  let count : Usize := UScalar.ofNatCore m (usize_lt_pow_big m (by omega))
  have hdiv : Slice.len q / 4#usize = Result.ok count :=
    usize_div_eq' (Slice.len q) 4#usize count (by decide) (by
      have hlen_s : (Slice.len q).val = 4 * m := by simpa [Slice.len] using hq_len
      rw [hlen_s]; change 4 * m / 4 = m; omega)
  have hlen_eq : Slice.len q = Slice.len w := UScalar.val_eq_imp _ _ (by simp [Slice.len, hq_len, hw_len])
  have hinner_t : ∀ (d s : Usize) (hd : d.val < m) (hs : s.val < 4)
      (rem : ℕ) (t : Usize) (_ : t.val + rem = 4) (c : Array Decic 7#usize)
      (hc : ∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))),
      ∃ c1 : Array Decic 7#usize,
        f5w24_prover.round_poly_gf_loop0_loop0_loop0 { start := t, «end» := 4#usize } q w c d s = Result.ok c1 ∧
        (∀ k : Fin 7, CanonG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) ∧
        ∀ k : Fin 7, absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) =
          absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) +
          ∑ r ∈ Finset.range rem,
            if s.val + permVal (t.val + r) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + (t.val + r)) else 0 := by
    intro d s hd hs rem; induction rem with
    | zero =>
      intro t ht c hc
      have hte : t = 4#usize := UScalar.val_eq_imp _ _ (by change t.val = 4; omega)
      subst hte; refine ⟨c, ?_, hc, by simp⟩
      unfold f5w24_prover.round_poly_gf_loop0_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.round_poly_gf_loop0_loop0_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro t ht c hc
      have htlt : t.val < 4 := by omega
      let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt t 4#usize (by change t.val < 4; exact htlt) (by decide)
      have hgp := arr_idx weights.PERM t (by rw [weights.PERM.property]; exact htlt)
      let p_t := weights.PERM.val[t.val]'(by rw [weights.PERM.property]; exact htlt)
      have hpt_v : p_t.val = permVal t.val := perm_val t.val htlt
      have hpt_lt : p_t.val < 4 := by rw [hpt_v]; unfold permVal; omega
      let idx_c := Usize.wrapping_add s p_t
      have hidx_c : idx_c.val = s.val + permVal t.val := by
        unfold idx_c; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hpt_v]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hgc := arr_idx c idx_c (by rw [c.property]; rw [show (7#usize).val = 7 from rfl, hidx_c]; unfold permVal; omega)
      let i3 := Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s
      let i5 := Usize.wrapping_add (Usize.wrapping_mul 4#usize d) t
      have hi3 : i3.val = 4 * d.val + s.val := by
        unfold i3; have hm : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * d.val ≤ 2 ^ 30; omega))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hi5 : i5.val = 4 * d.val + t.val := by
        unfold i5; have hm : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * d.val ≤ 2 ^ 30; omega))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hgq := sl_idx q i3 (by omega)
      have hgw := sl_idx w i5 (by omega)
      obtain ⟨d3, hd3, cd3, ad3⟩ := g_mul_f _ _ (hq i3.val (by omega)) (hw i5.val (by omega))
      obtain ⟨d4, hd4, cd4, ad4⟩ := g_add _ d3 (hc ⟨idx_c.val, by rw [hidx_c]; unfold permVal; omega⟩) cd3
      obtain ⟨c_m, hup, hcm_v⟩ := arr_upd c idx_c d4 (by rw [c.property]; rw [show (7#usize).val = 7 from rfl, hidx_c]; unfold permVal; omega)
      have hcm_at : ∀ k : Fin 7, c_m.val[k.val]'(by rw [c_m.property]; exact k.isLt) =
          if k.val = idx_c.val then d4 else c.val[k.val]'(by rw [c.property]; exact k.isLt) := fun k => by
        by_cases hke : k.val = idx_c.val
        · rw [ite_eq_left hke]; simp [hcm_v, hke]
        · rw [ite_eq_right hke]; simp only [hcm_v]; exact List.getElem_set_ne (Ne.symm hke) _
      obtain ⟨c1, hrest, hc1_c, hc1_v⟩ := ih t1 (by change t.val + 1 + rem = 4; omega) c_m
        (fun k => by rw [hcm_at k]; split_ifs <;> [exact cd4; exact hc k])
      refine ⟨c1, ?_, hc1_c, fun k => ?_⟩
      · have hbody : f5w24_prover.round_poly_gf_loop0_loop0_loop0.body q w d s { start := t, «end» := 4#usize } c =
            Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, c_m)) := by
          unfold f5w24_prover.round_poly_gf_loop0_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgp, bind_ok, bind_lift]; dsimp only [idx_c, p_t] at hgc hup
          rw [hgc, bind_ok, bind_lift, bind_lift]; dsimp only [i3] at hgq
          rw [hgq, bind_ok, bind_lift, bind_lift]; dsimp only [i5] at hgw
          rw [hgw, bind_ok, hd3, bind_ok, hd4, bind_ok, bind_lift, hup, bind_ok]
        unfold f5w24_prover.round_poly_gf_loop0_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hc1_v k, hcm_at k]
        conv_rhs => rw [Finset.sum_range_succ']
        have hrest_eq : ∑ r ∈ Finset.range rem,
              (if s.val + permVal (t1.val + r) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + (t1.val + r)) else 0) =
            ∑ r ∈ Finset.range rem,
              (if s.val + permVal (t.val + (r + 1)) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + (t.val + (r + 1))) else 0) := by
          apply Finset.sum_congr rfl; intro r _
          have heq : t1.val + r = t.val + (r + 1) := by change t.val + 1 + r = t.val + (r + 1); omega
          simp only [heq]
        rw [hrest_eq, Nat.add_zero]
        by_cases hke : k.val = idx_c.val
        · rw [ite_eq_left hke, ite_eq_left (by omega : s.val + permVal t.val = k.val), ad4, ad3]
          simp only [qf, wf, dite_eq_left (by omega : 4 * d.val + s.val < q.val.length),
            dite_eq_left (by omega : 4 * d.val + t.val < w.val.length), hi3, hi5, hke]; ring
        · rw [ite_eq_right hke, ite_eq_right (by omega : s.val + permVal t.val ≠ k.val)]; ring
  have hinner_s : ∀ (d : Usize) (hd : d.val < m) (rem : ℕ) (s : Usize) (_ : s.val + rem = 4)
      (c : Array Decic 7#usize) (hc : ∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))),
      ∃ c1 : Array Decic 7#usize,
        f5w24_prover.round_poly_gf_loop0_loop0 { start := s, «end» := 4#usize } q w c d = Result.ok c1 ∧
        (∀ k : Fin 7, CanonG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) ∧
        ∀ k : Fin 7, absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) =
          absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) +
          ∑ r ∈ Finset.range rem, ∑ t : Fin 4,
            if (s.val + r) + permVal t.val = k.val then qf (4 * d.val + (s.val + r)) * wf (4 * d.val + t.val) else 0 := by
    intro d hd rem; induction rem with
    | zero =>
      intro s hs c hc
      have hse : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
      subst hse; refine ⟨c, ?_, hc, by simp⟩
      unfold f5w24_prover.round_poly_gf_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.round_poly_gf_loop0_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro s hs c hc
      have hslt : s.val < 4 := by omega
      let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt s 4#usize (by change s.val < 4; exact hslt) (by decide)
      obtain ⟨c_m, hcm_ok, hcm_c, hcm_v⟩ := hinner_t d s hd hslt 4 0#usize (by decide) c hc
      obtain ⟨c1, hrest, hc1_c, hc1_v⟩ := ih s1 (by change s.val + 1 + rem = 4; omega) c_m hcm_c
      refine ⟨c1, ?_, hc1_c, fun k => ?_⟩
      · have hbody : f5w24_prover.round_poly_gf_loop0_loop0.body q w d { start := s, «end» := 4#usize } c =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, c_m)) := by
          unfold f5w24_prover.round_poly_gf_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hcm_ok, bind_ok]
        unfold f5w24_prover.round_poly_gf_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hc1_v k, hcm_v k]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : ∑ r ∈ Finset.range 4, (if s.val + permVal ((0#usize).val + r) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + ((0#usize).val + r)) else 0) =
            ∑ t : Fin 4, if (s.val + 0) + permVal t.val = k.val then qf (4 * d.val + (s.val + 0)) * wf (4 * d.val + t.val) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro t _; simp
        have hrest_eq : ∑ r ∈ Finset.range rem, ∑ t : Fin 4,
              (if s1.val + r + permVal t.val = k.val then qf (4 * d.val + (s1.val + r)) * wf (4 * d.val + t.val) else 0) =
            ∑ r ∈ Finset.range rem, ∑ t : Fin 4,
              (if s.val + (r + 1) + permVal t.val = k.val then qf (4 * d.val + (s.val + (r + 1))) * wf (4 * d.val + t.val) else 0) := by
          apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro t _
          have heq : s1.val + r = s.val + (r + 1) := by change s.val + 1 + r = s.val + (r + 1); omega
          simp only [heq]
        rw [h0, hrest_eq]; ring
  have houter : ∀ (rem : ℕ) (d : Usize) (_ : d.val + rem = m) (c : Array Decic 7#usize)
      (hc : ∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))),
      ∃ c1 : Array Decic 7#usize,
        f5w24_prover.round_poly_gf_loop0 { start := d, «end» := count } q w c = Result.ok c1 ∧
        (∀ k : Fin 7, CanonG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) ∧
        ∀ k : Fin 7, absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) =
          absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) +
          ∑ r ∈ Finset.range rem, ∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + permVal t.val = k.val then qf (4 * (d.val + r) + s.val) * wf (4 * (d.val + r) + t.val) else 0 := by
    intro rem; induction rem with
    | zero =>
      intro d hd c hc
      have hde : d = count := UScalar.val_eq_imp _ _ (by simp [count]; omega)
      subst hde; refine ⟨c, ?_, hc, by simp⟩
      unfold f5w24_prover.round_poly_gf_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.round_poly_gf_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro d hd c hc
      have hdlt : d.val < m := by omega
      let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt d count (by simp [count]; exact hdlt) (by simp [count]; omega)
      obtain ⟨c_m, hcm_ok, hcm_c, hcm_v⟩ := hinner_s d hdlt 4 0#usize (by decide) c hc
      obtain ⟨c1, hrest, hc1_c, hc1_v⟩ := ih d1 (by change d.val + 1 + rem = m; omega) c_m hcm_c
      refine ⟨c1, ?_, hc1_c, fun k => ?_⟩
      · have hbody : f5w24_prover.round_poly_gf_loop0.body q w { start := d, «end» := count } c =
            Result.ok (ControlFlow.cont ({ start := d1, «end» := count }, c_m)) := by
          unfold f5w24_prover.round_poly_gf_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hcm_ok, bind_ok]
        unfold f5w24_prover.round_poly_gf_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hc1_v k, hcm_v k]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : ∑ r ∈ Finset.range 4, ∑ t : Fin 4,
              (if (0#usize).val + r + permVal t.val = k.val then qf (4 * d.val + ((0#usize).val + r)) * wf (4 * d.val + t.val) else 0) =
            ∑ s : Fin 4, ∑ t : Fin 4,
              if s.val + permVal t.val = k.val then qf (4 * (d.val + 0) + s.val) * wf (4 * (d.val + 0) + t.val) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro t _; simp
        have hrest_eq : ∑ r ∈ Finset.range rem, ∑ s : Fin 4, ∑ t : Fin 4,
              (if s.val + permVal t.val = k.val then qf (4 * (d1.val + r) + s.val) * wf (4 * (d1.val + r) + t.val) else 0) =
            ∑ r ∈ Finset.range rem, ∑ s : Fin 4, ∑ t : Fin 4,
              (if s.val + permVal t.val = k.val then qf (4 * (d.val + (r + 1)) + s.val) * wf (4 * (d.val + (r + 1)) + t.val) else 0) := by
          apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro t _
          have heq : d1.val + r = d.val + (r + 1) := by change d.val + 1 + r = d.val + (r + 1); omega
          simp only [heq]
        rw [h0, hrest_eq]; ring
  have hrep7 : (Array.repeat 7#usize Decic.ZERO).val = List.replicate 7 Decic.ZERO := rfl
  obtain ⟨c1, hc1_ok, hc1_c, hc1_v⟩ := houter m 0#usize (by simp) (Array.repeat 7#usize Decic.ZERO)
    (fun k => by simp only [hrep7, List.getElem_replicate]; exact g_zero_canon)
  obtain ⟨c2, hc2_gf, _, hc2_c, hc2_v⟩ := quarter_scale_iter_mut c1 hc1_c
  refine ⟨c2, ?_, hc2_c, fun k => ?_⟩
  · unfold f5w24_prover.round_poly_gf
    dsimp only; rw [show massert (q.len = w.len) = Result.ok () by unfold massert; exact ite_eq_left hlen_eq, bind_ok]
    rw [hdiv, bind_ok, hc1_ok, bind_ok]; exact hc2_gf
  · rw [hc2_v k, hc1_v k, roundPolyCoeff]
    have hz : absG ((Array.repeat 7#usize Decic.ZERO).val[k.val]'(by rw [Array.repeat_val]; simp)) = 0 := by
      simp only [hrep7, List.getElem_replicate]; exact g_zero_abs
    rw [hz, zero_add]; congr 1
    apply Finset.sum_congr rfl; intro d _; simp [qf, wf]

/-- **Headline `round_poly_gg` refinement**: computes `roundPolyCoeff qf wf m`. -/
theorem round_poly_gg_refines (q w : Slice Decic) (m : ℕ) (hm : m ≤ 256)
    (hq_len : q.val.length = 4 * m) (hw_len : w.val.length = 4 * m)
    (hq : ∀ idx (hidx : idx < q.val.length), CanonG (q.val[idx]'hidx))
    (hw : ∀ idx (hidx : idx < w.val.length), CanonG (w.val[idx]'hidx)) :
    let qf : ℕ → G := fun idx => if h : idx < q.val.length then absG (q.val[idx]'h) else 0
    let wf : ℕ → G := fun idx => if h : idx < w.val.length then absG (w.val[idx]'h) else 0
    ∃ c : Array Decic 7#usize,
      f5w24_prover.round_poly_gg q w = Result.ok c ∧
      (∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))) ∧
      ∀ k : Fin 7, absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) = roundPolyCoeff qf wf m k := by
  dsimp only
  let qf : ℕ → G := fun idx => if h : idx < q.val.length then absG (q.val[idx]'h) else 0
  let wf : ℕ → G := fun idx => if h : idx < w.val.length then absG (w.val[idx]'h) else 0
  let count : Usize := UScalar.ofNatCore m (usize_lt_pow_big m (by omega))
  have hdiv : Slice.len q / 4#usize = Result.ok count :=
    usize_div_eq' (Slice.len q) 4#usize count (by decide) (by
      have hlen_s : (Slice.len q).val = 4 * m := by simpa [Slice.len] using hq_len
      rw [hlen_s]; change 4 * m / 4 = m; omega)
  have hlen_eq : Slice.len q = Slice.len w := UScalar.val_eq_imp _ _ (by simp [Slice.len, hq_len, hw_len])
  have hinner_t : ∀ (d s : Usize) (hd : d.val < m) (hs : s.val < 4)
      (rem : ℕ) (t : Usize) (_ : t.val + rem = 4) (c : Array Decic 7#usize)
      (hc : ∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))),
      ∃ c1 : Array Decic 7#usize,
        f5w24_prover.round_poly_gg_loop0_loop0_loop0 { start := t, «end» := 4#usize } q w c d s = Result.ok c1 ∧
        (∀ k : Fin 7, CanonG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) ∧
        ∀ k : Fin 7, absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) =
          absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) +
          ∑ r ∈ Finset.range rem,
            if s.val + permVal (t.val + r) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + (t.val + r)) else 0 := by
    intro d s hd hs rem; induction rem with
    | zero =>
      intro t ht c hc
      have hte : t = 4#usize := UScalar.val_eq_imp _ _ (by change t.val = 4; omega)
      subst hte; refine ⟨c, ?_, hc, by simp⟩
      unfold f5w24_prover.round_poly_gg_loop0_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.round_poly_gg_loop0_loop0_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro t ht c hc
      have htlt : t.val < 4 := by omega
      let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt t 4#usize (by change t.val < 4; exact htlt) (by decide)
      have hgp := arr_idx weights.PERM t (by rw [weights.PERM.property]; exact htlt)
      let p_t := weights.PERM.val[t.val]'(by rw [weights.PERM.property]; exact htlt)
      have hpt_v : p_t.val = permVal t.val := perm_val t.val htlt
      have hpt_lt : p_t.val < 4 := by rw [hpt_v]; unfold permVal; omega
      let idx_c := Usize.wrapping_add s p_t
      have hidx_c : idx_c.val = s.val + permVal t.val := by
        unfold idx_c; rw [Usize.wrapping_add_val_eq, UScalar.size_def, hpt_v]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hgc := arr_idx c idx_c (by rw [c.property]; rw [show (7#usize).val = 7 from rfl, hidx_c]; unfold permVal; omega)
      let i3 := Usize.wrapping_add (Usize.wrapping_mul 4#usize d) s
      let i5 := Usize.wrapping_add (Usize.wrapping_mul 4#usize d) t
      have hi3 : i3.val = 4 * d.val + s.val := by
        unfold i3; have hm : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * d.val ≤ 2 ^ 30; omega))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hi5 : i5.val = 4 * d.val + t.val := by
        unfold i5; have hm : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change 4 * d.val ≤ 2 ^ 30; omega))
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm]; exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by omega))
      have hgq := sl_idx q i3 (by omega)
      have hgw := sl_idx w i5 (by omega)
      obtain ⟨d4, hd4, cd4, ad4⟩ := g_mul _ _ (hq i3.val (by omega)) (hw i5.val (by omega))
      obtain ⟨d5, hd5, cd5, ad5⟩ := g_add _ d4 (hc ⟨idx_c.val, by rw [hidx_c]; unfold permVal; omega⟩) cd4
      obtain ⟨c_m, hup, hcm_v⟩ := arr_upd c idx_c d5 (by rw [c.property]; rw [show (7#usize).val = 7 from rfl, hidx_c]; unfold permVal; omega)
      have hcm_at : ∀ k : Fin 7, c_m.val[k.val]'(by rw [c_m.property]; exact k.isLt) =
          if k.val = idx_c.val then d5 else c.val[k.val]'(by rw [c.property]; exact k.isLt) := fun k => by
        by_cases hke : k.val = idx_c.val
        · rw [ite_eq_left hke]; simp [hcm_v, hke]
        · rw [ite_eq_right hke]; simp only [hcm_v]; exact List.getElem_set_ne (Ne.symm hke) _
      obtain ⟨c1, hrest, hc1_c, hc1_v⟩ := ih t1 (by change t.val + 1 + rem = 4; omega) c_m
        (fun k => by rw [hcm_at k]; split_ifs <;> [exact cd5; exact hc k])
      refine ⟨c1, ?_, hc1_c, fun k => ?_⟩
      · have hbody : f5w24_prover.round_poly_gg_loop0_loop0_loop0.body q w d s { start := t, «end» := 4#usize } c =
            Result.ok (ControlFlow.cont ({ start := t1, «end» := 4#usize }, c_m)) := by
          unfold f5w24_prover.round_poly_gg_loop0_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgp, bind_ok, bind_lift]; dsimp only [idx_c, p_t] at hgc hup
          rw [hgc, bind_ok, bind_lift, bind_lift]; dsimp only [i3] at hgq
          rw [hgq, bind_ok, bind_lift, bind_lift]; dsimp only [i5] at hgw
          rw [hgw, bind_ok, hd4, bind_ok, hd5, bind_ok, bind_lift, hup, bind_ok]
        unfold f5w24_prover.round_poly_gg_loop0_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hc1_v k, hcm_at k]
        conv_rhs => rw [Finset.sum_range_succ']
        have hrest_eq : ∑ r ∈ Finset.range rem,
              (if s.val + permVal (t1.val + r) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + (t1.val + r)) else 0) =
            ∑ r ∈ Finset.range rem,
              (if s.val + permVal (t.val + (r + 1)) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + (t.val + (r + 1))) else 0) := by
          apply Finset.sum_congr rfl; intro r _
          have heq : t1.val + r = t.val + (r + 1) := by change t.val + 1 + r = t.val + (r + 1); omega
          simp only [heq]
        rw [hrest_eq, Nat.add_zero]
        by_cases hke : k.val = idx_c.val
        · rw [ite_eq_left hke, ite_eq_left (by omega : s.val + permVal t.val = k.val), ad5, ad4]
          simp only [qf, wf, dite_eq_left (by omega : 4 * d.val + s.val < q.val.length),
            dite_eq_left (by omega : 4 * d.val + t.val < w.val.length), hi3, hi5, hke]; ring
        · rw [ite_eq_right hke, ite_eq_right (by omega : s.val + permVal t.val ≠ k.val)]; ring
  have hinner_s : ∀ (d : Usize) (hd : d.val < m) (rem : ℕ) (s : Usize) (_ : s.val + rem = 4)
      (c : Array Decic 7#usize) (hc : ∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))),
      ∃ c1 : Array Decic 7#usize,
        f5w24_prover.round_poly_gg_loop0_loop0 { start := s, «end» := 4#usize } q w c d = Result.ok c1 ∧
        (∀ k : Fin 7, CanonG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) ∧
        ∀ k : Fin 7, absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) =
          absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) +
          ∑ r ∈ Finset.range rem, ∑ t : Fin 4,
            if (s.val + r) + permVal t.val = k.val then qf (4 * d.val + (s.val + r)) * wf (4 * d.val + t.val) else 0 := by
    intro d hd rem; induction rem with
    | zero =>
      intro s hs c hc
      have hse : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
      subst hse; refine ⟨c, ?_, hc, by simp⟩
      unfold f5w24_prover.round_poly_gg_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.round_poly_gg_loop0_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro s hs c hc
      have hslt : s.val < 4 := by omega
      let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt s 4#usize (by change s.val < 4; exact hslt) (by decide)
      obtain ⟨c_m, hcm_ok, hcm_c, hcm_v⟩ := hinner_t d s hd hslt 4 0#usize (by decide) c hc
      obtain ⟨c1, hrest, hc1_c, hc1_v⟩ := ih s1 (by change s.val + 1 + rem = 4; omega) c_m hcm_c
      refine ⟨c1, ?_, hc1_c, fun k => ?_⟩
      · have hbody : f5w24_prover.round_poly_gg_loop0_loop0.body q w d { start := s, «end» := 4#usize } c =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, c_m)) := by
          unfold f5w24_prover.round_poly_gg_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hcm_ok, bind_ok]
        unfold f5w24_prover.round_poly_gg_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hc1_v k, hcm_v k]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : ∑ r ∈ Finset.range 4, (if s.val + permVal ((0#usize).val + r) = k.val then qf (4 * d.val + s.val) * wf (4 * d.val + ((0#usize).val + r)) else 0) =
            ∑ t : Fin 4, if (s.val + 0) + permVal t.val = k.val then qf (4 * d.val + (s.val + 0)) * wf (4 * d.val + t.val) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro t _; simp
        have hrest_eq : ∑ r ∈ Finset.range rem, ∑ t : Fin 4,
              (if s1.val + r + permVal t.val = k.val then qf (4 * d.val + (s1.val + r)) * wf (4 * d.val + t.val) else 0) =
            ∑ r ∈ Finset.range rem, ∑ t : Fin 4,
              (if s.val + (r + 1) + permVal t.val = k.val then qf (4 * d.val + (s.val + (r + 1))) * wf (4 * d.val + t.val) else 0) := by
          apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro t _
          have heq : s1.val + r = s.val + (r + 1) := by change s.val + 1 + r = s.val + (r + 1); omega
          simp only [heq]
        rw [h0, hrest_eq]; ring
  have houter : ∀ (rem : ℕ) (d : Usize) (_ : d.val + rem = m) (c : Array Decic 7#usize)
      (hc : ∀ k : Fin 7, CanonG (c.val[k.val]'(by rw [c.property]; exact k.isLt))),
      ∃ c1 : Array Decic 7#usize,
        f5w24_prover.round_poly_gg_loop0 { start := d, «end» := count } q w c = Result.ok c1 ∧
        (∀ k : Fin 7, CanonG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt))) ∧
        ∀ k : Fin 7, absG (c1.val[k.val]'(by rw [c1.property]; exact k.isLt)) =
          absG (c.val[k.val]'(by rw [c.property]; exact k.isLt)) +
          ∑ r ∈ Finset.range rem, ∑ s : Fin 4, ∑ t : Fin 4,
            if s.val + permVal t.val = k.val then qf (4 * (d.val + r) + s.val) * wf (4 * (d.val + r) + t.val) else 0 := by
    intro rem; induction rem with
    | zero =>
      intro d hd c hc
      have hde : d = count := UScalar.val_eq_imp _ _ (by simp [count]; omega)
      subst hde; refine ⟨c, ?_, hc, by simp⟩
      unfold f5w24_prover.round_poly_gg_loop0; rw [loop]; dsimp only
      unfold f5w24_prover.round_poly_gg_loop0.body; rw [range_next_eq, prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro d hd c hc
      have hdlt : d.val < m := by omega
      let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := range_next_lt d count (by simp [count]; exact hdlt) (by simp [count]; omega)
      obtain ⟨c_m, hcm_ok, hcm_c, hcm_v⟩ := hinner_s d hdlt 4 0#usize (by decide) c hc
      obtain ⟨c1, hrest, hc1_c, hc1_v⟩ := ih d1 (by change d.val + 1 + rem = m; omega) c_m hcm_c
      refine ⟨c1, ?_, hc1_c, fun k => ?_⟩
      · have hbody : f5w24_prover.round_poly_gg_loop0.body q w { start := d, «end» := count } c =
            Result.ok (ControlFlow.cont ({ start := d1, «end» := count }, c_m)) := by
          unfold f5w24_prover.round_poly_gg_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only; rw [hcm_ok, bind_ok]
        unfold f5w24_prover.round_poly_gg_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · rw [hc1_v k, hcm_v k]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : ∑ r ∈ Finset.range 4, ∑ t : Fin 4,
              (if (0#usize).val + r + permVal t.val = k.val then qf (4 * d.val + ((0#usize).val + r)) * wf (4 * d.val + t.val) else 0) =
            ∑ s : Fin 4, ∑ t : Fin 4,
              if s.val + permVal t.val = k.val then qf (4 * (d.val + 0) + s.val) * wf (4 * (d.val + 0) + t.val) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro t _; simp
        have hrest_eq : ∑ r ∈ Finset.range rem, ∑ s : Fin 4, ∑ t : Fin 4,
              (if s.val + permVal t.val = k.val then qf (4 * (d1.val + r) + s.val) * wf (4 * (d1.val + r) + t.val) else 0) =
            ∑ r ∈ Finset.range rem, ∑ s : Fin 4, ∑ t : Fin 4,
              (if s.val + permVal t.val = k.val then qf (4 * (d.val + (r + 1)) + s.val) * wf (4 * (d.val + (r + 1)) + t.val) else 0) := by
          apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro t _
          have heq : d1.val + r = d.val + (r + 1) := by change d.val + 1 + r = d.val + (r + 1); omega
          simp only [heq]
        rw [h0, hrest_eq]; ring
  have hrep7 : (Array.repeat 7#usize Decic.ZERO).val = List.replicate 7 Decic.ZERO := rfl
  obtain ⟨c1, hc1_ok, hc1_c, hc1_v⟩ := houter m 0#usize (by simp) (Array.repeat 7#usize Decic.ZERO)
    (fun k => by simp only [hrep7, List.getElem_replicate]; exact g_zero_canon)
  obtain ⟨c2, _, hc2_gg, hc2_c, hc2_v⟩ := quarter_scale_iter_mut c1 hc1_c
  refine ⟨c2, ?_, hc2_c, fun k => ?_⟩
  · unfold f5w24_prover.round_poly_gg
    dsimp only; rw [show massert (q.len = w.len) = Result.ok () by unfold massert; exact ite_eq_left hlen_eq, bind_ok]
    rw [hdiv, bind_ok, hc1_ok, bind_ok]; exact hc2_gg
  · rw [hc2_v k, hc1_v k, roundPolyCoeff]
    have hz : absG ((Array.repeat 7#usize Decic.ZERO).val[k.val]'(by rw [Array.repeat_val]; simp)) = 0 := by
      simp only [hrep7, List.getElem_replicate]; exact g_zero_abs
    rw [hz, zero_add]; congr 1
    apply Finset.sum_congr rfl; intro d _; simp [qf, wf]

#print axioms double_x_f_refines
#print axioms quintic_pow_refines
#print axioms eval_at_ood_refines
#print axioms combine_refines
#print axioms point_weights_new_refines
#print axioms fold_g_refines
#print axioms fold_f_to_g_dual_refines
#print axioms point_weights_raw_refines
#print axioms kappa_sum_f_refines
#print axioms point_weights_materialize_refines
#print axioms powers_g_4_refines
#print axioms point_weights_dual_raw_g_refines
#print axioms inactive_sum_g_refines
#print axioms round_poly_gf_refines
#print axioms round_poly_gg_refines

end
end V2.ProverRefine4
