import QueryWeightRefine
import model.Bridge.Terminal

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

/-! ### 1. Boundaries and model instantiation for `PointWeightsF5W24` -/

/-- Library-semantics boundary for the `x ↦ 2*x - 1` `Array.map` call inside
`PointWeightsF5W24.at_table_g`. Discharged unconditionally under the standard
`FunsExternal.lean` library instantiation (`StdSemantics.factors_map`). -/
def ArrayMapFactor : Prop :=
  ∀ (x : Array Quintic 6#usize) (ys : List Quintic),
    List.Forall₂ (fun a b => ∃ t, Quintic.add a a = Result.ok t ∧
      Quintic.sub t Quintic.ONE = Result.ok b) x.val ys →
    ∃ y, core.array.Array.map
      f5w24_weights.PointWeightsF5W24.at_table_g.closure_1.Insts.CoreOpsFunctionFnMutTupleQuinticQuintic
      x () = Result.ok y ∧ y.val = ys

/-- Concrete circle OOD basis weight at parameter `t : F` and row index `j : ℕ`, matching
`V2.ZK.Concrete.weights` for `r ∈ {4, 5, 6}`. -/
def circleOodWeight (t : F) (j : ℕ) : F :=
  let a := (1 - t ^ 2) / (1 + t ^ 2)
  let b := (2 * t) / (1 + t ^ 2)
  V2.ZK.Concrete.line a (j / 2) 9 * (if j % 2 = 0 then 1 else b)

/-- Concrete instantiation predicate for the abstract circle basis `D.circle` inside `Geometry`,
matching `Payment.oodWeight D t i` with `D.e (circleOodWeight t (Payment.number i).val)`. -/
def CircleBasisMatch (D : Geometry M F G) : Prop :=
  ∀ (t : F) (i : IOP.Row),
    Payment.oodWeight D t i = D.e (circleOodWeight t (Payment.number i).val)

/-! ### 2. Basic helpers: `powers_g`, `double_x_f`, `xor12_point_f`, `successor_point_f` -/

theorem uncurry_pair {α β γ : Type} (f : α → β → γ) (a : α) (b : β) :
    Aeneas.Std.uncurry f (a, b) = f a b := rfl

theorem canon_decic_zero : CanonG Decic.ZERO := by
  refine ⟨?_, ?_⟩ <;> (unfold Decic.ZERO Quintic.ZERO CanonF CanonM31; decide)

theorem absG_zero : absG Decic.ZERO = 0 := by
  simp [absG, Decic.ZERO, Quintic.ZERO, absF, limb, absM31, eval5]

theorem canon_decic_one : CanonG Decic.ONE := by
  refine ⟨?_, ?_⟩ <;> (unfold Decic.ONE Quintic.ONE Quintic.ZERO CanonF CanonM31; decide)

theorem absG_one : absG Decic.ONE = 1 := by
  simp [absG, Decic.ONE, Quintic.ONE, Quintic.ZERO, absF, limb, absM31, eval5]

theorem canon_quintic_zero : CanonF Quintic.ZERO := by
  unfold Quintic.ZERO CanonF CanonM31; decide

theorem absF_zero : absF Quintic.ZERO = 0 := by
  simp [Quintic.ZERO, absF, limb, absM31, eval5]

theorem canon_quintic_one : CanonF Quintic.ONE := by
  unfold Quintic.ONE CanonF CanonM31; decide

theorem absF_one : absF Quintic.ONE = 1 := by
  simp [Quintic.ONE, absF, limb, absM31, eval5]

theorem powers_g_loop_refines {N : Usize} (x : Decic) (hx : CanonG x) :
    ∀ k (out : Array Decic N) (cur : Decic) (i : Usize),
      i.val + k = N.val → 0 < k →
      CanonG cur → absG cur = (absG x) ^ i.val →
      (∀ j < i.val, ∃ q, out.val[j]? = some q ∧ CanonG q ∧ absG q = (absG x) ^ j) →
      ∃ out', f5w24_weights.powers_g_loop x out cur i = Result.ok out' ∧
        ∀ j < N.val, ∃ q, out'.val[j]? = some q ∧ CanonG q ∧ absG q = (absG x) ^ j := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k ih =>
    intro out cur i hi _ hcur vcur hpre
    have hilt : i.val < N.val := by omega
    obtain ⟨_, back, him, _, hback⟩ := array_index_mut_ok out i hilt
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]
      exact Nat.mod_eq_of_lt (by have := UScalar.hSize N; omega)
    cases k with
    | zero =>
      have hterm : Usize.wrapping_add i 1#usize = N := UScalar.eq_of_val_eq (by omega)
      refine ⟨back cur, ?_, ?_⟩
      · have hbody : f5w24_weights.powers_g_loop.body x out cur i =
            Result.ok (ControlFlow.done (back cur)) := by
          simp only [f5w24_weights.powers_g_loop.body, show i < N from hilt, ↓reduceIte,
            him, bind_ok, bind_lift, hterm]
          rfl
        unfold f5w24_weights.powers_g_loop
        rw [loop]
        simp only [hbody, bind_ok]
      · intro j hj
        by_cases hje : j = i.val
        · subst hje; exact ⟨cur, (hback cur).1, hcur, vcur⟩
        · rw [(hback cur).2 j hje]; exact hpre j (by omega)
    | succ k' =>
      have hne : Usize.wrapping_add i 1#usize ≠ N := fun h => by
        have := congrArg UScalar.val h; omega
      have hpre' : ∀ j < (Usize.wrapping_add i 1#usize).val,
          ∃ q, (back cur).val[j]? = some q ∧ CanonG q ∧ absG q = (absG x) ^ j := by
        intro j hj
        by_cases hje : j = i.val
        · subst hje; exact ⟨cur, (hback cur).1, hcur, vcur⟩
        · rw [(hback cur).2 j hje]; exact hpre j (by omega)
      by_cases h1 : Usize.wrapping_add i 1#usize = 1#usize
      · have hi0 : i.val = 0 := by
          have := congrArg UScalar.val h1
          simp only [hi1_val, UScalar.ofNatCore_val_eq] at this; omega
        have h1N : (1#usize : Usize) ≠ N := by rw [← h1]; exact hne
        obtain ⟨out', eout', hout'⟩ := ih (back cur) x (Usize.wrapping_add i 1#usize)
          (by omega) (by omega) hx (by rw [hi1_val, hi0]; simp) hpre'
        refine ⟨out', ?_, hout'⟩
        have hbody : f5w24_weights.powers_g_loop.body x out cur i =
            Result.ok (ControlFlow.cont (back cur, x, Usize.wrapping_add i 1#usize)) := by
          simp only [f5w24_weights.powers_g_loop.body, show i < N from hilt, ↓reduceIte,
            him, bind_ok, bind_lift, h1, h1N]
          rfl
        unfold f5w24_weights.powers_g_loop
        rw [loop]
        simp only [hbody, bind_ok]
        exact eout'
      · obtain ⟨nx, enx, cnx, vnx⟩ := g_mul cur x hcur hx
        obtain ⟨out', eout', hout'⟩ := ih (back cur) nx (Usize.wrapping_add i 1#usize)
          (by omega) (by omega) cnx (by rw [vnx, vcur, hi1_val, pow_succ]) hpre'
        refine ⟨out', ?_, hout'⟩
        have hbody : f5w24_weights.powers_g_loop.body x out cur i =
            Result.ok (ControlFlow.cont (back cur, nx, Usize.wrapping_add i 1#usize)) := by
          simp only [f5w24_weights.powers_g_loop.body, show i < N from hilt, ↓reduceIte,
            him, bind_ok, bind_lift, hne, h1, enx]
          rfl
        unfold f5w24_weights.powers_g_loop
        rw [loop]
        simp only [hbody, bind_ok]
        exact eout'

theorem powers_g_refines {N : Usize} (hN : 0 < N.val) (x : Decic) (hx : CanonG x) :
    ∃ out, f5w24_weights.powers_g N x = Result.ok out ∧
      ∀ j < N.val, ∃ q, out.val[j]? = some q ∧ CanonG q ∧ absG q = (absG x) ^ j := by
  unfold f5w24_weights.powers_g
  exact powers_g_loop_refines x hx N.val (Array.repeat N Decic.ZERO) Decic.ONE 0#usize
    (by simp) hN canon_decic_one (by simp [absG_one]) (fun j hj => by simp at hj)

theorem double_x_f_refines (x : Quintic) (hx : CanonF x) :
    ∃ y, double_x_f x = Result.ok y ∧ CanonF y ∧ absF y = 2 * (absF x) ^ 2 - 1 := by
  obtain ⟨s, es, cs, vs⟩ := f_square x hx
  obtain ⟨q, eq, cq, vq⟩ := f_add s s cs cs
  obtain ⟨y, ey, cy, vy⟩ := f_sub q Quintic.ONE cq canon_quintic_one
  refine ⟨y, ?_, cy, ?_⟩
  · simp only [double_x_f, es, eq, ey, bind_ok]
  · rw [vy, vq, vs, absF_one]; ring

def iterDoubleF (k : ℕ) (x : F) : F :=
  (fun y : F => 2 * y ^ 2 - 1)^[k] x

theorem iterDoubleF_zero (x : F) : iterDoubleF 0 x = x := rfl

theorem iterDoubleF_succ (k : ℕ) (x : F) :
    iterDoubleF (k + 1) x = 2 * (iterDoubleF k x) ^ 2 - 1 := by
  simp only [iterDoubleF, Function.iterate_succ_apply']

theorem xor12_point_f_refines (alpha : Samples10)
    (ha : ∀ i < 10, ∃ q, alpha.val[i]? = some q ∧ CanonF q) :
    ∃ out, aspis_statement.pool_v1.f5_poseidon.xor12_point_f alpha = Result.ok out ∧
      ∀ i : Fin 10, ∃ q, out.val[i.val]? = some q ∧ CanonF q ∧
        absF q = if i.val = 6 ∨ i.val = 7 then
          1 - absF (alpha.val[i.val]?.getD Quintic.ZERO)
        else absF (alpha.val[i.val]?.getD Quintic.ZERO) := by
  obtain ⟨q7, hq7, cq7⟩ := ha 7 (by decide)
  obtain ⟨q6, hq6, cq6⟩ := ha 6 (by decide)
  obtain ⟨s7, es7, cs7, vs7⟩ := f_sub Quintic.ONE q7 canon_quintic_one cq7
  obtain ⟨p1, ep1, hp1_7, hp1_ne⟩ := array_update_ok alpha 7#usize s7 (by decide)
  have hp1_6 : p1.val[6]? = some q6 := by rw [hp1_ne 6 (by decide)]; exact hq6
  obtain ⟨s6, es6, cs6, vs6⟩ := f_sub Quintic.ONE q6 canon_quintic_one cq6
  obtain ⟨p2, ep2, hp2_6, hp2_ne⟩ := array_update_ok p1 6#usize s6 (by decide)
  refine ⟨p2, ?_, ?_⟩
  · simp only [aspis_statement.pool_v1.f5_poseidon.xor12_point_f,
      array_index_of_getElem? alpha 7#usize hq7, es7, ep1,
      array_index_of_getElem? p1 6#usize hp1_6, es6, ep2, bind_ok]
  · intro i
    by_cases h6 : i.val = 6
    · refine ⟨s6, h6 ▸ hp2_6, cs6, ?_⟩
      rw [h6, hq6]; simp [vs6, absF_one]
    · by_cases h7 : i.val = 7
      · refine ⟨s7, ?_, cs7, ?_⟩
        · rw [h7, hp2_ne 7 (by decide)]; exact hp1_7
        · rw [h7, hq7]; simp [vs7, absF_one]
      · obtain ⟨qi, hqi, cqi⟩ := ha i.val i.isLt
        refine ⟨qi, ?_, cqi, ?_⟩
        · rw [hp2_ne i.val h6, hp1_ne i.val h7]; exact hqi
        · rw [hqi]; simp [h6, h7]

def suffixProd (x : Fin 10 → F) (c : ℕ) : F :=
  ∏ j : Fin 10, if c ≤ j.val then x j else 1

theorem suffixProd_ten (x : Fin 10 → F) : suffixProd x 10 = 1 := by
  unfold suffixProd
  apply Finset.prod_eq_one
  intro j _; rw [ite_eq_right (by omega)]

theorem suffixProd_step (x : Fin 10 → F) (c : ℕ) (hc : c < 10) :
    suffixProd x c = x ⟨c, hc⟩ * suffixProd x (c + 1) := by
  unfold suffixProd
  let k : Fin 10 := ⟨c, hc⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 10 => if c ≤ j.val then x j else 1) (Finset.mem_univ k)]
  rw [ite_eq_left (le_refl c)]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 10 => if c + 1 ≤ j.val then x j else 1) (Finset.mem_univ k)]
  rw [ite_eq_right (by show ¬ (c + 1 ≤ c); omega), one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j.val ≠ c := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  by_cases hle : c ≤ j.val
  · rw [ite_eq_left hle, ite_eq_left (by omega)]
  · rw [ite_eq_right hle, ite_eq_right (by omega)]

theorem successor_point_f_loop_refines (alpha : Samples10)
    (ha : ∀ i < 10, ∃ q, alpha.val[i]? = some q ∧ CanonF q) :
    let x : Fin 10 → F := fun i => absF (alpha.val[i.val]?.getD Quintic.ZERO)
    ∀ (c : ℕ) (hc : c ≤ 10) (coord : Usize) (hcoord : coord.val = c)
      (succ_arr : Samples10) (carry : Quintic),
      CanonF carry → absF carry = suffixProd x c →
      (∀ i : Fin 10, c ≤ i.val →
        ∃ q, succ_arr.val[i.val]? = some q ∧ CanonF q ∧
          absF q = x i + suffixProd x (i.val + 1) - 2 * x i * suffixProd x (i.val + 1)) →
      ∃ out, aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop alpha succ_arr carry
          coord = Result.ok out ∧
        ∀ i : Fin 10, ∃ q, out.val[i.val]? = some q ∧ CanonF q ∧
          absF q = x i + suffixProd x (i.val + 1) - 2 * x i * suffixProd x (i.val + 1) := by
  intro x c
  induction c with
  | zero =>
    intro _ coord hcoord succ_arr carry _ _ hinv
    have h0 : coord = 0#usize := UScalar.eq_of_val_eq hcoord
    refine ⟨succ_arr, ?_, fun i => hinv i (Nat.zero_le _)⟩
    unfold aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop
    rw [loop]
    simp [aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body, h0]
  | succ c ih =>
    intro hc coord hcoord succ_arr carry ccar vcar hinv
    let coord1 : Usize := Usize.wrapping_sub coord 1#usize
    have hcoord1 : coord1.val = c := by
      simp only [coord1, Usize.wrapping_sub_val_eq, hcoord, UScalar.ofNatCore_val_eq]
      have hs : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
      rw [show c + 1 + (UScalar.size .Usize - 1) = c + UScalar.size .Usize by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨bit, hbit, cbit⟩ := ha c (by omega)
    obtain ⟨bc, ebc, cbc, vbc⟩ := f_mul bit carry cbit ccar
    obtain ⟨q, eq, cq, vq⟩ := f_add bit carry cbit ccar
    obtain ⟨q1, eq1, cq1, vq1⟩ := f_add bc bc cbc cbc
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_sub q q1 cq cq1
    obtain ⟨arr', earr', harr'_c, harr'_ne⟩ := array_update_ok succ_arr coord1 q2 (by
      rw [hcoord1]; simp only [UScalar.ofNatCore_val_eq]; omega)
    have hxbit : absF bit = x ⟨c, by omega⟩ := by
      dsimp only [x]; rw [hbit]; rfl
    have hcar' : absF bc = suffixProd x c := by
      rw [vbc, hxbit, vcar, suffixProd_step x c (by omega)]
    have hinv' : ∀ i : Fin 10, c ≤ i.val →
        ∃ q, arr'.val[i.val]? = some q ∧ CanonF q ∧
          absF q = x i + suffixProd x (i.val + 1) - 2 * x i * suffixProd x (i.val + 1) := by
      intro i hi
      by_cases hie : i.val = c
      · have hfi : i = ⟨c, by omega⟩ := Fin.ext hie
        rw [hfi]
        refine ⟨q2, by simpa [hcoord1] using harr'_c, cq2, ?_⟩
        rw [vq2, vq, vq1, vbc, hxbit, vcar]; ring
      · rw [harr'_ne i.val (by rw [hcoord1]; exact hie)]
        exact hinv i (by omega)
    obtain ⟨out, eout, hout⟩ := ih (by omega) coord1 hcoord1 arr' bc cbc hcar' hinv'
    refine ⟨out, ?_, hout⟩
    have hgt : coord > 0#usize := by
      change (0#usize).val < coord.val; rw [hcoord]; simp
    have hbody : aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body alpha succ_arr carry coord =
        Result.ok (ControlFlow.cont (arr', bc, coord1)) := by
      simp only [aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body, hgt, ↓reduceIte,
        bind_lift]
      dsimp only [coord1] at hbit earr' hcoord1 ⊢
      simp only [array_index_of_getElem? alpha (Usize.wrapping_sub coord 1#usize) (by rw [hcoord1]; exact hbit),
        ebc, eq, eq1, eq2, earr', bind_ok]
    unfold aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop
    rw [loop]
    simp only [hbody, bind_ok]
    exact eout

theorem successor_point_f_refines (alpha : Samples10)
    (ha : ∀ i < 10, ∃ q, alpha.val[i]? = some q ∧ CanonF q) :
    let x : Fin 10 → F := fun i => absF (alpha.val[i.val]?.getD Quintic.ZERO)
    ∃ out, aspis_statement.pool_v1.f5_poseidon.successor_point_f alpha = Result.ok out ∧
      ∀ i : Fin 10, ∃ q, out.val[i.val]? = some q ∧ CanonF q ∧
        absF q = V2.ZK.Concrete.shifted ⟨x, 0, 0, 0, 0, 0, 0⟩ 1 i := by
  intro x
  obtain ⟨out, eout, hout⟩ := successor_point_f_loop_refines alpha ha 10 le_rfl 10#usize rfl
    alpha Quintic.ONE canon_quintic_one (by rw [absF_one, suffixProd_ten]) (fun i hi => absurd hi (by omega))
  refine ⟨out, ?_, fun i => ?_⟩
  · exact eout
  · obtain ⟨q, hq, cq, vq⟩ := hout i
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]
    have hcarry : (∏ j : Fin 10, if i < j then x j else 1) = suffixProd x (i.val + 1) := by
      unfold suffixProd
      apply Finset.prod_congr rfl
      intro j _
      have hiff : (i < j) ↔ (i.val + 1 ≤ j.val) :=
        ⟨fun h => Nat.succ_le_iff.mpr h, fun h => Nat.succ_le_iff.mp h⟩
      simp only [hiff]
    change _ = (let x' := x i; let carry := ∏ j : Fin 10, if i < j then x j else 1;
      if 1 = 0 then x' else if 1 = 1 then x' + carry - 2 * x' * carry
      else if i.val = 6 ∨ i.val = 7 then 1 - x' else x')
    dsimp only
    rw [ite_eq_right (by decide : 1 ≠ 0), ite_eq_left rfl, hcarry]

/-! ### 3. `PointWeightsF5W24.new` refinement -/

/-- The 4-entry digit factor for OOD point `t` at base-4 digit `d ∈ 0..4` and value `c ∈ 0..3`. -/
def oodDigitFactor (t : F) (d c : ℕ) : F :=
  let a := (1 - t ^ 2) / (1 + t ^ 2)
  let b := (2 * t) / (1 + t ^ 2)
  if d = 0 then
    (if c % 2 = 1 then b else 1) * (if c / 2 = 1 then a else 1)
  else
    let x := iterDoubleF (2 * d - 1) a
    let y := iterDoubleF (2 * d) a
    (if c % 2 = 1 then x else 1) * (if c / 2 = 1 then y else 1)

theorem circleOodWeight_factor (t : F) (u v d0 d1 d2 : ℕ)
    (hu : u < 4) (hv : v < 4) (hd0 : d0 < 4) (hd1 : d1 < 4) (hd2 : d2 < 4) :
    let j := u + 4 * v + 16 * d0 + 64 * d1 + 256 * d2
    circleOodWeight t j =
      oodDigitFactor t 0 u * oodDigitFactor t 1 v *
      oodDigitFactor t 2 d0 * oodDigitFactor t 3 d1 * oodDigitFactor t 4 d2 := by
  intro j
  set a := (1 - t ^ 2) / (1 + t ^ 2)
  set b := (2 * t) / (1 + t ^ 2)
  unfold circleOodWeight V2.ZK.Concrete.line
  have hj2 : j / 2 = u / 2 + 2 * v + 8 * d0 + 32 * d1 + 128 * d2 := by omega
  have hmod : j % 2 = u % 2 := by omega
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hb0 : (j / 2).testBit 0 = decide (u / 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb1 : (j / 2).testBit 1 = decide (v % 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb2 : (j / 2).testBit 2 = decide (v / 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb3 : (j / 2).testBit 3 = decide (d0 % 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb4 : (j / 2).testBit 4 = decide (d0 / 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb5 : (j / 2).testBit 5 = decide (d1 % 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb6 : (j / 2).testBit 6 = decide (d1 / 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb7 : (j / 2).testBit 7 = decide (d2 % 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb8 : (j / 2).testBit 8 = decide (d2 / 2 = 1) := by
    rw [hj2]; apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb_eq : (if j % 2 = 0 then (1 : F) else 2 * t / (1 + t ^ 2)) =
      (if u % 2 = 1 then 2 * t / (1 + t ^ 2) else 1) := by
    rw [hmod]; by_cases h : u % 2 = 1
    · rw [ite_eq_right (by omega), ite_eq_left h]
    · rw [ite_eq_left (by omega), ite_eq_right h]
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, decide_eq_true_eq,
    oodDigitFactor, iterDoubleF, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceSub]
  rw [hb_eq]
  simp only [Function.iterate_zero, id_eq]
  ring

theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok (x, back) ∧
      v.val[i.val]? = some x ∧
      ∀ y, (back y).val.length = v.val.length ∧
        (back y).val[i.val]? = some y ∧
        ∀ j, j ≠ i.val → (back y).val[j]? = v.val[j]? := by
  refine ⟨v.val[i.val], v.set i, ?_, List.getElem?_eq_getElem hi, ?_⟩
  · simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
      alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hi]
  · intro y
    refine ⟨by simp, by simp [List.getElem?_set_self hi],
      fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩

theorem new_loop0_loop0_refines (t : F) (base : Usize) (hbase : base.val + 20 ≤ 60) :
    let a := (1 - t ^ 2) / (1 + t ^ 2)
    ∀ (rem : ℕ) (d : Usize) (wf : alloc.vec.Vec Quintic) (x : Quintic),
      1 ≤ d.val → d.val + rem = 5 → wf.val.length = 60 →
      CanonF x → absF x = iterDoubleF (2 * d.val - 1) a →
      ∃ wf', f5w24_weights.PointWeightsF5W24.new_loop0_loop0 wf base x d = Result.ok wf' ∧
        wf'.val.length = 60 ∧
        (∀ j, j < base.val + 4 * d.val ∨ base.val + 20 ≤ j → wf'.val[j]? = wf.val[j]?) ∧
        (∀ d' c, d.val ≤ d' → d' < 5 → c < 4 →
          ∃ q, wf'.val[base.val + 4 * d' + c]? = some q ∧ CanonF q ∧
            absF q = oodDigitFactor t d' c) := by
  intro a rem
  induction rem with
  | zero =>
    intro d wf x hd hsum hlen _ _
    have hd5 : d = 5#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨wf, ?_, hlen, fun _ _ => rfl, fun d' _ h1 h2 => by omega⟩
    unfold f5w24_weights.PointWeightsF5W24.new_loop0_loop0
    rw [loop]
    simp [f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body, hd5]
  | succ rem ih =>
    intro d wf x hd hsum hlen cx vx
    have hdlt : d.val < 5 := by omega
    have hS : 60 < UScalar.size .Usize := UScalar.hSize 60#usize
    obtain ⟨y, ey, cy, vy⟩ := double_x_f_refines x cx
    obtain ⟨xy, exy, cxy, vxy⟩ := f_mul x y cx cy
    obtain ⟨x1, ex1, cx1, vx1⟩ := double_x_f_refines y cy
    have hi_val : (Usize.wrapping_mul 4#usize d).val = 4 * d.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq]
      exact Nat.mod_eq_of_lt (by omega)
    let off := Usize.wrapping_add base (Usize.wrapping_mul 4#usize d)
    have hoff_val : off.val = base.val + 4 * d.val := by
      simp only [off, Usize.wrapping_add_val_eq, hi_val]
      exact Nat.mod_eq_of_lt (by omega)
    have hi1_val : (Usize.wrapping_add off 1#usize).val = off.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hi2_val : (Usize.wrapping_add off 2#usize).val = off.val + 2 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hi3_val : (Usize.wrapping_add off 3#usize).val = off.val + 3 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hd1_val : (Usize.wrapping_add d 1#usize).val = d.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨_, b0, em0, _, hb0⟩ := vec_index_mut_ok wf off (by omega)
    let wf1 := b0 Quintic.ONE
    obtain ⟨_, b1, em1, _, hb1⟩ := vec_index_mut_ok wf1 (Usize.wrapping_add off 1#usize)
      (by rw [(hb0 _).1]; omega)
    let wf2 := b1 x
    obtain ⟨_, b2, em2, _, hb2⟩ := vec_index_mut_ok wf2 (Usize.wrapping_add off 2#usize)
      (by rw [(hb1 _).1, (hb0 _).1]; omega)
    let wf3 := b2 y
    obtain ⟨_, b3, em3, _, hb3⟩ := vec_index_mut_ok wf3 (Usize.wrapping_add off 3#usize)
      (by rw [(hb2 _).1, (hb1 _).1, (hb0 _).1]; omega)
    let wf4 := b3 xy
    have hlen4 : wf4.val.length = 60 := by
      rw [(hb3 _).1, (hb2 _).1, (hb1 _).1, (hb0 _).1, hlen]
    have hvy_it : absF y = iterDoubleF (2 * d.val) a := by
      rw [vy, vx, show 2 * d.val = (2 * d.val - 1) + 1 by omega, iterDoubleF_succ, Nat.add_sub_cancel]
    have hvx1_it : absF x1 = iterDoubleF (2 * (Usize.wrapping_add d 1#usize).val - 1) a := by
      rw [vx1, hvy_it, hd1_val, show 2 * (d.val + 1) - 1 = 2 * d.val + 1 by omega, iterDoubleF_succ]
    obtain ⟨wf', ewf', hlen', hpres', hfill'⟩ := ih (Usize.wrapping_add d 1#usize) wf4 x1
      (by omega) (by omega) hlen4 cx1 hvx1_it
    refine ⟨wf', ?_, hlen', ?_, ?_⟩
    · have hbody : f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body base wf x d =
          Result.ok (ControlFlow.cont (wf4, x1, Usize.wrapping_add d 1#usize)) := by
        simp only [f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body,
          show d < 5#usize from hdlt, ↓reduceIte, ey, bind_ok, bind_lift]
        dsimp only [off, wf1, wf2, wf3, wf4] at em0 em1 em2 em3 ⊢
        simp only [em0, em1, em2, exy, em3, ex1, uncurry_pair, bind_lift, bind_ok]
      unfold f5w24_weights.PointWeightsF5W24.new_loop0_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      exact ewf'
    · intro j hj
      rw [hpres' j (by rw [hd1_val]; omega)]
      rw [(hb3 _).2.2 j (by omega), (hb2 _).2.2 j (by omega),
          (hb1 _).2.2 j (by omega), (hb0 _).2.2 j (by omega)]
    · intro d' c hge hlt hc
      by_cases hde : d' = d.val
      · subst hde
        have hpos : base.val + 4 * d.val + c < base.val + 4 * (Usize.wrapping_add d 1#usize).val := by
          rw [hd1_val]; omega
        rw [hpres' _ (Or.inl hpos)]
        have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
        rcases hc_cases with rfl | rfl | rfl | rfl
        · refine ⟨Quintic.ONE, ?_, canon_quintic_one, ?_⟩
          · rw [(hb3 _).2.2 _ (by omega), (hb2 _).2.2 _ (by omega), (hb1 _).2.2 _ (by omega)]
            simpa [hoff_val] using (hb0 Quintic.ONE).2.1
          · simp [oodDigitFactor, show d.val ≠ 0 by omega, absF_one]
        · refine ⟨x, ?_, cx, ?_⟩
          · rw [(hb3 _).2.2 _ (by omega), (hb2 _).2.2 _ (by omega)]
            simpa [hi1_val, hoff_val] using (hb1 x).2.1
          · simp [oodDigitFactor, show d.val ≠ 0 by omega, vx, a]
        · refine ⟨y, ?_, cy, ?_⟩
          · rw [(hb3 _).2.2 _ (by omega)]
            simpa [hi2_val, hoff_val] using (hb2 y).2.1
          · simp [oodDigitFactor, show d.val ≠ 0 by omega, hvy_it, a]
        · refine ⟨xy, ?_, cxy, ?_⟩
          · simpa [hi3_val, hoff_val] using (hb3 xy).2.1
          · simp [oodDigitFactor, show d.val ≠ 0 by omega, vxy, vx, hvy_it, a]
      · exact hfill' d' c (by rw [hd1_val]; omega) hlt hc

theorem new_loop0_refines (z : Array QuinticCirclePoint 3#usize) (ts : Fin 3 → F)
    (hz : ∀ k : Fin 3, ∃ pt, z.val[k.val]? = some pt ∧ onCircle (ts k) pt) :
    ∀ (rem : ℕ) (k : Usize) (wf : alloc.vec.Vec Quintic),
      k.val + rem = 3 → wf.val.length = 60 →
      (∀ k' : Fin 3, k'.val < k.val → ∀ d c, d < 5 → c < 4 →
        ∃ q, wf.val[20 * k'.val + 4 * d + c]? = some q ∧ CanonF q ∧
          absF q = oodDigitFactor (ts k') d c) →
      ∃ wf', f5w24_weights.PointWeightsF5W24.new_loop0 z wf k = Result.ok wf' ∧
        wf'.val.length = 60 ∧
        ∀ k' : Fin 3, ∀ d c, d < 5 → c < 4 →
          ∃ q, wf'.val[20 * k'.val + 4 * d + c]? = some q ∧ CanonF q ∧
            absF q = oodDigitFactor (ts k') d c := by
  intro rem
  induction rem with
  | zero =>
    intro k wf hsum hlen hpre
    have hk3 : k = 3#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨wf, ?_, hlen, fun k' => hpre k' (by omega)⟩
    unfold f5w24_weights.PointWeightsF5W24.new_loop0
    rw [loop]
    simp [f5w24_weights.PointWeightsF5W24.new_loop0.body, hk3]
  | succ rem ih =>
    intro k wf hsum hlen hpre
    have hklt : k.val < 3 := by omega
    have hS : 60 < UScalar.size .Usize := UScalar.hSize 60#usize
    let kf : Fin 3 := ⟨k.val, hklt⟩
    obtain ⟨pt, hpt, hcirc⟩ := hz kf
    obtain ⟨cx, cy, vx, vy⟩ := hcirc
    have vx' : absF pt.x = (1 - (ts kf) ^ 2) / (1 + (ts kf) ^ 2) := by rw [vx, add_comm]
    have vy' : absF pt.y = (2 * ts kf) / (1 + (ts kf) ^ 2) := by
      rw [vy, ← two_mul, add_comm ((ts kf) ^ 2) 1]
    obtain ⟨xy, exy, cxy, vxy⟩ := f_mul pt.x pt.y cx cy
    obtain ⟨dx, edx, cdx, vdx⟩ := double_x_f_refines pt.x cx
    let base := Usize.wrapping_mul 20#usize k
    have hbase_val : base.val = 20 * k.val := by
      simp only [base, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hi0_val : (Usize.wrapping_add base 1#usize).val = base.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hi1_val : (Usize.wrapping_add base 2#usize).val = base.val + 2 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hi2_val : (Usize.wrapping_add base 3#usize).val = base.val + 3 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hk1_val : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨_, b0, em0, _, hb0⟩ := vec_index_mut_ok wf base (by omega)
    let wf1 := b0 Quintic.ONE
    obtain ⟨_, b1, em1, _, hb1⟩ := vec_index_mut_ok wf1 (Usize.wrapping_add base 1#usize)
      (by rw [(hb0 _).1]; omega)
    let wf2 := b1 pt.y
    obtain ⟨_, b2, em2, _, hb2⟩ := vec_index_mut_ok wf2 (Usize.wrapping_add base 2#usize)
      (by rw [(hb1 _).1, (hb0 _).1]; omega)
    let wf3 := b2 pt.x
    obtain ⟨_, b3, em3, _, hb3⟩ := vec_index_mut_ok wf3 (Usize.wrapping_add base 3#usize)
      (by rw [(hb2 _).1, (hb1 _).1, (hb0 _).1]; omega)
    let wf4 := b3 xy
    have hlen4 : wf4.val.length = 60 := by
      rw [(hb3 _).1, (hb2 _).1, (hb1 _).1, (hb0 _).1, hlen]
    obtain ⟨wf5, ewf5, hlen5, hpres5, hfill5⟩ := new_loop0_loop0_refines (ts kf) base (by omega)
      4 1#usize wf4 dx (by decide) (by decide) hlen4 cdx
      (by rw [vdx, vx']; simp [iterDoubleF])
    have hpre' : ∀ k' : Fin 3, k'.val < (Usize.wrapping_add k 1#usize).val →
        ∀ d c, d < 5 → c < 4 →
          ∃ q, wf5.val[20 * k'.val + 4 * d + c]? = some q ∧ CanonF q ∧
            absF q = oodDigitFactor (ts k') d c := by
      intro k' hk' d c hd hc
      by_cases hke : k'.val = k.val
      · have hkfe : k' = kf := Fin.ext hke
        subst hkfe
        cases d with
        | zero =>
          have hlt4 : 20 * kf.val + 4 * 0 + c < base.val + 4 * (1#usize).val := by
            simp only [kf, UScalar.ofNatCore_val_eq]; omega
          rw [hpres5 _ (Or.inl hlt4)]
          have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
          rcases hc_cases with rfl | rfl | rfl | rfl
          · refine ⟨Quintic.ONE, ?_, canon_quintic_one, ?_⟩
            · rw [(hb3 _).2.2 _ (by simp only [kf, hi2_val, hbase_val]; omega),
                  (hb2 _).2.2 _ (by simp only [kf, hi1_val, hbase_val]; omega),
                  (hb1 _).2.2 _ (by simp only [kf, hi0_val, hbase_val]; omega)]
              simpa [hbase_val, kf] using (hb0 Quintic.ONE).2.1
            · simp [oodDigitFactor, absF_one]
          · refine ⟨pt.y, ?_, cy, ?_⟩
            · rw [(hb3 _).2.2 _ (by simp only [kf, hi2_val, hbase_val]; omega),
                  (hb2 _).2.2 _ (by simp only [kf, hi1_val, hbase_val]; omega)]
              simpa [hi0_val, hbase_val, kf] using (hb1 pt.y).2.1
            · simp [oodDigitFactor, vy']
          · refine ⟨pt.x, ?_, cx, ?_⟩
            · rw [(hb3 _).2.2 _ (by simp only [kf, hi2_val, hbase_val]; omega)]
              simpa [hi1_val, hbase_val, kf] using (hb2 pt.x).2.1
            · simp [oodDigitFactor, vx']
          · refine ⟨xy, ?_, cxy, ?_⟩
            · simpa [hi2_val, hbase_val, kf] using (hb3 xy).2.1
            · simp [oodDigitFactor, vxy, vx', vy']; ring
        | succ d' =>
          simpa [hbase_val, kf] using hfill5 (d' + 1) c (by simp only [UScalar.ofNatCore_val_eq]; omega) hd hc
      · have hlt_old : 20 * k'.val + 4 * d + c < base.val := by omega
        rw [hpres5 _ (Or.inl (by omega))]
        rw [(hb3 _).2.2 _ (by omega), (hb2 _).2.2 _ (by omega),
            (hb1 _).2.2 _ (by omega), (hb0 _).2.2 _ (by omega)]
        exact hpre k' (by omega) d c hd hc
    obtain ⟨wf', ewf', hlen', hout'⟩ := ih (Usize.wrapping_add k 1#usize) wf5
      (by omega) hlen5 hpre'
    refine ⟨wf', ?_, hlen', hout'⟩
    have hbody : f5w24_weights.PointWeightsF5W24.new_loop0.body z wf k =
        Result.ok (ControlFlow.cont (wf5, Usize.wrapping_add k 1#usize)) := by
      simp only [f5w24_weights.PointWeightsF5W24.new_loop0.body,
        show k < 3#usize from hklt, ↓reduceIte, bind_lift]
      dsimp only [base, wf1, wf2, wf3, wf4] at em0 em1 em2 em3 ewf5 ⊢
      simp only [em0, array_index_of_getElem? z k hpt, em1, em2, exy, em3, edx, ewf5,
        uncurry_pair, bind_lift, bind_ok]
    unfold f5w24_weights.PointWeightsF5W24.new_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    exact ewf'

theorem point_weights_new_refines (hres60 : Reservation 60#usize)
    (alpha : Samples10) (z : Array QuinticCirclePoint 3#usize) (ts : Fin 3 → F)
    (ha : ∀ i < 10, ∃ q, alpha.val[i]? = some q ∧ CanonF q)
    (hz : ∀ k : Fin 3, ∃ pt, z.val[k.val]? = some pt ∧ onCircle (ts k) pt) :
    let x : Fin 10 → F := fun i => absF (alpha.val[i.val]?.getD Quintic.ZERO)
    ∃ weights, f5w24_weights.PointWeightsF5W24.new alpha z = Result.ok (.Ok weights) ∧
      weights.wide_factors.val.length = 60 ∧
      (∀ k : Fin 3, ∀ d c, d < 5 → c < 4 →
        ∃ q, weights.wide_factors.val[20 * k.val + 4 * d + c]? = some q ∧ CanonF q ∧
          absF q = oodDigitFactor (ts k) d c) ∧
      (∀ r : Fin 3, ∃ pt, weights.points.val[r.val]? = some pt ∧
        ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧
          absF q = V2.ZK.Concrete.shifted ⟨x, 0, 0, 0, 0, 0, 0⟩ r.val i) := by
  intro x
  obtain ⟨v0, ev0, hv0⟩ := reserved 60#usize _ hres60
  have hlen0 : v0.val.length = 60 := by rw [hv0]; simp
  obtain ⟨wf, ewf, hlen_wf, hwf⟩ := new_loop0_refines z ts hz 3 0#usize v0 rfl hlen0
    (fun k' hk' => by simp at hk')
  obtain ⟨s1, es1, hs1⟩ := successor_point_f_refines alpha ha
  obtain ⟨s2, es2, hs2⟩ := xor12_point_f_refines alpha ha
  refine ⟨⟨wf, Array.make 3#usize [alpha, s1, s2]⟩, ?_, hlen_wf, hwf, ?_⟩
  · unfold f5w24_weights.PointWeightsF5W24.new
    have hf : aspis_core.r0.heap.filled Quintic.Insts.CoreMarkerCopy 60#usize Quintic.ZERO =
        Result.ok (.Ok v0) := ev0
    simp only [hf, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      ewf, es1, es2, bind_ok]
  · intro r
    fin_cases r
    · refine ⟨alpha, rfl, fun i => ?_⟩
      obtain ⟨q, hq, cq⟩ := ha i.val i.isLt
      exact ⟨q, hq, cq, by dsimp only [V2.ZK.Concrete.shifted, x]; rw [hq]; rfl⟩
    · exact ⟨s1, rfl, hs1⟩
    · refine ⟨s2, rfl, fun i => ?_⟩
      obtain ⟨q, hq, cq, vq⟩ := hs2 i
      exact ⟨q, hq, cq, by rw [vq]; rfl⟩

/-! ### 4. `inactive_groups_f` and `accum_inactive_and_mask_f` refinement -/

/-- The 14 inactive-group membership table for `(u, v) ∈ Fin 4 × Fin 4` (where `j = 16*t + 4*v + u`, V2-PIN-3). -/
def inactGroupHas (g : ℕ) (u v : Fin 4) : Bool :=
  match v.val, u.val with
  | 0, 0 => g == 0 || g == 1 || g == 3 || g == 4 || g == 5 || g == 6 || g == 7 || g == 11 || g == 13
  | 1, 2 => g == 1 || g == 3 || g == 4 || g == 5 || g == 6 || g == 7
  | 1, 3 => g == 1 || g == 2 || g == 4 || g == 5 || g == 6 || g == 7 || g == 9
  | 2, 0 => g == 0 || g == 4 || g == 5 || g == 6 || g == 7 || g == 8 || g == 12
  | 3, 1 => g == 4 || g == 5 || g == 6 || g == 7 || g == 9
  | 3, 2 => g == 1 || g == 2 || g == 3 || g == 4 || g == 7 || g == 8 || g == 9 || g == 10 || g == 11 || g == 13
  | 3, 3 => g == 0 || g == 1 || g == 2 || g == 6 || g == 7 || g == 8 || g == 9 || g == 10 || g == 12 || g == 13
  | _, _ => g == 4 || g == 5 || g == 6 || g == 7

def s2GroupNat (t : ℕ) : ℕ :=
  (f5w24_weights.S2_INACTIVE_GROUPS.val[t]?.getD 0#u8).val

theorem s2_inactive_groups_lt : ∀ t : Fin 64, s2GroupNat t.val < 14 := by
  unfold s2GroupNat f5w24_weights.S2_INACTIVE_GROUPS
  decide

theorem s2_inactive_groups_exact :
    ∀ (t : Fin 64) (u v : Fin 4),
      Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) =
        inactGroupHas (s2GroupNat t.val) u v := by
  unfold s2GroupNat f5w24_weights.S2_INACTIVE_GROUPS inactGroupHas
    Payment.Pin3.inactive V2.ZK.Concrete.inactive V2.ZK.Concrete.active V2.ZK.Concrete.row
  decide

theorem inactive_groups_f_loop_refines (eq : Array Quintic 64#usize)
    (heq : ∀ t < 64, ∃ q, eq.val[t]? = some q ∧ CanonF q) :
    let eqv : ℕ → F := fun t => absF (eq.val[t]?.getD Quintic.ZERO)
    ∀ (rem : ℕ) (j : Usize) (groups : Array Quintic 14#usize),
      j.val + rem = 64 →
      (∀ g < 14, ∃ q, groups.val[g]? = some q ∧ CanonF q ∧
        absF q = ∑ t ∈ Finset.range j.val, if s2GroupNat t = g then eqv t else 0) →
      ∃ out, f5w24_weights.inactive_groups_f_loop eq groups j = Result.ok out ∧
        ∀ g < 14, ∃ q, out.val[g]? = some q ∧ CanonF q ∧
          absF q = ∑ t ∈ Finset.range 64, if s2GroupNat t = g then eqv t else 0 := by
  intro eqv rem
  induction rem with
  | zero =>
    intro j groups hsum hinv
    have hj64 : j = 64#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨groups, ?_, fun g hg => by simpa [hj64] using hinv g hg⟩
    unfold f5w24_weights.inactive_groups_f_loop
    rw [loop]
    simp [f5w24_weights.inactive_groups_f_loop.body, hj64]
  | succ rem ih =>
    intro j groups hsum hinv
    have hjlt : j.val < 64 := by omega
    have hS : 64 < UScalar.size .Usize := UScalar.hSize 64#usize
    obtain ⟨gi, hgi_idx, hgi_get⟩ := array_index_ok f5w24_weights.S2_INACTIVE_GROUPS j hjlt
    let g_u : Usize := UScalar.cast .Usize gi
    have hg_eq : g_u.val = s2GroupNat j.val := by
      simp only [g_u, s2GroupNat, hgi_get, Option.getD_some, U8.cast_Usize_val_eq]
    have hg_lt : g_u.val < 14 := by rw [hg_eq]; exact s2_inactive_groups_lt ⟨j.val, hjlt⟩
    obtain ⟨qg, hqg, cqg, vqg⟩ := hinv g_u.val hg_lt
    obtain ⟨qe, hqe, cqe⟩ := heq j.val hjlt
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_add qg qe cqg cqe
    obtain ⟨groups', egroups', hup_eq, hup_ne⟩ := array_update_ok groups g_u q2 hg_lt
    have hj1_val : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hinv' : ∀ g < 14, ∃ q, groups'.val[g]? = some q ∧ CanonF q ∧
        absF q = ∑ t ∈ Finset.range (Usize.wrapping_add j 1#usize).val,
          if s2GroupNat t = g then eqv t else 0 := by
      intro g hg
      rw [hj1_val, Finset.sum_range_succ]
      by_cases hge : g = g_u.val
      · subst hge
        refine ⟨q2, hup_eq, cq2, ?_⟩
        rw [vq2, vqg, if_pos hg_eq.symm]
        simp [eqv, hqe]
      · rw [hup_ne g hge, if_neg (by rw [← hg_eq]; exact Ne.symm hge), add_zero]
        exact hinv g hg
    obtain ⟨out, eout, hout⟩ := ih (Usize.wrapping_add j 1#usize) groups' (by omega) hinv'
    refine ⟨out, ?_, hout⟩
    have hbody : f5w24_weights.inactive_groups_f_loop.body eq groups j =
        Result.ok (ControlFlow.cont (groups', Usize.wrapping_add j 1#usize)) := by
      simp only [f5w24_weights.inactive_groups_f_loop.body, show j < 64#usize from hjlt, ↓reduceIte,
        hgi_idx, bind_ok, bind_lift]
      dsimp only [g_u] at hqg egroups'
      simp only [array_index_of_getElem? groups (UScalar.cast .Usize gi) hqg,
        array_index_of_getElem? eq j hqe, eq2, egroups', bind_ok]
    unfold f5w24_weights.inactive_groups_f_loop
    rw [loop]
    simp only [hbody, bind_ok]
    exact eout

theorem inactive_groups_f_refines (eq : Array Quintic 64#usize)
    (heq : ∀ t < 64, ∃ q, eq.val[t]? = some q ∧ CanonF q) :
    let eqv : ℕ → F := fun t => absF (eq.val[t]?.getD Quintic.ZERO)
    ∃ out, f5w24_weights.inactive_groups_f eq = Result.ok out ∧
      ∀ g < 14, ∃ q, out.val[g]? = some q ∧ CanonF q ∧
        absF q = ∑ t : Fin 64, if s2GroupNat t.val = g then eqv t.val else 0 := by
  intro eqv
  obtain ⟨out, eout, hout⟩ := inactive_groups_f_loop_refines eq heq 64 0#usize
    (Array.repeat 14#usize Quintic.ZERO) rfl (fun g hg => by
      refine ⟨Quintic.ZERO, ?_, canon_quintic_zero, by simp [absF_zero]⟩
      change (List.replicate (14#usize).val Quintic.ZERO)[g]? = some Quintic.ZERO
      simp only [UScalar.ofNatCore_val_eq, List.getElem?_replicate, if_pos hg])
  refine ⟨out, eout, fun g hg => ?_⟩
  obtain ⟨q, hq, cq, vq⟩ := hout g hg
  exact ⟨q, hq, cq, by rw [vq, ← Fin.sum_univ_eq_sum_range]⟩

abbrev Mat4 := Array (Array Quintic 4#usize) 4#usize

def Mat4Get (mat : Mat4) (u v : ℕ) (q : Quintic) : Prop :=
  ∃ row, mat.val[u]? = some row ∧ row.val[v]? = some q

theorem mat4_set_ok (mat : Mat4) (u v : Usize) (x : Quintic) (hu : u.val < 4) (hv : v.val < 4) :
    ∃ row back row',
      Array.index_mut_usize mat u = Result.ok (row, back) ∧
      Array.update row v x = Result.ok row' ∧
      Mat4Get (back row') u.val v.val x ∧
      ∀ u' v' q, (u' ≠ u.val ∨ v' ≠ v.val) → (Mat4Get (back row') u' v' q ↔ Mat4Get mat u' v' q) := by
  obtain ⟨row, back, him, hrow, hback⟩ := array_index_mut_ok mat u hu
  obtain ⟨row', erow', hup_v, hup_ne⟩ := array_update_ok row v x hv
  refine ⟨row, back, row', him, erow', ⟨row', (hback row').1, hup_v⟩, ?_⟩
  intro u' v' q hne
  by_cases hue : u' = u.val
  · subst hue
    have hve : v' ≠ v.val := hne.resolve_left (not_not.mpr rfl)
    simp only [Mat4Get, (hback row').1, hrow, Option.some.injEq, exists_eq_left', hup_ne v' hve]
  · simp only [Mat4Get, (hback row').2 u' hue]

theorem mat4_add_ok (mat : Mat4) (u v : Usize) (addend : Quintic)
    (hu : u.val < 4) (hv : v.val < 4)
    {old : Quintic} (hold : Mat4Get mat u.val v.val old)
    (cold : CanonF old) (cadd : CanonF addend) :
    ∃ row0 row1 back row' q',
      Array.index_usize mat u = Result.ok row0 ∧
      Array.index_usize row0 v = Result.ok old ∧
      Quintic.add old addend = Result.ok q' ∧
      Array.index_mut_usize mat u = Result.ok (row1, back) ∧
      Array.update row1 v q' = Result.ok row' ∧
      CanonF q' ∧ absF q' = absF old + absF addend ∧
      Mat4Get (back row') u.val v.val q' ∧
      ∀ u' v' q, (u' ≠ u.val ∨ v' ≠ v.val) → (Mat4Get (back row') u' v' q ↔ Mat4Get mat u' v' q) := by
  obtain ⟨row0, hrow0, hval0⟩ := hold
  obtain ⟨q', eq', cq', vq'⟩ := f_add old addend cold cadd
  obtain ⟨row1, back, row', him, erow', hget', hpres'⟩ := mat4_set_ok mat u v q' hu hv
  exact ⟨row0, row1, back, row', q',
    array_index_of_getElem? mat u hrow0, array_index_of_getElem? row0 v hval0,
    eq', him, erow', cq', vq', hget', hpres'⟩

theorem mask_entry_sum (x : Fin 10 → F) (eqv : ℕ → F) (u v : Fin 4) :
    (∑ t : Fin 64, eqv t.val *
      V2.ZK.Concrete.weights ⟨x, 0, 0, 0, 0, 0, 0⟩ 3 (16 * t.val + 4 * v.val + u.val)) =
    ∑ i : Fin 10,
      let slot := if i.val < 8 then 4 + 2 * i.val else 44 + 2 * i.val
      let h := 4 * v.val + u.val
      if h < 14 then (eqv slot + eqv (slot + 1) * x i ^ 14) * x i ^ h else 0 := by
  simp only [V2.ZK.Concrete.weights, show ¬ (3 < 3) by decide, ↓reduceIte, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  set slot := if i.val < 8 then 4 + 2 * i.val else 44 + 2 * i.val
  have hslot_lt : slot + 1 < 64 := by
    dsimp only [slot]; split_ifs <;> omega
  have hmi : ∀ h : Fin 28,
      V2.ZK.Concrete.maskIndex i.val h.val =
        16 * (if h.val < 14 then slot else slot + 1) + (if h.val < 14 then h.val else h.val - 14) := by
    intro h
    unfold V2.ZK.Concrete.maskIndex
    dsimp only [slot]
    split_ifs <;> omega
  rw [Finset.sum_comm]
  have hinner : ∀ h : Fin 28,
      (∑ t : Fin 64, eqv t.val *
        (if 16 * t.val + 4 * v.val + u.val = V2.ZK.Concrete.maskIndex i.val h.val then x i ^ h.val else 0)) =
      if 4 * v.val + u.val = (if h.val < 14 then h.val else h.val - 14) then
        eqv (if h.val < 14 then slot else slot + 1) * x i ^ h.val
      else 0 := by
    intro h
    rw [hmi h]
    let t_star : Fin 64 := ⟨if h.val < 14 then slot else slot + 1, by split_ifs <;> omega⟩
    rw [Finset.sum_eq_single t_star]
    · have hcond : (16 * t_star.val + 4 * v.val + u.val =
          16 * (if h.val < 14 then slot else slot + 1) + (if h.val < 14 then h.val else h.val - 14)) ↔
          (4 * v.val + u.val = if h.val < 14 then h.val else h.val - 14) := by
        simp only [t_star]; omega
      simp only [hcond, t_star]
      by_cases hc : 4 * v.val + u.val = if h.val < 14 then h.val else h.val - 14
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte, mul_zero]
    · intro t _ hne
      have hneq : 16 * t.val + 4 * v.val + u.val ≠
          16 * (if h.val < 14 then slot else slot + 1) + (if h.val < 14 then h.val else h.val - 14) := by
        have htv : t.val ≠ t_star.val := fun he => hne (Fin.ext he)
        have hrem : (if h.val < 14 then h.val else h.val - 14) < 14 := by split_ifs <;> omega
        simp only [t_star] at htv; omega
      rw [ite_eq_right hneq, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ t_star) hnot
  simp_rw [hinner]
  by_cases hh : 4 * v.val + u.val < 14
  · rw [if_pos hh]
    let h0 : Fin 28 := ⟨4 * v.val + u.val, by omega⟩
    let h1 : Fin 28 := ⟨4 * v.val + u.val + 14, by omega⟩
    have hne10 : h1 ≠ h0 := fun h => by have := congrArg Fin.val h; simp [h0, h1] at this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h0)]
    rw [← Finset.add_sum_erase (Finset.univ.erase h0) _ (Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ h1⟩)]
    have hrest : ∑ h ∈ (Finset.univ.erase h0).erase h1,
        (if 4 * v.val + u.val = (if h.val < 14 then h.val else h.val - 14) then
          eqv (if h.val < 14 then slot else slot + 1) * x i ^ h.val else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro h hh_mem
      have hne1 : h ≠ h1 := (Finset.mem_erase.mp hh_mem).1
      have hne0 : h ≠ h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hh_mem).2).1
      rw [if_neg]
      intro heq
      split_ifs at heq with hlt
      · exact hne0 (Fin.ext heq.symm)
      · exact hne1 (Fin.ext (by simp [h1]; omega))
    rw [hrest, add_zero]
    simp only [h0, h1, if_pos hh, if_neg (by omega : ¬ (4 * v.val + u.val + 14 < 14)),
      Nat.add_sub_cancel, ↓reduceIte]
    rw [pow_add]; ring
  · rw [if_neg hh]
    apply Finset.sum_eq_zero
    intro h _
    rw [if_neg]
    split_ifs <;> omega

def maskTerm (x : Fin 10 → F) (eqv : ℕ → F) (k4v : F) (i : ℕ) (u v : Fin 4) : F :=
  if hi : i < 10 then
    let slot := if i < 8 then 4 + 2 * i else 44 + 2 * i
    let h := 4 * v.val + u.val
    if h < 14 then k4v * (eqv slot + eqv (slot + 1) * x ⟨i, hi⟩ ^ 14) * x ⟨i, hi⟩ ^ h else 0
  else 0

theorem accum_mask_loop_refines (point : Samples10) (eq : Array Quintic 64#usize) (k4 : Quintic)
    (hp : ∀ i < 10, ∃ q, point.val[i]? = some q ∧ CanonF q)
    (heq : ∀ t < 64, ∃ q, eq.val[t]? = some q ∧ CanonF q)
    (ck4 : CanonF k4) :
    let x : Fin 10 → F := fun i => absF (point.val[i.val]?.getD Quintic.ZERO)
    let eqv : ℕ → F := fun t => absF (eq.val[t]?.getD Quintic.ZERO)
    ∀ (baseV : Fin 4 → Fin 4 → F) (rem : ℕ) (i : Usize) (mat : Mat4),
      i.val + rem = 10 →
      (∀ u v : Fin 4, ∃ q, Mat4Get mat u.val v.val q ∧ CanonF q ∧
        absF q = baseV u v + ∑ j ∈ Finset.range i.val, maskTerm x eqv (absF k4) j u v) →
      ∃ out, f5w24_weights.accum_inactive_and_mask_f_loop mat point eq k4 i = Result.ok out ∧
        ∀ u v : Fin 4, ∃ q, Mat4Get out u.val v.val q ∧ CanonF q ∧
          absF q = baseV u v + ∑ j ∈ Finset.range 10, maskTerm x eqv (absF k4) j u v := by
  intro x eqv baseV rem
  induction rem with
  | zero =>
    intro i mat hsum hinv
    have hi10 : i = 10#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨mat, ?_, fun u v => by simpa [hi10] using hinv u v⟩
    unfold f5w24_weights.accum_inactive_and_mask_f_loop
    rw [loop]
    simp [f5w24_weights.accum_inactive_and_mask_f_loop.body, hi10]
  | succ rem ih =>
    intro i mat hsum hinv
    have hilt : i.val < 10 := by omega
    have hS : 64 < UScalar.size .Usize := UScalar.hSize 64#usize
    obtain ⟨qx, hqx, cqx⟩ := hp i.val hilt
    have vqx : absF qx = x ⟨i.val, hilt⟩ := by dsimp only [x]; rw [hqx]; rfl
    obtain ⟨x2, ex2, cx2, vx2⟩ := f_square qx cqx
    obtain ⟨x4, ex4, cx4, vx4⟩ := f_square x2 cx2
    obtain ⟨x8, ex8, cx8, vx8⟩ := f_square x4 cx4
    obtain ⟨x12, ex12, cx12, vx12⟩ := f_mul x4 x8 cx4 cx8
    let slot : Usize :=
      if i < 8#usize then Usize.wrapping_add 4#usize (Usize.wrapping_mul 2#usize i)
      else Usize.wrapping_add 44#usize (Usize.wrapping_mul 2#usize i)
    have hslot_val : slot.val = if i.val < 8 then 4 + 2 * i.val else 44 + 2 * i.val := by
      dsimp only [slot]
      by_cases h8 : i.val < 8
      · have h8u : i < 8#usize := h8
        rw [if_pos h8u, if_pos h8, Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq]
        simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega : 2 * i.val < UScalar.size .Usize),
            Nat.mod_eq_of_lt (by omega)]
      · have h8u : ¬ (i < 8#usize) := h8
        rw [if_neg h8u, if_neg h8, Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq]
        simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega : 2 * i.val < UScalar.size .Usize),
            Nat.mod_eq_of_lt (by omega)]
    have hslot_lt : slot.val + 1 < 64 := by rw [hslot_val]; split_ifs <;> omega
    have hslot1_val : (Usize.wrapping_add slot 1#usize).val = slot.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨qeq0, hqeq0, cqeq0⟩ := heq slot.val (by omega)
    obtain ⟨qeq1, hqeq1, cqeq1⟩ := heq (slot.val + 1) hslot_lt
    obtain ⟨x14, ex14, cx14, vx14⟩ := f_mul x12 x2 cx12 cx2
    obtain ⟨t1, et1, ct1, vt1⟩ := f_mul qeq1 x14 cqeq1 cx14
    obtain ⟨t2, et2, ct2, vt2⟩ := f_add qeq0 t1 cqeq0 ct1
    obtain ⟨p0, ep0, cp0, vp0⟩ := f_mul t2 k4 ct2 ck4
    obtain ⟨p1, ep1, cp1, vp1⟩ := f_mul p0 qx cp0 cqx
    obtain ⟨p2, ep2, cp2, vp2⟩ := f_mul p1 qx cp1 cqx
    obtain ⟨p3, ep3, cp3, vp3⟩ := f_mul p2 qx cp2 cqx
    -- Perform the 14 matrix additions sequentially.
    obtain ⟨o00, ho00, co00, vo00⟩ := hinv 0 0
    obtain ⟨r1a, r1b, bk1, rw1, n00, hr1, hv1, ea1, hm1, hu1, cn00, vn00, hm1_00, hm1_p⟩ :=
      mat4_add_ok mat 0#usize 0#usize p0 (by decide) (by decide) ho00 co00 cp0
    let m1 := bk1 rw1
    obtain ⟨o10, ho10, co10, vo10⟩ := hinv 1 0
    obtain ⟨r2a, r2b, bk2, rw2, n10, hr2, hv2, ea2, hm2, hu2, cn10, vn10, hm2_10, hm2_p⟩ :=
      mat4_add_ok m1 1#usize 0#usize p1 (by decide) (by decide) ((hm1_p 1 0 o10 (Or.inl (by decide))).mpr ho10) co10 cp1
    let m2 := bk2 rw2
    obtain ⟨o20, ho20, co20, vo20⟩ := hinv 2 0
    obtain ⟨r3a, r3b, bk3, rw3, n20, hr3, hv3, ea3, hm3, hu3, cn20, vn20, hm3_20, hm3_p⟩ :=
      mat4_add_ok m2 2#usize 0#usize p2 (by decide) (by decide) ((hm2_p 2 0 o20 (Or.inl (by decide))).mpr ((hm1_p 2 0 o20 (Or.inl (by decide))).mpr ho20)) co20 cp2
    let m3 := bk3 rw3
    obtain ⟨o30, ho30, co30, vo30⟩ := hinv 3 0
    obtain ⟨r4a, r4b, bk4, rw4, n30, hr4, hv4, ea4, hm4, hu4, cn30, vn30, hm4_30, hm4_p⟩ :=
      mat4_add_ok m3 3#usize 0#usize p3 (by decide) (by decide) ((hm3_p 3 0 o30 (Or.inl (by decide))).mpr ((hm2_p 3 0 o30 (Or.inl (by decide))).mpr ((hm1_p 3 0 o30 (Or.inl (by decide))).mpr ho30))) co30 cp3
    let m4 := bk4 rw4
    obtain ⟨p0x4, ep0x4, cp0x4, vp0x4⟩ := f_mul p0 x4 cp0 cx4
    obtain ⟨p1x4, ep1x4, cp1x4, vp1x4⟩ := f_mul p1 x4 cp1 cx4
    obtain ⟨p2x4, ep2x4, cp2x4, vp2x4⟩ := f_mul p2 x4 cp2 cx4
    obtain ⟨p3x4, ep3x4, cp3x4, vp3x4⟩ := f_mul p3 x4 cp3 cx4
    obtain ⟨p0x8, ep0x8, cp0x8, vp0x8⟩ := f_mul p0 x8 cp0 cx8
    obtain ⟨p1x8, ep1x8, cp1x8, vp1x8⟩ := f_mul p1 x8 cp1 cx8
    obtain ⟨p2x8, ep2x8, cp2x8, vp2x8⟩ := f_mul p2 x8 cp2 cx8
    obtain ⟨p3x8, ep3x8, cp3x8, vp3x8⟩ := f_mul p3 x8 cp3 cx8
    obtain ⟨p0x12, ep0x12, cp0x12, vp0x12⟩ := f_mul p0 x12 cp0 cx12
    obtain ⟨p1x12, ep1x12, cp1x12, vp1x12⟩ := f_mul p1 x12 cp1 cx12
    have hm4_v : ∀ u v q, v ≠ 0 → (Mat4Get m4 u v q ↔ Mat4Get mat u v q) := fun u v q hv => by
      rw [hm4_p u v q (Or.inr hv), hm3_p u v q (Or.inr hv), hm2_p u v q (Or.inr hv), hm1_p u v q (Or.inr hv)]
    obtain ⟨o01, ho01, co01, vo01⟩ := hinv 0 1
    obtain ⟨r5a, r5b, bk5, rw5, n01, hr5, hv5, ea5, hm5, hu5, cn01, vn01, hm5_01, hm5_p⟩ :=
      mat4_add_ok m4 0#usize 1#usize p0x4 (by decide) (by decide) ((hm4_v 0 1 o01 (by decide)).mpr ho01) co01 cp0x4
    let m5 := bk5 rw5
    obtain ⟨o11, ho11, co11, vo11⟩ := hinv 1 1
    obtain ⟨r6a, r6b, bk6, rw6, n11, hr6, hv6, ea6, hm6, hu6, cn11, vn11, hm6_11, hm6_p⟩ :=
      mat4_add_ok m5 1#usize 1#usize p1x4 (by decide) (by decide) ((hm5_p 1 1 o11 (Or.inl (by decide))).mpr ((hm4_v 1 1 o11 (by decide)).mpr ho11)) co11 cp1x4
    let m6 := bk6 rw6
    obtain ⟨o21, ho21, co21, vo21⟩ := hinv 2 1
    obtain ⟨r7a, r7b, bk7, rw7, n21, hr7, hv7, ea7, hm7, hu7, cn21, vn21, hm7_21, hm7_p⟩ :=
      mat4_add_ok m6 2#usize 1#usize p2x4 (by decide) (by decide) ((hm6_p 2 1 o21 (Or.inl (by decide))).mpr ((hm5_p 2 1 o21 (Or.inl (by decide))).mpr ((hm4_v 2 1 o21 (by decide)).mpr ho21))) co21 cp2x4
    let m7 := bk7 rw7
    obtain ⟨o31, ho31, co31, vo31⟩ := hinv 3 1
    obtain ⟨r8a, r8b, bk8, rw8, n31, hr8, hv8, ea8, hm8, hu8, cn31, vn31, hm8_31, hm8_p⟩ :=
      mat4_add_ok m7 3#usize 1#usize p3x4 (by decide) (by decide) ((hm7_p 3 1 o31 (Or.inl (by decide))).mpr ((hm6_p 3 1 o31 (Or.inl (by decide))).mpr ((hm5_p 3 1 o31 (Or.inl (by decide))).mpr ((hm4_v 3 1 o31 (by decide)).mpr ho31)))) co31 cp3x4
    let m8 := bk8 rw8
    have hm8_v : ∀ u v q, v ≠ 1 → (Mat4Get m8 u v q ↔ Mat4Get m4 u v q) := fun u v q hv => by
      rw [hm8_p u v q (Or.inr hv), hm7_p u v q (Or.inr hv), hm6_p u v q (Or.inr hv), hm5_p u v q (Or.inr hv)]
    obtain ⟨o02, ho02, co02, vo02⟩ := hinv 0 2
    obtain ⟨r9a, r9b, bk9, rw9, n02, hr9, hv9, ea9, hm9, hu9, cn02, vn02, hm9_02, hm9_p⟩ :=
      mat4_add_ok m8 0#usize 2#usize p0x8 (by decide) (by decide) ((hm8_v 0 2 o02 (by decide)).mpr ((hm4_v 0 2 o02 (by decide)).mpr ho02)) co02 cp0x8
    let m9 := bk9 rw9
    obtain ⟨o12, ho12, co12, vo12⟩ := hinv 1 2
    obtain ⟨r10a, r10b, bk10, rw10, n12, hr10, hv10, ea10, hm10, hu10, cn12, vn12, hm10_12, hm10_p⟩ :=
      mat4_add_ok m9 1#usize 2#usize p1x8 (by decide) (by decide) ((hm9_p 1 2 o12 (Or.inl (by decide))).mpr ((hm8_v 1 2 o12 (by decide)).mpr ((hm4_v 1 2 o12 (by decide)).mpr ho12))) co12 cp1x8
    let m10 := bk10 rw10
    obtain ⟨o22, ho22, co22, vo22⟩ := hinv 2 2
    obtain ⟨r11a, r11b, bk11, rw11, n22, hr11, hv11, ea11, hm11, hu11, cn22, vn22, hm11_22, hm11_p⟩ :=
      mat4_add_ok m10 2#usize 2#usize p2x8 (by decide) (by decide) ((hm10_p 2 2 o22 (Or.inl (by decide))).mpr ((hm9_p 2 2 o22 (Or.inl (by decide))).mpr ((hm8_v 2 2 o22 (by decide)).mpr ((hm4_v 2 2 o22 (by decide)).mpr ho22)))) co22 cp2x8
    let m11 := bk11 rw11
    obtain ⟨o32, ho32, co32, vo32⟩ := hinv 3 2
    obtain ⟨r12a, r12b, bk12, rw12, n32, hr12, hv12, ea12, hm12, hu12, cn32, vn32, hm12_32, hm12_p⟩ :=
      mat4_add_ok m11 3#usize 2#usize p3x8 (by decide) (by decide) ((hm11_p 3 2 o32 (Or.inl (by decide))).mpr ((hm10_p 3 2 o32 (Or.inl (by decide))).mpr ((hm9_p 3 2 o32 (Or.inl (by decide))).mpr ((hm8_v 3 2 o32 (by decide)).mpr ((hm4_v 3 2 o32 (by decide)).mpr ho32))))) co32 cp3x8
    let m12 := bk12 rw12
    have hm12_v : ∀ u v q, v ≠ 2 → (Mat4Get m12 u v q ↔ Mat4Get m8 u v q) := fun u v q hv => by
      rw [hm12_p u v q (Or.inr hv), hm11_p u v q (Or.inr hv), hm10_p u v q (Or.inr hv), hm9_p u v q (Or.inr hv)]
    obtain ⟨o03, ho03, co03, vo03⟩ := hinv 0 3
    obtain ⟨r13a, r13b, bk13, rw13, n03, hr13, hv13, ea13, hm13, hu13, cn03, vn03, hm13_03, hm13_p⟩ :=
      mat4_add_ok m12 0#usize 3#usize p0x12 (by decide) (by decide) ((hm12_v 0 3 o03 (by decide)).mpr ((hm8_v 0 3 o03 (by decide)).mpr ((hm4_v 0 3 o03 (by decide)).mpr ho03))) co03 cp0x12
    let m13 := bk13 rw13
    obtain ⟨o13, ho13, co13, vo13⟩ := hinv 1 3
    obtain ⟨r14a, r14b, bk14, rw14, n13, hr14, hv14, ea14, hm14, hu14, cn13, vn13, hm14_13, hm14_p⟩ :=
      mat4_add_ok m13 1#usize 3#usize p1x12 (by decide) (by decide) ((hm13_p 1 3 o13 (Or.inl (by decide))).mpr ((hm12_v 1 3 o13 (by decide)).mpr ((hm8_v 1 3 o13 (by decide)).mpr ((hm4_v 1 3 o13 (by decide)).mpr ho13)))) co13 cp1x12
    let m14 := bk14 rw14
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbaseP0 : absF p0 = absF k4 * (eqv slot.val + eqv (slot.val + 1) * x ⟨i.val, hilt⟩ ^ 14) := by
      rw [vp0, vt2, vt1, vx14, vx12, vx8, vx4, vx2, vqx]
      simp only [eqv, hqeq0, hqeq1, Option.getD_some]; ring
    have hinv' : ∀ u v : Fin 4, ∃ q, Mat4Get m14 u.val v.val q ∧ CanonF q ∧
        absF q = baseV u v + ∑ j ∈ Finset.range (Usize.wrapping_add i 1#usize).val,
          maskTerm x eqv (absF k4) j u v := by
      intro u v
      rw [hi1_val, Finset.sum_range_succ, ← add_assoc]
      have hm_eq : maskTerm x eqv (absF k4) i.val u v =
          if 4 * v.val + u.val < 14 then
            absF p0 * x ⟨i.val, hilt⟩ ^ (4 * v.val + u.val)
          else 0 := by
        simp only [maskTerm, dif_pos hilt, ← hslot_val, hbaseP0]
      rw [hm_eq]
      fin_cases v <;> fin_cases u
      · refine ⟨n00, (hm14_p 0 0 n00 (Or.inr (by decide))).mpr ((hm13_p 0 0 n00 (Or.inr (by decide))).mpr ((hm12_v 0 0 n00 (by decide)).mpr ((hm8_v 0 0 n00 (by decide)).mpr ((hm4_p 0 0 n00 (Or.inl (by decide))).mpr ((hm3_p 0 0 n00 (Or.inl (by decide))).mpr ((hm2_p 0 0 n00 (Or.inl (by decide))).mpr hm1_00)))))), cn00, ?_⟩
        rw [vn00, vo00]; simp
      · refine ⟨n10, (hm14_p 1 0 n10 (Or.inr (by decide))).mpr ((hm13_p 1 0 n10 (Or.inr (by decide))).mpr ((hm12_v 1 0 n10 (by decide)).mpr ((hm8_v 1 0 n10 (by decide)).mpr ((hm4_p 1 0 n10 (Or.inl (by decide))).mpr ((hm3_p 1 0 n10 (Or.inl (by decide))).mpr hm2_10))))), cn10, ?_⟩
        rw [vn10, vo10, vp1, vqx]; simp
      · refine ⟨n20, (hm14_p 2 0 n20 (Or.inr (by decide))).mpr ((hm13_p 2 0 n20 (Or.inr (by decide))).mpr ((hm12_v 2 0 n20 (by decide)).mpr ((hm8_v 2 0 n20 (by decide)).mpr ((hm4_p 2 0 n20 (Or.inl (by decide))).mpr hm3_20)))), cn20, ?_⟩
        rw [vn20, vo20, vp2, vp1, vqx]; simp; ring
      · refine ⟨n30, (hm14_p 3 0 n30 (Or.inr (by decide))).mpr ((hm13_p 3 0 n30 (Or.inr (by decide))).mpr ((hm12_v 3 0 n30 (by decide)).mpr ((hm8_v 3 0 n30 (by decide)).mpr hm4_30))), cn30, ?_⟩
        rw [vn30, vo30, vp3, vp2, vp1, vqx]; simp; ring
      · refine ⟨n01, (hm14_p 0 1 n01 (Or.inr (by decide))).mpr ((hm13_p 0 1 n01 (Or.inr (by decide))).mpr ((hm12_v 0 1 n01 (by decide)).mpr ((hm8_p 0 1 n01 (Or.inl (by decide))).mpr ((hm7_p 0 1 n01 (Or.inl (by decide))).mpr ((hm6_p 0 1 n01 (Or.inl (by decide))).mpr hm5_01))))), cn01, ?_⟩
        rw [vn01, vo01, vp0x4, vx4, vx2, vqx]
        change baseV 0 1 + (∑ j ∈ Finset.range i.val, maskTerm x eqv (absF k4) j 0 1) +
            absF p0 * ((x ⟨i.val, hilt⟩ ^ 2) ^ 2) =
          baseV 0 1 + (∑ j ∈ Finset.range i.val, maskTerm x eqv (absF k4) j 0 1) +
            if 4 * 1 + 0 < 14 then absF p0 * x ⟨i.val, hilt⟩ ^ (4 * 1 + 0) else 0
        rw [ite_eq_left (by decide)]; ring
      · refine ⟨n11, (hm14_p 1 1 n11 (Or.inr (by decide))).mpr ((hm13_p 1 1 n11 (Or.inr (by decide))).mpr ((hm12_v 1 1 n11 (by decide)).mpr ((hm8_p 1 1 n11 (Or.inl (by decide))).mpr ((hm7_p 1 1 n11 (Or.inl (by decide))).mpr hm6_11)))), cn11, ?_⟩
        rw [vn11, vo11, vp1x4, vp1, vx4, vx2, vqx]; simp; ring
      · refine ⟨n21, (hm14_p 2 1 n21 (Or.inr (by decide))).mpr ((hm13_p 2 1 n21 (Or.inr (by decide))).mpr ((hm12_v 2 1 n21 (by decide)).mpr ((hm8_p 2 1 n21 (Or.inl (by decide))).mpr hm7_21))), cn21, ?_⟩
        rw [vn21, vo21, vp2x4, vp2, vp1, vx4, vx2, vqx]; simp; ring
      · refine ⟨n31, (hm14_p 3 1 n31 (Or.inr (by decide))).mpr ((hm13_p 3 1 n31 (Or.inr (by decide))).mpr ((hm12_v 3 1 n31 (by decide)).mpr hm8_31)), cn31, ?_⟩
        rw [vn31, vo31, vp3x4, vp3, vp2, vp1, vx4, vx2, vqx]; simp; ring
      · refine ⟨n02, (hm14_p 0 2 n02 (Or.inr (by decide))).mpr ((hm13_p 0 2 n02 (Or.inr (by decide))).mpr ((hm12_p 0 2 n02 (Or.inl (by decide))).mpr ((hm11_p 0 2 n02 (Or.inl (by decide))).mpr ((hm10_p 0 2 n02 (Or.inl (by decide))).mpr hm9_02)))), cn02, ?_⟩
        rw [vn02, vo02, vp0x8, vx8, vx4, vx2, vqx]
        change baseV 0 2 + (∑ j ∈ Finset.range i.val, maskTerm x eqv (absF k4) j 0 2) +
            absF p0 * (((x ⟨i.val, hilt⟩ ^ 2) ^ 2) ^ 2) =
          baseV 0 2 + (∑ j ∈ Finset.range i.val, maskTerm x eqv (absF k4) j 0 2) +
            if 4 * 2 + 0 < 14 then absF p0 * x ⟨i.val, hilt⟩ ^ (4 * 2 + 0) else 0
        rw [ite_eq_left (by decide)]; ring
      · refine ⟨n12, (hm14_p 1 2 n12 (Or.inr (by decide))).mpr ((hm13_p 1 2 n12 (Or.inr (by decide))).mpr ((hm12_p 1 2 n12 (Or.inl (by decide))).mpr ((hm11_p 1 2 n12 (Or.inl (by decide))).mpr hm10_12))), cn12, ?_⟩
        rw [vn12, vo12, vp1x8, vp1, vx8, vx4, vx2, vqx]; simp; ring
      · refine ⟨n22, (hm14_p 2 2 n22 (Or.inr (by decide))).mpr ((hm13_p 2 2 n22 (Or.inr (by decide))).mpr ((hm12_p 2 2 n22 (Or.inl (by decide))).mpr hm11_22)), cn22, ?_⟩
        rw [vn22, vo22, vp2x8, vp2, vp1, vx8, vx4, vx2, vqx]; simp; ring
      · refine ⟨n32, (hm14_p 3 2 n32 (Or.inr (by decide))).mpr ((hm13_p 3 2 n32 (Or.inr (by decide))).mpr hm12_32), cn32, ?_⟩
        rw [vn32, vo32, vp3x8, vp3, vp2, vp1, vx8, vx4, vx2, vqx]; simp; ring
      · refine ⟨n03, (hm14_p 0 3 n03 (Or.inl (by decide))).mpr hm13_03, cn03, ?_⟩
        rw [vn03, vo03, vp0x12, vx12, vx8, vx4, vx2, vqx]
        change baseV 0 3 + (∑ j ∈ Finset.range i.val, maskTerm x eqv (absF k4) j 0 3) +
            absF p0 * (((x ⟨i.val, hilt⟩ ^ 2) ^ 2) * (((x ⟨i.val, hilt⟩ ^ 2) ^ 2) ^ 2)) =
          baseV 0 3 + (∑ j ∈ Finset.range i.val, maskTerm x eqv (absF k4) j 0 3) +
            if 4 * 3 + 0 < 14 then absF p0 * x ⟨i.val, hilt⟩ ^ (4 * 3 + 0) else 0
        rw [ite_eq_left (by decide)]; ring
      · refine ⟨n13, hm14_13, cn13, ?_⟩
        rw [vn13, vo13, vp1x12, vp1, vx12, vx8, vx4, vx2, vqx]; simp; ring
      · obtain ⟨o23, ho23, co23, vo23⟩ := hinv 2 3
        refine ⟨o23, (hm14_p 2 3 o23 (Or.inl (by decide))).mpr ((hm13_p 2 3 o23 (Or.inl (by decide))).mpr ((hm12_v 2 3 o23 (by decide)).mpr ((hm8_v 2 3 o23 (by decide)).mpr ((hm4_v 2 3 o23 (by decide)).mpr ho23)))), co23, ?_⟩
        rw [vo23]; simp
      · obtain ⟨o33, ho33, co33, vo33⟩ := hinv 3 3
        refine ⟨o33, (hm14_p 3 3 o33 (Or.inl (by decide))).mpr ((hm13_p 3 3 o33 (Or.inl (by decide))).mpr ((hm12_v 3 3 o33 (by decide)).mpr ((hm8_v 3 3 o33 (by decide)).mpr ((hm4_v 3 3 o33 (by decide)).mpr ho33)))), co33, ?_⟩
        rw [vo33]; simp
    obtain ⟨out, eout, hout⟩ := ih (Usize.wrapping_add i 1#usize) m14 (by omega) hinv'
    refine ⟨out, ?_, hout⟩
    have hslot_step : (if i < 8#usize then
        Result.ok (Usize.wrapping_add 4#usize (Usize.wrapping_mul 2#usize i))
      else
        Result.ok (Usize.wrapping_add 44#usize (Usize.wrapping_mul 2#usize i))) = Result.ok slot := by
      dsimp only [slot]; split_ifs <;> rfl
    have hbody : f5w24_weights.accum_inactive_and_mask_f_loop.body point eq k4 mat i =
        Result.ok (ControlFlow.cont (m14, Usize.wrapping_add i 1#usize)) := by
      simp only [f5w24_weights.accum_inactive_and_mask_f_loop.body, show i < 10#usize from hilt,
        ↓reduceIte, array_index_of_getElem? point i hqx, ex2, ex4, ex8, ex12, bind_ok, bind_lift,
        hslot_step, array_index_of_getElem? eq slot hqeq0,
        array_index_of_getElem? eq (Usize.wrapping_add slot 1#usize) (by rw [hslot1_val]; exact hqeq1),
        ex14, et1, et2, ep0, ep1, ep2, ep3]
      dsimp only [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14] at *
      simp only [hr1, hv1, ea1, hm1, hu1, hr2, hv2, ea2, hm2, hu2, hr3, hv3, ea3, hm3, hu3,
        hr4, hv4, ea4, hm4, hu4, hr5, hv5, ea5, hm5, hu5, hr6, hv6, ea6, hm6, hu6,
        hr7, hv7, ea7, hm7, hu7, hr8, hv8, ea8, hm8, hu8, hr9, hv9, ea9, hm9, hu9,
        hr10, hv10, ea10, hm10, hu10, hr11, hv11, ea11, hm11, hu11, hr12, hv12, ea12, hm12, hu12,
        hr13, hv13, ea13, hm13, hu13, hr14, hv14, ea14, hm14, hu14,
        ep0x4, ep1x4, ep2x4, ep3x4, ep0x8, ep1x8, ep2x8, ep3x8, ep0x12, ep1x12,
        uncurry_pair, bind_lift, bind_ok]
    unfold f5w24_weights.accum_inactive_and_mask_f_loop
    rw [loop]
    simp only [hbody, bind_ok]
    exact eout

theorem inactive_group_sum (eqv : ℕ → F) (u v : Fin 4) :
    (∑ t : Fin 64, if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then eqv t.val else 0) =
    ∑ g : Fin 14, if inactGroupHas g.val u v then
      (∑ t : Fin 64, if s2GroupNat t.val = g.val then eqv t.val else 0)
    else 0 := by
  have h1 : ∀ t : Fin 64,
      (if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then eqv t.val else 0) =
      ∑ g : Fin 14, if inactGroupHas g.val u v then
        (if s2GroupNat t.val = g.val then eqv t.val else 0)
      else 0 := by
    intro t
    let gt : Fin 14 := ⟨s2GroupNat t.val, s2_inactive_groups_lt t⟩
    rw [Finset.sum_eq_single gt]
    · simp only [gt, ↓reduceIte, s2_inactive_groups_exact t u v]
    · intro g _ hne
      have hne' : s2GroupNat t.val ≠ g.val := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ gt) hnot
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : inactGroupHas g.val u v = true
  · simp [hg]
  · simp [hg]

theorem accum_inactive_and_mask_f_refines (mat0 : Mat4) (point : Samples10)
    (eq : Array Quintic 64#usize) (k4 : Quintic)
    (hp : ∀ i < 10, ∃ q, point.val[i]? = some q ∧ CanonF q)
    (heq : ∀ t < 64, ∃ q, eq.val[t]? = some q ∧ CanonF q)
    (ck4 : CanonF k4) :
    let x : Fin 10 → F := fun i => absF (point.val[i.val]?.getD Quintic.ZERO)
    let eqv : ℕ → F := fun t => absF (eq.val[t]?.getD Quintic.ZERO)
    let pts : V2.ZK.Concrete.Points := ⟨x, 0, 0, 0, 0, 0, 0⟩
    ∃ out, f5w24_weights.accum_inactive_and_mask_f mat0 point eq k4 = Result.ok out ∧
      ∀ u v : Fin 4, ∃ q, Mat4Get out u.val v.val q ∧ CanonF q ∧
        absF q = ∑ t : Fin 64, eqv t.val *
          ((if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
           absF k4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val)) := by
  intro x eqv pts
  obtain ⟨groups, egr, hgr⟩ := inactive_groups_f_refines eq heq
  obtain ⟨g0, hg0, cg0, vg0⟩ := hgr 0 (by decide)
  obtain ⟨g1, hg1, cg1, vg1⟩ := hgr 1 (by decide)
  obtain ⟨g2, hg2, cg2, vg2⟩ := hgr 2 (by decide)
  obtain ⟨g3, hg3, cg3, vg3⟩ := hgr 3 (by decide)
  obtain ⟨g4, hg4, cg4, vg4⟩ := hgr 4 (by decide)
  obtain ⟨g5, hg5, cg5, vg5⟩ := hgr 5 (by decide)
  obtain ⟨g6, hg6, cg6, vg6⟩ := hgr 6 (by decide)
  obtain ⟨g7, hg7, cg7, vg7⟩ := hgr 7 (by decide)
  obtain ⟨g8, hg8, cg8, vg8⟩ := hgr 8 (by decide)
  obtain ⟨g9, hg9, cg9, vg9⟩ := hgr 9 (by decide)
  obtain ⟨g10, hg10, cg10, vg10⟩ := hgr 10 (by decide)
  obtain ⟨g11, hg11, cg11, vg11⟩ := hgr 11 (by decide)
  obtain ⟨g12, hg12, cg12, vg12⟩ := hgr 12 (by decide)
  obtain ⟨g13, hg13, cg13, vg13⟩ := hgr 13 (by decide)
  -- Group sums in exact order of PIN-3 `accum_inactive_and_mask_f`.
  obtain ⟨q2, eq2, cq2, vq2⟩ := f_add g0 g1 cg0 cg1
  obtain ⟨q4, eq4, cq4, vq4⟩ := f_add q2 g3 cq2 cg3
  obtain ⟨q6, eq6, cq6, vq6⟩ := f_add q4 g4 cq4 cg4
  obtain ⟨q8, eq8, cq8, vq8⟩ := f_add q6 g5 cq6 cg5
  obtain ⟨q10, eq10, cq10, vq10⟩ := f_add q8 g6 cq8 cg6
  obtain ⟨q12, eq12, cq12, vq12⟩ := f_add q10 g7 cq10 cg7
  obtain ⟨q14, eq14, cq14, vq14⟩ := f_add q12 g11 cq12 cg11
  obtain ⟨s0, es0, cs0, vs0⟩ := f_add q14 g13 cq14 cg13
  obtain ⟨q16, eq16, cq16, vq16⟩ := f_add g4 g5 cg4 cg5
  obtain ⟨q17, eq17, cq17, vq17⟩ := f_add q16 g6 cq16 cg6
  obtain ⟨s1, es1, cs1, vs1⟩ := f_add q17 g7 cq17 cg7
  obtain ⟨q18, eq18, cq18, vq18⟩ := f_add g1 g3 cg1 cg3
  obtain ⟨q19, eq19, cq19, vq19⟩ := f_add q18 g4 cq18 cg4
  obtain ⟨q20, eq20, cq20, vq20⟩ := f_add q19 g5 cq19 cg5
  obtain ⟨q21, eq21, cq21, vq21⟩ := f_add q20 g6 cq20 cg6
  obtain ⟨s2, es2, cs2, vs2⟩ := f_add q21 g7 cq21 cg7
  obtain ⟨q23, eq23, cq23, vq23⟩ := f_add g1 g2 cg1 cg2
  obtain ⟨q24, eq24, cq24, vq24⟩ := f_add q23 g4 cq23 cg4
  obtain ⟨q25, eq25, cq25, vq25⟩ := f_add q24 g5 cq24 cg5
  obtain ⟨q26, eq26, cq26, vq26⟩ := f_add q25 g6 cq25 cg6
  obtain ⟨q27, eq27, cq27, vq27⟩ := f_add q26 g7 cq26 cg7
  obtain ⟨s3, es3, cs3, vs3⟩ := f_add q27 g9 cq27 cg9
  obtain ⟨q29, eq29, cq29, vq29⟩ := f_add g0 g4 cg0 cg4
  obtain ⟨q30, eq30, cq30, vq30⟩ := f_add q29 g5 cq29 cg5
  obtain ⟨q31, eq31, cq31, vq31⟩ := f_add q30 g6 cq30 cg6
  obtain ⟨q32, eq32, cq32, vq32⟩ := f_add q31 g7 cq31 cg7
  obtain ⟨q34, eq34, cq34, vq34⟩ := f_add q32 g8 cq32 cg8
  obtain ⟨s4, es4, cs4, vs4⟩ := f_add q34 g12 cq34 cg12
  obtain ⟨s5, es5, cs5, vs5⟩ := f_add s1 g9 cs1 cg9
  obtain ⟨q40, eq40, cq40, vq40⟩ := f_add q23 g3 cq23 cg3
  obtain ⟨q41, eq41, cq41, vq41⟩ := f_add q40 g4 cq40 cg4
  obtain ⟨q42, eq42, cq42, vq42⟩ := f_add q41 g7 cq41 cg7
  obtain ⟨q43, eq43, cq43, vq43⟩ := f_add q42 g8 cq42 cg8
  obtain ⟨q44, eq44, cq44, vq44⟩ := f_add q43 g9 cq43 cg9
  obtain ⟨q46, eq46, cq46, vq46⟩ := f_add q44 g10 cq44 cg10
  obtain ⟨q47, eq47, cq47, vq47⟩ := f_add q46 g11 cq46 cg11
  obtain ⟨s6, es6, cs6, vs6⟩ := f_add q47 g13 cq47 cg13
  obtain ⟨q49, eq49, cq49, vq49⟩ := f_add q2 g2 cq2 cg2
  obtain ⟨q50, eq50, cq50, vq50⟩ := f_add q49 g6 cq49 cg6
  obtain ⟨q51, eq51, cq51, vq51⟩ := f_add q50 g7 cq50 cg7
  obtain ⟨q52, eq52, cq52, vq52⟩ := f_add q51 g8 cq51 cg8
  obtain ⟨q53, eq53, cq53, vq53⟩ := f_add q52 g9 cq52 cg9
  obtain ⟨q54, eq54, cq54, vq54⟩ := f_add q53 g10 cq53 cg10
  obtain ⟨q55, eq55, cq55, vq55⟩ := f_add q54 g12 cq54 cg12
  obtain ⟨s7, es7, cs7, vs7⟩ := f_add q55 g13 cq55 cg13
  -- Write the 16 entries into `mat0`.
  obtain ⟨_, b0, r0, im0, up0, g_00, p0⟩ := mat4_set_ok mat0 0#usize 0#usize s0 (by decide) (by decide)
  obtain ⟨_, b1, r1, im1, up1, g_10, p1⟩ := mat4_set_ok (b0 r0) 1#usize 0#usize s1 (by decide) (by decide)
  obtain ⟨_, b2, r2, im2, up2, g_20, p2⟩ := mat4_set_ok (b1 r1) 2#usize 0#usize s1 (by decide) (by decide)
  obtain ⟨_, b3, r3, im3, up3, g_30, p3⟩ := mat4_set_ok (b2 r2) 3#usize 0#usize s1 (by decide) (by decide)
  obtain ⟨_, b4, r4, im4, up4, g_01, p4⟩ := mat4_set_ok (b3 r3) 0#usize 1#usize s1 (by decide) (by decide)
  obtain ⟨_, b5, r5, im5, up5, g_11, p5⟩ := mat4_set_ok (b4 r4) 1#usize 1#usize s1 (by decide) (by decide)
  obtain ⟨_, b6, r6, im6, up6, g_21, p6⟩ := mat4_set_ok (b5 r5) 2#usize 1#usize s2 (by decide) (by decide)
  obtain ⟨_, b7, r7, im7, up7, g_31, p7⟩ := mat4_set_ok (b6 r6) 3#usize 1#usize s3 (by decide) (by decide)
  obtain ⟨_, b8, r8, im8, up8, g_02, p8⟩ := mat4_set_ok (b7 r7) 0#usize 2#usize s4 (by decide) (by decide)
  obtain ⟨_, b9, r9, im9, up9, g_12, p9⟩ := mat4_set_ok (b8 r8) 1#usize 2#usize s1 (by decide) (by decide)
  obtain ⟨_, b10, r10, im10, up10, g_22, p10⟩ := mat4_set_ok (b9 r9) 2#usize 2#usize s1 (by decide) (by decide)
  obtain ⟨_, b11, r11, im11, up11, g_32, p11⟩ := mat4_set_ok (b10 r10) 3#usize 2#usize s1 (by decide) (by decide)
  obtain ⟨_, b12, r12, im12, up12, g_03, p12⟩ := mat4_set_ok (b11 r11) 0#usize 3#usize s1 (by decide) (by decide)
  obtain ⟨_, b13, r13, im13, up13, g_13, p13⟩ := mat4_set_ok (b12 r12) 1#usize 3#usize s5 (by decide) (by decide)
  obtain ⟨_, b14, r14, im14, up14, g_23, p14⟩ := mat4_set_ok (b13 r13) 2#usize 3#usize s6 (by decide) (by decide)
  obtain ⟨_, b15, r15, im15, up15, g_33, p15⟩ := mat4_set_ok (b14 r14) 3#usize 3#usize s7 (by decide) (by decide)
  let m16 := b15 r15
  let baseV : Fin 4 → Fin 4 → F := fun u v =>
    ∑ t : Fin 64, if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then eqv t.val else 0
  let grpSum : ℕ → F := fun g => ∑ t : Fin 64, if s2GroupNat t.val = g then eqv t.val else 0
  have hsum14 : ∀ u v : Fin 4, baseV u v =
      (if inactGroupHas 0 u v then grpSum 0 else 0) +
      ((if inactGroupHas 1 u v then grpSum 1 else 0) +
      ((if inactGroupHas 2 u v then grpSum 2 else 0) +
      ((if inactGroupHas 3 u v then grpSum 3 else 0) +
      ((if inactGroupHas 4 u v then grpSum 4 else 0) +
      ((if inactGroupHas 5 u v then grpSum 5 else 0) +
      ((if inactGroupHas 6 u v then grpSum 6 else 0) +
      ((if inactGroupHas 7 u v then grpSum 7 else 0) +
      ((if inactGroupHas 8 u v then grpSum 8 else 0) +
      ((if inactGroupHas 9 u v then grpSum 9 else 0) +
      ((if inactGroupHas 10 u v then grpSum 10 else 0) +
      ((if inactGroupHas 11 u v then grpSum 11 else 0) +
      ((if inactGroupHas 12 u v then grpSum 12 else 0) +
      (if inactGroupHas 13 u v then grpSum 13 else 0))))))))))))) := by
    intro u v
    dsimp only [baseV]
    rw [inactive_group_sum eqv u v,
      Fin.sum_univ_eq_sum_range (fun n => if inactGroupHas n u v then grpSum n else 0) 14]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  have hm16 : ∀ u v : Fin 4, ∃ q, Mat4Get m16 u.val v.val q ∧ CanonF q ∧
      absF q = baseV u v + ∑ j ∈ Finset.range (0#usize).val, maskTerm x eqv (absF k4) j u v := by
    intro u v
    simp only [UScalar.ofNatCore_val_eq, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [hsum14 u v]
    have hstep : ∀ {mA mB : Mat4} {u0 v0 : Usize} {u1 v1 : ℕ} {q : Quintic},
        (∀ u' v' q', (u' ≠ u0.val ∨ v' ≠ v0.val) → (Mat4Get mA u' v' q' ↔ Mat4Get mB u' v' q')) →
        (u1 ≠ u0.val ∨ v1 ≠ v0.val) → Mat4Get mB u1 v1 q → Mat4Get mA u1 v1 q :=
      fun hp hne h => (hp _ _ _ hne).mpr h
    fin_cases v <;> fin_cases u
    · refine ⟨s0, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) <| hstep p7 (by decide) <| hstep p6 (by decide) <| hstep p5 (by decide) <| hstep p4 (by decide) <| hstep p3 (by decide) <| hstep p2 (by decide) <| hstep p1 (by decide) g_00, cs0, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs0, vq14, vq12, vq10, vq8, vq6, vq4, vq2, vg0, vg1, vg3, vg4, vg5, vg6, vg7, vg11, vg13]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) <| hstep p7 (by decide) <| hstep p6 (by decide) <| hstep p5 (by decide) <| hstep p4 (by decide) <| hstep p3 (by decide) <| hstep p2 (by decide) g_10, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) <| hstep p7 (by decide) <| hstep p6 (by decide) <| hstep p5 (by decide) <| hstep p4 (by decide) <| hstep p3 (by decide) g_20, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) <| hstep p7 (by decide) <| hstep p6 (by decide) <| hstep p5 (by decide) <| hstep p4 (by decide) g_30, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) <| hstep p7 (by decide) <| hstep p6 (by decide) <| hstep p5 (by decide) g_01, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) <| hstep p7 (by decide) <| hstep p6 (by decide) g_11, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s2, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) <| hstep p7 (by decide) g_21, cs2, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs2, vq21, vq20, vq19, vq18, vg1, vg3, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s3, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) <| hstep p8 (by decide) g_31, cs3, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs3, vq27, vq26, vq25, vq24, vq23, vg1, vg2, vg4, vg5, vg6, vg7, vg9]; simp only [grpSum]; ring
    · refine ⟨s4, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) <| hstep p9 (by decide) g_02, cs4, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs4, vq34, vq32, vq31, vq30, vq29, vg0, vg4, vg5, vg6, vg7, vg8, vg12]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) <| hstep p10 (by decide) g_12, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) <| hstep p11 (by decide) g_22, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) <| hstep p12 (by decide) g_32, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s1, hstep p15 (by decide) <| hstep p14 (by decide) <| hstep p13 (by decide) g_03, cs1, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs1, vq17, vq16, vg4, vg5, vg6, vg7]; simp only [grpSum]; ring
    · refine ⟨s5, hstep p15 (by decide) <| hstep p14 (by decide) g_13, cs5, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs5, vs1, vq17, vq16, vg4, vg5, vg6, vg7, vg9]; simp only [grpSum]; ring
    · refine ⟨s6, hstep p15 (by decide) g_23, cs6, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs6, vq47, vq46, vq44, vq43, vq42, vq41, vq40, vq23, vg1, vg2, vg3, vg4, vg7, vg8, vg9, vg10, vg11, vg13]; simp only [grpSum]; ring
    · refine ⟨s7, g_33, cs7, ?_⟩
      simp only [inactGroupHas, Fin.val_zero, Fin.val_succ, ↓reduceIte, beq_iff_eq, Bool.or_eq_true,
        Nat.reduceEqDiff, or_false, or_true, add_zero, zero_add]
      rw [vs7, vq55, vq54, vq53, vq52, vq51, vq50, vq49, vq2, vg0, vg1, vg2, vg6, vg7, vg8, vg9, vg10, vg12, vg13]; simp only [grpSum]; ring
  obtain ⟨out, eout, hout⟩ := accum_mask_loop_refines point eq k4 hp heq ck4 baseV 10 0#usize m16 rfl hm16
  refine ⟨out, ?_, fun u v => ?_⟩
  · unfold f5w24_weights.accum_inactive_and_mask_f
    simp only [egr, array_index_of_getElem? groups 0#usize hg0,
      array_index_of_getElem? groups 1#usize hg1, array_index_of_getElem? groups 2#usize hg2,
      array_index_of_getElem? groups 3#usize hg3, array_index_of_getElem? groups 4#usize hg4,
      array_index_of_getElem? groups 5#usize hg5, array_index_of_getElem? groups 6#usize hg6,
      array_index_of_getElem? groups 7#usize hg7, array_index_of_getElem? groups 8#usize hg8,
      array_index_of_getElem? groups 9#usize hg9, array_index_of_getElem? groups 10#usize hg10,
      array_index_of_getElem? groups 11#usize hg11, array_index_of_getElem? groups 12#usize hg12,
      array_index_of_getElem? groups 13#usize hg13,
      eq2, eq4, eq6, eq8, eq10, eq12, eq14, es0, eq16, eq17, es1, eq18, eq19, eq20, eq21, es2,
      eq23, eq24, eq25, eq26, eq27, es3, eq29, eq30, eq31, eq32, eq34, es4, es5,
      eq40, eq41, eq42, eq43, eq44, eq46, eq47, es6, eq49, eq50, eq51, eq52, eq53, eq54, eq55, es7,
      bind_ok]
    simp only [im0, up0, im1, up1, im2, up2, im3, up3, im4, up4, im5, up5,
      im6, up6, im7, up7, im8, up8, im9, up9, im10, up10, im11, up11, im12, up12, im13, up13,
      im14, up14, im15, up15, uncurry_pair, bind_ok]
    exact eout
  · obtain ⟨q, hq, cq, vq⟩ := hout u v
    refine ⟨q, hq, cq, ?_⟩
    rw [vq, ← Fin.sum_univ_eq_sum_range]
    have hmask : (∑ j : Fin 10, maskTerm x eqv (absF k4) j.val u v) =
        absF k4 * ∑ t : Fin 64, eqv t.val * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) := by
      rw [mask_entry_sum x eqv u v, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [maskTerm, dif_pos i.isLt]
      split_ifs <;> ring
    rw [hmask, Finset.mul_sum]
    change (∑ t : Fin 64, if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then eqv t.val else 0) +
      (∑ t : Fin 64, absF k4 * (eqv t.val * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val))) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> ring

#print axioms powers_g_refines
#print axioms double_x_f_refines
#print axioms xor12_point_f_refines
#print axioms successor_point_f_refines
#print axioms point_weights_new_refines
#print axioms inactive_groups_f_refines
#print axioms accum_inactive_and_mask_f_refines
end
end V2.Refine.OnlineProof
