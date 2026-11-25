/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientAbsField
import ClientScalarNoWrap

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- The emitted prime has the value of the unchanged model characteristic. -/
theorem emitted_P_val : aspis_core.field.P.val = P := by
  unfold aspis_core.field.P
  decide

/-- S1 verifier:200: canonical input addition cannot wrap u32. -/
theorem m31_add_no_wrap (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  apply u32_add_no_wrap
  unfold CanonM31 at hx hy
  simp only [P] at *
  omega

/-- S1 verifier:224: adding P to a canonical input cannot wrap u32. -/
theorem m31_sub_add_no_wrap (x : aspis_core.field.M31) (hx : CanonM31 x) :
    (U32.wrapping_add x aspis_core.field.P).val = x.val + P := by
  rw [u32_add_no_wrap, emitted_P_val]
  unfold CanonM31 at hx
  rw [emitted_P_val]
  simp only [P] at *
  omega

/-- S1 verifier:225: canonical rhs cannot underflow the intermediate self+P. -/
theorem m31_sub_no_underflow (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val =
      x.val + P - y.val := by
  rw [u32_sub_no_wrap, m31_sub_add_no_wrap x hx]
  rw [m31_sub_add_no_wrap x hx]
  unfold CanonM31 at hy
  simp only [P] at *
  omega

/-- S1 verifier:202 and verifier:227: the local comparison discharges subtraction. -/
theorem m31_cond_sub_no_wrap (s : U32) (h : aspis_core.field.P ≤ s) :
    (U32.wrapping_sub s aspis_core.field.P).val = s.val - P := by
  rw [u32_sub_no_wrap s aspis_core.field.P h, emitted_P_val]

/-- One guarded subtract canonicalizes a u32 below 2P and preserves its residue.
This is a scalar helper, not a replacement definition of the emitted arithmetic. -/
theorem m31_cond_sub (s : U32) (hs : s.val < 2 * P) :
    let y := if s ≥ aspis_core.field.P then U32.wrapping_sub s aspis_core.field.P else s
    CanonM31 y ∧ absM31 y = (s.val : M31Exact) := by
  dsimp only
  split_ifs with h
  · have hv := m31_cond_sub_no_wrap s h
    have hg : P ≤ s.val := by
      change aspis_core.field.P.val ≤ s.val at h
      rwa [emitted_P_val] at h
    constructor
    · unfold CanonM31
      rw [hv]
      simp only [P] at *
      omega
    · unfold absM31
      rw [hv, Nat.cast_sub hg, ZMod.natCast_self, sub_zero]
  · constructor
    · unfold CanonM31
      have hg : ¬ P ≤ s.val := by
        change ¬ aspis_core.field.P.val ≤ s.val at h
        rwa [emitted_P_val] at h
      simp only [P] at *
      omega
    · rfl

/-- Pinned emitted M31.add succeeds canonically and refines model addition. -/
theorem m31_add_refines (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.add x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x + absM31 y := by
  have hv := m31_add_no_wrap x y hx hy
  have hb : (U32.wrapping_add x y).val < 2 * P := by
    rw [hv]
    unfold CanonM31 at hx hy
    simp only [P] at *
    omega
  have hc := m31_cond_sub (U32.wrapping_add x y) hb
  refine ⟨_, ?_, hc.1, ?_⟩
  · simp only [aspis_core.field.M31.add, bind_lift]
    split_ifs <;> rfl
  · rw [hc.2, hv, Nat.cast_add]
    rfl

/-- Pinned emitted M31.double refines doubling via the proved emitted add. -/
theorem m31_double_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ z, aspis_core.field.M31.double x = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x + absM31 x := by
  simpa only [aspis_core.field.M31.double] using m31_add_refines x x hx hx

/-- Pinned emitted M31.sub succeeds canonically and refines model subtraction. -/
theorem m31_sub_refines (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.sub x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x - absM31 y := by
  have hv := m31_sub_no_underflow x y hx hy
  have hg : y.val ≤ x.val + P := by unfold CanonM31 at hy; omega
  have hb : (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val < 2*P := by
    rw [hv]
    unfold CanonM31 at hx hy
    simp only [P] at *
    omega
  have hc := m31_cond_sub _ hb
  refine ⟨_, ?_, hc.1, ?_⟩
  · simp only [aspis_core.field.M31.sub, bind_lift]
    split_ifs <;> rfl
  · rw [hc.2, hv, Nat.cast_sub hg, Nat.cast_add, ZMod.natCast_self, add_zero]
    rfl

/-- S1 verifier:350: canonical self is below P, so negation cannot underflow. -/
theorem m31_neg_no_wrap (x : aspis_core.field.M31) (hx : CanonM31 x) :
    (U32.wrapping_sub aspis_core.field.P x).val = P - x.val := by
  rw [u32_sub_no_wrap, emitted_P_val]
  rw [emitted_P_val]
  exact Nat.le_of_lt hx

/-- Pinned emitted M31.neg succeeds canonically and refines model negation. -/
theorem m31_neg_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ z, aspis_core.field.M31.neg x = Result.ok z ∧
      CanonM31 z ∧ absM31 z = -absM31 x := by
  by_cases h : x = 0#u32
  · subst x
    refine ⟨0#u32, ?_, ?_, ?_⟩
    · simp only [aspis_core.field.M31.neg, eq_self, ite_true]
    · unfold CanonM31; decide
    · simp [absM31]
  · have hv := m31_neg_no_wrap x hx
    have hp : 0 < x.val := by
      have hn : x.val ≠ 0 := by
        intro he
        apply h
        apply UScalar.val_eq_imp
        exact he
      simp only [P] at *
      omega
    refine ⟨U32.wrapping_sub aspis_core.field.P x, ?_, ?_, ?_⟩
    · simp only [aspis_core.field.M31.neg, h, ite_false, bind_lift]
    · unfold CanonM31
      rw [hv]
      simp only [P] at *
      omega
    · unfold absM31
      rw [hv, Nat.cast_sub (Nat.le_of_lt hx), ZMod.natCast_self, zero_sub]

#print axioms emitted_P_val
#print axioms m31_add_no_wrap
#print axioms m31_sub_add_no_wrap
#print axioms m31_sub_no_underflow
#print axioms m31_cond_sub_no_wrap
#print axioms m31_cond_sub
#print axioms m31_add_refines
#print axioms m31_double_refines
#print axioms m31_sub_refines
#print axioms m31_neg_no_wrap
#print axioms m31_neg_refines
end PVQM31
