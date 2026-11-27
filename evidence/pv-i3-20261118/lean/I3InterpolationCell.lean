import I2Successful12
import ClientM31MulRefine

namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Native interpolation cell at its constant coefficient. -/
theorem basis_cell_zero (basis : Array aspis_core.field.M31 28#usize)
    (root z : aspis_core.field.M31)
    (ha : ∀ x ∈ basis.val, CanonM31 x) (hr : CanonM31 root)
    (success : host_sumcheck.basis_cell basis 0#usize root = ok z) :
    CanonM31 z ∧ absM31 z = -(absM31 basis.val[0]! * absM31 root) := by
  unfold host_sumcheck.basis_cell at success
  simp only [↓reduceIte, bind_ok] at success
  obtain ⟨a, haRead, success⟩ := I1.bind_returns _ _ _ success
  have haValue : a = basis.val[0]! := by
    simpa only [Array.getElem!_Nat_eq, show (0#usize).val = 0 from rfl] using I2.index_read basis 0#usize a haRead
  have hac := I1.array_index_preserves CanonM31 basis ha 0#usize a haRead
  obtain ⟨m, hm, hmc, hme⟩ := m31_mul_refines a root hac hr
  rw [hm, bind_ok] at success
  obtain ⟨v, hv, hvc, hve⟩ := m31_sub_refines _ m m31_zero_canon hmc
  rw [hv] at success
  have he := Result.ok_injective success
  subst z
  refine ⟨hvc, ?_⟩
  rw [hve, absM31_zero, hme, haValue, zero_sub]

#print axioms basis_cell_zero

/-- Every native coefficient cell implements multiplication by X-root. -/
theorem basis_cell_positive (platform : I1.PlatformWord64)
    (basis : Array aspis_core.field.M31 28#usize) (k : Usize)
    (root z : aspis_core.field.M31) (hk : 0 < k.val) (hb : k.val < 28)
    (ha : ∀ x ∈ basis.val, CanonM31 x) (hr : CanonM31 root)
    (success : host_sumcheck.basis_cell basis k root = ok z) :
    CanonM31 z ∧ absM31 z = absM31 basis[k.val-1]! -
      absM31 basis[k.val]! * absM31 root := by
  have hkn : k ≠ 0#usize := by intro he; subst k; simp at hk
  have hsub := I2.wrap_sub_small platform k 1#usize (by simp; omega)
  unfold host_sumcheck.basis_cell at success
  simp only [ite_eq_right hkn, lift, bind_ok] at success
  obtain ⟨a, haRead, success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b, hbRead, success⟩ := I1.bind_returns _ _ _ success
  have hac := I1.array_index_preserves CanonM31 basis ha _ a haRead
  have hbc := I1.array_index_preserves CanonM31 basis ha _ b hbRead
  obtain ⟨m, hm, hmc, hme⟩ := m31_mul_refines b root hbc hr
  rw [hm, bind_ok] at success
  obtain ⟨v, hv, hvc, hve⟩ := m31_sub_refines a m hac hmc
  rw [hv] at success
  cases Result.ok_injective success
  refine ⟨hvc, ?_⟩
  rw [hve, hme, I2.index_read basis _ a haRead, I2.index_read basis _ b hbRead]
  simpa only [hsub, show (1#usize).val = 1 from rfl]

#print axioms basis_cell_positive
end I3
