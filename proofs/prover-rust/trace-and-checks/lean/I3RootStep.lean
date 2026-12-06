import I3InterpolationCell
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def shiftedCoeff (b : Array aspis_core.field.M31 28#usize) (j : Nat) : M31Exact :=
  if j=0 then 0 else absM31 b[j-1]!

def rootCoeff (b : Array aspis_core.field.M31 28#usize) (root : aspis_core.field.M31)
    (j : Nat) : M31Exact := shiftedCoeff b j - absM31 b[j]! * absM31 root

theorem basis_cell_refines (platform : I1.PlatformWord64)
    (b : Array aspis_core.field.M31 28#usize) (k : Usize)
    (root z : aspis_core.field.M31) (hk : k.val < 28)
    (ha : ∀ x ∈ b.val, CanonM31 x) (hr : CanonM31 root)
    (success : host_sumcheck.basis_cell b k root = ok z) :
    CanonM31 z ∧ absM31 z = rootCoeff b root k.val := by
  by_cases hz : k=0#usize
  · subst k
    obtain ⟨hc,he⟩ := basis_cell_zero b root z ha hr success
    refine ⟨hc, ?_⟩
    simpa [rootCoeff, shiftedCoeff, Array.getElem!_Nat_eq] using he
  · have hp : 0<k.val := by
      by_contra h
      have he : k.val = (0#usize).val := by simp; omega
      exact hz (UScalar.eq_of_val_eq he)
    obtain ⟨hc,he⟩ := basis_cell_positive platform b k root z hp hk ha hr success
    refine ⟨hc, ?_⟩
    simpa [rootCoeff, shiftedCoeff, Nat.ne_of_gt hp] using he

theorem array_update_canonical {n : Usize} (b out : Array aspis_core.field.M31 n)
    (i : Usize) (z : aspis_core.field.M31)
    (hb : ∀ x ∈ b.val, CanonM31 x) (hz : CanonM31 z)
    (h : Array.update b i z = ok out) : ∀ x ∈ out.val, CanonM31 x := by
  rw [I2.update_return_eq_set b out i z h]
  simpa only [Array.set_val_eq] using I1.list_set_preserves CanonM31 b.val hb i.val z hz

/-- One descending native write; cells at higher addresses retain their values. -/
theorem multiply_root_step (platform : I1.PlatformWord64)
    (b out : Array aspis_core.field.M31 28#usize) (root : aspis_core.field.M31)
    (k next : Usize) (hk : 0 < k.val ∧ k.val ≤ 28)
    (hb : ∀ x ∈ b.val, CanonM31 x) (hr : CanonM31 root)
    (success : host_sumcheck.multiply_by_root_loop.body root b k = ok (.cont (out,next))) :
    next.val = k.val-1 ∧ (∀ x ∈ out.val, CanonM31 x) ∧
    absM31 out[next.val]! = rootCoeff b root next.val ∧
    (∀ j, next.val ≠ j → out[j]! = b[j]!) := by
  have hgt : k > 0#usize := by change 0 < k.val; exact hk.1
  unfold host_sumcheck.multiply_by_root_loop.body at success
  simp only [hgt, ↓reduceIte, lift, bind_ok] at success
  obtain ⟨z,hz,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b',hu,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have hv : (Usize.wrapping_sub k 1#usize).val = k.val-1 := by
    simpa using I2.wrap_sub_small platform k 1#usize (by simp; omega)
  obtain ⟨cz,ez⟩ := basis_cell_refines platform b _ root z (by rw [hv]; omega) hb hr hz
  refine ⟨hv, array_update_canonical b out _ z hb cz hu, ?_, ?_⟩
  · rw [I2.update_read_written b out _ z (by simpa only [Array.length, Array.property, show (28#usize).val = 28 from rfl] using (show (Usize.wrapping_sub k 1#usize).val < 28 by rw [hv]; omega)) hu]
    exact ez
  · intro j hj
    exact I2.update_read_frame b out _ z j hj hu

#print axioms basis_cell_refines
#print axioms array_update_canonical
#print axioms multiply_root_step
end I3
