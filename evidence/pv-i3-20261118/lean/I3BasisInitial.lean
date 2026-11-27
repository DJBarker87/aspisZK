import I3BasisLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem initial_basis_reads (b : Array aspis_core.field.M31 28#usize)
    (success : Array.update (Array.repeat 28#usize aspis_core.field.M31.ZERO)
      0#usize aspis_core.field.M31.ONE = ok b) (j : Nat) (hj : j<28) :
    absM31 b[j]! = if j=0 then 1 else 0 := by
  have hr := I2.update_read_if12 _ b 0#usize aspis_core.field.M31.ONE j
    (by simp only [Array.length,Array.property,show (28#usize).val=28 from rfl]; exact hj) success
  rw [hr]
  by_cases hz : j=0
  · subst j
    simp only [show (0#usize).val=0 from rfl,↓reduceIte,absM31_one]
  · have hn : (0#usize).val ≠ j := by change 0≠j; omega
    rw [ite_eq_right hn]
    have he : (Array.repeat 28#usize aspis_core.field.M31.ZERO)[j]! = aspis_core.field.M31.ZERO := by
      simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (28#usize).val=28 from rfl,List.getElem!_replicate,hj,↓reduceIte]
    rw [he,absM31_zero,ite_eq_right hz]

theorem initial_basis (b : Array aspis_core.field.M31 28#usize)
    (success : Array.update (Array.repeat 28#usize aspis_core.field.M31.ZERO)
      0#usize aspis_core.field.M31.ONE = ok b) :
    (∀ x ∈ b.val, CanonM31 x) ∧ mpoly b=1 := by
  refine ⟨array_update_canonical _ b _ _
    (I1.array_repeat_preserves CanonM31 28#usize _ m31_zero_canon) m31_one_canon success,?_⟩
  ext j
  by_cases hj : j<28
  · rw [mpoly_coeff_lt b j hj,initial_basis_reads b success j hj]
    simp only [Polynomial.coeff_one]
  · rw [mpoly_coeff_ge b j (by omega)]
    have hn : j≠0 := by omega
    simp only [Polynomial.coeff_one,ite_eq_right hn]

theorem lagrange_basis_refines (platform : I1.PlatformWord64)
    (i : Usize) (b out : Array aspis_core.field.M31 28#usize)
    (den : aspis_core.field.M31) (hi : i.val<28)
    (hb : Array.update (Array.repeat 28#usize aspis_core.field.M31.ZERO)
      0#usize aspis_core.field.M31.ONE = ok b)
    (success : host_sumcheck.lagrange_basis b i = ok (den,out)) :
    (∀ x ∈ out.val, CanonM31 x) ∧ CanonM31 den ∧
      mpoly out=rootStage i.val 28 ∧ absM31 den=denomStage i.val 28 ∧ absM31 den≠0 := by
  obtain ⟨hc,hp⟩ := initial_basis b hb
  obtain ⟨co,cd,po,pd⟩ := lagrange_loop_refines platform i 0#usize 0#usize b out _ den hi
    ⟨hc,m31_one_canon,by simp,by rfl,by simpa only [show (0#usize).val=0 from rfl,rootStage] using hp,by exact absM31_one⟩ success
  exact ⟨co,cd,po,pd,by rw [pd]; exact denomStage_nonzero ⟨i.val,hi⟩ 28 (by omega)⟩

#print axioms initial_basis_reads
#print axioms initial_basis
#print axioms lagrange_basis_refines
end I3
