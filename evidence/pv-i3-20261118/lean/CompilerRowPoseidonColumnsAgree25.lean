import CompilerRowPoseidonColumns25
import CompilerRowColumnsAgree24
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- Masking frame at the used Poseidon cells (local rows 0..12 of the 57 blocks, columns 0..15): the
masked semantic c1 equals the compiler's semantic c1 there, and its first sixteen columns have 1024 rows. -/
def MaskFramePoseidon25 (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (c : I1.Compilation) : Prop :=
  (∀ i, i < 16 → (noised.c1[i]!).val.length = 1024) ∧
  ∀ i r, I2.UsedPoseidonCell25 i r → (noised.c1[i]!).val[r]! = (c.semantic_c1.c1[i]!).val[r]!

/-- Per-execution antecedent for the Poseidon summand: the oracle's columns equal the lifted compiler bank
cells at the used Poseidon cells. Derived below from the masking frame. -/
def ColumnsAgreePoseidon25 (columns : QColumns) (c : I1.Compilation) : Prop :=
  ∀ i r, I2.UsedPoseidonCell25 i r →
    colCell23 columns i r = baseToQ (absM31 (I2.bankWord9 c i r))

open aspis_prover.state_only_hiding in
theorem mask_frame_poseidon25 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone c.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised)) :
    MaskFramePoseidon25 noised c := by
  obtain ⟨hsame, hrows⟩ := I2.apply_same24 platform noised_c1 noised material applied hap
  have hc1 := I2.clone_trace24 _ _ hcl
  refine ⟨fun i hi => (hsame.1 i).trans (hrows i hi), ?_⟩
  intro i r hu
  have hn : ¬ I2.Elig24 i r := by
    rintro ⟨ru, cu, hru, hcu, hfree⟩
    exact I2.poseidon_not_elig25 platform ru cu (by rw [hru]; exact hu.2.1) (by rw [hru]; exact hu.2.2) hfree
  rw [hsame.2 i r hn, hc1]

theorem columns_agree_poseidon25 (platform : I1.PlatformWord64) (c : I1.Compilation) (hst : I2.CompilationStorage c)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised, mask_only) = ok c1)
    (hl : ∀ i, i < 26 → (c1[i]!).val.length ≤ 1024)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok columns)
    (hframe : MaskFramePoseidon25 noised c) :
    ColumnsAgreePoseidon25 columns c := by
  intro i r hu
  obtain ⟨hi, hr1, hr2⟩ := hu
  obtain ⟨hlen, hfr⟩ := hframe
  have e1 := semantic_columns_lane23 c1 h1 g d columns hl hsem i (by omega)
  have e2 := c1_from_fn_lanes23 dg ci noised mask_only c1 hfrom i (by omega)
  have e3 := hfr i r ⟨hi, hr1, hr2⟩
  have e4 := I2.semantic_cell_eq_bank25 platform c hst i hi r (by omega)
  have hr : r < (noised.c1[i]!).val.length := by rw [hlen i hi]; omega
  have hh := map_lift_get23 (noised.c1[i]!).val r hr
  rw [qm31_inhabited_coherent] at hh
  unfold colCell23
  rw [e1, e2, hh, e3, e4]

end I3
