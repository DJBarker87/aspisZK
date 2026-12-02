import CompilerRowMaskFrame24
import CompilerRowPartialZero23S7
import ForestRelFreeS7Core
import PartialWriterValueS7Core
import PartialCellLawsS7

/-! Column agreement at the 30 partial cells: the oracle columns equal the compiler bank there because
the masking leaves them alone (they are not mask-eligible: `is_partial_bit_cell` marks them used).
Mirrors `free_not_used24` / `mask_frame24` / `columns_agree23` of the older used-value cells. -/
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open PartialWriterValueS7Core
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem free_not_used_partial (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (r c : Usize) (b : Nat) (hb : b < 30) (hr : r.val = (cellOf b).1) (hc : c.val = (cellOf b).2)
    (h : pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 r c = ok true) : False := by
  have law := is_partial_bit_cell_true anyR pairEq
  have hr912 : 912 ≤ r.val := by rw [hr]; unfold cellOf; split_ifs <;> omega
  have h' := ForestRelFreeS7Core.old_of_new r c h
  unfold ForestRelFreeS7Core.oldBody at h'
  obtain ⟨pb,hpb,h'⟩ := I1.bind_returns _ _ _ h'
  have hp0 := forest_poseidon_row_false24 platform r hr912 pb hpb
  subst hp0
  simp only [Bool.false_eq_true, ite_false] at h'
  obtain ⟨b1,hb1,h'⟩ := I1.bind_returns _ _ _ h'
  unfold pair_forest_hiding.forest_aux_cell_is_used at hb1
  obtain ⟨i,hi,hb1⟩ := I1.bind_returns _ _ _ hb1
  obtain ⟨z1,hz1,vz1⟩ := forest_value_row_start24
  rw [hz1] at hi
  have hiz := Result.ok_injective hi
  subst hiz
  have z1eq : z1 = 1008#usize := UScalar.eq_of_val_eq (by rw [vz1]; rfl)
  subst z1eq
  obtain ⟨pbc,hpbc,hb1⟩ := I1.bind_returns _ _ _ hb1
  obtain ⟨bit,hbit⟩ : ∃ bit : Usize, bit.val = b := ⟨UScalar.ofNatCore b (by scalar_tac), by simp⟩
  obtain ⟨row',col',hcell⟩ : ∃ row' col' : Usize, fee_conservation.partial_bit_cell 1008#usize bit = ok (row',col') := by
    unfold fee_conservation.partial_bit_cell
    split_ifs <;> simp [lift] <;> exact ⟨_, _, rfl⟩
  have ce := cell_exact platform bit row' col' (by omega) hcell
  rw [hbit] at ce
  have hrr : row' = r := UScalar.eq_of_val_eq (by have := congrArg Prod.fst ce; simp at this; omega)
  have hcc : col' = c := UScalar.eq_of_val_eq (by have := congrArg Prod.snd ce; simp at this; omega)
  subst hrr hcc
  have := law _ _ _ bit (by omega) hcell
  rw [this] at hpbc
  have e := Result.ok_injective hpbc
  subst e
  simp only [ite_true] at hb1
  have e2 := Result.ok_injective hb1
  subst e2
  simp at h'

#print axioms free_not_used_partial
end I2

namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_prover.state_only_hiding
open I2.PartialWriterValueS7Core

/-- The masking frame at the 30 partial cells. -/
def MaskFramePartial (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (c : I1.Compilation) : Prop :=
  ∀ b, b < 30 → (noised.c1[(cellOf b).2]!).val[(cellOf b).1]! =
    (c.semantic_c1.c1[(cellOf b).2]!).val[(cellOf b).1]!

theorem mask_frame_partial (platform : I1.PlatformWord64)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (c : I1.Compilation)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone c.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised)) :
    MaskFramePartial noised c := by
  obtain ⟨hsame, hrows⟩ := I2.apply_same24 platform noised_c1 noised material applied hap
  have hc1 := I2.clone_trace24 _ _ hcl
  intro b hb
  have hn : ¬ I2.Elig24 (cellOf b).2 (cellOf b).1 := by
    rintro ⟨ru, cu, hru, hcu, hfree⟩
    exact I2.free_not_used_partial platform anyR pairEq ru cu b hb hru hcu hfree
  rw [hsame.2 _ _ hn, hc1]

theorem columns_agree_partial (platform : I1.PlatformWord64) (c : I1.Compilation) (hst : I2.CompilationStorage c)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised,mask_only)=ok c1)
    (hl : ∀ i, i<26 → (c1[i]!).val.length ≤ 1024)
    (hsem : host_semantic.semantic_columns c1 h1 g d=ok columns)
    (hframe : MaskFrame23 noised c) (hfp : MaskFramePartial noised c) :
    ColumnsAgreePartial23 columns c := by
  intro b hb
  have hcell : 1014 ≤ (cellOf b).1 ∧ (cellOf b).1 < 1024 ∧ (cellOf b).2 < 16 := by
    unfold cellOf; split_ifs <;> omega
  obtain ⟨hlen,_⟩ := hframe
  have e1 := semantic_columns_lane23 c1 h1 g d columns hl hsem (cellOf b).2 (by omega)
  have e2 := c1_from_fn_lanes23 dg ci noised mask_only c1 hfrom (cellOf b).2 (by omega)
  have e3 := hfp b hb
  have e4 := I2.semantic_cell_eq_bank23 platform c hst (cellOf b).2 hcell.2.2 (cellOf b).1 (by omega) hcell.2.1
  have hr : (cellOf b).1 < (noised.c1[(cellOf b).2]!).val.length := by
    rw [hlen _ hcell.2.2]; exact hcell.2.1
  have hh := map_lift_get23 (noised.c1[(cellOf b).2]!).val (cellOf b).1 hr
  rw [qm31_inhabited_coherent] at hh
  unfold colCell23 I2.partialBitWord
  rw [e1,e2,hh,e3,e4]

#print axioms mask_frame_partial
#print axioms columns_agree_partial
end I3
end
