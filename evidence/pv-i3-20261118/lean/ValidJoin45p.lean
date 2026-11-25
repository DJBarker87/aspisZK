import ValidJoin45a

noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

/-- Actual generated COPY_LINKS[24], with the low append-bit weight. -/
def indexProbeLink45 : R0P.CopyLink :=
  ⟨1124073496, 3, 0, ⟨539, 0, 1⟩, ⟨556, 0, 1⟩⟩

theorem index_probe_mem45 : indexProbeLink45 ∈ R0P.copyLinks := by
  have h : R0P.copyLinksAfterPositivity[6]? = some indexProbeLink45 := rfl
  unfold R0P.copyLinks
  exact List.mem_append.mpr (Or.inr (List.mem_of_getElem? h))

/-- Fieldwise weight readback cannot ignore the input's append index:
this actual link has weights one and zero at indices zero and one. -/
theorem index_probe_weights45 {F : Type} [Field F] :
    R0P.copyLinkWeight (K := F) indexProbeLink45 0 .privateTransfer = 1 ∧
    R0P.copyLinkWeight (K := F) indexProbeLink45 1 .privateTransfer = 0 := by
  constructor <;> norm_num [R0P.copyLinkWeight, indexProbeLink45]

/-- The same generated link precludes a universal index-independent weight
readback over every field; this is a sub-obligation counterexample, not a
compiled-input counterexample to all of ModelCopyJoin44. -/
theorem no_index_free_weight_readback45 {F : Type} [Field F] :
    ¬ ∀ index : Nat, R0P.copyLinkWeight (K := F) indexProbeLink45 index .privateTransfer =
      R0P.copyLinkWeight (K := F) indexProbeLink45 0 .privateTransfer := by
  intro h
  have he := h 1
  rw [(index_probe_weights45 (F := F)).1, (index_probe_weights45 (F := F)).2] at he
  exact zero_ne_one he

/-- No record description independent of `sp` can force this readback for
arbitrary `sp`. Two concrete candidate records differ only in asset_id.
This does not refute the readback for the actual returned semantic record. -/
theorem public_readback_not_universal45 (payment : Payment32) (compiled : I1.Compilation)
    (sp : DigestPublic) :
    ¬ ∀ candidate : DigestPublic,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        (publicOf32 payment compiled) = ok candidate := by
  intro h
  have h0 := h {sp with asset_id := aspis_core.field.M31.ZERO}
  have h1 := h {sp with asset_id := aspis_core.field.M31.ONE}
  have he := congrArg (fun p : DigestPublic => p.asset_id) (Result.ok_injective (h0.symm.trans h1))
  have hv := congrArg (fun v : aspis_core.field.M31 => v.val) he
  change aspis_core.field.M31.ZERO.val = aspis_core.field.M31.ONE.val at hv
  rw [I2.m31_zero_val27, I2.m31_one_val27] at hv
  exact Nat.zero_ne_one hv

#print axioms index_probe_mem45
#print axioms index_probe_weights45
#print axioms no_index_free_weight_readback45
#print axioms public_readback_not_universal45
end I3
