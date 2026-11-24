import AspisRRKS42Gate

set_option autoImplicit false
namespace AspisRR.RoundKS43
open Aeneas Aeneas.Std AspisX1

theorem gate_exposes_loop (indices : Slice U32)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged indices = .ok true) :
    ∃ first, Slice.index_usize indices 0#usize = .ok first ∧
      aspis_r1_cost_probe.multiproof.well_formed_merged_loop indices
        (first.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val) 1#usize = .ok true := by
  unfold aspis_r1_cost_probe.multiproof.well_formed_merged at h
  by_cases he : indices.val = []
  · simp [core.slice.Slice.is_empty, he, lift] at h
  · simp [core.slice.Slice.is_empty, he, lift] at h
    by_cases hm : aspis_r1_cost_probe.multiproof.MAX_MERGED.val < indices.val.length
    · simp [hm] at h
    · simp only [if_neg hm] at h
      cases hf : Slice.index_usize indices 0#usize with
      | vis e k => simp [he, hf] at h
      | div => simp [he, hf] at h
      | ret first =>
        refine ⟨first, rfl, ?_⟩
        simpa [he, hf, lift] using h

#print axioms gate_exposes_loop
end AspisRR.RoundKS43
