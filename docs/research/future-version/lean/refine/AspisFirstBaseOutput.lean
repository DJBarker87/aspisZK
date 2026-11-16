import AspisFirstBaseOutputRow

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Internal lane prefix for the actual output loop. -/
theorem first_base_output_loop (acc : Array U64 416#usize) (raw : alloc.vec.Vec U64)
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize)) (lane : Usize)
    (hr : raw.val = acc.val) (hl : lane.val ≤ 26) (hlen : out.val.length = 26)
    (pre : ∀ a : Fin 26, ∀ b : Fin 4, a.val < lane.val → FirstBaseStored acc out a b) :
    ∃ result, aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0
      ⟨lane,26#usize⟩ raw out = Result.ok result ∧ result.val.length = 26 ∧
      ∀ a : Fin 26, ∀ b : Fin 4, FirstBaseStored acc result a b := by
  generalize he : 26-lane.val = n
  induction n generalizing lane out with
  | zero =>
    have el : lane.val = 26 := by omega
    refine ⟨out,?_,hlen,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0.body,
        usize_range_next_ge lane 26#usize (by change 26 ≤ lane.val; omega),bind_ok]
    · intro a b
      exact pre a b (by rw [el]; exact a.isLt)
  | succ n ih =>
    have hll : lane.val < 26 := by omega
    obtain ⟨mid,hrow,hmid,stored,others⟩ := first_base_output_row acc raw out lane hr hll hlen
    obtain ⟨next,en,ht⟩ := usize_range_next_lt lane 26#usize hll
    have hstep : aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0.body
        raw ⟨lane,26#usize⟩ out = Result.ok (.cont (⟨next,26#usize⟩,mid)) := by
      unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0.body
      simp! only [ht,bind_ok,hrow]
    have pre1 : ∀ a : Fin 26, ∀ b : Fin 4, a.val < next.val → FirstBaseStored acc mid a b := by
      intro a b ha
      by_cases h : a.val = lane.val
      · have ea : a = ⟨lane.val,hll⟩ := Fin.ext h
        subst a
        exact stored b
      · unfold FirstBaseStored
        rw [others a b h]
        exact pre a b (by omega)
    obtain ⟨result,ho,hlenr,storedr⟩ := ih mid next (by omega) hmid pre1 (by omega)
    refine ⟨result,?_,hlenr,storedr⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0 at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Complete output conversion for all 26 lanes and four coefficients.
Initial output values are arbitrary and no raw u64 precondition is needed. -/
theorem first_base_output_refines (acc : Array U64 416#usize) (raw : alloc.vec.Vec U64)
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (hr : raw.val = acc.val) (hlen : out.val.length = 26) :
    ∃ result, aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0
      ⟨0#usize,26#usize⟩ raw out = Result.ok result ∧ result.val.length = 26 ∧
      ∀ a : Fin 26, ∀ b : Fin 4, FirstBaseStored acc result a b := by
  exact first_base_output_loop acc raw out 0#usize hr (by decide) hlen
    (by intro a b ha; change a.val < 0 at ha; omega)

#print axioms first_base_output_loop
#print axioms first_base_output_refines
end AspisRefine
