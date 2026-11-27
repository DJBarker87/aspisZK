import AspisRRKS30Dispatch

/-! The emitted verifier's initial count gate. -/
set_option autoImplicit false
namespace AspisRR.RoundKS41
open Aeneas Aeneas.Std AspisX1

theorem zero_count {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (slot : Slice U8) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val 0#usize slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed, idx, val) := by
  simp [aspis_r1_cost_probe.multiproof.verify_counting_merged]

theorem excessive_count {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8)
    (nonzero : n ≠ 0#usize)
    (excessive : n > aspis_r1_cost_probe.multiproof.MAX_MERGED) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val n slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Malformed, idx, val) := by
  simp [aspis_r1_cost_probe.multiproof.verify_counting_merged, nonzero, excessive]

theorem done_count_bounds {H : Type} (d : aspis_core.digest.Digest32 H) (hash : H)
    (root : Array U8 32#usize) (idx : Array U32 22#usize)
    (val : Array (Array U8 32#usize) 22#usize) (n : Usize) (slot : Slice U8)
    (b : Bool) (offset : Usize) (idx' : Array U32 22#usize)
    (val' : Array (Array U8 32#usize) 22#usize)
    (done : aspis_r1_cost_probe.multiproof.verify_counting_merged d hash root idx val n slot =
      .ok (aspis_r1_cost_probe.multiproof.Counted.Done b offset, idx', val')) :
    n ≠ 0#usize ∧ n ≤ aspis_r1_cost_probe.multiproof.MAX_MERGED := by
  have nz : n ≠ 0#usize := by
    intro eq
    subst n
    rw [zero_count] at done
    cases (Result.ok_injective done)
  refine ⟨nz, ?_⟩
  by_contra h
  have gt : n > aspis_r1_cost_probe.multiproof.MAX_MERGED := by exact lt_of_not_ge h
  rw [excessive_count d hash root idx val n slot nz gt] at done
  cases (Result.ok_injective done)

#print axioms done_count_bounds
#print axioms zero_count
#print axioms excessive_count
end AspisRR.RoundKS41
