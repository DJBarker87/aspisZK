import AspisFirstBaseRead
import AspisFirstBaseSigned

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstBaseLaneWord (q : Array U8 480#usize) (lane : Fin 26) (slot : Fin 4) : U64 :=
  firstBaseWord64 q (120*slot.val+4*lane.val)
def firstBaseLaneSigned (q : Array U8 480#usize) (lane : Fin 26) : Array U64 4#usize :=
  firstBaseSigned (firstBaseLaneWord q lane 0) (firstBaseLaneWord q lane 1)
    (firstBaseLaneWord q lane 2) (firstBaseLaneWord q lane 3)

/-- The actual same-four-byte decoder successes supplied by the scan. -/
def FirstBaseScan (q : Array U8 480#usize) : Prop :=
  ∀ lane : Fin 26, ∀ slot : Fin 4, ∃ x, aspis_core.field.M31.from_le_bytes
    (firstBaseBytes4 q (120*slot.val+4*lane.val)) = Result.ok (some x)

theorem first_base_scan_bound (q : Array U8 480#usize) (scan : FirstBaseScan q)
    (lane : Fin 26) (slot : Fin 4) : (firstBaseLaneWord q lane slot).val < P := by
  obtain ⟨x,hx⟩ := scan lane slot
  unfold firstBaseLaneWord
  rw [first_base_word64_value]
  exact first_base_word_canonical q _ x hx

/-- All four source word reads, with their exact unsigned addresses. -/
theorem first_base_lane_reads (q : Array U8 480#usize) (lane : Usize) (hl : lane.val < 26) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
      q (Usize.wrapping_mul 4#usize lane) = Result.ok (firstBaseLaneWord q ⟨lane.val,hl⟩ 0) ∧
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
      q (Usize.wrapping_add 120#usize (Usize.wrapping_mul 4#usize lane)) = Result.ok (firstBaseLaneWord q ⟨lane.val,hl⟩ 1) ∧
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
      q (Usize.wrapping_add 240#usize (Usize.wrapping_mul 4#usize lane)) = Result.ok (firstBaseLaneWord q ⟨lane.val,hl⟩ 2) ∧
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call
      q (Usize.wrapping_add 360#usize (Usize.wrapping_mul 4#usize lane)) = Result.ok (firstBaseLaneWord q ⟨lane.val,hl⟩ 3) := by
  have hm : (Usize.wrapping_mul 4#usize lane).val = 4*lane.val := by
    apply geometry_small_mul
    change 4*lane.val < 4294967296
    omega
  have ha (s : Usize) (hs : s.val ≤ 360) :
      (Usize.wrapping_add s (Usize.wrapping_mul 4#usize lane)).val = s.val+4*lane.val := by
    rw [geometry_small_add,hm]
    rw [hm]; omega
  refine ⟨?_,?_,?_,?_⟩
  · simpa [firstBaseLaneWord,hm] using first_base_read q (Usize.wrapping_mul 4#usize lane) (by rw [hm]; omega)
  · have hh := ha 120#usize (by decide)
    simp only [UScalar.ofNatCore_val_eq] at hh
    simpa [firstBaseLaneWord,hh] using first_base_read q
      (Usize.wrapping_add 120#usize (Usize.wrapping_mul 4#usize lane)) (by rw [hh]; omega)
  · have hh := ha 240#usize (by decide)
    simp only [UScalar.ofNatCore_val_eq] at hh
    simpa [firstBaseLaneWord,hh] using first_base_read q
      (Usize.wrapping_add 240#usize (Usize.wrapping_mul 4#usize lane)) (by rw [hh]; omega)
  · have hh := ha 360#usize (by decide)
    simp only [UScalar.ofNatCore_val_eq] at hh
    simpa [firstBaseLaneWord,hh] using first_base_read q
      (Usize.wrapping_add 360#usize (Usize.wrapping_mul 4#usize lane)) (by rw [hh]; omega)

theorem first_base_lane_signed_bound (q : Array U8 480#usize) (scan : FirstBaseScan q) (lane : Fin 26) :
    ∀ k : Fin 4, ((firstBaseLaneSigned q lane).val[k.val]'(by simp)).val ≤ 2147483650 := by
  intro k
  exact (first_base_signed_refines _ _ _ _ (first_base_scan_bound q scan lane 0)
    (first_base_scan_bound q scan lane 1) (first_base_scan_bound q scan lane 2)
    (first_base_scan_bound q scan lane 3) k).2.1

#print axioms first_base_scan_bound
#print axioms first_base_lane_reads
#print axioms first_base_lane_signed_bound
end AspisRefine
