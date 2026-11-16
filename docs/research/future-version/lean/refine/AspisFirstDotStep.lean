import AspisFirstBaseFold
import AspisFirstCanonicalFinish
import AspisM31InverseRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstDotRawAdd (s r : U64) : U64 := U64.wrapping_add s (firstBaseFoldValue r)

/-- At most MAX_TERMS folded raw products fit each private dot sum. -/
theorem first_dot_add_value (s r : U64) (n : Nat) (hn : n < 4096)
    (hs : s.val ≤ n*10737418238) :
    (firstDotRawAdd s r).val = s.val+mersenneFold r.val ∧
    (firstDotRawAdd s r).val ≤ (n+1)*10737418238 ∧
    ((firstDotRawAdd s r).val : M31Exact) = (s.val : M31Exact)+(r.val : M31Exact) := by
  obtain ⟨hv,hb,he⟩ := first_base_fold_value r
  have hn' : n ≤ 4095 := by omega
  have bound := Nat.mul_le_mul_right 10737418238 hn'
  have hw : s.val+(firstBaseFoldValue r).val < 18446744073709551616 := by omega
  have ha : (firstDotRawAdd s r).val = s.val+(firstBaseFoldValue r).val :=
    u64_add_no_wrap _ _ hw
  refine ⟨by rw [ha,hv],?_,?_⟩
  · rw [ha,Nat.add_mul]; omega
  · rw [ha,Nat.cast_add,he]

/-- Exact one-entry execution of the emitted private dot loop. Arithmetic
no-wrap is proved separately from its MAX_TERMS-derived state invariant. -/
theorem first_dot_raw_step (raw : Array U64 4#usize)
    (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot) (i e : Usize)
    (hi : i.val < e.val) (he : e.val ≤ 4) :
    ∃ next, next.val = i.val+1 ∧
      aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop.body raw ⟨i,e⟩ d =
        Result.ok (.cont (⟨next,e⟩,⟨Aeneas.Std.Array.set d.sums i
          (firstDotRawAdd (d.sums.val[i.val]'(by simp; omega)) (raw.val[i.val]'(by simp; omega)))⟩)) := by
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  have hp : core.convert.num.FromU64U32.from aspis_r1_cost_probe.fast_pairing.canonical.P =
      aspis_r1_cost_probe.verifier.candidate.one_tx.P64 := by
    unfold aspis_r1_cost_probe.fast_pairing.canonical.P
      aspis_r1_cost_probe.verifier.candidate.one_tx.P64
    rfl
  have ld : d.sums.val.length = 4 := by simp
  have lr : raw.val.length = 4 := by simp
  refine ⟨next,en,?_⟩
  unfold aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop.body
  simp only [ht,bind_ok,hp,bind_lift]
  simp (disch := omega) [Array.index_usize,Array.update,Aeneas.Std.Array.set,
    firstDotRawAdd,firstBaseFoldValue,core.num.U64.wrapping_add,U64.wrapping_add]

#print axioms first_dot_add_value
#print axioms first_dot_raw_step
end AspisRefine
