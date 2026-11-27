import AspisFirstEDot
import AspisFirstKDot

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Actual finish_e4, with no state-bound hypothesis. -/
theorem first_finish_e4 (dots : Array aspis_r1_cost_probe.fast_pairing.EbyKDot 4#usize) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4 dots = Result.ok out ∧
      ∀ k : Fin 4, CanonE (out.val[k.val]'(by simp)) ∧
        absE (out.val[k.val]'(by simp)) = firstEValue (dots.val[k.val]'(by simp)) := by
  obtain ⟨a,ha,ca,ea⟩ := first_e_finish (dots.val[0]'(by simp))
  obtain ⟨b,hb,cb,eb⟩ := first_e_finish (dots.val[1]'(by simp))
  obtain ⟨c,hc,cc,ec⟩ := first_e_finish (dots.val[2]'(by simp))
  obtain ⟨d,hd,cd,ed⟩ := first_e_finish (dots.val[3]'(by simp))
  refine ⟨Array.make 4#usize [a,b,c,d],?_,?_⟩
  · have ar (i : Usize) (hi : i.val < 4) : Array.index_usize dots i =
        Result.ok (dots.val[i.val]'(by simp; omega)) := by simp [Array.index_usize,hi]
    simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.finish_e4,
      first_e_value_eq_finish,ar 0#usize (by decide),ar 1#usize (by decide),ar 2#usize (by decide),ar 3#usize (by decide),
      UScalar.ofNatCore_val_eq,ha,hb,hc,hd,bind_ok]
  · intro k
    rcases k with ⟨k,hk⟩
    interval_cases k
    · simpa using And.intro ca ea
    · simpa using And.intro cb eb
    · simpa using And.intro cc ec
    · simpa using And.intro cd ed

/-- Actual terminal extension-lane branch. It does not inspect the opening
or circle arrays once the range iterator is exhausted. -/
theorem first_extension_done (dots : Array aspis_r1_cost_probe.fast_pairing.KbyKDot 4#usize)
    (openings : Slice U8) (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (which i e : Usize) (he : e.val ≤ i.val) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop.body
      openings circle which ⟨i,e⟩ dots = Result.ok (.done (.Ok out)) ∧
      ∀ k : Fin 4, CanonQM31 (out.val[k.val]'(by simp)) ∧
        absQM31 (out.val[k.val]'(by simp)) = firstKValue (dots.val[k.val]'(by simp)) := by
  obtain ⟨a,ha,ca,ea⟩ := first_k_finish (dots.val[0]'(by simp))
  obtain ⟨b,hb,cb,eb⟩ := first_k_finish (dots.val[1]'(by simp))
  obtain ⟨c,hc,cc,ec⟩ := first_k_finish (dots.val[2]'(by simp))
  obtain ⟨d,hd,cd,ed⟩ := first_k_finish (dots.val[3]'(by simp))
  refine ⟨Array.make 4#usize [a,b,c,d],?_,?_⟩
  · have ar (j : Usize) (hj : j.val < 4) : Array.index_usize dots j =
        Result.ok (dots.val[j.val]'(by simp; omega)) := by simp [Array.index_usize,hj]
    simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.extension_lane_loop.body,
      usize_range_next_ge i e he,bind_ok,first_k_value_eq_finish,
      ar 0#usize (by decide),ar 1#usize (by decide),ar 2#usize (by decide),ar 3#usize (by decide),
      UScalar.ofNatCore_val_eq,ha,hb,hc,hd]
  · intro k
    rcases k with ⟨k,hk⟩
    interval_cases k
    · simpa using And.intro ca ea
    · simpa using And.intro cb eb
    · simpa using And.intro cc ec
    · simpa using And.intro cd ed

#print axioms first_finish_e4
#print axioms first_extension_done
end AspisRefine
