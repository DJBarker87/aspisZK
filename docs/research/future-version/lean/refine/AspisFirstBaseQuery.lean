import AspisFirstBaseLaneLoop
import AspisFirstBaseCoefficients

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstBaseQueryContribution (q : Array U8 480#usize) (coeff : Array aspis_core.field.QM31 4#usize)
    (a : Fin 26) (b c : Fin 4) : Nat :=
  (firstBaseCoefficientLimb coeff b c).val * ((firstBaseLaneSigned q a).val[b.val]'(by simp)).val

/-- Exact complete base_query, including the coefficient constructor and all
416 accumulator updates. Canonicality comes from the same-byte scan. -/
theorem first_base_query_refines (acc : Array U64 416#usize) (q : Array U8 480#usize)
    (coeff : Array aspis_core.field.QM31 4#usize) (n : Nat)
    (hn : n < 3) (scan : FirstBaseScan q)
    (cc : ∀ k : Fin 4, CanonQM31 (coeff.val[k.val]'(by simp)))
    (ha : ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt acc a b c).val ≤
      10737418238+n*4611686018427387900) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query acc q coeff = Result.ok out ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val = (firstBaseAt acc a b c).val+
        firstBaseQueryContribution q coeff a b c) ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val ≤
        10737418238+(n+1)*4611686018427387900 := by
  obtain ⟨l,hcopy,hlimb⟩ := first_base_coefficients coeff (Array.repeat 16#usize 0#u64)
  have he (b c : Fin 4) : firstBaseLimb l b c = firstBaseCoefficientLimb coeff b c := hlimb b c
  have hl (b c : Fin 4) : (firstBaseLimb l b c).val < P := by
    rw [he b c]
    exact first_base_coefficient_limb_bound coeff cc b c
  obtain ⟨out,ho,changed,bounded⟩ := first_base_lanes_refines acc l q n hn scan hl ha
  refine ⟨out,?_,?_,bounded⟩
  · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query
    simp only [hcopy,bind_ok,ho]
  · intro a b c
    simpa only [firstBaseContribution,he b c,firstBaseQueryContribution] using changed a b c

#print axioms first_base_query_refines
end AspisRefine
