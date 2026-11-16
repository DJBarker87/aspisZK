import AspisPreparedPowers

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The real source weights constructor supplies every gamma power and every
canonicality fact used by the first-fold contraction. -/
theorem first_gamma_producer (gamma : aspis_core.field.wide_exact.WideExact) (cgamma : CanonE gamma)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (produced : aspis_r1_cost_probe.weights.powers 29#usize gamma = Result.ok g) :
    ∀ l : Fin 29, CanonE (g.val[l.val]'(by simp)) ∧ absE (g.val[l.val]'(by simp)) = absE gamma ^ l.val := by
  obtain ⟨out,hout,values⟩ := Relation.powers_refines 29#usize (by scalar_tac) gamma cgamma
  have e : out = g := Result.ok_injective (hout.symm.trans produced)
  subst out
  intro l
  exact values ⟨l.val,by simpa using l.isLt⟩

#print axioms first_gamma_producer
end AspisRefine
