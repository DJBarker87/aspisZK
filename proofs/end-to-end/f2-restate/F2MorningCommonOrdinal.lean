import F2MorningFiniteRowDraw

/-! Exact finite uniform choices can be driven by a common independent
ordinal whose cardinal is a multiple of the selected domain's cardinal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall ManySpend.FiniteLaw
open PTOP.PrivacyGame (average average_equiv average_prod average_const)

private def splitOrdinal {a d : Nat} (h : a ∣ d) : _root_.Equiv (Fin d) (Fin a × Fin (d/a)) := by
  have he : a * (d/a) = d := Nat.mul_div_cancel' h
  exact (finCongr he.symm).trans finProdFinEquiv.symm

/-- Selecting a coordinate from a divisible common domain is exact,
including for a selected domain of size one. -/
def ordinalUniform (S : Type) [Fintype S] {d : Nat} (h : Fintype.card S ∣ d) (r : Fin d) : S :=
  (Fintype.equivFin S).symm ((splitOrdinal h r).1)

theorem ordinalUniform_expectation (S : Type) [Fintype S] [Nonempty S]
    (d : Nat) [Nonempty (Fin d)] (h : Fintype.card S ∣ d) (test : S → ℚ) :
    expectation (uniformLaw (Fin d)) (fun r => test (ordinalUniform S h r)) =
      expectation (uniformLaw S) test := by
  have ha : 0 < Fintype.card S := Fintype.card_pos
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr inferInstance
  have hq : 0 < d / Fintype.card S := by
    have he : Fintype.card S * (d / Fintype.card S) = d := Nat.mul_div_cancel' h
    by_contra hn
    have hz : d / Fintype.card S = 0 := Nat.eq_zero_of_not_pos hn
    simp only [hz, Nat.mul_zero] at he
    omega
  letI : Nonempty (Fin (d/Fintype.card S)) := ⟨⟨0,hq⟩⟩
  rw [expectation_uniform, expectation_uniform]
  calc
    _ = average (fun i : Fin (Fintype.card S) × Fin (d/Fintype.card S) =>
        test ((Fintype.equivFin S).symm i.1)) :=
      average_equiv (splitOrdinal h) (fun i => test ((Fintype.equivFin S).symm i.1))
    _ = _ := by
      rw [average_prod]
      simp only [average_const]
      exact average_equiv (Fintype.equivFin S).symm test

#print axioms ordinalUniform_expectation
end AspisE2E.F2Morning.Probe
