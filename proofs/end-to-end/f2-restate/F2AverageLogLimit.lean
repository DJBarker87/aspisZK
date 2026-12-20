import F2AverageTaggedCapacity

/-! A sufficient criterion using only the replies read on exceptional
paths. The encoding is a mathematical count and is never run by the
key program. Its size bound is per auxiliary input and per key slot. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal F2Reduction

variable {Ω : Type} {U : Nat} {A Q T J : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (D : ∀ i, RedData (A i) (Q i) (T i) (J i)) (O : ∀ i, Ω → Q i → Option AspisRR.Public)
    (E : Ω → Prop) (cap : Nat)

theorem overflow_zero_of_logs
    (h : ∀ i a, (logs (D i) L (fun w => key w i) (aux i) (O i) E a).card ≤ cap) :
    L.mass (overflow L key aux D O E cap) = 0 := by
  apply AspisRR.RealHidden.mass_zero
  rintro w ⟨i,_,hw⟩
  exact (not_le_of_gt hw) ((exceptional_card (D i) L (fun w => key w i)
    (aux i) (O i) E (aux i w)).trans (h i _))

theorem overflow_zero_of_codes (out : ∀ i, A i → Fin cap → Key)
    (h : ∀ i, ∀ w ∈ L.weights.map Prod.fst, missAt key aux D O E i w →
      ∃ t, out i (aux i w) t =
        decodedKey (D i) (aux i w) (readLog (D i) (aux i) (O i) w)) :
    L.mass (overflow L key aux D O E cap) = 0 := by
  apply AspisRR.RealHidden.mass_zero
  rintro w ⟨i,_,hw⟩
  apply (not_le_of_gt hw)
  apply le_trans (fibre_image _ _ _ _ _ Finset.univ (out i (aux i w)) ?_)
  · simp
  intro z hz ha he
  obtain ⟨t,ht⟩ := h i z hz he
  exact ⟨t,Finset.mem_univ _,ha ▸ ht.trans he.2.2.1⟩

theorem overflow_zero_of_read_agreement
    (h : ∀ i, ∀ w ∈ L.weights.map Prod.fst, E w →
      readLog (D i) (aux i) (O i) w = simLog (D i) (fun v => key v i) (aux i) w) :
    L.mass (overflow L key aux D O E cap) = 0 := by
  apply overflow_zero_of_codes _ _ _ _ _ _ cap (fun _ _ _ => 0)
  intro i w hw he
  exact False.elim (he.2.1 (h i w hw he.1))

#print axioms overflow_zero_of_logs
#print axioms overflow_zero_of_codes
#print axioms overflow_zero_of_read_agreement
end AspisE2E.F2Average
