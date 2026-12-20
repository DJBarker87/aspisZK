import F2AverageObserved

/-! Count key possibilities directly from first-contact projected words.
The cover can depend on the slot and auxiliary input. Responses,
publications and journals can otherwise vary freely. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1 F2WitnessIdeal F2Law
open UtxoConservation (epsP2Coll)
attribute [local irreducible] Finset.univ keySet

def pool (t : Finset Received) : Finset Key := t.biUnion keySet

theorem pool_card (t : Finset Received) : (pool t).card ≤ t.card * 100 := by
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (s := t) (fun w _ => keySet_card w)).trans (by simp)

variable {Ω : Type} {U : Nat} {A : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (cover : ∀ i, A i → Finset Received)

def inPool (w : Ω) := ∃ i, key w i ∈ pool (cover i (aux i w))

theorem pool_charge (n : Nat)
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i))
    (hc : ∀ i a, (cover i a).card ≤ n) :
    L.mass (inPool key aux cover) ≤ (U:ℚ)*(((n*100:Nat):ℚ)/p8) := by
  apply mass_exists_fin_le L (fun i w => key w i ∈ pool (cover i (aux i w)))
  intro i
  rw [fibre_charge L _ _ (hu i) (fun a => pool (cover i a))]
  apply div_le_div_of_nonneg_right _ p8_pos.le
  apply expectation_le_const
  intro w
  exact_mod_cast (pool_card _).trans (Nat.mul_le_mul_right 100 (hc i (aux i w)))

variable (obs : Ω → Observation) (words : Ω → Received) (F : Ω → Prop)

def obsWin := win (fun w => (obs w).handed) (fun w => (obs w).cands)

def beyond (w : Ω) :=
  obsWin obs w ∧ ¬ F w ∧ ¬ inPool key aux cover w ∧
    ∃ i, words w ∉ cover i (aux i w) ∧ key w i ∈ keySet (words w)

theorem cover_bound (n : Nat)
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i))
    (hc : ∀ i a, (cover i a).card ≤ n)
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (obs w).handed.filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (obs w).cands → F w)
    (hk : ∀ w, ∀ x v, (x,v) ∈ (obs w).cands → v.sk ∈ keySet (words w)) :
    L.mass (obsWin obs) ≤ L.mass F + (U:ℚ)*(((n*100:Nat):ℚ)/p8) +
      L.mass (beyond key aux cover obs words F) := by
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le L (fun w => F w ∨ inPool key aux cover w)
    (beyond key aux cover obs words F)).trans (add_le_add
      ((AspisRR.RealComposition.mass_or_le L F _).trans
        (add_le_add le_rfl (pool_charge L key aux cover n hu hc))) le_rfl))
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw he
  by_cases f : F w
  · exact Or.inl (Or.inl f)
  by_cases e : inPool key aux cover w
  · exact Or.inl (Or.inr e)
  obtain ⟨i,x,v,hv,hkey⟩ := win_candidate L key (fun z => (obs z).handed)
    (fun z => (obs z).cands) F hHon hCollRed w hw he f
  have hm : key w i ∈ keySet (words w) := hkey ▸ hk w x v hv
  exact Or.inr ⟨he,f,e,i,fun h => e ⟨i,Finset.mem_biUnion.mpr ⟨words w,h,hm⟩⟩,hm⟩

theorem cover_headline (N n : Nat) (hN : N ≤ 2^113+2^33) (hu : U ≤ 2^32)
    (hc : U * (n*100) ≤ 2^115*N + 2^31)
    (hCR : Poseidon2CR4Bound L.mass N epsP2Coll F)
    (h : L.mass (obsWin obs) ≤ L.mass F + (U:ℚ)*(((n*100:Nat):ℚ)/p8) +
      L.mass (beyond key aux cover obs words F)) :
    L.mass (obsWin obs) ≤ (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 +
      L.mass (beyond key aux cover obs words F) := by
  have hz : 0 ≤ epsB4 U N := by
    unfold epsB4 epsKeyRec
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) p8_pos.le)
  exact h.trans (add_le_add ((add_le_add
    (hCR.2.2.trans (le_add_of_nonneg_left hz)) le_rfl).trans (full_capacity N U _ hN hu hc)) le_rfl)

theorem cover_schedule (N : Nat) :
    2^20 * (((2^95*N + 2^11)/100)*100) ≤ 2^115*N + 2^31 :=
  (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans (schedule_capacity N)

#print axioms pool_card
#print axioms pool_charge
#print axioms cover_bound
#print axioms cover_headline
#print axioms cover_schedule
end AspisE2E.F2Average
