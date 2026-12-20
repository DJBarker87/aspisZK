import F2AverageSelector

/-! Original N1 is an event bound for a specified algorithm.
The implication below explicitly reports any violating selector.
No comparison for a new algorithm is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall WitnessHardnessN1 F2Law
open UtxoConservation (epsP2Coll)
open F2CountExt (PState)
attribute [local irreducible] Finset.univ

theorem position_budget (N : Nat) (hN : N ≤ 2^113+2^33) :
    epsP2Coll N + 2^20 * (8000 * epsKeyRec N) ≤
      (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  have hq : (N:ℚ) ≤ 2^113+2^33 := by exact_mod_cast hN
  have h := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg N)
  norm_num [epsKeyRec,p8,epsP2Coll,MerkleForest.poseidon2BirthdayBound,
    MerkleForest.poseidon2DigestCard]
  linarith only [h,Nat.cast_nonneg (α := ℚ) N]

variable {Ω : Type} {U : Nat} {A : Fin U → Type} (L : Law Ω)
    (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (p : ∀ i, Prepare (A i)) (N : Nat)

def violated :=
  ∃ i, ∃ j : Fin 8000, ¬ N1KeyRecovery L (fun w => key w i) (aux i) ((p i).select N j.val) N

def reached (w : Ω) := ∃ i, (p i).reaches N (aux i w) (key w i)

theorem position_charge
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i)) :
    L.mass (reached key aux p N) ≤ (U:ℚ) * (8000 * epsKeyRec N) ∨
      violated L key aux p N := by
  by_cases bad : violated L key aux p N
  · exact Or.inr bad
  left
  apply mass_exists_fin_le L (fun i w => (p i).reaches N (aux i w) (key w i))
  intro i
  let success := fun (j : Fin 8000) w =>
    (((p i).select N j.val).output (key w i) (aux i w)).1 = key w i
  have h (j : Fin 8000) : L.mass (success j) ≤ epsKeyRec N := by
    have ha : N1KeyRecovery L (fun w => key w i) (aux i) ((p i).select N j.val) N :=
      byContradiction fun e => bad ⟨i,j,e⟩
    exact ha (hu i) ((p i).count N j.val)
  have hs := mass_exists_fin_le L success _ h
  rw [Nat.cast_ofNat] at hs
  apply le_trans _ hs
  apply AspisRR.RealDelivered.mass_mono_support
  rintro w _ ⟨j,hb,ht⟩
  exact ⟨j,(p i).selects N j.val _ _ hb ht⟩

variable (obs : Ω → Observation) (inputs : Ω → List PState) (F : Ω → Prop)

def missedQuery (w : Ω) :=
  obsWin obs w ∧ ¬ F w ∧ ¬ reached key aux p N w ∧
    ∃ i, ownerState (key w i) ∈ inputs w ∧ ¬ (p i).reaches N (aux i w) (key w i)

theorem position_split
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (obs w).handed.filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (obs w).cands → F w)
    (ht : ∀ w, ∀ x v, (x,v) ∈ (obs w).cands → ownerState v.sk ∈ inputs w) :
    L.mass (obsWin obs) ≤ L.mass F + L.mass (reached key aux p N) +
      L.mass (missedQuery key aux p N obs inputs F) := by
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le L
    (fun w => F w ∨ reached key aux p N w) (missedQuery key aux p N obs inputs F)).trans
      (add_le_add (AspisRR.RealComposition.mass_or_le L F _) le_rfl))
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw he
  by_cases f : F w
  · exact Or.inl (Or.inl f)
  by_cases r : reached key aux p N w
  · exact Or.inl (Or.inr r)
  obtain ⟨i,x,v,hv,hk⟩ := win_candidate L key (fun z => (obs z).handed)
    (fun z => (obs z).cands) F hHon hCollRed w hw he f
  exact Or.inr ⟨he,f,r,i,hk ▸ ht w x v hv,fun h => r ⟨i,h⟩⟩

#print axioms position_budget
#print axioms position_charge
#print axioms position_split
end AspisE2E.F2Average
