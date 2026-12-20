import F2AverageBlind

/-! Charge the expected number of distinct recorded owner states in
an auxiliary replay. No new N1 instance or collision event enters. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2CountExt WitnessHardnessN1 F2Law
open UtxoConservation (epsP2Coll)
attribute [local irreducible] Finset.univ

def ownerKeys (r : List PState) : Finset Key :=
  ((r.map R0P.digestOf).toFinset).filter fun k => ownerState k ∈ r

theorem ownerKeys_mem (r : List PState) (k : Key) : k ∈ ownerKeys r ↔ ownerState k ∈ r := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => ?_⟩
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨ownerState k,h,owner_state_key k⟩),h⟩

theorem ownerKeys_card (r : List PState) : (ownerKeys r).card ≤ r.length := by
  exact (Finset.card_filter_le _ _).trans
    ((List.toFinset_card_le (r.map R0P.digestOf)).trans (by simp))

variable {Ω : Type} {U : Nat} {A : Fin U → Type} (L : Law Ω)
    (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (recorded : Ω → List PState) (rep : ∀ i, A i → Ω) (N : Nat)

def replayKeys (i : Fin U) (a : A i) :=
  ownerKeys ((recorded (rep i a)).take (min 8000 (N+1)))

def hitReplay (w : Ω) := ∃ i, key w i ∈ replayKeys recorded rep N i (aux i w)

def replayCharge := (List.finRange U).map (fun i =>
  expectation L (fun w => ((replayKeys recorded rep N i (aux i w)).card:ℚ)) / p8)

theorem replay_bound (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i)) :
    L.mass (hitReplay key aux recorded rep N) ≤ (replayCharge L aux recorded rep N).sum ∧
    (replayCharge L aux recorded rep N).sum ≤ (U:ℚ)*((min 8000 (N+1):Nat)/p8) := by
  constructor
  · have h := mass_exists_list_le L
      (fun i w => key w i ∈ replayKeys recorded rep N i (aux i w)) (List.finRange U)
    apply le_trans (AspisRR.RealDelivered.mass_mono_support L _ _
      (fun w _ ⟨i,hi⟩ => ⟨i,List.mem_finRange i,hi⟩)) (h.trans ?_)
    unfold replayCharge
    exact List.sum_le_sum (fun i _ => (fibre_charge L _ _ (hu i)
      (replayKeys recorded rep N i)).le)
  · let q : ℚ := (min 8000 (N+1):Nat)/p8
    apply le_trans (b := ((List.finRange U).map (fun _ => q)).sum)
    · unfold replayCharge
      apply List.sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ p8_pos.le
      apply expectation_le_const
      intro w
      unfold replayKeys
      exact_mod_cast (ownerKeys_card _).trans (List.length_take.trans_le (min_le_left _ _))
    · rw [List.map_const',List.sum_replicate,List.length_finRange,nsmul_eq_mul]

variable (obs : Ω → Observation) (F : Ω → Prop)

def omitted (w : Ω) :=
  obsWin obs w ∧ ¬ F w ∧ ¬ hitReplay key aux recorded rep N w ∧
    ∃ i, ownerState (key w i) ∈ recorded w ∧
      ownerState (key w i) ∉ (recorded (rep i (aux i w))).take (min 8000 (N+1))

theorem replay_split
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i))
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (obs w).handed.filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (obs w).cands → F w)
    (ht : ∀ w, ∀ x v, (x,v) ∈ (obs w).cands → ownerState v.sk ∈ recorded w) :
    L.mass (obsWin obs) ≤ L.mass F + (replayCharge L aux recorded rep N).sum +
      L.mass (omitted key aux recorded rep N obs F) := by
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le L
    (fun w => F w ∨ hitReplay key aux recorded rep N w)
    (omitted key aux recorded rep N obs F)).trans
      (add_le_add ((AspisRR.RealComposition.mass_or_le L F _).trans
        (add_le_add le_rfl (replay_bound L key aux recorded rep N hu).1)) le_rfl))
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw he
  by_cases f : F w
  · exact Or.inl (Or.inl f)
  by_cases r : hitReplay key aux recorded rep N w
  · exact Or.inl (Or.inr r)
  obtain ⟨i,x,v,hv,hk⟩ := win_candidate L key (fun z => (obs z).handed)
    (fun z => (obs z).cands) F hHon hCollRed w hw he f
  exact Or.inr ⟨he,f,r,i,hk ▸ ht w x v hv,fun h => r ⟨i,(ownerKeys_mem _ _).mpr h⟩⟩

#print axioms ownerKeys_mem
#print axioms ownerKeys_card
#print axioms replay_bound
#print axioms replay_split
end AspisE2E.F2Average
