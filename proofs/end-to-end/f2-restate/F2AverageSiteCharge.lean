import F2AverageRecordCharge

/-! Count distinct decoded keys on every accepted prefix of each replay.
This is a support estimate and performs no additional game queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2CountExt WitnessHardnessN1 F2Law
attribute [local irreducible] Finset.univ

variable {Ω B : Type} {U : Nat} {A : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (recorded : Ω → List PState) (rep : ∀ i, A i → Ω) (N : Nat)
    (logs : Ω → List B) (decode : B → Option Key) (rs : ∀ i, A i → Finset Ω)

def extraKeys (i : Fin U) (a : A i) :=
  ((rs i a).biUnion fun w => ((logs w).filterMap decode).toFinset) \
    replayKeys recorded rep N i a

def extraHit (w : Ω) := ∃ i, key w i ∈ extraKeys recorded rep N logs decode rs i (aux i w)

def extraCharge := (List.finRange U).map (fun i =>
  expectation L (fun w => ((extraKeys recorded rep N logs decode rs i (aux i w)).card:ℚ)) / p8)

theorem extra_bound (b t : Nat) (hl : ∀ w, (logs w).length ≤ b)
    (hr : ∀ i a, (rs i a).card ≤ t)
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i)) :
    L.mass (extraHit key aux recorded rep N logs decode rs) ≤
      (extraCharge L aux recorded rep N logs decode rs).sum ∧
    (extraCharge L aux recorded rep N logs decode rs).sum ≤ (U:ℚ)*(((t*b:Nat):ℚ)/p8) := by
  constructor
  · have h := mass_exists_list_le L
      (fun i w => key w i ∈ extraKeys recorded rep N logs decode rs i (aux i w)) (List.finRange U)
    apply le_trans (AspisRR.RealDelivered.mass_mono_support L _ _
      (fun w _ ⟨i,hi⟩ => ⟨i,List.mem_finRange i,hi⟩)) (h.trans ?_)
    unfold extraCharge
    exact List.sum_le_sum (fun i _ => (fibre_charge L _ _ (hu i)
      (extraKeys recorded rep N logs decode rs i)).le)
  · let q : ℚ := ((t*b:Nat):ℚ)/p8
    apply le_trans (b := ((List.finRange U).map (fun _ => q)).sum)
    · unfold extraCharge
      apply List.sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ p8_pos.le
      apply expectation_le_const
      intro w
      have hk (v : Ω) : ((logs v).filterMap decode).toFinset.card ≤ b :=
        (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (hl v))
      have h : (extraKeys recorded rep N logs decode rs i (aux i w)).card ≤ t*b := by
        apply (Finset.card_le_card Finset.sdiff_subset).trans
        apply Finset.card_biUnion_le.trans
        apply (Finset.sum_le_sum (fun v _ => hk v)).trans
        simpa using Nat.mul_le_mul_right b (hr i (aux i w))
      exact_mod_cast h
    · rw [List.map_const',List.sum_replicate,List.length_finRange,nsmul_eq_mul]

variable (obs : Ω → Observation) (F : Ω → Prop)

def siteMiss (w : Ω) :=
  omitted key aux recorded rep N obs F w ∧ ¬ extraHit key aux recorded rep N logs decode rs w ∧
    ∃ i, ownerState (key w i) ∈ recorded w ∧
      (∃ r ∈ logs w, decode r = some (key w i)) ∧
      ∀ v ∈ rs i (aux i w), ∀ r ∈ logs v, decode r ≠ some (key w i)

theorem site_split
    (hHon : ∀ w ∈ L.weights.map Prod.fst,
      ∀ u ∈ (obs w).handed.filterMap AspisRREnv.realSourceParser.parse,
        ∃ i, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key w i) salt)
    (hCollRed : ∀ w ∈ L.weights.map Prod.fst,
      RunNullifierCollision ((List.finRange U).map (key w)) (obs w).cands → F w)
    (ht : ∀ w, ∀ x v, (x,v) ∈ (obs w).cands → ownerState v.sk ∈ recorded w)
    (hs : ∀ w, ∀ x v, (x,v) ∈ (obs w).cands → ∃ r ∈ logs w, decode r = some v.sk) :
    L.mass (omitted key aux recorded rep N obs F) ≤
      L.mass (extraHit key aux recorded rep N logs decode rs) +
      L.mass (siteMiss key aux recorded rep N logs decode rs obs F) := by
  apply le_trans _ (AspisRR.RealComposition.mass_or_le L _ _)
  apply AspisRR.RealDelivered.mass_mono_support
  intro w hw h
  by_cases e : extraHit key aux recorded rep N logs decode rs w
  · exact Or.inl e
  obtain ⟨i,x,v,hv,hk⟩ := win_candidate L key (fun z => (obs z).handed)
    (fun z => (obs z).cands) F hHon hCollRed w hw h.1 h.2.1
  refine Or.inr ⟨h,e,i,hk ▸ ht w x v hv,hk ▸ hs w x v hv,?_⟩
  intro z hz r hr hd
  exact e ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
    ⟨z,hz,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨r,hr,hd⟩)⟩,
    fun hm => h.2.2.1 ⟨i,hm⟩⟩⟩

#print axioms extra_bound
#print axioms site_split
end AspisE2E.F2Average
