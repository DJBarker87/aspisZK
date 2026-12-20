import F2AverageRouteTree

/-! Pay only for reachable routed-table splits on the original joint
law. The family at each auxiliary value is fixed before the actual draw. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical HonestCall ManySpend.FiniteLaw
open F2Fac F2Reduction F2Law F2WitnessIdeal WitnessHardnessN1
attribute [local irreducible] Finset.univ

variable {Ω : Type} {U : Nat} {A T J : Fin U → Type}
    (L : Law Ω) (key : Ω → Fin U → Key) (aux : ∀ i, Ω → A i)
    (D : ∀ i, RedData (A i) Query (T i) (J i)) (tbl : Ω → Table)
    (obs : Ω → Observation) (R : Ω → Prop) (QA : Nat)
    (f : ∀ i, A i → Forecast) (m d : Nat)

def splitAt (i : Fin U) (w : Ω) :=
  firstKey (obs w).cands = key w i ∧
  diverges (answer (tbl w)) ((D i).ans (aux i w) ((D i).table (aux i w) (key w i)))
    ((D i).adv (aux i w)) QA

def eligible (i : Fin U) (a : A i) : Family := fun t =>
  ∃ w ∈ L.weights.map Prod.fst, aux i w = a ∧ R w ∧ ¬ guessed key aux D w ∧
    splitAt key aux D tbl obs QA i w ∧ tbl w = t

def short (i : Fin U) (w : Ω) :=
  let P := eligible L key aux D tbl obs R QA i (aux i w)
  let z := effort (f i (aux i w)) (tbl w) ((D i).adv (aux i w)) P
  z.1 ≤ m ∧ z.2 ≤ d

def excess (w : Ω) :=
  cutLoss key aux D (fun _ w => answer (tbl w)) obs R QA w ∧
  ∀ i, splitAt key aux D tbl obs QA i w → ¬ short L key aux D tbl obs R QA f m d i w

def covered (i : Fin U) (w : Ω) :=
  R w ∧ ¬ guessed key aux D w ∧ splitAt key aux D tbl obs QA i w ∧
    short L key aux D tbl obs R QA f m d i w

theorem routed_charge
    (hReal : ∀ i, ∀ w ∈ L.weights.map Prod.fst,
      (obs w).cands = (D i).realCands (aux i w) (answer (tbl w)))
    (hu : ∀ i, KeyUniformIndep L (fun w => key w i) (aux i)) :
    L.mass (cutLoss key aux D (fun _ w => answer (tbl w)) obs R QA) ≤
      (U:ℚ)*((leaves m d:ℚ)/p8) + L.mass (excess L key aux D tbl obs R QA f m d) := by
  let E := covered L key aux D tbl obs R QA f m d
  have hc (i : Fin U) : L.mass (E i) ≤ (leaves m d:ℚ)/p8 := by
    apply (fibre_bound L _ _ (hu i) (E i)).trans
    apply div_le_div_of_nonneg_right _ p8_pos.le
    apply expectation_le_const
    intro z
    let a := aux i z
    let P := eligible L key aux D tbl obs R QA i a
    obtain ⟨l,hl,hc⟩ := cover_exists (f i a) ((D i).adv a) P m d
    have h : (fibre L (fun w => key w i) (aux i) (E i) a).card ≤ leaves m d := by
      apply le_trans _ ((List.toFinset_card_le l).trans hl)
      apply fibre_image L _ _ _ a _ (decodedKey (D i) a)
      intro w hw ha he
      obtain ⟨hr,hg,hs,hb⟩ := he
      have hp : P (tbl w) := ⟨w,hw,ha,hr,hg,hs,rfl⟩
      unfold short at hb
      rw [ha] at hb
      refine ⟨_,List.mem_toFinset.mpr (hc _ hp hb.1 hb.2),?_⟩
      rw [decoded_real,← ha,← hReal i w hw]
      exact hs.1
    exact_mod_cast h
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le L (fun w => ∃ i, E i w) _).trans
    (add_le_add (mass_exists_fin_le L E _ hc) le_rfl))
  apply AspisRR.RealDelivered.mass_mono_support
  intro w _ he
  by_cases h : ∃ i, E i w
  · exact Or.inl h
  exact Or.inr ⟨he,fun i hi hb => h ⟨i,he.1,he.2.1,hi,hb⟩⟩

#print axioms routed_charge
end AspisE2E.F2Average.Routing
