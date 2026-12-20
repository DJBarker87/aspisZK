import F2MorningHeadlineHonest
import F2NightAuxObserved

/-! The challenged compiler trace key depends on the tape, while auxiliary
events may depend on both the tape and its sampled run. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall
open ManySpend.RrFinalM2 (tableLawExp)
open AspisE2E.F2Keyed
open AspisE2E.F2WitnessIdeal (mass_true card_key)
open AspisE2E.WitnessHardnessN1
open AspisE2E.F2Night (auxEvent_supports_every_key)
open ManySpend.Multi (CompiledPayment)

variable {I Aux : Type} {D : I → Type}
variable (Phi : Law I) (L : ∀ i, Law (D i))

theorem sigmaD_tape_mass (P : I → Prop) :
    (Law.sigmaD Phi L).mass (fun ω => P ω.1) = Phi.mass P := by
  classical
  rw [sigmaD_mass Phi L (fun i _ => P i)]
  unfold tableLawExp Law.mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases hp : P e.1
  · change e.2 * (L e.1).mass (fun _ => P e.1) = _
    simp only [hp, mass_true, mul_one, ite_true]
  · change e.2 * (L e.1).mass (fun _ => P e.1) = _
    simp [Law.mass, hp]

/-- The exact independence condition in terms of the tape's key and the
conditional auxiliary event mass in that tape's run law. -/
theorem sigmaD_traceUniform_iff (κ : I → Key) (aux : (Σ i, D i) → Aux) :
    KeyUniformIndep (Law.sigmaD Phi L) (fun ω => κ ω.1) aux ↔
      ∀ k (E : Aux → Prop),
        tableLawExp Phi (fun i =>
          if κ i = k then (L i).mass (fun d => E (aux ⟨i, d⟩)) else 0) =
        tableLawExp Phi (fun i => (L i).mass (fun d => E (aux ⟨i, d⟩))) / p8 := by
  classical
  unfold KeyUniformIndep
  have hmass (k : Key) (E : Aux → Prop) :
      (Law.sigmaD Phi L).mass (fun ω => κ ω.1 = k ∧ E (aux ω)) =
        tableLawExp Phi (fun i =>
          if κ i = k then (L i).mass (fun d => E (aux ⟨i, d⟩)) else 0) := by
    rw [sigmaD_mass Phi L (fun i d => κ i = k ∧ E (aux ⟨i, d⟩))]
    congr 1
    funext i
    by_cases hk : κ i = k
    · simp only [hk, true_and, ite_true]
    · simp [Law.mass, hk]
  constructor <;> intro h k E
  · rw [← hmass, ← sigmaD_mass Phi L (fun i d => E (aux ⟨i, d⟩))]
    exact h k E
  · rw [hmass, sigmaD_mass Phi L (fun i d => E (aux ⟨i, d⟩))]
    exact h k E

theorem sigmaD_traceUniform_marginal (κ : I → Key) (aux : (Σ i, D i) → Aux)
    (hU : KeyUniformIndep (Law.sigmaD Phi L) (fun ω => κ ω.1) aux) (k : Key) :
    Phi.mass (fun i => κ i = k) = 1 / p8 := by
  have h := hU k (fun _ => True)
  rw [← sigmaD_tape_mass Phi L (fun i => κ i = k)]
  simpa only [and_true, mass_true] using h

/-- The tape law, not the conditional wallet sampling, must supply a
positive-weight tape for every possible challenged compiler key. -/
theorem sigmaD_traceUniform_positiveTape (κ : I → Key) (aux : (Σ i, D i) → Aux)
    (hU : KeyUniformIndep (Law.sigmaD Phi L) (fun ω => κ ω.1) aux) (k : Key) :
    ∃ e ∈ Phi.weights, 0 < e.2 ∧ κ e.1 = k := by
  obtain ⟨entry, he, hp, hk, _⟩ := auxEvent_supports_every_key (Law.sigmaD Phi L)
    (fun ω => κ ω.1) aux hU (fun _ => True)
    (by rw [mass_true]; exact one_pos) k
  change entry ∈ sigmaDWeights Phi L at he
  unfold sigmaDWeights at he
  obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨t, ht, ?_, hk⟩
  change 0 < t.2 * r.2 at hp
  by_contra! h
  have hzero := le_antisymm h (Phi.nonnegative t ht)
  simp [hzero] at hp

theorem scheduleTraceUniform_minWeightRows (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length) (u : Fin (2 ^ 20)) (aux : (Σ i, D i) → Aux)
    (hU : KeyUniformIndep (Law.sigmaD Phi L) (fun ω => scheduleTraceKey sched hn ω.1 u) aux) :
    AspisE2E.MerkleForest.poseidon2DigestCard ≤
      (Phi.weights.filter (fun e => decide (0 < e.2))).length := by
  classical
  let positive := Phi.weights.filter (fun e => decide (0 < e.2))
  let keys := positive.map (fun e => scheduleTraceKey sched hn e.1 u)
  have hsub : (Finset.univ : Finset Key) ⊆ keys.toFinset := by
    intro k _
    obtain ⟨e, he, hw, hk⟩ := sigmaD_traceUniform_positiveTape Phi L (fun i => scheduleTraceKey sched hn i u) aux hU k
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hw⟩, hk⟩)
  have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le keys)
  rw [Finset.card_univ, card_key] at hcard
  simpa only [keys, List.length_map] using hcard

#print axioms sigmaD_tape_mass
#print axioms sigmaD_traceUniform_iff
#print axioms sigmaD_traceUniform_marginal
#print axioms sigmaD_traceUniform_positiveTape
#print axioms scheduleTraceUniform_minWeightRows
end AspisE2E.F2Morning
