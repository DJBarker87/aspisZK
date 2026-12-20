import F2LawConcrete
import F2MorningErrorBudget

/-! Transport bounds on the exact tagged draw to the existing averaged
witness quantity. The reference comparison remains explicit. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall
open AspisE2E.F2Law (Observation)
open AspisE2E.F2Keyed
open AspisR1.SpendRelation (Wspend)
open AspisRR.RealDeliveredB (WitnessWinAnyX)
open AspisRR.RealKSBridge (RelS mean_mono2 mean_add2)
open AspisRREnv (realSourceParser)
open AspisV8R19.OracleResampling (mean mean_const)
open AspisRRIdxLaw (permMean)
open AspisRRIdxFinal (permMean_mono permMean_add permMean_const)
open ManySpend.RrFinalM2 (tableLawExp)

abbrev WitnessProjection := List AspisRR.Public × List (AspisRR.Public × Wspend)

def witnessProjectionOf (o : Observation) : WitnessProjection := (o.handed, o.cands)

def projectedWitnessWin (v : WitnessProjection) : Prop :=
  WitnessWinAnyX realSourceParser RelS v.1 v.2

/-- A comparison of the complete observations suffices after the same
projection, with no further loss. The observations may retain errors,
aborts and the preceding public transcript. -/
theorem observables_project_bound {A B V : Type} (actual : Law A) (reference : Law B)
    (observe : A → V) (refObserve : B → V) (project : V → WitnessProjection) (err : ℚ)
    (h : ∀ event : V → Prop, actual.mass (fun a => event (observe a)) ≤
      reference.mass (fun b => event (refObserve b)) + err) (event : WitnessProjection → Prop) :
    actual.mass (fun a => event (project (observe a))) ≤
      reference.mass (fun b => event (project (refObserve b))) + err :=
  h (fun v => event (project v))

/-- A coupling charges only the mass where its two observable projections
may disagree. Marginal equalities concern every event of the projections. -/
theorem witness_projection_of_coupling {A B C : Type} (actual : Law A) (reference : Law B)
    (coupled : Law C) (view : A → WitnessProjection) (refView : B → WitnessProjection)
    (left right : C → WitnessProjection) (bad : C → Prop)
    (hActual : ∀ test : WitnessProjection → Prop,
      actual.mass (fun a => test (view a)) = coupled.mass (fun c => test (left c)))
    (hReference : ∀ test : WitnessProjection → Prop,
      reference.mass (fun b => test (refView b)) = coupled.mass (fun c => test (right c)))
    (hAgree : ∀ c, ¬ bad c → left c = right c) (test : WitnessProjection → Prop) :
    actual.mass (fun a => test (view a)) ≤
      reference.mass (fun b => test (refView b)) + coupled.mass bad := by
  rw [hActual, hReference]
  have hDiff := AspisRR.RealSwap.mass_diff_le coupled (fun _ => True) (fun c => test (left c))
    (fun c => test (right c)) bad (fun c _ hc => by rw [hAgree c hc])
  simp only [and_true, true_and] at hDiff
  linarith only [hDiff]

/-- Agreement is needed only when the reference has neither overflowed
nor encountered a projection error. Overflow is paid by the reference
event and is not included in the projection error mass. -/
theorem witness_projection_off_overflow {A B C : Type} (actual : Law A) (reference : Law B)
    (coupled : Law C) (view : A → WitnessProjection) (refView : B → WitnessProjection)
    (left right : C → WitnessProjection) (overflow : B → Prop) (hit bad : C → Prop)
    (hActual : ∀ test : WitnessProjection → Prop,
      actual.mass (fun a => test (view a)) = coupled.mass (fun c => test (left c)))
    (hReference : ∀ test : WitnessProjection → Prop,
      reference.mass (fun b => test (refView b) ∨ overflow b) =
        coupled.mass (fun c => test (right c) ∨ hit c))
    (hAgree : ∀ c, ¬ hit c → ¬ bad c → left c = right c) (test : WitnessProjection → Prop) :
    actual.mass (fun a => test (view a)) ≤
      reference.mass (fun b => test (refView b) ∨ overflow b) + coupled.mass bad := by
  rw [hActual, hReference]
  refine le_trans ?_ (AspisRR.RealComposition.mass_or_le coupled (fun c => test (right c) ∨ hit c) bad)
  apply AspisRR.RealDelivered.mass_mono_support
  intro c _ hc
  by_cases hBad : bad c
  · exact Or.inr hBad
  by_cases hHit : hit c
  · exact Or.inl (Or.inr hHit)
  · exact Or.inl (Or.inl (hAgree c hHit hBad ▸ hc))

theorem witness_projection_additive {A B : Type} (actual : Law A) (reference : Law B)
    (view : A → WitnessProjection) (refView : B → WitnessProjection) (overflow : B → Prop)
    (projectionError retryError bound : ℚ)
    (hprojection : ∀ test : WitnessProjection → Prop,
      actual.mass (fun a => test (view a)) ≤
        reference.mass (fun a => test (refView a) ∨ overflow a) + projectionError)
    (hretry : reference.mass (fun a => projectedWitnessWin (refView a) ∨ overflow a) ≤
      bound + retryError) :
    actual.mass (fun a => projectedWitnessWin (view a)) ≤ bound + retryError + projectionError := by
  exact (hprojection projectedWitnessWin).trans (add_le_add hretry le_rfl)

theorem tagged_witness_averaging {α C I : Type} [Fintype α] [Fintype C] [Nonempty C]
    {D : I → Type} (Phi : Law I) (L : Equiv.Perm α → C → ∀ i, Law (D i))
    (G : Equiv.Perm α → C → I → ℚ) (view : Equiv.Perm α → C → (Σ i, D i) → WitnessProjection)
    (bound : ℚ) (retryError projectionError : Equiv.Perm α → C → ℚ)
    (hG : ∀ s coins, ∀ i ∈ Phi.weights.map Prod.fst,
      G s coins i = (L s coins i).mass (fun d => projectedWitnessWin (view s coins ⟨i, d⟩)))
    (hpoint : ∀ s coins, (Law.sigmaD Phi (L s coins)).mass
        (fun d => projectedWitnessWin (view s coins d)) ≤ bound + retryError s coins + projectionError s coins) :
    permMean (fun s => mean (fun coins => tableLawExp Phi (G s coins))) ≤
      bound + permMean (fun s => mean (retryError s)) + permMean (fun s => mean (projectionError s)) := by
  have htag : ∀ s coins, tableLawExp Phi (G s coins) ≤ bound + retryError s coins + projectionError s coins := by
    intro s coins
    have hEq : tableLawExp Phi (G s coins) =
        tableLawExp Phi (fun i => (L s coins i).mass
          (fun d => projectedWitnessWin (view s coins ⟨i, d⟩))) := by
      unfold tableLawExp
      congr 1
      apply List.map_congr_left
      intro z hz
      rw [hG s coins _ (List.mem_map_of_mem hz)]
    rw [hEq, ← sigmaD_mass Phi (L s coins) (fun i d => projectedWitnessWin (view s coins ⟨i, d⟩))]
    exact hpoint s coins
  have h := permMean_mono (fun s => mean_mono2 (htag s))
  simpa only [mean_add2, mean_const, permMean_add, permMean_const] using h

#print axioms witness_projection_additive
#print axioms tagged_witness_averaging
#print axioms observables_project_bound
#print axioms witness_projection_of_coupling
#print axioms witness_projection_off_overflow
end AspisE2E.F2Morning
