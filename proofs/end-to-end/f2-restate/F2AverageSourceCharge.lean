import F2AverageSourceFallback

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Source
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot

open Classical F2Fac HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
variable (avail : Nat → Fin 16 → Bool) {n : Nat} (fb : Fin (2^20) → PreparedWalletPlan)

def overflow (x : Sample n) := ∃ j : Fin (schedule avail x).length, high (schedule avail x)[j]

theorem failed_iff (i : Ready avail n) :
    Provider.failed (entries avail) (bank avail) i ↔ overflow avail i.val := by
  exact exists_congr (bank_fault avail i)

theorem different_only (i : Ready avail n) :
    different (entries avail) (pos avail) (bank avail) fb (plansOf avail fb) i →
      Provider.failed (entries avail) (bank avail) i := by
  rintro ⟨u,h⟩
  have hd : candidate (entries avail) (pos avail) (bank avail) fb u i ≠
      plansOf avail fb u i := fun e => h (congrArg (fun p => Routing.render p _) e.symm)
  obtain ⟨j,_,hj⟩ := ((plan_gap avail i fb u).mp hd).1
  exact ⟨j,(bank_fault avail i j).mpr hj⟩

theorem mismatch_iff (i : Ready avail n) :
    Provider.bad (entries avail) (pos avail)
      (candidate (entries avail) (pos avail) (bank avail) fb) i ↔
      ∃ u, let k := scheduleTraceKey (entries avail) (pos avail) i u
           blocked avail i k ∧ Routing.mismatch (entries avail i) (pos avail i) (fb u) k := by
  apply exists_congr
  intro u
  dsimp only [candidate]
  rw [fallback]
  split
  · rename_i h
    exact ⟨fun hm => ⟨h,hm⟩,And.right⟩
  · rename_i h
    refine ⟨fun hm => ?_,fun hh => (h hh.1).elim⟩
    exfalso
    apply (Routing.mismatch_iff _ _ _ _).mp hm
    exact congrArg answer (render_mask _ _ _ _ _ (traceMask_matches _ _ (success avail i))).symm

variable (raw : Law (Sample n)) (hp : 0 < weight (prepare avail raw))
local notation "Phi" => readyLaw (prepare avail raw) hp

theorem raw_charge :
    let G := Provider.failed (entries avail) (bank avail)
    let Δ := different (entries avail) (pos avail) (bank avail) fb (plansOf avail fb)
    weight (prepare avail raw) * ((Phi).mass G + (Phi).mass (fun i => ¬ G i ∧ Δ i)) =
      raw.mass (overflow avail) := by
  intro G Δ
  have hz : (Phi).mass (fun i => ¬ G i ∧ Δ i) = 0 := by
    apply AspisRR.RealHidden.mass_zero
    exact fun i h => h.1 (different_only avail fb i h.2)
  rw [hz,add_zero]
  have ha := Native.admit_mass Phi (prepare avail raw) _ (ready_identity _ hp) (onReady G)
  have hn : (prepare avail raw).mass (Native.abortPart (onReady G)) = 0 := by
    apply AspisRR.RealHidden.mass_zero
    intro out h
    cases out <;> exact h
  rw [hn,zero_add] at ha
  refine ha.symm.trans ?_
  rw [prepare,mass_expectation,expectation_push,mass_expectation]
  apply congrArg (expectation raw)
  funext x
  by_cases h : 0 < (schedule avail x).length
  · simp only [classify,dite_eq_left h,onReady,G,failed_iff]
  · have ho : ¬ overflow avail x := by
      rintro ⟨j,_⟩
      exact h (Nat.zero_lt_of_lt j.isLt)
    simp [classify,h,onReady,ho]

#print axioms failed_iff
#print axioms different_only
#print axioms mismatch_iff
#print axioms raw_charge
end AspisE2E.F2Average.Source
