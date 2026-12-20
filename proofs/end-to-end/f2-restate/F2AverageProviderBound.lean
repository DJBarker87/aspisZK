import F2AverageProviderPlan
import F2AverageRowFinal

/-! Compare the same finite test for any supplied view with the forest
candidate. Keep differences between views when applying this to a
distinct wallet implementation. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Provider
open Classical F2Fac F2Night F2Morning WitnessHardnessN1
open ManySpend.Multi (CompiledPayment)
open PTOP.R2L HonestCall
open UtxoConservation (epsP2Coll)

def margin (N : Nat) : ℚ := 255/2^223 + 575*(N:ℚ)/2^142 +
  3*(N:ℚ)*(2^113+2^33-(N:ℚ))/2^249

theorem budget (N : Nat) (hn : N ≤ 2^113+2^33) :
    epsP2Coll N + epsB4 (2^20) N + margin N ≤
      (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  have hq : (N:ℚ) ≤ 2^113+2^33 := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg N)
  norm_num [margin,epsB4,epsKeyRec,p8,epsP2Coll,MerkleForest.poseidon2BirthdayBound,
    MerkleForest.poseidon2DigestCard]
  linarith only [h2,Nat.cast_nonneg (α := ℚ) N]

variable {I : Type} (Phi : HonestCall.Law I) (sched : I → List CompiledPayment)
    (hn : ∀ i, 0 < (sched i).length)
    (rs : ∀ i, ∀ j : Fin (sched i).length, Record (sched i)[j])
    (fb : Fin (2^20) → PreparedWalletPlan)
    (p : Fin (2^20) → I → PreparedWalletPlan)

def candidate (u : Fin (2^20)) (i : I) :=
  forestPlan (sched i) (hn i) (rs i) (scheduleTraceKey sched hn i u) (fb u)

def failed (i : I) := ∃ j, fault (sched i)[j] (rs i j)

def different (i : I) := ∃ u,
  let k := scheduleTraceKey sched hn i u
  Routing.render (p u i) k ≠ Routing.render (candidate sched hn rs fb u i) k

def bad (i : I) := ∃ u, Routing.mismatch (sched i) (hn i) (p u i)
    (scheduleTraceKey sched hn i u)

theorem compare (hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
    I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) :
    Phi.mass (bad sched hn p) ≤ Phi.mass (failed sched rs) +
      Phi.mass (fun i => ¬ failed sched rs i ∧ different sched hn rs fb p i) := by
  apply le_trans _ (AspisRR.RealComposition.mass_or_le Phi _ _)
  apply AspisRR.RealDelivered.mass_mono_support
  rintro i hi ⟨u,hu⟩
  by_cases h : failed sched rs i
  · exact Or.inl h
  refine Or.inr ⟨h,u,fun he => ?_⟩
  have hm : Routing.mismatch (sched i) (hn i) (candidate sched hn rs fb u i)
      (scheduleTraceKey sched hn i u) := by
    rw [Routing.mismatch_iff,← he]
    exact (Routing.mismatch_iff _ _ _ _).mp hu
  obtain ⟨j,_,hj⟩ := forest_mismatch _ _ (rs i) _ (fb u) (hc i hi) hm
  exact h ⟨j,hj⟩

theorem candidate_bound (hc : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
    I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) :
    Phi.mass (bad sched hn (candidate sched hn rs fb)) ≤ Phi.mass (failed sched rs) := by
  apply AspisRR.RealDelivered.mass_mono_support
  rintro i hi ⟨u,hu⟩
  obtain ⟨j,_,hj⟩ := forest_mismatch _ _ (rs i) _ (fb u) (hc i hi) hu
  exact ⟨j,hj⟩

#print axioms budget
#print axioms compare
#print axioms candidate_bound
end AspisE2E.F2Average.Provider
