import ComposeCheckZeroSampleAvoid
import ComposeCheckZeroDrawAddresses

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

theorem finiteOracle_else {I : Type} (addr : I → Bytes) (answer : I → State)
    (fallback : Hash) (b : Bytes) (hb : ∀ i, addr i ≠ b) :
    finiteOracle addr answer fallback b = fallback b := by
  unfold finiteOracle
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact (hb i hi).elim
  · rfl

/-- Both semantic draws are realizable by the actual six queries, with six
pairwise distinct answers outside prior values. This is an oracle suffix;
it does not assert that a prelude reaches the received initial state. -/
theorem exists_two_draw_oracle (x : AspisRR.Public) (s : State) (lam chi : Q4)
    (fallback : Hash) (used : Finset State) (room : used.card + 6 < 2^128) :
    ∃ (H : Hash) (u0 s1 u1 : State),
      (Semantic.step x H s 0 0 []).value = lam ∧
      (Semantic.step x H (Semantic.step x H s 0 0 []).state 1 0 []).value = chi ∧
      (∀ i, H (twoDrawAddresses x s u0 s1 u1 i) ∉ used) ∧
      Set.InjOn H (Set.range (twoDrawAddresses x s u0 s1 u1)) ∧
      (∀ b, (∀ i, twoDrawAddresses x s u0 s1 u1 i ≠ b) → H b = fallback b) := by
  let qs : Fin 6 → Q4 := ![Semantic.zero,lam,Semantic.zero,Semantic.zero,chi,Semantic.zero]
  obtain ⟨answers,hinj,hsample,havoid⟩ := samples_avoiding 6 qs used room
  let addr := twoDrawAddresses x s (answers 0) (answers 2) (answers 3)
  have ha : Function.Injective addr := twoDrawAddresses_injective x s (answers 0) (answers 2) (answers 3)
    (fun he => (by decide : (0 : Fin 6) ≠ 3) (hinj he))
  let H := finiteOracle addr answers fallback
  have hH : ∀ i, H (addr i) = answers i := finiteOracle_at addr answers fallback ha
  have hvec : twoDrawAnswers (answers 0) (answers 1) (answers 2) (answers 3) (answers 4) (answers 5) = answers := by
    funext i
    fin_cases i <;> rfl
  have hdraw := two_draws_exact x H s (answers 0) (answers 1) (answers 2) (answers 3) (answers 4) (answers 5)
    (fun i => (hH i).trans (congrFun hvec i).symm)
  refine ⟨H,answers 0,answers 2,answers 3,?_,?_,?_,?_,?_⟩
  · exact hdraw.1.trans (hsample 1)
  · exact hdraw.2.2.1.trans (hsample 4)
  · intro i
    rw [hH]
    exact havoid i
  · intro b hb c hc he
    obtain ⟨i,rfl⟩ := hb
    obtain ⟨j,rfl⟩ := hc
    rw [hH,hH] at he
    exact congrArg addr (hinj he)
  · intro b hb
    exact finiteOracle_else addr answers fallback b hb

#print axioms finiteOracle_else
#print axioms exists_two_draw_oracle
end PTOP.ComposeCheckZero
end
