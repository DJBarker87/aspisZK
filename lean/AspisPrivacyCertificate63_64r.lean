import AspisPrivacyCertificate63_64q
import AspisPrivacyCertificate63_64c

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62

/-- Exact test for accidental value matches: if a selected coin can be changed
arbitrarily without changing the real run or class, this value-matching
candidate admits no stable extension. The three local antecedents are named
ADDED; no witness to them, or real-call counterexample, is asserted here. -/
theorem unused_coin_obstructs_stable_consumed64 {C D Pi : Type} (s0 : CallInputs21 C D)
    (store : Store) (publish0 : Publication → Pi)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (cn : CoinCoord50)
    (member_added : Sum.inr cn ∈ consumedInventory64 s0 store publish0 x u)
    (run_invariant_added : ∀ z : State,
      sim62 s0 store publish0 (sharedHash62 s0 store x) (Function.update u (.inr cn) z) =
        sim62 s0 store publish0 (sharedHash62 s0 store x) u)
    (class_invariant_added : ∀ z : State,
      classMap62 s0 store x u = classMap62 s0 store x (Function.update u (.inr cn) z)) :
    ¬StableRemaining62 s0 store (consumedInventory64 s0 store publish0) ext := by
  intro stable_added
  obtain ⟨z, avoid⟩ := exists_avoid_hidden64 s0 store publish0 x u
  have selection := stable_update64 s0 store (consumedInventory64 s0 store publish0) ext stable_added
    x u (.inr cn) z member_added (class_invariant_added z)
  have selected : Sum.inr cn ∈ consumedInventory64 s0 store publish0 x (Function.update u (.inr cn) z) := by
    rw [selection]
    exact member_added
  have operand_member := (Finset.mem_filter.mp selected).1
  obtain ⟨a, hidden_added, operand_added⟩ := (Finset.mem_filter.mp operand_member).2
  rw [run_invariant_added z] at hidden_added
  apply avoid a hidden_added
  simpa only [Function.update_self,windows57] using operand_added

#print axioms unused_coin_obstructs_stable_consumed64
end PTOP.AspisPrivacyCertificate62
