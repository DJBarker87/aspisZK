import AspisPrivacyCertificate63_69bo
import AspisPrivacyCertificate63_69ba
import AspisPrivacyCertificate63_69dx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 material33

/-- The original reached relation fixes the initial store at the initial
attempt. ADDED reachability is the native threaded-store relation. -/
theorem reached_initial_store69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store target : Store)
    (reached_added : Reached35 H s fuel start store start target) : target = store := by
  obtain ⟨m,index_added,store_added⟩ := reached_threaded35 H s fuel start store start target reached_added
  have zero_added : m = 0 := by omega
  subst m
  exact store_added

/-- Actual first-attempt material entry is invariant under the native
class. ADDED precheck/class facts are local; both initial reaches and
threaded-store identities are supplied. -/
theorem first_material_same_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    Nonempty (MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store) s0.publicInput) ↔
    Nonempty (MaterialEntry35 (nativeHash68 s0 store x v)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data 0 store) s0.publicInput) := by
  have material_added := native_material_same_class69 s0 store x u v 0 precheck_added class_added
  constructor
  · intro entry_added
    obtain ⟨target,reached_added,right_entry_added⟩ := material_added.mp ⟨store,.here 7 0 store,entry_added⟩
    have store_added := reached_initial_store69 _ _ 8 0 store target reached_added
    rw [store_added] at right_entry_added
    exact right_entry_added
  · intro entry_added
    obtain ⟨target,reached_added,left_entry_added⟩ := material_added.mpr ⟨store,.here 7 0 store,entry_added⟩
    have store_added := reached_initial_store69 _ _ 8 0 store target reached_added
    rw [store_added] at left_entry_added
    exact left_entry_added

/-- First entropy-success existence is class invariant, with the initial
reach supplied internally. No Good, tape or output premise is added. -/
theorem first_entropy_same_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    (∃ sec, getSecrets ((withCoins50 s0 (jointCoins62 u)).data 0).coins
      ((withCoins50 s0 (jointCoins62 u)).data 0).available = .ok sec) ↔
    (∃ sec, getSecrets ((withCoins50 s0 (jointCoins62 v)).data 0).coins
      ((withCoins50 s0 (jointCoins62 v)).data 0).available = .ok sec) := by
  have live_added := native_live_same_class69 s0 store x u v 0 precheck_added class_added
  constructor
  · rintro ⟨sec,entropy_added⟩
    obtain ⟨target,sec',_,right_added⟩ := live_added.mp ⟨store,sec,.here 7 0 store,entropy_added⟩
    exact ⟨sec',right_added⟩
  · rintro ⟨sec,entropy_added⟩
    obtain ⟨target,sec',_,left_added⟩ := live_added.mpr ⟨store,sec,.here 7 0 store,entropy_added⟩
    exact ⟨sec',left_added⟩

#print axioms reached_initial_store69
#print axioms first_material_same_class69
#print axioms first_entropy_same_class69
end PTOP.AspisPrivacyCertificate62
