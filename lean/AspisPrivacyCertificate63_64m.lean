import AspisPrivacyCertificate63_64e
import AspisPrivacyCertificate63_64k

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Rejected public-precheck runs have no reads. ADDED precheck_added names
this branch condition; it does not restrict the admitted-input obligation. -/
theorem precheck_false_log64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = false)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 = [] := by
  rw [sim62_log58]
  have hp : publicPrecheck21 (withCoins50 s0 (fun cn => u (.inr cn))) = false := precheck_added
  have code : honestCallGuarded21 (withCoins50 s0 (fun cn => u (.inr cn))) store =
      .done ⟨store,precheckFailure21 (withCoins50 s0 (fun cn => u (.inr cn))),[]⟩ := by
    unfold honestCallGuarded21
    rw [hp]
    rfl
  unfold sim58
  rw [code]
  unfold AspisRR.Round147.run
  rw [AspisRR.Round146.direct_fresh]
  rfl

/-- In this zero-read branch the candidate really is empty, rather than
being replaced by an unrelated inventory. -/
theorem precheck_operand_empty64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = false)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    operandInventory64 s0 store publish0 x u = ∅ := by
  apply Finset.ext
  intro j
  constructor
  · intro member_added
    obtain ⟨a, hidden, operand⟩ := (Finset.mem_filter.mp member_added).2
    have cache := hidden.2.1
    rw [precheck_false_log64 s0 store publish0 precheck_added x u] at cache
    simp [AspisRR.Round139.freshCache,AspisRR.Round139.cache] at cache
  · intro impossible_added
    simp at impossible_added

/-- All three construction propositions on the rejected-precheck branch.
The admitted-input stability and output/path obligations remain separate. -/
theorem precheck_construction64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = false) :
    StableRemaining62 s0 store (consumedInventory64 s0 store publish0) (emptyExtension64 s0 store) ∧
    SelectedCoverRemaining62 s0 store publish0 (consumedInventory64 s0 store publish0) ∧
    AddressOnlyRemaining62 s0 store publish0
      (selectedCoins63 (consumedInventory64 s0 store publish0))
      (selectedSlots63 (consumedInventory64 s0 store publish0)) := by
  have empty : consumedInventory64 s0 store publish0 = emptyInventory64 s0 store := by
    funext x u
    simp only [consumedInventory64,precheck_operand_empty64 s0 store publish0 precheck_added x u,
      Finset.filter_empty,emptyInventory64]
  rw [empty]
  refine ⟨stable_empty64 s0 store, ?_, addressOnly_empty64 s0 store publish0⟩
  intro x u a hs hc ho
  rw [precheck_false_log64 s0 store publish0 precheck_added x u] at hc
  simp [AspisRR.Round139.freshCache,AspisRR.Round139.cache] at hc

#print axioms precheck_false_log64
#print axioms precheck_operand_empty64
#print axioms precheck_construction64
end PTOP.AspisPrivacyCertificate62
