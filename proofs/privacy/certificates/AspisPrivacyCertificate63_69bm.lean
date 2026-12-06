import AspisPrivacyCertificate63_69bi
import AspisPrivacyCertificate63_69bk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- An actual hidden root-seed read selects the whole non-nonce fill block.
The exact entropy fill and its root coordinate are supplied internally.
ADDED facts are public validity, reachability, material entry and hiddenness. -/
theorem hidden_root_fill_selected69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (target : Store) (guard_added : sourcePublicCheck s0.publicInput = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (entry_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) s0.publicInput)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u)
      (maskFrame (PTOP.ComposeObligations26P.preludeContext26 (nativeHash68 s0 store x u)
        ⟨s0.publicInput,s0.variant⟩ entry_added.sec) entry_added.sec.root).address) :
    Sum.inr (k,CoinField50.root 0) ∈ commonInventory69 s0 store publish0 x u := by
  obtain ⟨i,origin_added⟩ := reached_root_origin69 (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store k target reached_added entry_added
  have value_added := coin_read_coordinate65 (nativeHash68 s0 store x u) s0 store u _ _ _ origin_added
  apply (closed_root69 _ k 0).mpr
  refine ⟨.root i,by simp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hidden_added,?_,True.intro⟩⟩
  refine ⟨?_,?_⟩
  · change u (.inr (k,.root i)) ∈ windows56 s0.publicInput.pubBytes.length _
    rw [value_added,windows56_frame s0.publicInput guard_added _ (show PublicOperands35 s0.publicInput (maskFrame _ _) from True.intro)]
    change entry_added.sec.root ∈ [entry_added.sec.root]
    exact List.mem_singleton_self _
  · change CoinReadOrigin65 (nativeHash68 s0 store x u) _ _ _ (u (.inr (k,.root i))) _
    rw [value_added]
    exact origin_added

#print axioms hidden_root_fill_selected69
end PTOP.AspisPrivacyCertificate62
