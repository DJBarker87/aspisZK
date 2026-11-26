import AspisPrivacyCertificate63_64w14

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP PTOP.AspisPrivacyCertificate56gP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The common tape's first expansion address is actually hidden in the
terminal call. ADDED inputs are admission and the two availability bits. -/
theorem collision_expansion_hidden64 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 [] publish0 (sharedHash62 s0 [] (fun _ => word36s 7)) collisionTape64)
      (ExtraFrame.expand false (word36s 5) 0).address := by
  let a : Fin 7 → Bytes := fun i => (collisionFrame64 s0.publicInput s0.variant i).address
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have inj : Function.Injective a := collisionFrame_injective64 s0.publicInput s0.variant guard
  have eq (i j : Fin 7) : (collisionFrame64 s0.publicInput s0.variant i).address =
      (collisionFrame64 s0.publicInput s0.variant j).address ↔ i = j := inj.eq_iff
  have ne : a 3 ≠ s0.publicInput.pubBytes := by
    change a 3 ≠ a 0
    exact fun same_added => (by decide : (3 : Fin 7) ≠ 0) (inj same_added)
  have terminal := sim_fits_terminal64 s0 [] publish0 (fun _ => word36s 7) collisionTape64
    (collisionHash64 s0.publicInput) .entropyZero
    (collision_native_fits64 s0 precheck_added available0_added available1_added)
    (native_collision_call64 s0 precheck_added available0_added available1_added).2.1
  refine ⟨ne,?_,?_⟩
  · rw [sim_collision_log64 s0 publish0 precheck_added available0_added available1_added]
    change AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes) (collisionLog64 s0.publicInput s0.variant) (a 3) ≠ none
    simp [AspisRR.Round139.freshCache,AspisRR.Round139.cache,ne,collisionLog64,put,a,eq]
  · rw [terminal]
    simp only [outputReads62,List.not_mem_nil,false_implies,implies_true]

/-- Any covered inventory must select one of the two ACTUAL seed-answer
positions on this tape. No stability or AddressOnly assumption is needed. -/
theorem collision_cover_forces_seed64 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 []) → State) → (J57 → State) → Finset J57)
    (cover_added : SelectedCoverRemaining62 s0 [] publish0 actual)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    Sum.inl 2 ∈ actual (fun _ => word36s 7) collisionTape64 ∨
      Sum.inl 7 ∈ actual (fun _ => word36s 7) collisionTape64 := by
  obtain ⟨j,member,window⟩ := selectedCover_hidden64 s0 [] publish0 actual cover_added
    (fun _ => word36s 7) collisionTape64 _
    (collision_expansion_hidden64 s0 publish0 precheck_added available0_added available1_added)
  simp only [windows57] at window
  rw [windows56_frame s0.publicInput (Bool.and_eq_true_iff.mp precheck_added).2
    (.expand false (word36s 5) 0) trivial] at window
  have value : collisionTape64 j = word36s 5 := List.mem_singleton.mp window
  rcases (collisionTape_seed_iff64 j).mp value with rfl | rfl
  · exact Or.inl member
  · exact Or.inr member

#print axioms collision_expansion_hidden64
#print axioms collision_cover_forces_seed64
end PTOP.AspisPrivacyCertificate62
