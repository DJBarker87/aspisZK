import AspisPrivacyCertificate63_66h

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem sim_retry_log66 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) (changed : Bool) :
    (sim62 s0 retryStore66 publish0 (sharedHash62 s0 retryStore66 (fun _ => word36s 7))
      (retryPoint66 changed)).1 = retryLog66 s0.publicInput s0.variant changed := by
  rw [sim_fits_log64 s0 retryStore66 publish0 (fun _ => word36s 7) (retryPoint66 changed)
    (retryHash66 s0.publicInput s0.variant)
    (retry_native_fits66 s0 precheck_added available0_added available1_added changed)]
  exact (native_retry66 s0 precheck_added available0_added available1_added changed).1

theorem sim_retry_terminal66 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) (changed : Bool) :
    (sim62 s0 retryStore66 publish0 (sharedHash62 s0 retryStore66 (fun _ => word36s 7))
      (retryPoint66 changed)).2 = some (.inl .reservation) := by
  exact sim_fits_terminal64 s0 retryStore66 publish0 (fun _ => word36s 7) (retryPoint66 changed)
    (retryHash66 s0.publicInput s0.variant) .reservation
    (retry_native_fits66 s0 precheck_added available0_added available1_added changed)
    (native_retry66 s0 precheck_added available0_added available1_added changed).2.1

theorem retry_same_class66 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    classMap62 s0 retryStore66 (fun _ => word36s 7) (retryPoint66 false) =
      classMap62 s0 retryStore66 (fun _ => word36s 7) (retryPoint66 true) := by
  exact classMap_fits_congr64 s0 retryStore66 (fun _ => word36s 7) (retryPoint66 false) (retryPoint66 true)
    (retryHash66 s0.publicInput s0.variant) (retryHash66 s0.publicInput s0.variant) precheck_added
    (retry_native_fits66 s0 precheck_added available0_added available1_added false)
    (retry_native_fits66 s0 precheck_added available0_added available1_added true)
    ((native_retry66 s0 precheck_added available0_added available1_added false).2.2.trans
      (native_retry66 s0 precheck_added available0_added available1_added true).2.2.symm)

theorem retry_hidden66 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 retryStore66 publish0 (sharedHash62 s0 retryStore66 (fun _ => word36s 7)) (retryPoint66 true))
      (retryFrame66 s0.publicInput s0.variant 5).address := by
  let a : Fin 6 → Bytes := fun i => (retryFrame66 s0.publicInput s0.variant i).address
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have inj : Function.Injective a := retryFrame_injective66 s0.publicInput s0.variant guard
  have eq (i j : Fin 6) : a i = a j ↔ i = j := inj.eq_iff
  have ne : a 5 ≠ s0.publicInput.pubBytes := fun h => (by decide : (5 : Fin 6) ≠ 0) (inj h)
  refine ⟨ne,?_,?_⟩
  · rw [sim_retry_log66 s0 publish0 precheck_added available0_added available1_added true,
      retryLog_explicit66 _ _ guard true]
    change AspisRR.Round139.freshCache (fun b => b = a 0)
      [(a 0,word36s 7),(a 1,indexState66 1),(a 2,indexState66 2),(a 3,rejectBlock64),
       (a 4,secondReject66),(a 0,word36s 7),(a 5,indexState66 6)] (a 5) ≠ none
    simp [AspisRR.Round139.freshCache,AspisRR.Round139.cache,put,eq]
  · rw [sim_retry_terminal66 s0 publish0 precheck_added available0_added available1_added true]
    simp [outputReads62]

theorem retry_hidden_unique66 {C D : Type} (s0 : CallInputs21 C D)
    (guard_added : sourcePublicCheck s0.publicInput = true) (j : J57)
    (window_added : retryPoint66 true j ∈ windows57 s0.publicInput.pubBytes.length j
      (retryFrame66 s0.publicInput s0.variant 5).address) : j = .inr (1,.nonce) := by
  simp only [windows57,retryFrame66] at window_added
  rw [windows56_frame s0.publicInput guard_added
    (.precommit s0.publicInput.pubBytes s0.variant (word36s 7) (word36s 2)) rfl] at window_added
  exact retryPoint_unique_nonce66 j (List.mem_singleton.mp window_added)

theorem retry_answer_changed66 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    (sim62 s0 retryStore66 publish0 (sharedHash62 s0 retryStore66 (fun _ => word36s 7)) (retryPoint66 false)).1[6]?.map Prod.snd ≠
      (sim62 s0 retryStore66 publish0 (sharedHash62 s0 retryStore66 (fun _ => word36s 7)) (retryPoint66 true)).1[6]?.map Prod.snd := by
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  rw [sim_retry_log66 s0 publish0 precheck_added available0_added available1_added false,
    sim_retry_log66 s0 publish0 precheck_added available0_added available1_added true,
    retryLog_explicit66 _ _ guard false,retryLog_explicit66 _ _ guard true]
  intro same_added
  have same : indexState66 1 = indexState66 6 := Option.some.inj same_added
  have byte := congrArg Fin.val (congrFun same 0)
  norm_num [indexState66] at byte

#print axioms sim_retry_log66
#print axioms sim_retry_terminal66
#print axioms retry_same_class66
#print axioms retry_hidden66
#print axioms retry_hidden_unique66
#print axioms retry_answer_changed66
end PTOP.AspisPrivacyCertificate62
