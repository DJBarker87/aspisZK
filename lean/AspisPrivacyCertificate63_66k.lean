import AspisPrivacyCertificate63_66j

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- At the unchanged endpoint the terminal reservation precommit is a cache
reread, so its physical position six cannot be selected as a consumed slot. -/
theorem retry_discarded66 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    ¬tapeConsumed64 s0 retryStore66 publish0 (fun _ => word36s 7) (retryPoint66 false) 6 := by
  let S := fun b => b = s0.publicInput.pubBytes
  let H := sharedHash62 s0 retryStore66 (fun _ => word36s 7)
  let U := tapeOf58 (retryPoint66 false)
  let s := withCoins50 s0 (jointCoins62 (retryPoint66 false))
  let a : Fin 6 → Bytes := fun i => (retryFrame66 s0.publicInput s0.variant i).address
  have guard : sourcePublicCheck s0.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have inj : Function.Injective a := retryFrame_injective66 s0.publicInput s0.variant guard
  have eq (i j : Fin 6) : a i = a j ↔ i = j := inj.eq_iff
  have flags : (AspisRR.Round147.trace S H U
      (hitCode62 s0 retryStore66 publish0 (jointCoins62 (retryPoint66 false))) (fun _ => none) 0).map Prod.snd =
      logConsumed66 S (fun _ => none) (retryLog66 s0.publicInput s0.variant false) := by
    rw [hitCode_def63]
    unfold extendedCode62
    rw [trace_outputProgram66,erase_honest38]
    have native := trace_fits66 S H (retryHash66 s0.publicInput s0.variant) U
      (honestCallGuarded21 s retryStore66) (fun _ => none) 0
      (retry_native_fits66 s0 precheck_added available0_added available1_added false)
    rw [(native_retry66 s0 precheck_added available0_added available1_added false).1] at native
    exact native
  have concrete : logConsumed66 S (fun _ => none) (retryLog66 s0.publicInput s0.variant false) =
      [false,true,true,true,true,false,false] := by
    rw [retryLog_explicit66 _ _ guard false]
    change logConsumed66 (fun b => b = a 0) (fun _ => none)
      [(a 0,word36s 7),(a 1,indexState66 1),(a 2,indexState66 2),(a 3,rejectBlock64),
       (a 4,secondReject66),(a 0,word36s 7),(a 1,indexState66 1)] = _
    simp [logConsumed66,put,eq]
  rw [concrete] at flags
  have at6 := congrArg (fun l : List Bool => l[6]?) flags
  simp only [List.getElem?_map] at at6
  intro consumed_added
  change ((AspisRR.Round147.trace S H U
    (hitCode62 s0 retryStore66 publish0 (jointCoins62 (retryPoint66 false))) (fun _ => none) 0)[6]?).map Prod.snd = some true at consumed_added
  rw [consumed_added] at at6
  cases at6

#print axioms retry_discarded66
end PTOP.AspisPrivacyCertificate62
