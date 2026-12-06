import AspisPrivacyCertificate63_66g

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem retryLog_explicit66 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (changed : Bool) :
    let a := fun i => (retryFrame66 x v i).address
    retryLog66 x v changed =
      [(a 0,word36s 7),(a 1,indexState66 1),(a 2,indexState66 2),
       (a 3,rejectBlock64),(a 4,secondReject66),(a 0,word36s 7),
       (a (if changed then 5 else 1),if changed then indexState66 6 else indexState66 1)] := by
  cases changed <;>
    simp only [retryLog66,retryFrames66,retryFirstFrames66,reads,List.map_append,
      List.map_cons,List.map_nil,answer,retryHash_values66 x v guard_added,retryValue66,
      Bool.false_eq_true,ite_true,ite_false,List.cons_append,List.nil_append]

/-- The native seven-read log fits the same injective position tape in both
cases. The last ask is a reread only at the unchanged endpoint. -/
theorem retryLog_fits66 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) (changed : Bool) :
    memoFits64 (fun b => b = x.pubBytes) (fun _ => word36s 7) (tapeOf58 (retryPoint66 changed))
      (fun _ => none) 0 (retryLog66 x v changed) := by
  let a : Fin 6 → Bytes := fun i => (retryFrame66 x v i).address
  have inj : Function.Injective a := retryFrame_injective66 x v guard_added
  have eq (i j : Fin 6) : a i = a j ↔ i = j := inj.eq_iff
  rw [retryLog_explicit66 x v guard_added changed]
  change memoFits64 (fun b => b = a 0) (fun _ => word36s 7) (tapeOf58 (retryPoint66 changed))
    (fun _ => none) 0
      [(a 0,word36s 7),(a 1,indexState66 1),(a 2,indexState66 2),
       (a 3,rejectBlock64),(a 4,secondReject66),(a 0,word36s 7),
       (a (if changed then 5 else 1),if changed then indexState66 6 else indexState66 1)]
  cases changed <;> simp [memoFits64,put,eq,tapeOf58,retryPoint66,retryBase66,retryTape66]

theorem retry_native_fits66 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) (changed : Bool) :
    memoFits64 (fun b => b = s0.publicInput.pubBytes)
      (sharedHash62 s0 retryStore66 (fun _ => word36s 7)) (tapeOf58 (retryPoint66 changed))
      (fun _ => none) 0
      (eval (retryHash66 s0.publicInput s0.variant)
        (honestCallGuarded21 (withCoins50 s0 (jointCoins62 (retryPoint66 changed))) retryStore66)).1 := by
  rw [(native_retry66 s0 precheck_added available0_added available1_added changed).1]
  exact retryLog_fits66 s0.publicInput s0.variant (Bool.and_eq_true_iff.mp precheck_added).2 changed

#print axioms retryLog_explicit66
#print axioms retryLog_fits66
#print axioms retry_native_fits66
end PTOP.AspisPrivacyCertificate62
