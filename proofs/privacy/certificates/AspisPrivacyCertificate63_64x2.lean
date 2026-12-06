import AspisPrivacyCertificate63_64y3

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A fitting native log is exactly the extended simulator's original log.
The single ADDED premise is the deterministic native-log/tape fit. -/
theorem sim_fits_log64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (native : Hash)
    (fits_added : memoFits64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (fun _ => none) 0
      (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1) :
    (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
      (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1 := by
  rw [sim62_log58]
  unfold sim58 AspisRR.Round147.run
  rw [AspisRR.Round146.direct_fresh]
  exact congrArg Prod.fst (memo_eval_fit64 (fun b => b = s0.publicInput.pubBytes)
    (sharedHash62 s0 store x) native (tapeOf58 u)
    (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store) (fun _ => none) 0 fits_added)

#print axioms sim_fits_log64
end PTOP.AspisPrivacyCertificate62
