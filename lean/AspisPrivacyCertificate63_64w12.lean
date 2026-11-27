import AspisPrivacyCertificate63_64w11

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The base native log fits the COMMON position tape. All cross-site
separations are supplied by the compiled native frame injectivity theorem. -/
theorem collisionTape_fits64 (x : AspisRR.Public) (v : Fin 256)
    (guard_added : sourcePublicCheck x = true) :
    memoFits64 (fun b => b = x.pubBytes) (fun _ => word36s 7) (tapeOf58 collisionTape64)
      (fun _ => none) 0 (collisionLog64 x v) := by
  let a : Fin 7 → Bytes := fun i => (collisionFrame64 x v i).address
  have inj : Function.Injective a := collisionFrame_injective64 x v guard_added
  have eq (i j : Fin 7) : a i = a j ↔ i = j := inj.eq_iff
  have pub : x.pubBytes = a 0 := rfl
  rw [pub]
  change memoFits64 (fun b => b = a 0) (fun _ => word36s 7) (tapeOf58 collisionTape64) (fun _ => none) 0
    [(a 0,word36s 7),(a 1,rejectBlock64),(a 2,word36s 5),(a 3,rejectBlock64),(a 4,rejectBlock64),
     (a 0,word36s 7),(a 5,rejectBlock64),(a 6,word36s 5),(a 3,rejectBlock64),(a 4,rejectBlock64)]
  simp [memoFits64,put,eq,tapeOf58,collisionTape64]

#print axioms collisionTape_fits64
end PTOP.AspisPrivacyCertificate62
