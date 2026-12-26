import Invocation
import ClientHooks
noncomputable section
namespace V2.ClientProof.Runtime
open Aeneas Aeneas.Std Coupling Coupling.Fourteen.Worker Coupling.Fifteen
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online MultiRho3
open AspisV2Client.f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {I : Type} (H : MultiRho3.Hash) (io : Store.DurableStorage)
  (mode : wallet_driver.Selected)
  (args : I → Args) (st : I → CPublic) (tr : I → CTrace)
  (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
  (plans : I → Digest → Client.Disk → PMF (Fin 8 → Plan))

structure Callbacks (I : Type) where
  large : SharedLoPoints
  small : SharedLoPoints
  hash : Host
  submit : I → Digest → Client.Disk → Fin 8 → Plan → Driver.Submit

variable (cb : Callbacks I)

-- The store hook already consumes the reservation. This continuation receives
-- its successful reply once, without performing a second append.
def execution : Client.Hooks I :=
  { hooks H io mode args st tr alloc plans with
    attempt := fun j s d i plan =>
      .ok (serial (Coordinator.finish (Driver.attempt H (cb.submit j s d i plan)
        (st j) (tr j) (block (attemptSeed H s i)) cb.large cb.small cb.hash
        (fun _ => .ok (.Ok (some mode)))))) }

def publication := ∀ j s d i plan,
  Driver.Published H (alloc j s d i) mode (cb.submit j s d i plan) plan

theorem executionEq (published : publication H mode alloc cb)
    (ready : ∀ j s d i, Dispatch.prepared H (alloc j s d i) (st j) (tr j) (block (attemptSeed H s i))) :
    execution H io mode args st tr alloc plans cb = hooks H io mode args st tr alloc plans := by
  dsimp only [execution,hooks]
  congr 1
  funext j s d i plan
  have delivered := Driver.delivered _ _ _ _ _ (published j s d i plan)
  simp only [scheduleAt]
  rw [Driver.accepted _ _ _ _ _ _ _ _ _ _ delivered (ready j s d i) _ rfl,
    Dispatch.sequential _ _ _ _ _ _ (ready j s d i)]

#print axioms executionEq
end V2.ClientProof.Runtime
