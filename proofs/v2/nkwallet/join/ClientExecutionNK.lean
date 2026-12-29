import nkwallet.join.ClientDriverNK
import nkwallet.join.ClientHooksNK

noncomputable section
namespace V2.ClientProof.Runtime.NK
open Aeneas Aeneas.Std Coupling.NK Coupling.NK.Fourteen.Worker Coupling.NK.Fifteen
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online MultiRho3
open AspisV2Client.f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {I : Type} (H : MultiRho3.Hash) (io : Store.DurableStorage)
  (mode : wallet_driver.Selected)
  (args : I → ClientProof.NK.ArgsNK) (st : I → CPublic) (tr : I → CTrace)
  (alloc : I → Digest → Client.Disk → Fin 8 → Dispatch.Allocation)
  (plans : I → Digest → Client.Disk → PMF (Fin 8 → Plan))

structure CallbacksNK (I : Type) where
  large : SharedLoPoints
  small : SharedLoPoints
  hash : Host
  submit : I → Digest → Client.Disk → Fin 8 → Plan → Driver.Submit

variable (cb : CallbacksNK I)

def executionNK : Client.Hooks I :=
  { hooksNK H io mode args st tr alloc plans with
    attempt := fun j s d i plan =>
      .ok (Coupling.Fourteen.Worker.serial (Coordinator.finish (Driver.NK.attemptNK H (cb.submit j s d i plan)
        (st j) (tr j) (V2.Coupling.block (attemptSeed H s i)) cb.large cb.small cb.hash
        (fun _ => .ok (.Ok (some mode)))))) }

def publicationNK := ∀ j s d i plan,
  Driver.Published H (alloc j s d i) mode (cb.submit j s d i plan) (fromNKPlan plan)

theorem executionEqNK (published : publicationNK H mode alloc cb)
    (ready : ∀ j s d i, Dispatch.NK.preparedNK H (alloc j s d i) (st j) (tr j) (V2.Coupling.block (attemptSeed H s i))) :
    executionNK H io mode args st tr alloc plans cb = hooksNK H io mode args st tr alloc plans := by
  dsimp only [executionNK, hooksNK]
  congr 1
  funext j s d i plan
  have delivered := Driver.delivered _ _ _ _ _ (published j s d i plan)
  simp only [scheduleAtNK]
  rw [session plan, serial_toNKSession,
    Driver.NK.acceptedNK _ _ _ _ _ _ _ _ _ _ delivered (ready j s d i) _ rfl,
    ← Dispatch.NK.sequentialNK _ _ _ _ _ (fromNKPlan plan) (ready j s d i),
    Coupling.Fourteen.Worker.session]

end V2.ClientProof.Runtime.NK
#print axioms V2.ClientProof.Runtime.NK.executionEqNK
