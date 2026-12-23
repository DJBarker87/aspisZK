import BitReversalCore8
import WorkerEquivalence
import ClientPublic
import ClientExecution
import Bound15

noncomputable section
namespace V2.ClientProof
open Aeneas Aeneas.Std Result Coupling Coupling.Fifteen Sound.RO Sound.RO.Exchange
open ZK3.Campaign.Seeded.Online MultiRho3
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Unconditional proof of `BitReversalTotal` (`V2.ClientProof.Interval.reversals`),
completely eliminating the `reversals` hypothesis from `clientSeven`. -/
theorem bitReversalTotal_proved : V2.ClientProof.Interval.reversals :=
  ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩

/-- Unconditional proof of `Workspace.requiredCalls` with zero external axioms. -/
theorem requiredCalls_proved
    (H : MultiRho3.Hash) (s : CPublic) (t : CTrace) (seed : Interval.Seed) :
    Workspace.requiredCalls H s t seed :=
  fun _ _ _ _ => bitReversalTotal_proved

#print axioms bitReversalTotal_proved
#print axioms requiredCalls_proved
end V2.ClientProof
