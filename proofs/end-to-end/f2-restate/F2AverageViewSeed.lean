import F2AverageViewZip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisE2E.F2Average.Sim
open F2Morning HonestCall
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open V1Close (PublicProtocol)
open AspisRR.RealWitnessGame
open Classical

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {m : Nat} {pivot : Fin 10 → Bool}
variable (P : Fin m → PublicProtocol pivot K E)

abbrev Padding := PC50 × (∀ i, Multi.TapeFor P i)

def padLaw (wallet : Law PC50) : Law (Padding P) :=
  bind wallet (fun real => push (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P))
    (Prod.mk real))

def assemble (sim : PC50) (pad : Padding P) : Multi.TableSeed P :=
  ⟨pad.1, sim, pad.2⟩

theorem split_seed (wallet : Law PC50) (n : Nat) (test : (Fin n → Multi.TableSeed P) → ℚ) :
    expectation (tapeLaw (Multi.tableSeedLaw P wallet) n) test =
      expectation (tapeLaw wallet n) (fun sims => expectation (tapeLaw (padLaw P wallet) n)
        (fun pads => test (fun i => assemble P (sims i) (pads i)))) := by
  apply tape_zip wallet (padLaw P wallet) _ (assemble P)
  intro f
  simp only [Multi.tableSeedLaw, padLaw, expectation_bind, expectation_push]
  rw [ManySpend.FiniteLaw.expectation_comm wallet wallet]
  rfl

#print axioms split_seed

end AspisE2E.F2Average.Sim
