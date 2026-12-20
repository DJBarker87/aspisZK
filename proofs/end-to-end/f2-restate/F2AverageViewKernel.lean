import F2AverageViewSeed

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

abbrev Shared (dom : Finset Bytes) (n : Nat) := (↥dom → State) × (Fin n → PC50)

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {m : Nat} {pivot : Fin 10 → Bool}
variable (P : Fin m → PublicProtocol pivot K E)
variable (dom : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)

def rebuild (v : Shared dom n) (pad : Fin n → Padding P)
    (real : Fin n → Multi.TableSeed P) :=
  MultiRpl.drawOfInd P dom n rest v.1 real (fun i => assemble P (v.2 i) (pad i))

/-- The same simulator sequence is used twice. No real sequence is needed. -/
def visible (v : Shared dom n) (pad : Fin n → Padding P) :
    WView Bytes State (Multi.TableSeed P) :=
  let seq := MultiCampaign.seedAt P rest.tailSeed (fun i => assemble P (v.2 i) (pad i))
  ⟨fun q => if h : q ∈ dom then v.1 ⟨q,h⟩ else rest.outside q, seq, seq, rest.own⟩

theorem visible_rebuild (v : Shared dom n) (pad : Fin n → Padding P)
    (real : Fin n → Multi.TableSeed P) :
    visible P dom n rest v pad = wview (rebuild P dom n rest v pad real) := rfl

theorem shared_rebuild (v : Shared dom n) (pad : Fin n → Padding P)
    (real : Fin n → Multi.TableSeed P) :
    walletDrawView P dom n (rebuild P dom n rest v pad real) = v := by
  apply Prod.ext
  · funext q
    simp only [walletDrawView, rebuild, MultiRpl.drawOfInd, MultiCampaign.drawOf,
      dite_eq_left q.property]
  · funext i
    simp only [walletDrawView, rebuild, MultiRpl.drawOfInd, MultiCampaign.seedAt,
      dite_eq_left i.isLt, assemble]

theorem split_draw (wallet : Law PC50)
    (test : Draw Unit Bytes State (Multi.TableSeed P) → ℚ) :
    expectation (MultiRpl.lawInd P dom n rest wallet) test =
      expectation (walletViewLaw dom n wallet) (fun v =>
        expectation (tapeLaw (padLaw P wallet) n) (fun pad =>
          expectation (tapeLaw (Multi.tableSeedLaw P wallet) n)
            (fun real => test (rebuild P dom n rest v pad real)))) := by
  rw [MultiRpl.lawInd_expectation]
  simp only [walletViewLaw, expectation_bind, expectation_push]
  apply congrArg (expectation (uniformLaw (↥dom → State)))
  funext table
  rw [ManySpend.FiniteLaw.expectation_comm, split_seed P wallet]
  rfl

#print axioms visible_rebuild
#print axioms shared_rebuild
#print axioms split_draw

end AspisE2E.F2Average.Sim
