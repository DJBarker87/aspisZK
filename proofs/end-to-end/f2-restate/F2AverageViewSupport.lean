import F2AverageViewKernel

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
variable (dom : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)

/-- Literal list support, including zero-weight entries. -/
theorem on_draw (wallet : Law PC50)
    (d : Draw Unit Bytes State (Multi.TableSeed P))
    (hd : d ∈ (MultiRpl.lawInd P dom n rest wallet).weights.map Prod.fst) :
    ∃ pad, visible P dom n rest (walletDrawView P dom n d) pad = wview d := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hu
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hw
  let v : Shared dom n := (t.1,fun i => (s.1 i).simCoins)
  let p : Fin n → Padding P := fun i => ((s.1 i).realCoins,(s.1 i).tapes)
  change ∃ pad, visible P dom n rest
    (walletDrawView P dom n (rebuild P dom n rest v p r.1)) pad =
      wview (rebuild P dom n rest v p r.1)
  rw [shared_rebuild]
  exact ⟨p,visible_rebuild P dom n rest v p r.1⟩

theorem split_view (wallet : Law PC50)
    (test : Shared dom n → WView Bytes State (Multi.TableSeed P) → ℚ) :
    expectation (MultiRpl.lawInd P dom n rest wallet)
      (fun d => test (walletDrawView P dom n d) (wview d)) =
      expectation (walletViewLaw dom n wallet) (fun v =>
        expectation (tapeLaw (padLaw P wallet) n)
          (fun pad => test v (visible P dom n rest v pad))) := by
  rw [split_draw]
  simp only [shared_rebuild, ← visible_rebuild, expectation_const]

#print axioms on_draw
#print axioms split_view

end AspisE2E.F2Average.Sim
