import MultiRplLaw

/-! Law facts (a) and (b) for `AspisRR.TableEnv.TableLawSpec.ofUniformAndSimSupport`
applied to `ManySpend.MultiRpl.lawInd` and `ManySpend.MultiRpl.oracleLawInd`.

NOTE: Importing `AspisRRTableEnv` alongside `MultiRplLaw` exceeds `-M5000` on import
load alone (`5210220 KiB`, `lean::memory_exception`, exit 134), because `MultiRplLaw`
alone sits at `5016472 KiB` (importing `RplTapeResample`, `RplSwapInterface`, and
`AspisRRBlitzGlueAudit` alongside the `MultiLaw`-only definitions `drawOfInd`, `lawInd`,
`oracleLawInd`). Splitting `drawOfInd`/`lawInd`/`oracleLawInd` into a `MultiLaw`-only
defs module will allow `TableLawSpec.ofUniformAndSimSupport` to be assembled directly
from these two theorems under `-M5000`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical

namespace ManySpend.MultiRpl

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate62

section LawSpec

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)

/-- Law fact (a): for every `dom`, `MultiRpl.oracleLawInd P dom rest` equals the
exact body of `AspisRR.TableEnv.uniformTableOracleLaw dom rest.outside` definitionally (`rfl`). -/
theorem oracleLawInd_eq_uniformTableOracleLaw_body
    (rest : MultiCampaign.Rest P) (dom : Finset Bytes) :
    oracleLawInd P dom rest =
      ManySpend.FiniteLaw.push (ManySpend.FiniteLaw.uniformLaw (↥dom → State))
        (fun table q => if h : q ∈ dom then table ⟨q, h⟩ else rest.outside q) := rfl

/-- Finite, `dom`-independent list of simulator-coin tapes covering the support of
`lawInd P dom n rest wallet`. -/
def simSupportInd (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) :
    List (Nat → Seed P) :=
  ((tapeLaw (Multi.tableSeedLaw P wallet) n).weights.map Prod.fst).map
    (MultiCampaign.seedAt P rest.tailSeed)

private theorem mem_bind_support {A B : Type} (L : Law A) (f : A → Law B) {b : B}
    (hb : b ∈ (bind L f).weights.map Prod.fst) :
    ∃ a ∈ L.weights.map Prod.fst, b ∈ (f a).weights.map Prod.fst := by
  obtain ⟨⟨b', w⟩, hmem, rfl⟩ := List.mem_map.mp hb
  obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp hmem
  obtain ⟨y, hy, heq⟩ := List.mem_map.mp hxy
  cases heq
  exact ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

private theorem mem_push_support {A B : Type} (L : Law A) (f : A → B) {b : B}
    (hb : b ∈ (push L f).weights.map Prod.fst) :
    ∃ a ∈ L.weights.map Prod.fst, f a = b := by
  obtain ⟨⟨b', w⟩, hmem, rfl⟩ := List.mem_map.mp hb
  obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
  cases heq
  exact ⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩

/-- Law fact (b): every draw in the support of `lawInd P dom n rest wallet` has
`simSamplerCoins = simCodeCoins = s` for some `s ∈ simSupportInd P n rest wallet`
(independent of `dom`), and fixed `ownCoins = rest.own`. -/
theorem lawInd_support_simCoins_ownCoins
    (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (dom : Finset Bytes) (d : HonestCall.Draw Unit Bytes State (Seed P))
    (hd : d ∈ (lawInd P dom n rest wallet).weights.map Prod.fst) :
    ∃ s ∈ simSupportInd P n rest wallet,
      d.simSamplerCoins = s ∧ d.simCodeCoins = s ∧ d.ownCoins = rest.own := by
  obtain ⟨table, _, h1⟩ := mem_bind_support _ _ hd
  obtain ⟨real, _, h2⟩ := mem_bind_support _ _ h1
  obtain ⟨sim, hsim, rfl⟩ := mem_push_support _ _ h2
  exact ⟨MultiCampaign.seedAt P rest.tailSeed sim,
    List.mem_map.mpr ⟨sim, hsim, rfl⟩, rfl, rfl, rfl⟩

end LawSpec

end ManySpend.MultiRpl
end

#print axioms ManySpend.MultiRpl.oracleLawInd_eq_uniformTableOracleLaw_body
#print axioms ManySpend.MultiRpl.lawInd_support_simCoins_ownCoins
