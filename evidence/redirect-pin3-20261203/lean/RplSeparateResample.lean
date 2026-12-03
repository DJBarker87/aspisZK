import RplSwapResample
import RplLawInterface
import AspisRRBlitzGlueAudit
import RplTransport

noncomputable section
open Classical
namespace ManySpend.PublicCampaign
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
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.FiniteLaw
open scoped BigOperators
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PTOP.AspisPrivacyCertificate62


open AspisRR.RealCoupling AspisRR.RealHidden AspisRR.RealStatement AspisRR.RealAssemble AspisRR.BlitzGlue
open ManySpend.RplProduct

/-- The uniform carrier oracle with the original fixed outside answers. -/
def oracleLawInd (D : Finset Bytes) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) : Law (Bytes → State) :=
  push (FiniteLaw.uniformLaw (↥D → State)) (fun table q => if h : q ∈ D then table ⟨q,h⟩ else rest.outside q)

/-- The actual simulator phase-pair marginal, including the fixed tail. -/
def coinsLawInd (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) (k : Nat) : Law (S pivot g base words layout tower ext terminal queryPoint foldPoint × S pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  push (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun sim =>
    (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim k, seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim k))

theorem lawInd_oracleResample (D : Finset Bytes) (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) :
    OracleResample (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) (oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint D rest) := by
  intro ev
  change (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass ev =
    expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) (fun d =>
      (oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint D rest).mass (fun H => ev {d with oracle := H}))
  simp only [mass_expectation, lawInd_expectation, oracleLawInd, expectation_push]
  have replaceOracle (table fresh : ↥D → State) (real sim : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
      {drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim with
        oracle := fun q => if h : q ∈ D then fresh ⟨q,h⟩ else rest.outside q} =
      drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest fresh real sim := rfl
  simp only [replaceOracle, expectation_const]
  rw [expectation_comm (FiniteLaw.uniformLaw (↥D → State)) (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)]
  apply congrArg (expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
  funext real
  exact expectation_comm (FiniteLaw.uniformLaw (↥D → State)) (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
    (fun table sim => indicator (ev (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim)))

theorem lawInd_coinResample (D : Finset Bytes) (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) :
    CoinResample (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) (coinsLawInd pivot g base words layout tower ext terminal queryPoint foldPoint n rest wallet) := by
  intro k ev
  change (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass ev =
    expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) (fun d =>
      (coinsLawInd pivot g base words layout tower ext terminal queryPoint foldPoint n rest wallet k).mass (fun sig => ev (setCoins d k sig)))
  simp only [mass_expectation, lawInd_expectation, coinsLawInd, expectation_push]
  have replaceCoins (table : ↥D → State) (real sim fresh : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
      setCoins (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim) k
        (seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed fresh k, seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed fresh k) =
      drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real (resampleTape k sim fresh) :=
    setOC_drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table table real sim fresh k
  simp only [replaceCoins]
  apply congrArg (expectation (FiniteLaw.uniformLaw (↥D → State)))
  funext table
  apply congrArg (expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
  funext real
  exact tape_redraw_nat (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n k
    (fun sim => indicator (ev (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim)))

/-- jlawInd is precisely the independent oracle × simulator-pair marginal,
in the extensional sense needed by every mass-based soundness premise. -/
theorem jlawInd_product_expectation (D : Finset Bytes) (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (k : Nat) (test : AspisRR.RealSwap.CallDraw Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    expectation (jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k) test =
      expectation (oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint D rest) (fun H =>
        expectation (coinsLawInd pivot g base words layout tower ext terminal queryPoint foldPoint n rest wallet k) (fun sig => test (H,sig))) := by
  simp only [jlawInd, oracleLawInd, coinsLawInd, expectation_bind, expectation_push]
  rfl

variable (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore
  (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50 (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
  (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit (S pivot g base words layout tower ext terminal queryPoint foldPoint))
  (D : Finset Bytes) (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
  (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)

/-- Exact interface requested by the soundness lane, old experiment first. -/
theorem existingWalletProductTransport :
    ExistingWalletProductTransport RP env () C
      (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) := by
  intro test
  have h := lawInd_execution_mass pivot g base words layout tower ext terminal queryPoint foldPoint RP env (fun _ => .real) D n rest C wallet ()
    (fun run => test (visible (entries run.journal)))
  change (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => test (visible (entries (pexecution RP env .real () C d).journal))) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => test (visible (entries (pexecution RP env .real () C d).journal))) at h
  simp only [(pexecution_real RP env () C _).2.1] at h
  exact h.symm

/-- Exact VisibleTransportFor transfer. This transports a bound, it does not
hide its original premise; the concrete headline supplies that premise. -/
theorem visibleTransportFor_ind (eps : ℚ)
    (h : VisibleTransportFor RP env () (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) C eps) :
    VisibleTransportFor RP env () (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) C eps := by
  intro test
  have re := lawInd_execution_mass pivot g base words layout tower ext terminal queryPoint foldPoint RP env (fun _ => .real) D n rest C wallet ()
    (fun run => test (pobservation run))
  have si := lawInd_execution_mass pivot g base words layout tower ext terminal queryPoint foldPoint RP env (fun _ => .simulated) D n rest C wallet ()
    (fun run => test (pobservation run))
  have obs (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :
      pobservation (pexecution RP env .real () C d) = observation (execution RP.base env .real () C d) := by
    unfold pobservation observation
    rw [(pexecution_real RP env () C d).1, (pexecution_real RP env () C d).2.1]
  change (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => test (pobservation (pexecution RP env .real () C d))) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => test (pobservation (pexecution RP env .real () C d))) at re
  simp only [obs] at re
  change (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => test (pobservation (pexecution RP env .simulated () C d))) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => test (pobservation (pexecution RP env .simulated () C d))) at si
  change distributionDistance _ _ ≤ eps
  rw [re, si]
  exact h test

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.lawInd_oracleResample
#print axioms ManySpend.PublicCampaign.lawInd_coinResample
#print axioms ManySpend.PublicCampaign.jlawInd_product_expectation
#print axioms ManySpend.PublicCampaign.existingWalletProductTransport
#print axioms ManySpend.PublicCampaign.visibleTransportFor_ind
