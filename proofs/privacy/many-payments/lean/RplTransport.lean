import RplLawInd
import RplTapeProduct
import RplScheduledCongr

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


def realMode : World → Bool | .real => true | .simulated => false

variable (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore
  (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50 (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
  (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit (S pivot g base words layout tower ext terminal queryPoint foldPoint))
  (mode : Nat → World) (D : Finset Bytes) (n : Nat)
  (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (table : ↥D → State)
  (real sim : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
  (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)

/-- A scheduled run sees exactly one complete record per ordinal. This is
structural and holds for any provider of these types, including RP_L. -/
theorem selected_draw_trace (c : Unit) (st ss : WalletStore) (i j o : Nat) :
    pscheduled RP env mode (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim) C c st ss i j o =
    pscheduled RP env mode (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
      (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim)) C c st ss i j o := by
  apply Rpl.scheduled_active_records RP env mode
    (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim)
    (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
      (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim)) rfl rfl
  · intro k hk
    constructor <;> simp [drawOfInd, drawOf, seedAt, RplProduct.selectTape, hk, realMode]
  · intro k hk
    constructor <;> simp [drawOfInd, drawOf, seedAt, RplProduct.selectTape, hk, realMode]

theorem selected_draw_execution (c : Unit) :
    pscheduledExecution RP env mode c C (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim) =
    pscheduledExecution RP env mode c C (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
      (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim)) := by
  unfold pscheduledExecution
  rw [selected_draw_trace pivot g base words layout tower ext terminal queryPoint foldPoint RP env mode D n rest table real sim C]
  rfl

/-- Factorization form: every test that reads the selected stream has the
same law, jointly with the unchanged oracle and observer coordinates. -/
theorem lawInd_factor_expectation (wallet : Law PC50)
    (test : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ)
    (factor : ∀ table real sim,
      test (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim) =
      test (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table
        (RplProduct.selectTape (fun k => realMode (mode k.val)) real sim))) :
    expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) test =
    expectation (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) test := by
  simp only [lawInd_expectation, law, expectation_bind, expectation_push]
  apply congrArg (expectation (uniformLaw (↥D → State)))
  funext table
  simp only [factor]
  exact RplProduct.tape_select (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n
    (fun k => realMode (mode k.val)) (fun tape => test (drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table tape))

/-- Arbitrary joint event on the oracle, own coins and complete execution.
This applies to every provider, hence both RP and RP_L, and both constant
worlds as well as every mixed schedule. -/
theorem lawInd_joint_execution_mass (wallet : Law PC50) (c : Unit)
    (event : (Bytes → State) → (Nat → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      PRun AspisRR.Public Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => event d.oracle d.ownCoins (pscheduledExecution RP env mode c C d)) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => event d.oracle d.ownCoins (pscheduledExecution RP env mode c C d)) := by
  simp only [mass_expectation]
  apply lawInd_factor_expectation pivot g base words layout tower ext terminal queryPoint foldPoint mode D n rest wallet
  intro table real sim
  rw [selected_draw_execution pivot g base words layout tower ext terminal queryPoint foldPoint RP env mode D n rest table real sim C c]
  rfl

/-- Exact law transport for every schedule, campaign and event on the entire
execution, with no horizon, capacity, freshness or validity side condition. -/
theorem lawInd_execution_mass (wallet : Law PC50) (c : Unit)
    (event : PRun AspisRR.Public Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => event (pscheduledExecution RP env mode c C d)) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass (fun d => event (pscheduledExecution RP env mode c C d)) :=
  lawInd_joint_execution_mass pivot g base words layout tower ext terminal queryPoint foldPoint RP env mode D n rest C wallet c (fun _ _ => event)

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.selected_draw_trace
#print axioms ManySpend.PublicCampaign.selected_draw_execution
#print axioms ManySpend.PublicCampaign.lawInd_execution_mass

#print axioms ManySpend.PublicCampaign.lawInd_factor_expectation
#print axioms ManySpend.PublicCampaign.lawInd_joint_execution_mass
