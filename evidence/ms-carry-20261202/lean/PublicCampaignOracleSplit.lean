import PublicCampaignSelected
import FiniteRestOracle
import PublicAverageCongr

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


open ManySpend.FiniteTree
attribute [local irreducible] Finset.univ Fintype.card

/-- Table-independent record constructor. Seeds and the oracle are separate
arguments, so selecting a finite carrier does not sample any answers. -/
def drawOracle (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) :
    HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) where
  family := ()
  oracle := H
  samplerCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  codeCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  simSamplerCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  simCodeCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed seeds
  ownCoins := rest.own

theorem drawOf_oracle (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State) (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table seeds =
    drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds
      (extendTable D rest.outside table) := by
  unfold drawOf drawOracle extendTable
  congr 1
  funext q
  by_cases h : q ∈ D
  · simp only [dif_pos h]
  · simp only [dif_neg h]

/-- Actual campaign law: independent rest first, its outside answers next,
then one uniform candidate-union table and the fresh selected seed. The
candidate set U is permitted to depend on rest but not on those latter draws. -/
theorem law_selected_oracle_split (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (k : Fin n)
    (U : (Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) → Finset Bytes)
    (cover : ∀ other ∈ support
      (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n), U other ⊆ D)
    (event : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass event =
    expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
      (fun other => average (fun outside : Outside D (U other) → State =>
        average (fun inside : ↥(U other) → State =>
          expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
            (fun selected => indicator (event
              (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest
                (replaceSeed other k selected)
                (extendTable (U other) (outsideTable D (U other) rest.outside outside) inside))))))) := by
  rw [law_selected pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet k event,expectation_uniform]
  simp only [drawOf_oracle]
  have core := expectation_split _ U D cover rest.outside
    (fun other H => expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun selected => indicator (event
        (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest
          (replaceSeed other k selected) H))))
  refine (average_congr_enum _ _ _ _ ?_).trans (core.trans ?_)
  · intro table
    rfl
  · apply congrArg (expectation (tapeLaw
      (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
    funext other
    refine average_congr_enum _ _ _ _ ?_
    intro outside
    refine average_congr_enum _ _ _ _ ?_
    intro inside
    rfl

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.law_selected_oracle_split
