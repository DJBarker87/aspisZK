import PublicCampaignCandidateIndependence

/-! Coordinate facts for the actual campaign draws at a cut: the selected seed
is the summation variable, every other ordinal keeps its seed, the own-prover
seeds and family label are shared, and the oracle is the supplied table. -/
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

theorem seedAt_replace_ne (n : Nat) (fb : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (other : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin n) (s : S pivot g base words layout tower ext terminal queryPoint foldPoint) (i : Nat) (hi : i ≠ k.val) :
    seedAt pivot g base words layout tower ext terminal queryPoint foldPoint fb (replaceSeed other k s) i =
      seedAt pivot g base words layout tower ext terminal queryPoint foldPoint fb other i := by
  unfold seedAt
  split
  · rename_i h
    have ne : (⟨i,h⟩ : Fin n) ≠ k := fun e => hi (congrArg Fin.val e)
    simp only [replaceSeed, if_neg ne]
  · rfl

theorem seedAt_replace_eq (n : Nat) (fb : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (other : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin n) (s : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    seedAt pivot g base words layout tower ext terminal queryPoint foldPoint fb (replaceSeed other k s) k.val = s := by
  unfold seedAt
  rw [dif_pos k.isLt]
  exact replaceSeed_at other k s

variable (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (other : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (k : Fin n) (s : S pivot g base words layout tower ext terminal queryPoint foldPoint) (H : Bytes → State)

set_option hygiene false in
local notation "dd" => drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest
  (replaceSeed other k s) H
set_option hygiene false in
local notation "d0" => drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest
  other rest.outside

theorem cut_sim_later : ∀ i, k.val < i → (d0).simSamplerCoins i = (dd).simSamplerCoins i := by
  intro i hi
  exact (seedAt_replace_ne pivot g base words layout tower ext terminal queryPoint foldPoint n rest.tailSeed
    other k s i (by omega)).symm

theorem cut_code_later : ∀ i, k.val < i → (d0).simCodeCoins i = (dd).simCodeCoins i := by
  intro i hi
  exact (seedAt_replace_ne pivot g base words layout tower ext terminal queryPoint foldPoint n rest.tailSeed
    other k s i (by omega)).symm

theorem cut_own : ∀ o, (d0).ownCoins o = (dd).ownCoins o := fun _ => rfl

theorem cut_family : (d0).family = (dd).family := rfl

theorem cut_selected_real : (dd).samplerCoins k.val = s :=
  seedAt_replace_eq pivot g base words layout tower ext terminal queryPoint foldPoint n rest.tailSeed other k s

theorem cut_selected_sim : (dd).simSamplerCoins k.val = s :=
  seedAt_replace_eq pivot g base words layout tower ext terminal queryPoint foldPoint n rest.tailSeed other k s

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.cut_sim_later
#print axioms ManySpend.PublicCampaign.cut_selected_sim
