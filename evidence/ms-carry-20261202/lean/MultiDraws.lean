import MultiCarrier
import ProgrammedOracleParameter

noncomputable section
open Classical
namespace ManySpend.MultiCampaign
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

open HonestCall HonestCall.Rev2 ManySpend.FiniteLaw ManySpend.PublicSampler
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)
open ManySpend.FiniteTree
local notation "Wire" => ManySpend2.AspisPublication.Publication
/-- The concrete law's selected seed replacement preserves every other
coordinate and can be passed through a separately chosen oracle parameter. -/
theorem drawOracle_replace (n : Nat)
    (rest : Rest P)
    (other : Fin n → Seed P)
    (k : Fin n) (selected : Seed P)
    (H : Bytes → State) :
    drawOracle P n rest
      (replaceSeed other k selected) H =
    CampaignSplice.replaceSimulators
      (CampaignSplice.replaceSelected
        (drawOracle P n rest other H)
        k.val selected selected)
      (seedAt P rest.tailSeed
        (replaceSeed other k selected))
      (seedAt P rest.tailSeed
        (replaceSeed other k selected)) := by
  have core := draw_replace P
    ∅ n rest (fun _ => zero) other k selected
  exact congrArg (fun d => {d with oracle := H}) core

/-- The entire candidate syntax (including impossible answer paths) is
independent of BOTH the chosen oracle and the full selected joint seed. -/
theorem prefixProgram_independent {Sample SimSample : Type}
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore
      (Seed P) Sample
      SimSample)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (Seed P))
    (n : Nat) (rest : Rest P)
    (other : Fin n → Seed P)
    (k : Fin n) (selected : Seed P)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit) (H : Bytes → State) :
    prefixProgram RP env k.val
      (drawOracle P n rest
        (replaceSeed other k selected) H) C () =
    prefixProgram RP env k.val
      (drawOracle P n rest other rest.outside) C () := by
  rw [drawOracle_replace]
  unfold prefixProgram
  rw [CampaignSplice.seek_replaceSimulators,CampaignSplice.seek_replaceSelected]
  have eq : drawOracle P n rest other H =
      {drawOracle P n rest other rest.outside with
        oracle := H} := rfl
  rw [eq,CampaignSplice.seek_oracle]


theorem seedAt_replace_ne (n : Nat) (fb : Seed P)
    (other : Fin n → Seed P)
    (k : Fin n) (s : Seed P) (i : Nat) (hi : i ≠ k.val) :
    seedAt P fb (replaceSeed other k s) i =
      seedAt P fb other i := by
  unfold seedAt
  split
  · rename_i h
    have ne : (⟨i,h⟩ : Fin n) ≠ k := fun e => hi (congrArg Fin.val e)
    simp only [replaceSeed, if_neg ne]
  · rfl

theorem seedAt_replace_eq (n : Nat) (fb : Seed P)
    (other : Fin n → Seed P)
    (k : Fin n) (s : Seed P) :
    seedAt P fb (replaceSeed other k s) k.val = s := by
  unfold seedAt
  rw [dif_pos k.isLt]
  exact replaceSeed_at other k s

variable (n : Nat) (rest : Rest P)
    (other : Fin n → Seed P)
    (k : Fin n) (s : Seed P) (H : Bytes → State)

set_option hygiene false in
local notation "dd" => drawOracle P n rest
  (replaceSeed other k s) H
set_option hygiene false in
local notation "d0" => drawOracle P n rest
  other rest.outside

theorem cut_sim_later : ∀ i, k.val < i → (d0).simSamplerCoins i = (dd).simSamplerCoins i := by
  intro i hi
  exact (seedAt_replace_ne P n rest.tailSeed
    other k s i (by omega)).symm

theorem cut_code_later : ∀ i, k.val < i → (d0).simCodeCoins i = (dd).simCodeCoins i := by
  intro i hi
  exact (seedAt_replace_ne P n rest.tailSeed
    other k s i (by omega)).symm

theorem cut_own : ∀ o, (d0).ownCoins o = (dd).ownCoins o := fun _ => rfl

theorem cut_family : (d0).family = (dd).family := rfl

theorem cut_selected_real : (dd).samplerCoins k.val = s :=
  seedAt_replace_eq P n rest.tailSeed other k s

theorem cut_selected_sim : (dd).simSamplerCoins k.val = s :=
  seedAt_replace_eq P n rest.tailSeed other k s


end ManySpend.MultiCampaign
end
#print axioms ManySpend.MultiCampaign.drawOracle_replace
#print axioms ManySpend.MultiCampaign.prefixProgram_independent
#print axioms ManySpend.MultiCampaign.seedAt_replace_ne
#print axioms ManySpend.MultiCampaign.seedAt_replace_eq
#print axioms ManySpend.MultiCampaign.cut_sim_later
#print axioms ManySpend.MultiCampaign.cut_code_later
#print axioms ManySpend.MultiCampaign.cut_own
#print axioms ManySpend.MultiCampaign.cut_family
#print axioms ManySpend.MultiCampaign.cut_selected_real
#print axioms ManySpend.MultiCampaign.cut_selected_sim
