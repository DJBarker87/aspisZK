import MultiCarrier
import MultiDraws
import AbstractSplitBound

noncomputable section
open Classical
namespace ManySpend.WireMulti.Campaign
open V1Close ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicSampler ManySpend.MultiCampaign
open HonestCall HonestCall.Rev2
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.AspisPrivacyCertificate50P PTOP.T1AssemblyPivot
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)

theorem prefixProgram_independent {Wire Sample SimSample : Type}
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore
      (MultiCampaign.Seed P) Sample SimSample)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit (MultiCampaign.Seed P))
    (n : Nat) (rest : Rest P) (other : Fin n → MultiCampaign.Seed P) (k : Fin n) (selected : MultiCampaign.Seed P)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit) (H : Bytes → State) :
    prefixProgram RP env k.val (drawOracle P n rest (replaceSeed other k selected) H) C () =
    prefixProgram RP env k.val (drawOracle P n rest other rest.outside) C () := by
  rw [drawOracle_replace]
  unfold prefixProgram
  rw [CampaignSplice.seek_replaceSimulators, CampaignSplice.seek_replaceSelected]
  have eq : drawOracle P n rest other H = {drawOracle P n rest other rest.outside with oracle := H} := rfl
  rw [eq, CampaignSplice.seek_oracle]

section CommonCarrier
variable {Wire SimSample : Type}
variable (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore
      (MultiCampaign.Seed P) PC50 SimSample)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit (MultiCampaign.Seed P))
    (n : Nat) (rest : Rest P) (wallet : Law PC50)
    (U : Fin (n+1) → (Fin n → MultiCampaign.Seed P) → Finset Bytes)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)

def commonCarrier : Finset Bytes :=
  CampaignCarrier.hybridCarrier RP env
    (tapeLaw (Multi.tableSeedLaw P wallet) n)
    U (fun j => cutoff j.val)
    (fun other => drawOracle P n rest other rest.outside) C ()

set_option hygiene false in
local notation "D" => commonCarrier P RP env n rest wallet U C

theorem law_common_split (k : Fin n)
    (event : HonestCall.Draw Unit Bytes State (MultiCampaign.Seed P) → Prop) :
    (law P D n rest wallet).mass event =
    expectation (tapeLaw (Multi.tableSeedLaw P wallet) n)
      (fun other => average (fun outside : Outside D (U k.castSucc other) → State =>
        average (fun inside : ↥(U k.castSucc other) → State =>
          expectation (Multi.tableSeedLaw P wallet)
            (fun selected => indicator (event
              (drawOracle P n rest
                (replaceSeed other k selected)
                (extendTable (U k.castSucc other)
                  (outsideTable D (U k.castSucc other) rest.outside outside) inside))))))) := by
  apply law_selected_oracle_split
  intro other ho
  exact CampaignCarrier.hybridCarrier_source RP env _ U _ _ C () other ho k.castSucc

def selectedValue (k : Fin n) (event : Draw Unit Bytes State (MultiCampaign.Seed P) → Prop)
    (other : Fin n → MultiCampaign.Seed P) (outside : Outside D (U k.castSucc other) → State)
    (inside : ↥(U k.castSucc other) → State) : ℚ :=
  expectation (Multi.tableSeedLaw P wallet) (fun selected => indicator (event
    (drawOracle P n rest (replaceSeed other k selected)
      (extendTable (U k.castSucc other)
        (outsideTable D (U k.castSucc other) rest.outside outside) inside))))

set_option hygiene false in
local notation "sv" => selectedValue P RP env n rest wallet U C

theorem event_split_bound (k : Fin n)
    (R S BR BS : Draw Unit Bytes State (MultiCampaign.Seed P) → Prop) (L : ℚ)
    (inner : ∀ other outside,
      |average (sv k R other outside) - average (sv k S other outside)| ≤
        L + average (sv k BR other outside) + 2 * average (sv k BS other outside)) :
    |(law P D n rest wallet).mass R - (law P D n rest wallet).mass S| ≤
      L + (law P D n rest wallet).mass BR + 2 * (law P D n rest wallet).mass BS := by
  rw [law_common_split P RP env n rest wallet U C k,
    law_common_split P RP env n rest wallet U C k,
    law_common_split P RP env n rest wallet U C k,
    law_common_split P RP env n rest wallet U C k]
  exact split_bound (fun _ => inferInstance) _ _ _ _ _ _ (fun _ => inferInstance) inner

end CommonCarrier
end ManySpend.WireMulti.Campaign
end
