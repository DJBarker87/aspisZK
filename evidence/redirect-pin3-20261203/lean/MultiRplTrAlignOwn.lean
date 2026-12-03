import MultiProvider
import AspisRRBlitzAll6OwnProof

/-! `hOwnAligned` (`AspisRR.BlitzAll6.OwnProveAligned`) for `MultiTable.provider`
and any simulator-swapped provider `RPL` with `RPL.base = MultiTable.provider.base`
(including `MultiRpl.provider` via `MultiRpl.base_eq := rfl`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRplTr

open V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.BlitzAll6

local notation "Wire" => ManySpend2.AspisPublication.Publication

section TableAlignOwn

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RP_tbl" =>
  MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed

/-- Unconditional `OwnProveAligned` at `MultiTable.provider` whenever `Env.ownProve`
always returns `.done none` (no own proving). -/
theorem multiTable_ownProveAligned_of_none
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (hNoOwn : ∀ c x w seed, Env.ownProve c x w seed = .done none) :
    OwnProveAligned (RP_tbl).base Env := by
  intro c x w seed H pub h
  rw [hNoOwn c x w seed] at h
  cases h

/-- `OwnProveAligned` for any provider `RPL` with `RPL.base = (MultiTable.provider ...).base`
(e.g. `MultiRpl.provider` via `MultiRpl.base_eq := rfl`). -/
theorem multiTable_ownProveAligned_of_base_eq
    (RPL : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
      WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
    (hBase : RPL.base = (RP_tbl).base)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (hOwn : OwnProveAligned (RP_tbl).base Env) :
    OwnProveAligned RPL.base Env := by
  rw [hBase]; exact hOwn

/-- Unconditional `OwnProveAligned` for any `RPL` sharing `MultiTable.provider.base`
whenever `Env.ownProve` always returns `.done none` (no own proving). -/
theorem multiTable_ownProveAligned_of_none_base_eq
    (RPL : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
      WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
    (hBase : RPL.base = (RP_tbl).base)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (hNoOwn : ∀ c x w seed, Env.ownProve c x w seed = .done none) :
    OwnProveAligned RPL.base Env :=
  multiTable_ownProveAligned_of_base_eq rows fallback entry side initial simInitial cost charges
    serialize exposed RPL hBase Env
    (multiTable_ownProveAligned_of_none rows fallback entry side initial simInitial cost charges
      serialize exposed Env hNoOwn)

end TableAlignOwn
end ManySpend.MultiRplTr
end
