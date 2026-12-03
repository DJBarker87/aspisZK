import MultiRplTrAlignCode
import MultiRplTrAlignRealGen

/-! `hRealAligned` (`DeliveredAligned` on `realLog`) for `MultiTable.provider`
and any simulator-swapped provider `RPL` sharing `RPL.base = MultiTable.provider.base`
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
open AspisRR.RealDelivered AspisRR.RealStatement

local notation "Wire" => ManySpend2.AspisPublication.Publication

section TableAlignReal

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

/-- Exact `hRealAligned` for `MultiTable.provider`, for any draw law `law`. -/
theorem multiTable_hRealAligned {Statement Nullifier : Type}
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (ctx : Unit)
    (law : Law (Draw Unit Bytes State (MultiTable.Seed rows)))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit) :
    ∀ d ∈ law.weights.map Prod.fst,
      DeliveredAligned (RP_tbl).base V (realLog (RP_tbl) Env ctx C d) :=
  fun d _ =>
    realLog_deliveredAlignedR (RP_tbl) Env V ctx
      (multiTable_code_statement rows fallback entry side initial simInitial cost charges serialize exposed)
      C d

/-- Exact `hRealAligned` for any simulator-swapped provider `RPL` with
`RPL.base = (MultiTable.provider ...).base` (e.g. `MultiRpl.provider` via `MultiRpl.base_eq := rfl`). -/
theorem multiTable_hRealAligned_of_base_eq {Statement Nullifier : Type}
    (RPL : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
      WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
    (hBase : RPL.base = (RP_tbl).base)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (ctx : Unit)
    (law : Law (Draw Unit Bytes State (MultiTable.Seed rows)))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit) :
    ∀ d ∈ law.weights.map Prod.fst,
      DeliveredAligned RPL.base V (realLog RPL Env ctx C d) :=
  fun d _ =>
    realLog_deliveredAlignedR RPL Env V ctx
      (by rw [hBase]; exact multiTable_code_statement rows fallback entry side initial simInitial cost charges serialize exposed)
      C d

end TableAlignReal
end ManySpend.MultiRplTr
end
