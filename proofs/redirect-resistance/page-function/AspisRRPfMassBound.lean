import AspisRRPfMassCall
import RrFinalM2Core

/-! # AspisRRPfMassBound — Consumer-ready `ProgrammingFailure` mass bound & numerical corollaries

Directly applicable to `AspisRRPageOut3Sim7.redirect_resistance_table_wallet_7_of_pf` (`:861`, `:916`)
at `b' := AspisRRPageOut.pageOutBudget b` (which has `b'.work = b.work + 1526 * b.calls`,
`b'.submissions = b.submissions`, `b'.calls = b.calls`, so every premise matches definitionally
with zero Aeneas import):
- `pfMass (b : HonestCall.Budget) : ℚ`: explicit closed rational formula.
- `pfMass_eq`: fully expanded rational formula in `(b.work, b.calls, b.submissions)`.
- `pfMass_table_bound`: proves
  `lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) ≤ pfMass b`
  from ONLY `hw : b.work ≤ 2^100`, `hs : b.submissions ≤ 2^100`, `hc : b.calls ≤ 2^20`,
  `hC : InClass b C`, and `hdom : rrTableCarrier ... b C ⊆ dom`.
- `pfMass_le_two_pow_neg52` and `pfMass_le_41_100`: numerical corollaries under
  `b.work ≤ 2^100`, `b.submissions ≤ 2^100`, `b.calls ≤ 2^20`.
- `pfMass_at_work100_calls20_sub0`: target-point evaluation at `work = 2^100`, `calls = 2^20`,
  `submissions = 0` (`pfMass b ≤ 1 / 2^64`). -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRR.PfMass

open Classical
open V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.LiteralByteProtocol (Decoder)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open HonestCall HonestCall.Rev2
open AspisRR.RealSimSplit AspisRR.RealSwap AspisRR.Table AspisRR.TableEnv AspisRR.TableGlue AspisRREnv
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.SimFresh ManySpend.SimCons ManySpend.RrFinalM2
open AspisRR.PfMass.Call

private abbrev Pub := AspisR1.RawCutProverCompiler.Public
private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-- Closed-form programming-failure mass bound for a campaign of budget `b`.
When applied at `b' := AspisRRPageOut.pageOutBudget b`, `b'.work = b.work + 1526 * b.calls`,
`b'.submissions = b.submissions`, and `b'.calls = b.calls`. -/
def pfMass (b : HonestCall.Budget) : ℚ :=
  pfMassRaw b

/-- Fully expanded rational formula for `pfMass b` in terms of `b.work`, `b.calls`, `b.submissions`. -/
theorem pfMass_eq (b : HonestCall.Budget) :
    pfMass b =
      (b.calls : ℚ) *
        (2 * (((b.work + 1372 * b.calls + 2222 * b.submissions : Nat) : ℚ) *
            (1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256)) +
         28676024 / (2 : ℚ) ^ 256 +
         (1122 : ℚ) * (((b.work + 1372 * b.calls + 2222 * b.submissions + 1122 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
         (66 : ℚ) * (((b.work + 1372 * b.calls + 2222 * b.submissions + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
         (3 : ℚ) * (((b.work + 1372 * b.calls + 2222 * b.submissions + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256)) := by
  have hnr : pfNr b + b.calls * 120 = b.work + 1372 * b.calls + 2222 * b.submissions := by
    unfold pfNr; omega
  unfold pfMass pfMassRaw
  dsimp only
  rw [hnr, epsPProved_eq, epsCProved_eq]

/-- Main theorem, directly applicable to `AspisRRPageOut3Sim7.redirect_resistance_table_wallet_7_of_pf`
(`:861`, `:916`) at `b := AspisRRPageOut.pageOutBudget b0` (every premise matches definitionally):
bounds `lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) ≤ pfMass b`. -/
theorem pfMass_table_bound
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign Pub (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges
      serialize exposed D parse pad rest b C ⊆ dom) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) ≤ pfMass b := by
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let L := tableLawSpecInd P b.calls rest wallet
  let extra :=
    tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b C ∪
    MultiCampaign.commonCarrier P RP Env b.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C) C
  have hExtra : extra ⊆ dom := extra_subset_of_tableFullCarrier prm extra dom hdom
  have hcar : tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_left hExtra
  have hBundle := table_soundness_premises_bundle (MultiTable.Seed rows) RPL L D parse pad b dom C hC hcar
  have hCalls : CallsBelow b.calls C := hBundle.2.2.2.2.2.2.2.2.1
  exact pfMass_lawInd_le rows fallback entry side initial simInitial cost charges serialize exposed
    D parse rest b extra dom C hw hs hc hC hCalls hdom

/-- Tight numerical bound: `pfMass b ≤ 1 / 2^52` under `b.work ≤ 2^100`, `b.submissions ≤ 2^100`,
`b.calls ≤ 2^20`. -/
theorem pfMass_le_two_pow_neg52 (b : HonestCall.Budget)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20) :
    pfMass b ≤ 1 / (2 : ℚ) ^ 52 := by
  rw [pfMass_eq]
  have hN_nat : b.work + 1372 * b.calls + 2222 * b.submissions ≤ 2224 * 2 ^ 100 := by omega
  have hN : ((b.work + 1372 * b.calls + 2222 * b.submissions : Nat) : ℚ) ≤ (2224 : ℚ) * (2 : ℚ) ^ 100 := by
    exact_mod_cast hN_nat
  have hcalls_q : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hcalls_nn : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hN1122 : ((b.work + 1372 * b.calls + 2222 * b.submissions + 1122 : Nat) : ℚ) ≤
      (2224 : ℚ) * (2 : ℚ) ^ 100 + 1122 := by
    rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  have hN1188 : ((b.work + 1372 * b.calls + 2222 * b.submissions + 1188 : Nat) : ℚ) ≤
      (2224 : ℚ) * (2 : ℚ) ^ 100 + 1188 := by
    rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  have hN1190 : ((b.work + 1372 * b.calls + 2222 * b.submissions + 1190 : Nat) : ℚ) ≤
      (2224 : ℚ) * (2 : ℚ) ^ 100 + 1190 := by
    rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  have hinner :
      2 * (((b.work + 1372 * b.calls + 2222 * b.submissions : Nat) : ℚ) *
          (1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256)) +
      28676024 / (2 : ℚ) ^ 256 +
      (1122 : ℚ) * (((b.work + 1372 * b.calls + 2222 * b.submissions + 1122 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
      (66 : ℚ) * (((b.work + 1372 * b.calls + 2222 * b.submissions + 1188 : Nat) : ℚ) / (2 : ℚ) ^ 256) +
      (3 : ℚ) * (((b.work + 1372 * b.calls + 2222 * b.submissions + 1190 : Nat) : ℚ) / (2 : ℚ) ^ 256) ≤
      2 * (((2224 : ℚ) * (2 : ℚ) ^ 100) * (1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256)) +
      28676024 / (2 : ℚ) ^ 256 +
      (1122 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1122) / (2 : ℚ) ^ 256) +
      (66 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1188) / (2 : ℚ) ^ 256) +
      (3 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1190) / (2 : ℚ) ^ 256) := by
    have h1 : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256 := by positivity
    have h2 : (0 : ℚ) ≤ (2 : ℚ) ^ 256 := by positivity
    have ha := mul_le_mul_of_nonneg_right hN h1
    have hb := div_le_div_of_nonneg_right hN1122 h2
    have hc' := div_le_div_of_nonneg_right hN1188 h2
    have hd := div_le_div_of_nonneg_right hN1190 h2
    linarith
  have hconst_le :
      (2 : ℚ) ^ 20 *
        (2 * (((2224 : ℚ) * (2 : ℚ) ^ 100) * (1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256)) +
         28676024 / (2 : ℚ) ^ 256 +
         (1122 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1122) / (2 : ℚ) ^ 256) +
         (66 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1188) / (2 : ℚ) ^ 256) +
         (3 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1190) / (2 : ℚ) ^ 256)) ≤
      1 / (2 : ℚ) ^ 52 := by
    norm_num
  have hinner_nn : (0 : ℚ) ≤
      2 * (((2224 : ℚ) * (2 : ℚ) ^ 100) * (1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256)) +
      28676024 / (2 : ℚ) ^ 256 +
      (1122 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1122) / (2 : ℚ) ^ 256) +
      (66 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1188) / (2 : ℚ) ^ 256) +
      (3 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1190) / (2 : ℚ) ^ 256) := by positivity
  calc _ ≤ (b.calls : ℚ) *
          (2 * (((2224 : ℚ) * (2 : ℚ) ^ 100) * (1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256)) +
           28676024 / (2 : ℚ) ^ 256 +
           (1122 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1122) / (2 : ℚ) ^ 256) +
           (66 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1188) / (2 : ℚ) ^ 256) +
           (3 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1190) / (2 : ℚ) ^ 256)) :=
        mul_le_mul_of_nonneg_left hinner hcalls_nn
    _ ≤ (2 : ℚ) ^ 20 *
          (2 * (((2224 : ℚ) * (2 : ℚ) ^ 100) * (1 / (2 : ℚ) ^ 186 + 107080 / (2 : ℚ) ^ 256)) +
           28676024 / (2 : ℚ) ^ 256 +
           (1122 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1122) / (2 : ℚ) ^ 256) +
           (66 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1188) / (2 : ℚ) ^ 256) +
           (3 : ℚ) * (((2224 : ℚ) * (2 : ℚ) ^ 100 + 1190) / (2 : ℚ) ^ 256)) :=
        mul_le_mul_of_nonneg_right hcalls_q hinner_nn
    _ ≤ 1 / (2 : ℚ) ^ 52 := hconst_le

/-- Consumer corollary: `pfMass b ≤ 41 / 100` under `b.work ≤ 2^100`, `b.submissions ≤ 2^100`,
`b.calls ≤ 2^20`. At `b' := AspisRRPageOut.pageOutBudget b0`, these hypotheses are definitionally
`b0.work + 1526 * b0.calls ≤ 2^100`, `b0.submissions ≤ 2^100`, `b0.calls ≤ 2^20`. -/
theorem pfMass_le_41_100 (b : HonestCall.Budget)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20) :
    pfMass b ≤ 41 / 100 :=
  le_trans (pfMass_le_two_pow_neg52 b hw hs hc) (by norm_num)

/-- Target-point evaluation at `work = 2^100`, `calls = 2^20`, `submissions = 0`:
`pfMass b ≤ 1 / 2^64` (`≈ 5.42 × 10^-20`, vs the consumer's `41/100`). -/
theorem pfMass_at_work100_calls20_sub0 :
    pfMass ⟨2 ^ 100, 0, 2 ^ 20, 2 ^ 100 + 0 + 2 ^ 20, rfl⟩ ≤ 1 / (2 : ℚ) ^ 64 := by
  rw [pfMass_eq]
  norm_num

end AspisRR.PfMass

#check @AspisRR.PfMass.pfMass
#check @AspisRR.PfMass.pfMass_eq
#check @AspisRR.PfMass.pfMass_table_bound
#check @AspisRR.PfMass.pfMass_le_two_pow_neg52
#check @AspisRR.PfMass.pfMass_le_41_100
#check @AspisRR.PfMass.pfMass_at_work100_calls20_sub0
#print axioms AspisRR.PfMass.pfMass_table_bound
#print axioms AspisRR.PfMass.pfMass_le_41_100
