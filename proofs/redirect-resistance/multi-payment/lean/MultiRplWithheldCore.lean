import MultiRplWithheldBound
import MultiRplHiddenWCallK

/-! Clean-hit expectation bound (`cleanHit_expectation_le`) for `ManySpend.MultiRpl.provider`:
`((M + 120 * b_calls) * epsPProved + (8 * 1188 * 1188) / |State|)` (0 `m`-dependence). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl.HiddenW

open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.FiniteLaw ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.LocalReservation ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplHiddenW
open ManySpend.FiniteTree ManySpend.TraceFold ManySpend.SimFresh
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

section WithheldCore
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
variable (dom : Finset Bytes) (n : Nat)
variable (rest : MultiCampaign.Rest (MultiTable.protocols rows))
variable (wallet : HonestCall.Law PC50)

local notation "P_all" => MultiTable.protocols rows
local notation "Wire" => ManySpend2.AspisPublication.Publication
local notation "TSeed" => MultiTable.Seed rows

private theorem expectation_sum_finset_m {α β : Type} (L : HonestCall.Law α) (S : Finset β) (f : β → α → ℚ) :
    expectation L (fun a => ∑ b ∈ S, f b a) = ∑ b ∈ S, expectation L (fun a => f b a) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact expectation_const L 0
  | @insert b S hb ih =>
    simp only [Finset.sum_insert hb]
    rw [ManySpend.FiniteLaw.expectation_add, ih]

theorem cleanHit_expectation_le
    (hN : NonceAtom wallet)
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (b_calls M : Nat) (hb : b_calls ≤ n) (hC : CallsBelow b_calls C)
    (k : Fin n) (hk : k.val < b_calls)
    (real orig : Fin n → TSeed) :
    expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
      expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk =>
        let d := MultiRpl.drawOfInd (P_all) dom n rest table real (replaceSeed orig k sk)
        let cr := runCleanCap M d.oracle
          (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
            k.val Env d C () initial simInitial 0 0 0) OracleState.empty
        indicator (MultiCleanHitAt rows fallback serialize d.oracle sk cr))) ≤
      ((M + 120 * b_calls : Nat) : ℚ) * epsPProved +
      ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
  let d0 : HonestCall.Draw Unit Bytes State TSeed :=
    MultiRpl.drawOfInd (P_all) dom n rest (fun _ => 0) real orig
  let ct : CleanTrace := cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
    k.val Env d0 C () initial simInitial 0 0 0
  have hct_eq : ∀ (table : ↥dom → State) (sk : TSeed),
      cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
        k.val Env (MultiRpl.drawOfInd (P_all) dom n rest table real (replaceSeed orig k sk)) C () initial simInitial 0 0 0 = ct := by
    intro table sk
    apply cleanCampaign_indep_k
    · rfl
    · intro i hi
      simp only [d0, MultiRpl.drawOfInd, MultiCampaign.seedAt]
      by_cases hin : i < n
      · simp only [dif_pos hin, replaceSeed]
        have hne : (⟨i, hin⟩ : Fin n) ≠ k := fun h => hi (congrArg Fin.val h)
        simp [hne]
      · simp only [dif_neg hin]
    · intro i hi
      simp only [d0, MultiRpl.drawOfInd, MultiCampaign.seedAt]
      by_cases hin : i < n
      · simp only [dif_pos hin, replaceSeed]
        have hne : (⟨i, hin⟩ : Fin n) ≠ k := fun h => hi (congrArg Fin.val h)
        simp [hne]
      · simp only [dif_neg hin]
  let τ : (↥dom → State) → CleanRec := fun table =>
    runCleanCap M (extendTable dom rest.outside table) ct OracleState.empty
  let Hit : (↥dom → State) → PC50 → (∀ j, Multi.TapeFor (P_all) j) → Prop :=
    fun table pc tapes =>
      MultiCleanHitAt rows fallback serialize (extendTable dom rest.outside table) ⟨pc, pc, tapes⟩ (τ table)
  have hlhs : expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
      expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk =>
        let d := MultiRpl.drawOfInd (P_all) dom n rest table real (replaceSeed orig k sk)
        let cr := runCleanCap M d.oracle
          (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
            k.val Env d C () initial simInitial 0 0 0) OracleState.empty
        indicator (MultiCleanHitAt rows fallback serialize d.oracle sk cr))) =
      expectation wallet (fun pc =>
        expectation (multiTableTapeLaw rows dom) (fun z => indicator (Hit z.1 pc z.2))) := by
    have h1 : ∀ table,
        expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk =>
          let d := MultiRpl.drawOfInd (P_all) dom n rest table real (replaceSeed orig k sk)
          let cr := runCleanCap M d.oracle
            (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
              k.val Env d C () initial simInitial 0 0 0) OracleState.empty
          indicator (MultiCleanHitAt rows fallback serialize d.oracle sk cr)) =
        expectation wallet (fun pc =>
          expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun tapes =>
            indicator (Hit table pc tapes))) := by
      intro table
      have horacle : ∀ sim, (MultiRpl.drawOfInd (P_all) dom n rest table real sim).oracle =
          extendTable dom rest.outside table := by
        intro sim; funext q; unfold MultiRpl.drawOfInd MultiCampaign.drawOf extendTable
        by_cases hq : q ∈ dom <;> simp [hq]
      simp_rw [hct_eq, horacle]
      simp only [Multi.tableSeedLaw, expectation_bind, expectation_push]
      trans expectation wallet (fun _ =>
        expectation wallet (fun pc =>
          expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun tapes =>
            indicator (Hit table pc tapes))))
      · apply congrArg (expectation wallet); funext r1
        apply congrArg (expectation wallet); funext pc
        apply congrArg (expectation _); funext tapes
        rfl
      · exact expectation_const wallet _
    simp_rw [h1]
    rw [expectation_comm]
    congr 1; funext pc
    rw [multiTableTapeLaw_expectation]
  rw [hlhs]
  let Φ := fiberRowSwap rows fallback dom rest.outside hcover
  have htransfer : ∀ pc,
      expectation (multiTableTapeLaw rows dom) (fun z => indicator (Hit z.1 pc z.2)) =
      expectation (multiTableTapeLaw rows dom) (fun z => indicator (Hit (Φ pc (τ z.1) z).1 pc (Φ pc (τ z.1) z).2)) := by
    intro pc
    let TT := multiTableTapeLaw rows dom
    exact Core.fiber_expectation_transfer
      (E := expectation TT)
      (E_sum := fun S f => expectation_sum_finset_m TT S f)
      (E_congr := fun f1 f2 h => by have : f1 = f2 := funext h; rw [this])
      τ (Φ pc)
      (fun cr f => fiberRowSwap_mass rows fallback dom rest.outside hcover pc cr f)
      (fun cr z => fiberRowSwap_fiber rows fallback dom rest.outside hcover M ct pc cr z)
      (fun z => indicator (Hit z.1 pc z.2))
  simp_rw [htransfer]
  have hswap_back :
      expectation wallet (fun pc =>
        expectation (multiTableTapeLaw rows dom) (fun z =>
          indicator (Hit (Φ pc (τ z.1) z).1 pc (Φ pc (τ z.1) z).2))) =
      expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
        expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk =>
          indicator (Hit (Φ sk.simCoins (τ table) (table, sk.tapes)).1 sk.simCoins
            (Φ sk.simCoins (τ table) (table, sk.tapes)).2))) := by
    simp_rw [multiTableTapeLaw_expectation]
    rw [expectation_comm]
    congr 1; funext table
    simp only [Multi.tableSeedLaw, expectation_bind, expectation_push, expectation_const]
  rw [hswap_back]
  apply expectation_le_const; intro table
  have hlen : (forbiddenList (τ table)).length ≤ M + 120 * b_calls := by
    simp only [forbiddenList, List.length_append]
    have h1 : (τ table).reads.length ≤ M := runCleanCap_reads_length M _ ct OracleState.empty
    let d_tab := MultiRpl.drawOfInd (P_all) dom n rest table real orig
    have hct_tab : cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
        k.val Env d_tab C () initial simInitial 0 0 0 = ct :=
      cleanCampaign_indep_k rows fallback entry side initial simInitial cost charges serialize exposed
        k.val Env d_tab d0 rfl (fun _ _ => rfl) (fun _ _ => rfl) C () initial simInitial 0 0 0
    have h2 := cleanCampaign_patched_length_le rows fallback entry side initial simInitial cost charges serialize exposed
      k.val b_calls Env d_tab C () initial simInitial 0 0 0 M OracleState.empty hC
    have hor : d_tab.oracle = extendTable dom rest.outside table := by
      funext q; unfold d_tab MultiRpl.drawOfInd MultiCampaign.drawOf extendTable
      by_cases hq : q ∈ dom <;> simp [hq]
    rw [hct_tab, hor, Nat.sub_zero] at h2
    exact Nat.add_le_add h1 h2
  exact cleanHit_postSwap_table_bound rows fallback serialize dom rest.outside wallet hN hcover M (M + 120 * b_calls) ct table hlen

end WithheldCore
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.cleanHit_expectation_le
