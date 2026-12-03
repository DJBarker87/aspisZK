import MultiProvider
import MultiRplLaw
import RplInstHiddenWFinalTerm1

/-! Key-clash expectation bound (`keyClash_lawInd_expectation_le`) for
`ManySpend.MultiRpl.lawInd`: `(((b_calls - 1) * 64) / 2^190)` (0 `m`-dependence). -/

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
open ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.LocalReservation ManySpend.RplHiddenW ManySpend.SimFresh

section Term1
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E)
variable (dom : Finset Bytes) (n : Nat)
variable (rest : MultiCampaign.Rest (MultiTable.protocols rows))
variable (wallet : HonestCall.Law PC50)

local notation "P_all" => MultiTable.protocols rows
local notation "TSeed" => MultiTable.Seed rows

theorem keyClash_lawInd_expectation_le
    (fallback : Fin m)
    (hN : NonceAtom wallet)
    (b_calls : Nat) (hb : b_calls ≤ n) (kn : Fin n) (hkn : kn.val < b_calls) :
    expectation (MultiRpl.lawInd (P_all) dom n rest wallet)
      (fun d => indicator (∃ m' : Fin n, m'.val < b_calls ∧ m' ≠ kn ∧
        ∃ w, SelectedKeys (d.simSamplerCoins kn.val).simCoins w ∧ SelectedKeys (d.simSamplerCoins m'.val).simCoins w)) ≤
      (((b_calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 := by
  rw [MultiRpl.lawInd_expectation]
  apply expectation_le_const; intro table
  apply expectation_le_const; intro real
  let P0 := P_all fallback
  have hkc := keyClashWith_bound pivot P0.g P0.base P0.words (protocolLayout P0) P0.tower P0.ext
    P0.terminal P0.queryPoint P0.foldPoint wallet hN hb kn hkn
  have hpush : ∀ (k : Nat) (f : (Fin k → PC50) → ℚ),
      expectation (tapeLaw (Multi.tableSeedLaw (P_all) wallet) k) (fun sim => f (fun i => (sim i).simCoins)) =
      expectation (tapeLaw (PublicCampaign.seedLaw pivot P0.g P0.base P0.words (protocolLayout P0) P0.tower P0.ext
        P0.terminal P0.queryPoint P0.foldPoint wallet) k) (fun sim => f (fun i => (sim i).simCoins)) := by
    intro k
    induction k with
    | zero =>
      intro f
      simp only [tapeLaw, expectation_point]
      congr 1; funext i; exact Fin.elim0 i
    | succ k ih =>
      intro f
      simp only [tapeLaw, expectation_bind, expectation_push]
      have hfc1 (t : TSeed) (tail : Fin k → TSeed) :
          (fun i => ((Fin.cons t tail : Fin (k + 1) → TSeed) i).simCoins) =
            (Fin.cons t.simCoins (fun j => (tail j).simCoins) : Fin (k + 1) → PC50) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have hfc2 (t : Multi.LocalSeed (P_all) fallback) (tail : Fin k → Multi.LocalSeed (P_all) fallback) :
          (fun i => ((Fin.cons t tail : Fin (k + 1) → Multi.LocalSeed (P_all) fallback) i).simCoins) =
            (Fin.cons t.simCoins (fun j => (tail j).simCoins) : Fin (k + 1) → PC50) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      simp_rw [hfc1, hfc2]
      have hhead : ∀ (g : PC50 → ℚ),
          expectation (Multi.tableSeedLaw (P_all) wallet) (fun s => g s.simCoins) =
          expectation (PublicCampaign.seedLaw pivot P0.g P0.base P0.words (protocolLayout P0) P0.tower P0.ext
            P0.terminal P0.queryPoint P0.foldPoint wallet) (fun s => g s.simCoins) := by
        intro g
        exact Multi.tableSeedLaw_coordinate (P_all) wallet fallback (fun sj => g sj.simCoins)
      rw [hhead (fun c0 => expectation (tapeLaw (Multi.tableSeedLaw (P_all) wallet) k) (fun tail =>
        f (Fin.cons c0 (fun j => (tail j).simCoins) : Fin (k + 1) → PC50)))]
      apply congrArg (expectation _)
      funext s0
      exact ih (fun rest_c => f (Fin.cons s0.simCoins rest_c : Fin (k + 1) → PC50))
  have hsimp : ∀ (sim : Fin n → TSeed),
      indicator (∃ m' : Fin n, m'.val < b_calls ∧ m' ≠ kn ∧
        ∃ w, SelectedKeys ((MultiRpl.drawOfInd (P_all) dom n rest table real sim).simSamplerCoins kn.val).simCoins w ∧
             SelectedKeys ((MultiRpl.drawOfInd (P_all) dom n rest table real sim).simSamplerCoins m'.val).simCoins w) =
      indicator (∃ m' : Fin n, m'.val < b_calls ∧ m' ≠ kn ∧
        ∃ w, SelectedKeys (sim kn).simCoins w ∧ SelectedKeys (sim m').simCoins w) := by
    intro sim
    have hlt : kn.val < n := lt_of_lt_of_le hkn hb
    simp only [MultiRpl.drawOfInd, MultiCampaign.seedAt, dif_pos hlt, dif_pos (Fin.isLt _)]
  simp_rw [hsimp]
  rw [hpush n (fun cs => indicator (∃ m' : Fin n, m'.val < b_calls ∧ m' ≠ kn ∧
    ∃ w, SelectedKeys (cs kn) w ∧ SelectedKeys (cs m') w))]
  exact hkc

end Term1
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.keyClash_lawInd_expectation_le
