import RplInstStoreRelCore
import RplTapeResample
import RplHiddenWFiberCore
import SimFreshBound

/-! Store-scrub and KeyClash bound for `ManySpend.Rpl.provider` (JOB gm-hidden2).
Proves:
(1) `StoreRel`: `history` equality + `SameAt keys` on `nonces`, preserved by
    `observeRead`, `retainReads`, and `ManySpend.Rpl.adapterProgram` (when
    `available := fun x _ => ready x` and `SelectedKeys pc ⊆ keys`).
(2) `adapterProgram_self_frame`: call `k`'s own `adapterProgram` preserves
    `StoreRel (fun n => ¬ SelectedKeys pc n)` relative to `retainReads ss [(x.pubBytes, dig)]`.
(3) `keyClashWith_bound`: under `tapeLaw (seedLaw wallet) n` with `NonceAtom wallet`,
    `KeyClashWith k b_calls` has probability at most `(b_calls - 1) * 64 / 2^190`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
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
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.LocalReservation ManySpend.FiniteLaw ManySpend.RplProduct
open ManySpend.Rpl ManySpend.RplHiddenW.Core

section KeyClash
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

/-- Call `k` shares a selected nonce key with some other call `j < b_calls` (`j ≠ k`). -/
def KeyClashWith {n : Nat} (k : Fin n) (b_calls : Nat)
    (sim : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) : Prop :=
  ∃ j : Fin n, j.val < b_calls ∧ j ≠ k ∧
    ∃ w, SelectedKeys (sim k).simCoins w ∧ SelectedKeys (sim j).simCoins w

theorem keyClash_pair_bound (wallet : HonestCall.Law PC50)
    (hN : ManySpend.SimFresh.NonceAtom wallet) (pc_other : PC50) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun s => indicator (∃ w, SelectedKeys s.simCoins w ∧ SelectedKeys pc_other w)) ≤
      (64 : ℚ) / (2 : ℚ)^190 := by
  rw [seedLaw_sim pivot g base words layout tower ext terminal queryPoint foldPoint wallet
    (fun pc => indicator (∃ w, SelectedKeys pc w ∧ SelectedKeys pc_other w))]
  have hpt : ∀ pc : PC50,
      indicator (∃ w, SelectedKeys pc w ∧ SelectedKeys pc_other w) ≤
      ∑ a : Fin 8, ∑ b : Fin 8, indicator (pc_other (b, .nonce) = pc (a, .nonce)) := by
    intro pc
    have hiff : (∃ w, SelectedKeys pc w ∧ SelectedKeys pc_other w) ↔
        ∃ p : Fin 8 × Fin 8, pc_other (p.2, .nonce) = pc (p.1, .nonce) := by
      constructor
      · rintro ⟨w, ⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨(a, b), hb.trans ha.symm⟩
      · rintro ⟨⟨a, b⟩, h⟩; exact ⟨pc (a, .nonce), ⟨a, rfl⟩, ⟨b, h⟩⟩
    by_cases hE : ∃ w, SelectedKeys pc w ∧ SelectedKeys pc_other w
    · obtain ⟨⟨a, b⟩, hab⟩ := hiff.mp hE
      have h1 : indicator (∃ w, SelectedKeys pc w ∧ SelectedKeys pc_other w) = 1 := by
        unfold indicator; rw [if_pos hE]
      rw [h1]
      have hinner : indicator (pc_other (b, .nonce) = pc (a, .nonce)) ≤
          ∑ b' : Fin 8, indicator (pc_other (b', .nonce) = pc (a, .nonce)) :=
        Finset.single_le_sum (f := fun b' : Fin 8 => indicator (pc_other (b', .nonce) = pc (a, .nonce)))
          (fun b' _ => by unfold indicator; split_ifs <;> norm_num) (Finset.mem_univ b)
      have houter : (∑ b' : Fin 8, indicator (pc_other (b', .nonce) = pc (a, .nonce))) ≤
          ∑ a' : Fin 8, ∑ b' : Fin 8, indicator (pc_other (b', .nonce) = pc (a', .nonce)) :=
        Finset.single_le_sum (f := fun a' : Fin 8 => ∑ b' : Fin 8, indicator (pc_other (b', .nonce) = pc (a', .nonce)))
          (fun a' _ => Finset.sum_nonneg (fun b' _ => by unfold indicator; split_ifs <;> norm_num))
          (Finset.mem_univ a)
      have hab1 : indicator (pc_other (b, .nonce) = pc (a, .nonce)) = 1 := by
        unfold indicator; rw [if_pos hab]
      linarith
    · have h0 : indicator (∃ w, SelectedKeys pc w ∧ SelectedKeys pc_other w) = 0 := by
        unfold indicator; rw [if_neg hE]
      rw [h0]
      exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by unfold indicator; split_ifs <;> norm_num))
  have hmono : expectation wallet (fun pc => indicator (∃ w, SelectedKeys pc w ∧ SelectedKeys pc_other w)) ≤
      expectation wallet (fun pc => ∑ a : Fin 8, ∑ b : Fin 8, indicator (pc_other (b, .nonce) = pc (a, .nonce))) :=
    expectation_mono wallet _ _ hpt
  have hsum : expectation wallet (fun pc => ∑ a : Fin 8, ∑ b : Fin 8, indicator (pc_other (b, .nonce) = pc (a, .nonce))) =
      ∑ a : Fin 8, ∑ b : Fin 8, expectation wallet (fun pc => indicator (pc_other (b, .nonce) = pc (a, .nonce))) := by
    have hfinset : ∀ (S : Finset (Fin 8)) (f : Fin 8 → PC50 → ℚ),
        expectation wallet (fun pc => ∑ i ∈ S, f i pc) = ∑ i ∈ S, expectation wallet (f i) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [expectation_const]
      | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [ManySpend.FiniteLaw.expectation_add, ih]
    refine (hfinset Finset.univ (fun a pc => ∑ b : Fin 8, indicator (pc_other (b, .nonce) = pc (a, .nonce)))).trans ?_
    apply Finset.sum_congr rfl
    intro a _
    exact hfinset Finset.univ (fun b pc => indicator (pc_other (b, .nonce) = pc (a, .nonce)))
  have hbound : ∑ a : Fin 8, ∑ b : Fin 8, expectation wallet (fun pc => indicator (pc_other (b, .nonce) = pc (a, .nonce))) ≤
      ∑ _a : Fin 8, ∑ _b : Fin 8, (1 : ℚ) / (2 : ℚ)^190 := by
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro b _
    exact hN a (pc_other (b, .nonce))
  have heval : (∑ _a : Fin 8, ∑ _b : Fin 8, (1 : ℚ) / (2 : ℚ)^190) = (64 : ℚ) / (2 : ℚ)^190 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

theorem keyClashWith_bound (wallet : HonestCall.Law PC50)
    (hN : ManySpend.SimFresh.NonceAtom wallet)
    {n b_calls : Nat} (hb : b_calls ≤ n) (k : Fin n) (hk : k.val < b_calls) :
    expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
      (fun sim => indicator (KeyClashWith pivot g base words layout tower ext terminal queryPoint foldPoint k b_calls sim)) ≤
      (((b_calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 := by
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  rw [tapeLaw_selected SL n k]
  have hinner : ∀ orig : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint,
      expectation SL (fun s => indicator (KeyClashWith pivot g base words layout tower ext terminal queryPoint foldPoint
        k b_calls (replaceSeed orig k s))) ≤
      (((b_calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 := by
    intro orig
    let Jset : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < b_calls ∧ j ≠ k)
    have hpt : ∀ s, indicator (KeyClashWith pivot g base words layout tower ext terminal queryPoint foldPoint
          k b_calls (replaceSeed orig k s)) ≤
        ∑ j ∈ Jset, indicator (∃ w, SelectedKeys s.simCoins w ∧ SelectedKeys (orig j).simCoins w) := by
      intro s
      by_cases hE : KeyClashWith pivot g base words layout tower ext terminal queryPoint foldPoint
          k b_calls (replaceSeed orig k s)
      · obtain ⟨j, hjb, hjk, w, hwk, hwj⟩ := hE
        have h1 : indicator (KeyClashWith pivot g base words layout tower ext terminal queryPoint foldPoint
            k b_calls (replaceSeed orig k s)) = 1 := by
          unfold indicator; rw [if_pos ⟨j, hjb, hjk, w, hwk, hwj⟩]
        rw [h1]
        have hself : replaceSeed orig k s k = s := by simp [replaceSeed]
        have hoth : replaceSeed orig k s j = orig j := by simp [replaceSeed, hjk]
        rw [hself] at hwk
        rw [hoth] at hwj
        have hjmem : j ∈ Jset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb, hjk⟩
        have hle := Finset.single_le_sum (f := fun j' => indicator (∃ w, SelectedKeys s.simCoins w ∧ SelectedKeys (orig j').simCoins w))
          (fun _ _ => by unfold indicator; split_ifs <;> norm_num) hjmem
        have hj1 : indicator (∃ w, SelectedKeys s.simCoins w ∧ SelectedKeys (orig j).simCoins w) = 1 := by
          unfold indicator; rw [if_pos ⟨w, hwk, hwj⟩]
        linarith
      · have h0 : indicator (KeyClashWith pivot g base words layout tower ext terminal queryPoint foldPoint
            k b_calls (replaceSeed orig k s)) = 0 := by
          unfold indicator; rw [if_neg hE]
        rw [h0]
        exact Finset.sum_nonneg (fun _ _ => by unfold indicator; split_ifs <;> norm_num)
    have hmono := expectation_mono SL _ _ hpt
    have hsum : expectation SL (fun s => ∑ j ∈ Jset, indicator (∃ w, SelectedKeys s.simCoins w ∧ SelectedKeys (orig j).simCoins w)) =
        ∑ j ∈ Jset, expectation SL (fun s => indicator (∃ w, SelectedKeys s.simCoins w ∧ SelectedKeys (orig j).simCoins w)) := by
      induction Jset using Finset.induction_on with
      | empty => simp [expectation_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [ManySpend.FiniteLaw.expectation_add, ih]
    have hbound : ∑ j ∈ Jset, expectation SL (fun s => indicator (∃ w, SelectedKeys s.simCoins w ∧ SelectedKeys (orig j).simCoins w)) ≤
        ∑ _j ∈ Jset, (64 : ℚ) / (2 : ℚ)^190 := by
      apply Finset.sum_le_sum
      intro j _
      exact keyClash_pair_bound pivot g base words layout tower ext terminal queryPoint foldPoint wallet hN (orig j).simCoins
    have hcard : Jset.card ≤ b_calls - 1 := by
      have h1 : (Finset.univ.filter (fun j : Fin n => j.val < b_calls)).card = b_calls := by
        have hbij : Finset.univ.filter (fun j : Fin n => j.val < b_calls) =
            (Finset.univ : Finset (Fin b_calls)).image (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by ext; simpa using congrArg Fin.val h)]
        simp
      have hkmem : k ∈ Finset.univ.filter (fun j : Fin n => j.val < b_calls) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have herase : Jset = (Finset.univ.filter (fun j : Fin n => j.val < b_calls)).erase k := by
        ext j; simp [Jset, and_comm]
      rw [herase, Finset.card_erase_of_mem hkmem, h1]
    have hsum_eval : (∑ _j ∈ Jset, (64 : ℚ) / (2 : ℚ)^190) ≤ (((b_calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    linarith
  have houter := expectation_mono (tapeLaw SL n) _ (fun _ => (((b_calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190) hinner
  simpa only [expectation_const] using houter

end KeyClash
end ManySpend.RplHiddenW
end

#print axioms ManySpend.RplHiddenW.adapterProgram_plift_storeRel
#print axioms ManySpend.RplHiddenW.adapterProgram_self_frame
#print axioms ManySpend.RplHiddenW.keyClashWith_bound
