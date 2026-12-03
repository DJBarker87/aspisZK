import AspisRRTableDispatch
import RplRootData
import RplRoot2Inventory

/-! Row-local inventory core (`tbl3`, Item 5 core):
minimal imports (`AspisRRTableDispatch`, `RplRootData`, `RplRoot2Inventory` only; zero
soundness-lane modules), proving:
- `rowInvAttemptAllTrees` (`≤ 176` raw positions per attempt across all 3 trees);
- `rowInv1408` (coin-only union over all 8 attempts of `seed.publicTape`, `≤ 1408` positions,
  independent of oracle `H`);
- `row_opened_subset_rowInv1408`: for any winning `callDraw`, `ManySpend.Rpl.Root2.pullback k.val
  (rplRootCall ...).opened ⊆ rowInv1408 p seed k` (where `Root2.pullback = Round70.pullback` by `rfl`). -/

set_option autoImplicit false
set_option linter.all false
noncomputable section
open Classical

namespace AspisRR.Table

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2

private theorem row_queryPositions_toFinset_card_le_22 (qs : List Nat) (k : Fin 3) :
    (ManySpend.Rpl.B2c.queryPositions qs k).toFinset.card ≤ 22 := by
  calc (ManySpend.Rpl.B2c.queryPositions qs k).toFinset.card
      ≤ (ManySpend.Rpl.B2c.queryPositions qs k).length := List.toFinset_card_le _
    _ = 22 := by simp [ManySpend.Rpl.B2c.queryPositions]

private theorem row_queryPositions_subset_0_or_2 (qs : List Nat) (t : Fin 3) :
    (ManySpend.Rpl.B2c.queryPositions qs t).toFinset ⊆
      (ManySpend.Rpl.B2c.queryPositions qs 0).toFinset ∪
      (ManySpend.Rpl.B2c.queryPositions qs 2).toFinset := by
  fin_cases t
  · exact Finset.subset_union_left
  · have h10 : ManySpend.Rpl.B2c.queryPositions qs 1 = ManySpend.Rpl.B2c.queryPositions qs 0 := by
      simp [ManySpend.Rpl.B2c.queryPositions]
    change (ManySpend.Rpl.B2c.queryPositions qs 1).toFinset ⊆ _
    rw [h10]; exact Finset.subset_union_left
  · exact Finset.subset_union_right

/-- Per-attempt pulled-back inventory covering all 3 trees (`≤ 176` raw positions). -/
def rowInvAttemptAllTrees (tc : ReplayTC → State) (k : Fin 3) : Finset (Fin (2^18)) :=
  ManySpend.Rpl.Root2.pullback k.val
    ((queryPositions (decodePublic40 (publicTCReader tc)).queries 0).toFinset ∪
     (queryPositions (decodePublic40 (publicTCReader tc)).queries 2).toFinset)

theorem rowInvAttemptAllTrees_card_le_176 (tc : ReplayTC → State) (k : Fin 3) :
    (rowInvAttemptAllTrees tc k).card ≤ 176 := by
  unfold rowInvAttemptAllTrees
  have hq0 := row_queryPositions_toFinset_card_le_22 (decodePublic40 (publicTCReader tc)).queries 0
  have hq2 := row_queryPositions_toFinset_card_le_22 (decodePublic40 (publicTCReader tc)).queries 2
  have hu : ((queryPositions (decodePublic40 (publicTCReader tc)).queries 0).toFinset ∪
      (queryPositions (decodePublic40 (publicTCReader tc)).queries 2).toFinset).card ≤ 44 :=
    (Finset.card_union_le _ _).trans (by omega)
  have hpull := ManySpend.Rpl.Root2.pullback_card k.val
    ((queryPositions (decodePublic40 (publicTCReader tc)).queries 0).toFinset ∪
     (queryPositions (decodePublic40 (publicTCReader tc)).queries 2).toFinset)
  split_ifs at hpull <;> omega

section RowInv

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool}

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Coin-only per-row inventory across all 8 attempts of `seed.publicTape`:
cardinality `≤ 8 * 176 = 1408`, independent of oracle `H`. -/
def rowInv1408 (p : RowParams pivot F E) (seed : RowSeed p) (k : Fin 3) :
    Finset (Fin (2^18)) :=
  Finset.univ.biUnion fun i : Fin PTOP.CallLawPivot.K =>
    rowInvAttemptAllTrees (seed.publicTape i).tc k

theorem rowInv1408_card_le (p : RowParams pivot F E) (seed : RowSeed p) (k : Fin 3) :
    (rowInv1408 p seed k).card ≤ 1408 := by
  unfold rowInv1408
  calc (Finset.univ.biUnion fun i : Fin PTOP.CallLawPivot.K =>
          rowInvAttemptAllTrees (seed.publicTape i).tc k).card
      ≤ ∑ i : Fin PTOP.CallLawPivot.K,
          (rowInvAttemptAllTrees (seed.publicTape i).tc k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin PTOP.CallLawPivot.K, 176 :=
        Finset.sum_le_sum fun i _ => rowInvAttemptAllTrees_card_le_176 _ k
    _ = 1408 := by
        have hK : PTOP.CallLawPivot.K = 8 := rfl
        simp [hK]

/-- Every winning `callDraw` at row `p` has its pulled-back opened positions covered by
`rowInv1408 p seed k` (`K = 1408`). -/
theorem row_opened_subset_rowInv1408 (p : RowParams pivot F E) (x : AspisRR.Public)
    (ss : WalletStore) (seed : RowSeed p) (H : Bytes → State) (final : OracleState Bytes State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (hdraw : callDraw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        (adapterView p.variant p.available x ss) seed.simCoins
        (effective final.patches H x.pubBytes) id seed.publicTape = .inr (some (j, pub, replay)))
    (t k : Fin 3) :
    ManySpend.Rpl.Root2.pullback k.val
      (ManySpend.Rpl.Root.rplRootCall pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint seed.publicTape j pub H final t).opened ⊆
      rowInv1408 p seed k := by
  have hpos := attemptDraw_positions pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
    (adapterView p.variant p.available x ss) seed.simCoins
    (effective final.patches H x.pubBytes) j.val (seed.publicTape j) pub replay
    (callDraw_selected_attempt pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
      p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
      (adapterView p.variant p.available x ss) seed.simCoins
      (effective final.patches H x.pubBytes) seed.publicTape j pub replay hdraw) t
  have hopen : opened pub t ⊆
      (queryPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries 0).toFinset ∪
      (queryPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries 2).toFinset := by
    simp only [opened, hpos]
    exact row_queryPositions_subset_0_or_2 _ t
  change ManySpend.Rpl.Root2.pullback k.val (opened pub t) ⊆ _
  exact (ManySpend.Rpl.Root2.pullback_mono hopen).trans
    (Finset.subset_biUnion_of_mem
      (fun i : Fin PTOP.CallLawPivot.K => rowInvAttemptAllTrees (seed.publicTape i).tc k)
      (Finset.mem_univ j))

end RowInv

#check @rowInv1408
#check @rowInv1408_card_le
#check @row_opened_subset_rowInv1408

#print axioms rowInv1408_card_le
#print axioms row_opened_subset_rowInv1408

end AspisRR.Table
