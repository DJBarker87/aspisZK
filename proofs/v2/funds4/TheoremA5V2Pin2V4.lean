import funds3.WholeDispatch24
import funds4.AdaptiveCpiBridge24
import funds4.Cost3Soundness24
import funds4.NativePoolHandlers24

/-!
# Aspis V2-PIN-2 Complete Funds Theorem — Pass 4 (`TheoremA5V2Pin2V4`)

Unifies all core repairs of `gm-v2funds4` against `V2-PIN-2` (`AspisV2Pool/Funs.lean`
`19acebaa...`, verifier `AspisV2/Funs.lean` `d43f8547...`, `v2ScaledLayout`, `Cost3`):

1. **Deterministic Whole-Processor Theorem (`theoremA5_V2_pin2_v4_deterministic`)**:
   operates over `RefinedProcessorTrace24` (where `hDispatched`, `hMarker`, and `hVaults` are
   derived directly from unfolded pinned `AspisV2Pool/Funs.lean` handlers in `NativePoolHandlers24`,
   NOT assumed per-root fields), proving nullifier uniqueness, B1 marker occupancy, native-SOL
   vault custody, exact vault-to-ledger lamport linkage, and conditional funds conservation.
2. **Sound Adaptive `TopIff` + `BCHLink` Theorem (`theoremA5_V2_pin2_v4_adaptive_topIff`)**:
   replaces the deleted vacuous `theoremA5_V2_pin2_complete_adaptive`. Goes through refereed
   `iff.TopIff`, `verify_return_data_w24_sound_concrete` (zero proposed rows), and BCH-discharged
   `BCHLink.Refinement.adaptive_failure_bound_proved`, with `k` constrained
   (`terminalCount24 ≤ k`), `Cost3` Poseidon2 work budget `v2FundsFullByteWork3`, ZERO `TraceSound H`,
   ZERO `SHA H`, and ZERO `BCH25_Theorem_4_6`.
3. **Pure `TopIff` Adaptive Theorem (`theoremA5_V2_pin2_v4_adaptive_iff_only`)**:
   routes directly through `iff.TopIff.verify_iff_model_from_publicMatch_pure` + `Exchange.reduction`
   + `v2_proximity` with zero verifier `solana_hash` axioms.
4. **Distinct Per-Submission Multi-Statement Adaptive Theorem
   (`theoremA5_V2_pin2_v4_adaptive_multi_statement`)**:
   supports distinct `Payment.Public` statements across all `j ≤ k` committed spends via
   `V2.Campaign.emitted` + `Cost3`'s `runBatch` + `iff.TopIff` + `v2_proximity`, with ONE shared
   `v2FundsFullByteBound3 U Q k N` bound and ZERO probabilistic `reads`/`submissions`/`binding`.
5. **Discharged Campaign Theorem with `702,297 * k` Restored
   (`theoremA5_V2_pin2_v4_cost3_campaign_discharged`)**:
   eliminates `O5_CampaignCpiBridge`'s probabilistic `reads`/`submissions`/`binding` premises and
   uses `v2FundsCampaignWork3` (restoring `C_log * 1369 * k = 702,297 * k` and `Cost3` `C_acc3`).

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations, zero proposed rows,
and `SplVaultCustody24` is NOT imported.
-/

set_option autoImplicit false

namespace V2.Funds4.TheoremA5V2Pin2V4

open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost2.Security V2.Cost3 V2.Cost3.Security
open V2.Refine.Rev
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.AirToSpend24 V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24
open V2.Funds4.AdaptiveCpiBridge24 V2.Funds4.Cost3Soundness24 V2.Funds4.NativePoolHandlers24

/-- Compile a `RefinedProcessorTrace24` directly into `PinnedV2PoolRun24` via
`refinedTrace_to_wholeProcessorTrace24` and `wholeProcessorTrace_to_pinnedV2PoolRun24`. -/
noncomputable def refinedTrace_to_pinnedV2PoolRun24
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) :
    PinnedV2PoolRun24 program_id system poseidon24Ops masterKey natives nv :=
  wholeProcessorTrace_to_pinnedV2PoolRun24
    (refinedTrace_to_wholeProcessorTrace24 sdk hRentRow hRentZeroPos tr)

theorem refinedTrace_pinnedRun_events_eq
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) :
    (refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos tr).events =
      refinedTraceEvents24 tr := by
  unfold refinedTrace_to_pinnedV2PoolRun24 PinnedV2PoolRun24.events
    wholeProcessorTrace_to_pinnedV2PoolRun24
  exact refinedTrace_events_eq_whole sdk hRentRow hRentZeroPos tr

theorem refinedTrace_pinnedRun_sInit_eq
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) :
    (refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos tr).sInit = tr.sInit := rfl

theorem refinedTrace_pinnedRun_sAfter_eq
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent) :
    (refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos tr).sAfter = tr.sAfter := rfl

attribute [irreducible] refinedTrace_to_pinnedV2PoolRun24

theorem refinedTrace_checkpoint_leaves_bounded
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent)
    {N : ℕ} (hLen : (refinedTraceEvents24 tr).length ≤ N) :
    CheckpointLeavesBounded24 N (refinedTraceEvents24 tr) := fun ls hMem =>
  (genesis_forestTrace_checkpoint_leaves_le poseidon24Ops (refinedTraceForestSteps tr.txs) ls hMem).trans hLen

private theorem prob_event_le_of_or {Q : ℕ} {P A B : Exchange.Words Q → Prop} {a b : ℚ}
    (hA : V2.Sound.prob (V2.Sound.event A) ≤ a)
    (hB : V2.Sound.prob (V2.Sound.event B) ≤ b)
    (hImp : ∀ y : Exchange.Words Q, P y → A y ∨ B y) :
    V2.Sound.prob (V2.Sound.event P) ≤ a + b := by
  refine (V2.Sound.prob_mono ?_).trans (V2.Sound.prob_join hA hB)
  intro y hy
  rw [V2.Sound.occurs] at hy
  exact (@Finset.mem_union (Exchange.Words Q) (Classical.decEq _) _ _ _).mpr
    ((hImp y hy).imp (V2.Sound.occurs.mpr) (V2.Sound.occurs.mpr))

/-! ## 1. Deterministic V4 Headline Theorem over Unfolded Native-SOL Pool Handlers -/

/-- **V4 Deterministic Funds Theorem (`theoremA5_V2_pin2_v4_deterministic`)**:
for any `RefinedProcessorTrace24` (where `hDispatched`, `hMarker`, and `hVaults` are derived
from unfolded pinned `AspisV2Pool/Funs.lean` handlers in `NativePoolHandlers24`):
1. All committed `ASQ2` nullifiers are duplicate-free (`Nodup`) and their unique B1 markers are
   occupied in `tr.sAfter`;
2. Ledger nullifiers are duplicate-free (`Nodup`);
3. Every tracked native-SOL vault retains Pool ownership, empty data, and `rentMin`;
4. Physical vault-to-ledger lamport conservation holds;
5. Conditional on `¬ MissingSpendWitness24` and `¬ SeqPoseidon2Break24`, full
   `FundsConservedAndSolvent24` holds (no unearned payout from any tracked native-SOL vault). -/
theorem theoremA5_V2_pin2_v4_deterministic
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (tr : RefinedProcessorTrace24 program_id system masterKey natives nv
      cellBytes refBytes cellLamports rent)
    (extW : Nat → Option SpendWitness24) :
    let run := refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos tr
    (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) run.markerTxs).Nodup ∧
    SpentOccupied (MarkerOccupied24 program_id) (b1MarkerKey24 program_id masterKey)
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) run.markerTxs) tr.sAfter ∧
    (ledgerNullifiers24 (refinedTraceEvents24 tr)).Nodup ∧
    AllNativeVaultsSafe24 program_id natives tr.sAfter ∧
    (tr.sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * totalDeposited24 (refinedTraceEvents24 tr) ≤
      (tr.sAfter nv.vaultKey).copied_lamports.val +
        NATIVE_SOL_UNIT * (totalWithdrawn24 (refinedTraceEvents24 tr) + totalFees24 (refinedTraceEvents24 tr)) ∧
    (¬ MissingSpendWitness24 poseidon24Ops (refinedTraceEvents24 tr) extW →
      ¬ SeqPoseidon2Break24 poseidon24Ops (refinedTraceEvents24 tr) extW →
      FundsConservedAndSolvent24 run extW) := by
  dsimp only
  let run := refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos tr
  have hEv : run.events = refinedTraceEvents24 tr :=
    refinedTrace_pinnedRun_events_eq sdk hRentRow hRentZeroPos tr
  have hSInit : run.sInit = tr.sInit :=
    refinedTrace_pinnedRun_sInit_eq sdk hRentRow hRentZeroPos tr
  have hSAfter : run.sAfter = tr.sAfter :=
    refinedTrace_pinnedRun_sAfter_eq sdk hRentRow hRentZeroPos tr
  have hDet := theoremA5_V2_pin2_deterministic sdk.hPoolNeSys run extW
  have hOcc := hDet.2.1; rw [hSAfter] at hOcc
  have hSafe := hDet.2.2.2.1; rw [hSAfter] at hSafe
  have hBal := hDet.2.2.2.2.1; rw [hEv, hSInit, hSAfter] at hBal
  have hNf := hDet.2.2.1; rw [hEv] at hNf
  refine ⟨hDet.1, hOcc, hNf, hSafe, hBal, ?_⟩
  intro hNoMiss hNoBreak
  rw [← hEv] at hNoMiss hNoBreak
  exact hDet.2.2.2.2.2.2 hNoMiss hNoBreak

/-! ## 2. Sound Adaptive `TopIff` + `BCHLink` Headline Theorem (Replaces Vacuous Adaptive Theorem) -/

/-- **V4 Headline Adaptive Theorem via Refereed `TopIff` + `BCHLink` (`theoremA5_V2_pin2_v4_adaptive_topIff`)**:
directly replaces the deleted vacuous `theoremA5_V2_pin2_complete_adaptive`:
- Goes through `verify_return_data_w24_sound_concrete` (zero proposed rows) and BCH-discharged
  `BCHLink.Refinement.adaptive_failure_bound_proved` (ZERO `TraceSound H`, ZERO `SHA H`,
  ZERO `BCH25_Theorem_4_6`).
- Constrains `k` via `hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y)) ≤ k`.
- Uses unfolded pinned `AspisV2Pool` native-SOL handlers (`RefinedProcessorTrace24`).
- Uses scaled `Cost3` Poseidon2 work budget `v2FundsFullByteWork3 U Q k N`. -/
theorem theoremA5_V2_pin2_v4_adaptive_topIff
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (pay : Payment.Public) (alloc : VerifierAllocations)
    (u : Exchange.User) (U Q k N : ℕ)
    (trs : Exchange.Words Q →
      RefinedProcessorTrace24 program_id system masterKey natives nv
        cellBytes refBytes cellLamports rent)
    (hLen : ∀ y, (refinedTraceEvents24 (trs y)).length ≤ N)
    (hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y)) ≤ k)
    (hCpi : ∀ (y : Exchange.Words Q) (i : Nat) (hi : i < (refinedTraceEvents24 (trs y)).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (refinedTraceEvents24 (trs y))[i]'hi = .terminal laneId pub →
      RecordedAsq2CpiRecord24 (Exchange.byteRun u Q [] y) pay pub)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (U + 5912 * Q + 99014419355 * k) (f1CollisionAllowance24 N)
      (fun y => ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y))
        (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))))) :
    let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
    let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))
    (∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter) ∧
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) ≤
      v2FundsFullByteBound3 U Q k N ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  dsimp only
  let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
  let evs := fun y => refinedTraceEvents24 (trs y)
  let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (evs y)
  have hDetAll : ∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter := by
    intro y
    have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
    exact ⟨hD.1, hD.2.2.2.1⟩
  have hO5 := o5_adaptive_topIff_proved pay alloc u Q k evs hTermLeK hCpi
  have hO6 : V2.Sound.prob (V2.Sound.event fun y => SeqPoseidon2Break24 poseidon24Ops (evs y) (extWs y)) ≤
      epsP2Coll24 (v2FundsFullByteWork3 U Q k N) :=
    o6_reduction_fullByte3 (fun P => V2.Sound.prob (V2.Sound.event P))
      (fun A B hAB => V2.Sound.prob_mono (by
        intro y hy; rw [V2.Sound.occurs] at hy ⊢; exact hAB y hy))
      poseidon24Ops U Q k N evs extWs hLen
      (fun y => refinedTrace_checkpoint_leaves_bounded (trs y) (hLen y))
      hColl
  refine ⟨hDetAll, ?_, RO.factor_small, RO.factor_read⟩
  unfold v2FundsFullByteBound3
  refine prob_event_le_of_or hO5 hO6 (fun y hy => ?_)
  by_contra hNeither
  push Not at hNeither
  have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
  exact hy (hD.2.2.2.2.2 hNeither.1 hNeither.2)

/-- **Pure `iff.TopIff` Adaptive Headline Theorem (`theoremA5_V2_pin2_v4_adaptive_iff_only`)**:
same hypotheses and bound as `theoremA5_V2_pin2_v4_adaptive_topIff`, routing directly through
`iff.TopIff.verify_iff_model_from_publicMatch_pure` + `Exchange.reduction` + `v2_proximity`
(without invoking `BCHLink.AdaptiveFailure`). -/
theorem theoremA5_V2_pin2_v4_adaptive_iff_only
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (pay : Payment.Public) (alloc : VerifierAllocations)
    (u : Exchange.User) (U Q k N : ℕ)
    (trs : Exchange.Words Q →
      RefinedProcessorTrace24 program_id system masterKey natives nv
        cellBytes refBytes cellLamports rent)
    (hLen : ∀ y, (refinedTraceEvents24 (trs y)).length ≤ N)
    (hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y)) ≤ k)
    (hCpi : ∀ (y : Exchange.Words Q) (i : Nat) (hi : i < (refinedTraceEvents24 (trs y)).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (refinedTraceEvents24 (trs y))[i]'hi = .terminal laneId pub →
      RecordedAsq2CpiRecord24 (Exchange.byteRun u Q [] y) pay pub)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (U + 5912 * Q + 99014419355 * k) (f1CollisionAllowance24 N)
      (fun y => ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y))
        (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))))) :
    let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
    let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))
    (∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter) ∧
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) ≤
      v2FundsFullByteBound3 U Q k N ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  dsimp only
  let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
  let evs := fun y => refinedTraceEvents24 (trs y)
  let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (evs y)
  have hDetAll : ∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter := by
    intro y
    have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
    exact ⟨hD.1, hD.2.2.2.1⟩
  have hO5 := o5_adaptive_iff_only_proved pay alloc u Q k evs hTermLeK hCpi
  have hO6 : V2.Sound.prob (V2.Sound.event fun y => SeqPoseidon2Break24 poseidon24Ops (evs y) (extWs y)) ≤
      epsP2Coll24 (v2FundsFullByteWork3 U Q k N) :=
    o6_reduction_fullByte3 (fun P => V2.Sound.prob (V2.Sound.event P))
      (fun A B hAB => V2.Sound.prob_mono (by
        intro y hy; rw [V2.Sound.occurs] at hy ⊢; exact hAB y hy))
      poseidon24Ops U Q k N evs extWs hLen
      (fun y => refinedTrace_checkpoint_leaves_bounded (trs y) (hLen y))
      hColl
  refine ⟨hDetAll, ?_, RO.factor_small, RO.factor_read⟩
  unfold v2FundsFullByteBound3
  refine prob_event_le_of_or hO5 hO6 (fun y hy => ?_)
  by_contra hNeither
  push Not at hNeither
  have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
  exact hy (hD.2.2.2.2.2 hNeither.1 hNeither.2)

/-! ## 3. Multi-Statement Adaptive Headline Theorem (Distinct Statements per Submission, `Cost3`) -/

/-- **V4 Headline Multi-Statement Adaptive Theorem (`theoremA5_V2_pin2_v4_adaptive_multi_statement`)**:
handles **arbitrary distinct `Payment.Public` statements** across all `j ≤ k` committed terminal
spends via `V2.Campaign.emitted` + `Cost3`'s `runBatch` (`extractFromByteIndexV3M`) + `iff.TopIff`
+ BCH-discharged `v2_proximity`, over unfolded pinned `AspisV2Pool` handlers (`RefinedProcessorTrace24`),
with `k` constrained (`terminalCount24 ≤ k`), scaled `Cost3` work budget `v2FundsFullByteWork3 U Q k N`,
ZERO probabilistic `reads`/`submissions`/`binding` premises, ZERO `TraceSound H`, ZERO `BCH25_Theorem_4_6`! -/
theorem theoremA5_V2_pin2_v4_adaptive_multi_statement
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (alloc : VerifierAllocations)
    (u : Exchange.User) (U Q k N : ℕ)
    (trs : Exchange.Words Q →
      RefinedProcessorTrace24 program_id system masterKey natives nv
        cellBytes refBytes cellLamports rent)
    (hLen : ∀ y, (refinedTraceEvents24 (trs y)).length ≤ N)
    (hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y)) ≤ k)
    (hCpi : ∀ (y : Exchange.Words Q) (i : Nat) (hi : i < (refinedTraceEvents24 (trs y)).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (refinedTraceEvents24 (trs y))[i]'hi = .terminal laneId pub →
      ∃ pay : Payment.Public, Nonempty (RecordedAsq2CpiRecord24 (Exchange.byteRun u Q [] y) pay pub))
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (U + 5912 * Q + 99014419355 * k) (f1CollisionAllowance24 N)
      (fun y => ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y))
        (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))))) :
    let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
    let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))
    (∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter) ∧
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) ≤
      v2FundsFullByteBound3 U Q k N ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  dsimp only
  let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
  let evs := fun y => refinedTraceEvents24 (trs y)
  let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (evs y)
  have hDetAll : ∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter := by
    intro y
    have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
    exact ⟨hD.1, hD.2.2.2.1⟩
  have hO5 := o5_adaptive_multi_statement_proved alloc u Q k evs hTermLeK hCpi
  have hO6 : V2.Sound.prob (V2.Sound.event fun y => SeqPoseidon2Break24 poseidon24Ops (evs y) (extWs y)) ≤
      epsP2Coll24 (v2FundsFullByteWork3 U Q k N) :=
    o6_reduction_fullByte3 (fun P => V2.Sound.prob (V2.Sound.event P))
      (fun A B hAB => V2.Sound.prob_mono (by
        intro y hy; rw [V2.Sound.occurs] at hy ⊢; exact hAB y hy))
      poseidon24Ops U Q k N evs extWs hLen
      (fun y => refinedTrace_checkpoint_leaves_bounded (trs y) (hLen y))
      hColl
  refine ⟨hDetAll, ?_, RO.factor_small, RO.factor_read⟩
  unfold v2FundsFullByteBound3
  refine prob_event_le_of_or hO5 hO6 (fun y hy => ?_)
  by_contra hNeither
  push Not at hNeither
  have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
  exact hy (hD.2.2.2.2.2 hNeither.1 hNeither.2)

/-! ## 4. General `Cost3` Campaign Headline Theorem (Probabilistic Fields Discharged, `702,297 * k` Restored) -/

/-- **V4 Discharged `Cost3` Campaign Theorem (`theoremA5_V2_pin2_v4_cost3_campaign_discharged`)**:
discharges ALL probabilistic fields of `funds2`'s `O5_CampaignCpiBridge` (`reads`, `submissions`,
`binding`), retargets the Poseidon2 work budget `t` to `v2FundsCampaignWork3 U Q k N` (restoring
`C_log * 1369 * k = 702,297 * k` and `Cost3` `C_acc3 = 99,014,690,126`), and supports distinct
per-submission statements over `RefinedProcessorTrace24`. -/
theorem theoremA5_V2_pin2_v4_cost3_campaign_discharged
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (u : Exchange.User) (U Q k N : ℕ)
    (trs : Exchange.Words Q →
      RefinedProcessorTrace24 program_id system masterKey natives nv
        cellBytes refBytes cellLamports rent)
    (hLen : ∀ y, (refinedTraceEvents24 (trs y)).length ≤ N)
    (hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y)) ≤ k)
    (hExtractOnCovered : ∀ (y : Exchange.Words Q),
      V2.Campaign.covered u Q (Exchange.byteRun u Q [] y) →
      ∀ (idx : Nat) (hi : idx < (refinedTraceEvents24 (trs y)).length)
        (laneId : Fin 8) (pub : PublicPayment24),
        (refinedTraceEvents24 (trs y))[idx]'hi = .terminal laneId pub →
        ∃ (pay : Payment.Public) (hVal : Payment.validate pay = some pay.toStatement)
          (wit : Witness M),
          pub = publicPaymentOfValidated pay pay.toStatement hVal ∧
          Valid (Payment.relation pay.toStatement v2Geometry) wit)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (reductionWorkShared3 Q 0 k U) (f1CollisionAllowance24 N)
      (fun y => ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y))
        (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))))) :
    let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
    let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))
    (∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter) ∧
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) ≤
      Q * (RO.factor * readLimit) + J Q + epsP2Coll24 (v2FundsCampaignWork3 U Q k N) ∧
    RO.factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ RO.factor * readLimit < R := by
  dsimp only
  let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
  let evs := fun y => refinedTraceEvents24 (trs y)
  let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (evs y)
  have _ := hTermLeK
  have hDetAll : ∀ y,
      (committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) (runs y).markerTxs).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (trs y).sAfter := by
    intro y
    have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
    exact ⟨hD.1, hD.2.2.2.1⟩
  have hO5 := o5_campaign_probabilistic_fields_discharged u Q evs hExtractOnCovered
  have hO6 : V2.Sound.prob (V2.Sound.event fun y => SeqPoseidon2Break24 poseidon24Ops (evs y) (extWs y)) ≤
      epsP2Coll24 (v2FundsCampaignWork3 U Q k N) :=
    o6_reduction_campaign3 (fun P => V2.Sound.prob (V2.Sound.event P))
      (fun A B hAB => V2.Sound.prob_mono (by
        intro y hy; rw [V2.Sound.occurs] at hy ⊢; exact hAB y hy))
      poseidon24Ops U Q k N evs extWs hLen
      (fun y => refinedTrace_checkpoint_leaves_bounded (trs y) (hLen y))
      hColl
  refine ⟨hDetAll, ?_, hO5.2.1, hO5.2.2⟩
  refine prob_event_le_of_or hO5.1 hO6 (fun y hy => ?_)
  by_contra hNeither
  push Not at hNeither
  have hD := theoremA5_V2_pin2_v4_deterministic sdk hRentRow hRentZeroPos (trs y) (extWs y)
  exact hy (hD.2.2.2.2.2 hNeither.1 hNeither.2)

/-- **Concrete `Q = 2^96, k = 2^20, N = 2^20` Specialization (`theoremA5_V2_pin2_v4_concrete_Q96`)**:
instantiates `theoremA5_V2_pin2_v4_adaptive_multi_statement` with `v2_funds_cost3_fullByte_Q96_k20_N20`,
yielding failure probability `< (661 / 1000) * 2^-37 < 2^-37` (`133.60` work-normalised bits)
with BCH discharged, zero `TraceSound H`, and unfolded native-SOL Pool handlers. -/
theorem theoremA5_V2_pin2_v4_concrete_Q96
    {program_id system masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    {rent : solana_rent.Rent}
    (sdk : AdoptedV1SdkRows24 program_id system cellBytes refBytes cellLamports)
    (hRentRow : ClusterRentMinRow24 rent nv.rentMin)
    (hRentZeroPos : ∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 → 1 ≤ r0.val)
    (alloc : VerifierAllocations)
    (u : Exchange.User)
    (trs : Exchange.Words (2 ^ 96) →
      RefinedProcessorTrace24 program_id system masterKey natives nv
        cellBytes refBytes cellLamports rent)
    (hLen : ∀ y, (refinedTraceEvents24 (trs y)).length ≤ 2 ^ 20)
    (hTermLeK : ∀ y, terminalCount24 (refinedTraceEvents24 (trs y)) ≤ 2 ^ 20)
    (hCpi : ∀ (y : Exchange.Words (2 ^ 96)) (i : Nat) (hi : i < (refinedTraceEvents24 (trs y)).length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (refinedTraceEvents24 (trs y))[i]'hi = .terminal laneId pub →
      ∃ pay : Payment.Public, Nonempty (RecordedAsq2CpiRecord24 (Exchange.byteRun u (2 ^ 96) [] y) pay pub))
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event P))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20) + 5912 * 2 ^ 96 + 99014419355 * 2 ^ 20)
      (f1CollisionAllowance24 (2 ^ 20))
      (fun y => ledgerQueries24 poseidon24Ops (refinedTraceEvents24 (trs y))
        (canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))))) :
    let runs := fun y => refinedTrace_to_pinnedV2PoolRun24 sdk hRentRow hRentZeroPos (trs y)
    let extWs := fun y => canonicalSpendExtractor24 poseidon24Ops (refinedTraceEvents24 (trs y))
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words (2 ^ 96) =>
      ¬ FundsConservedAndSolvent24 (runs y) (extWs y)) <
      (661 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 37) := by
  have hMain := theoremA5_V2_pin2_v4_adaptive_multi_statement sdk hRentRow hRentZeroPos alloc
    u (baselineAdversaryWork (2 ^ 96) 0 (2 ^ 20)) (2 ^ 96) (2 ^ 20) (2 ^ 20)
    trs hLen hTermLeK hCpi hColl
  exact lt_of_le_of_lt hMain.2.1 v2_funds_cost3_fullByte_Q96_k20_N20.2.1

#print axioms theoremA5_V2_pin2_v4_deterministic
#print axioms theoremA5_V2_pin2_v4_adaptive_topIff
#print axioms theoremA5_V2_pin2_v4_adaptive_iff_only
#print axioms theoremA5_V2_pin2_v4_adaptive_multi_statement
#print axioms theoremA5_V2_pin2_v4_cost3_campaign_discharged
#print axioms theoremA5_V2_pin2_v4_concrete_Q96

end V2.Funds4.TheoremA5V2Pin2V4
