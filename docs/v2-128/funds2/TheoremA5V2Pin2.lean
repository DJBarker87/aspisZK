import AspisV2Pool.Funs
import funds.DoubleSpend
import funds.BoundedCollision
import funds.UtxoConservation24
import funds2.RuntimeRows24
import funds2.MarkerUniqueness24
import funds2.VaultCustody24
import funds2.CheckpointProvenance24
import funds2.SoundnessReduction24

/-!
# Aspis V2 Funds Theorem Against Pinned `V2-PIN-2` Pool (`AspisV2Pool/Funs.lean`, `19acebaa...`)

Main end-to-end assembly for `V2-PIN-2`, porting the audited V1 Theorem A5 structure
(`e2e-sound:proofs/end-to-end/E2ETheoremA5.lean`) directly onto the pinned `V2-PIN-2` Pool
translation (`AspisV2Pool/Funs.lean`, SHA-256 `19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b`):

1. **Obligation `O1` (Nullifier-Marker Uniqueness & `V2-PIN-1` Exploit Impossibility)**:
   discharged from pinned `create_with_seed` derivation (`MarkerUniqueness24`).
2. **Obligation `O2` (Ledger Nullifier Alignment)**:
   exact list equality `ledgerNullifiers24 events = forestStepNullifiers24 steps` (`CheckpointProvenance24`).
3. **Obligation `O3` (Native-SOL Vault Custody & Physical Lamport Linkage)**:
   two-level induction over transactions and root instructions (not modus ponens), directly
   anchored in pinned `plan_native_withdrawal_transfer_from_identity_v1` and
   `plan_custody_transfers_w24` (`VaultCustody24`), yielding physical vault-to-ledger linkage
   `sInit(vault).lamports + 1_000_000 * deposited ≤ sAfter(vault).lamports + 1_000_000 * (withdrawn + fees)`.
4. **Obligation `O4` (Checkpoint Root Provenance)**:
   induction across `AS2I`/`AS2D`/`AS2C`/`ASQ2` anchored in pinned `check_inputs_identity_w24`,
   `pair_forest_global_root_24_pool`, `compute_deposit_append_w24`, and `verify_return_data_w24`
   (`CheckpointProvenance24`).
5. **Obligation `O5` (Verifier Soundness)**:
   reduced directly to refereed `V2.Cost2.v2_costed_campaign_byteOracle_proved` (`BCHLink.Cost`,
   zero `BCH25_Theorem_4_6` premise) and refereed `V2.Sound.campaign` (`Sound.Campaign`), isolating
   the exact remaining deterministic CPI/AIR event inclusion `O5_ByteOracleCpiBridge` /
   `O5_CampaignCpiBridge` (`SoundnessReduction24`).
6. **Obligation `O6` (Poseidon2-24 Collision / Zero-Preimage)**:
   reduced directly to `BoundedCollision.CollisionBound24` at constrained total Poseidon2 work
   `t = v2FundsPoseidonWork U Q k N = U + 513 * Q + 98,595,259,726 * k + 199 * N + 421 * N^2`
   (`SoundnessReduction24`).

Uses **only** V1 owner-adopted runtime rows (`RuntimeRows24`); zero proposed rows are used in any
headline theorem. Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations.
-/

set_option autoImplicit false

namespace V2.Funds2.TheoremA5V2Pin2

open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std
open AspisV2Pool
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom
open V2.Cost V2.Cost2 V2.Cost2.Security
open V2.Funds.DoubleSpend
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24
open V2.Funds2.MarkerUniqueness24
open V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24
open V2.Funds2.SoundnessReduction24

/-! ## 1. Per-Execution Bundle for One Tracked `V2-PIN-2` Native-SOL Pool Master -/

/-- Committed 40-byte nullifiers recorded across a `PinnedPoolTxStep24` trace. -/
def committedMarkerNullifiers24 {program_id system master : solana_pubkey.Pubkey}
    (txs : List (PinnedPoolTxStep24 program_id system master)) : List (Array U8 40#usize) :=
  committedNullifiersMulti (·.committed) (·.roots) (·.spentNf) txs

/-- Complete execution record of one run of a pinned `V2-PIN-2` native-SOL Pool master
`masterKey` with native vault `nv ∈ natives`, unifying the marker, vault, and forest traces
from clean genesis (`AS2I`) to final physical state `sAfter`. -/
structure PinnedV2PoolRun24 (program_id system : solana_pubkey.Pubkey)
    (ops : HashOps24) (masterKey : solana_pubkey.Pubkey)
    (natives : List NativeVaultSpec24) (nv : NativeVaultSpec24) where
  hNvMem : nv ∈ natives
  /-- Initial physical state right after `AS2I` genesis. -/
  sInit : PhysicalAccountState24
  /-- Final physical state after the transaction sequence. -/
  sAfter : PhysicalAccountState24
  /-- Canonical 40-byte nullifier serialization (injective on `Digest24`). -/
  nfToBytes : Digest24 → Array U8 40#usize
  hNfToBytesInj : Function.Injective nfToBytes
  /-- Marker-layer transaction trace audited against pinned `prepare_marker_account_24`. -/
  markerTxs : List (PinnedPoolTxStep24 program_id system masterKey)
  hMarkerThread : Sequence (·.pre) (·.post) markerTxs sInit sAfter
  /-- Vault-layer transaction trace audited against pinned `plan_custody_transfers_w24`. -/
  vaultTxs : List (PinnedVaultTxStep24 program_id system natives)
  hVaultThread : Sequence (·.pre) (·.post) vaultTxs sInit sAfter
  hVaultInitSafe : AllNativeVaultsSafe24 program_id natives sInit
  /-- Forest-layer step trace from clean `AS2I` genesis (`genesisForestSnapshot24 ops`). -/
  forestSteps : List (PinnedForestStep24 ops)
  hForestValid : ValidForestTrace24 ops (genesisForestSnapshot24 ops) forestSteps
  /-- Cross-layer alignment: committed 40-byte marker nullifiers match serialized forest-step nullifiers. -/
  hNullifierAlign :
    (forestStepNullifiers24 forestSteps).map nfToBytes = committedMarkerNullifiers24 markerTxs
  /-- Cross-layer alignment: native-SOL vault deposit/withdrawal/fee unit totals equal the
  projected ledger event totals. -/
  hDepositAlign :
    txsDepositedUnits nv vaultTxs =
      totalDeposited24 (forestTraceEvents24 ops (genesisForestSnapshot24 ops) forestSteps)
  hWithdrawnAlign :
    txsWithdrawnUnits nv vaultTxs =
      totalWithdrawn24 (forestTraceEvents24 ops (genesisForestSnapshot24 ops) forestSteps)
  hFeeAlign :
    txsFeeUnits nv vaultTxs =
      totalFees24 (forestTraceEvents24 ops (genesisForestSnapshot24 ops) forestSteps)

/-- Projected chronological `List LedgerEvent24` of a `PinnedV2PoolRun24`. -/
def PinnedV2PoolRun24.events {program_id system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (run : PinnedV2PoolRun24 program_id system ops masterKey natives nv) : List LedgerEvent24 :=
  forestTraceEvents24 ops (genesisForestSnapshot24 ops) run.forestSteps

/-! ## 2. Deterministic Headline Theorem (`theoremA5_V2_pin2_deterministic`) -/

/-- Exact funds-safety predicate for one run and extracted spend witnesses `extW`:
1. Exact UTXO conservation (`totalDeposited = totalWithdrawn + totalFees + unspentValue`),
2. No unearned ledger payout (`totalWithdrawn + totalFees ≤ totalDeposited`),
3. Physical native-SOL vault solvency (`sInit(nv).lamports ≤ sAfter(nv).lamports`). -/
def FundsConservedAndSolvent24 {program_id system : solana_pubkey.Pubkey}
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (run : PinnedV2PoolRun24 program_id system ops masterKey natives nv)
    (extW : Nat → Option SpendWitness24) : Prop :=
  totalDeposited24 run.events =
    totalWithdrawn24 run.events + totalFees24 run.events + unspentValue24 ops run.events extW ∧
  totalWithdrawn24 run.events + totalFees24 run.events ≤ totalDeposited24 run.events ∧
  (run.sInit nv.vaultKey).copied_lamports.val ≤ (run.sAfter nv.vaultKey).copied_lamports.val

/-- **Deterministic Headline Theorem (`theoremA5_V2_pin2_deterministic`)**:
for every run of the pinned `V2-PIN-2` Pool (`AspisV2Pool/Funs.lean`, `19acebaa`) from clean `AS2I`
genesis (`program_id ≠ system`):
1. **No double spend (`O1` + `O2`)**: committed 40-byte marker nullifiers and projected ledger
   nullifiers are both `Nodup`, and every committed nullifier's unique B1 `create_with_seed`
   marker is occupied in `sAfter`.
2. **Native-SOL vault custody & exact physical lamport linkage (`O3`)**: every tracked native vault
   retains Pool ownership, empty data, and its rent-exempt floor, and
   `sInit(nv).lamports + 1_000_000 * totalDeposited24 ≤ sAfter(nv).lamports + 1_000_000 * (totalWithdrawn24 + totalFees24)`.
3. **Checkpoint root provenance (`O4`)**: every committed terminal spend authenticates a strictly
   earlier checkpoint whose leaves came from strictly earlier deposits or spends.
4. **Conditional UTXO conservation and physical vault solvency**: whenever neither
   `MissingSpendWitness24` nor `SeqPoseidon2Break24` occurs, `FundsConservedAndSolvent24` holds. -/
theorem theoremA5_V2_pin2_deterministic
    {program_id system : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (run : PinnedV2PoolRun24 program_id system ops masterKey natives nv)
    (extW : Nat → Option SpendWitness24) :
    (committedMarkerNullifiers24 run.markerTxs).Nodup ∧
    SpentOccupied (MarkerOccupied24 program_id) (b1MarkerKey24 program_id masterKey)
      (committedMarkerNullifiers24 run.markerTxs) run.sAfter ∧
    (ledgerNullifiers24 run.events).Nodup ∧
    AllNativeVaultsSafe24 program_id natives run.sAfter ∧
    ((run.sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * totalDeposited24 run.events ≤
      (run.sAfter nv.vaultKey).copied_lamports.val +
        NATIVE_SOL_UNIT * (totalWithdrawn24 run.events + totalFees24 run.events)) ∧
    AuthenticAnchors24 ops run.events ∧
    (¬ MissingSpendWitness24 ops run.events extW →
      ¬ SeqPoseidon2Break24 ops run.events extW →
      FundsConservedAndSolvent24 run extW) := by
  have ⟨hMarkerNd, hMarkerOcc⟩ :=
    pinned_pool_no_double_spend_24 program_id system masterKey
      run.markerTxs run.sInit run.sAfter run.hMarkerThread
  have hLedgNd : (ledgerNullifiers24 run.events).Nodup := by
    unfold PinnedV2PoolRun24.events
    rw [pinned_pool_ledger_nullifier_alignment_24]
    have hMapNd : ((forestStepNullifiers24 run.forestSteps).map run.nfToBytes).Nodup := by
      rw [run.hNullifierAlign]
      exact hMarkerNd
    exact List.Nodup.of_map run.nfToBytes hMapNd
  have ⟨hCustody, hBalAll⟩ :=
    pinned_pool_native_vault_custody_and_accounting_24 hNe
      run.vaultTxs run.sInit run.sAfter run.hVaultThread run.hVaultInitSafe
  have hBalNv :
      (run.sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * totalDeposited24 run.events ≤
        (run.sAfter nv.vaultKey).copied_lamports.val +
          NATIVE_SOL_UNIT * (totalWithdrawn24 run.events + totalFees24 run.events) := by
    have h0 := hBalAll nv run.hNvMem
    rw [run.hDepositAlign, run.hWithdrawnAlign, run.hFeeAlign] at h0
    exact h0
  have hAnch : AuthenticAnchors24 ops run.events :=
    pinned_pool_checkpoint_provenance_24 ops run.forestSteps run.hForestValid
  refine ⟨hMarkerNd, hMarkerOcc, hLedgNd, hCustody, hBalNv, hAnch, ?_⟩
  intro hNoMiss hNoBreak
  have hSpendValid :
      ∀ (i : Nat) (hi : i < run.events.length) (laneId : Fin 8) (pub : PublicPayment24),
        run.events[i]'hi = .terminal laneId pub →
        ∃ w, extW i = some w ∧ SpendRelation24 ops pub w := by
    intro i hi laneId pub hEv
    by_contra hNot
    exact hNoMiss ⟨i, hi, laneId, pub, hEv, hNot⟩
  have hHyp : LedgerHypotheses24 ops run.events extW :=
    { hSpendValid := hSpendValid
      hNullifiersNodup := hLedgNd
      hAuthenticAnchors := hAnch }
  have hExact := utxo_conservation_exact_24 ops hHyp hNoBreak
  have hNoUn := no_unearned_payout_24 ops hHyp hNoBreak
  have hPhys := no_unearned_physical_vault_payout_24 hBalNv hNoUn
  exact ⟨hExact, hNoUn, hPhys⟩

/-! ## 3. Probabilistic Headline Theorems (Campaign Path & Byte-Oracle Path) -/

private theorem R_lt_unit133 : V2.Sound.R < V2.Sound.unit133 := by
  have h1 : V2.Sound.R ≤ V2.Sound.submitLimit := V2.Sound.submission_bound
  unfold V2.Sound.submitLimit at h1
  have hpos : (0 : ℚ) < V2.Sound.unit133 := V2.Sound.unit_pos
  linarith

/-- **Headline V2 Funds Theorem Against Pinned `V2-PIN-2` Pool (General Campaign Path)**:
over any finite probability space `Ω`, for a family of runs `run ω` of at most `N` committed ledger
events (`(run ω).events.length ≤ N`), under:
- `O5_CampaignCpiBridge Q k ops (fun ω => (run ω).events) extW` (isolated deterministic bridge to
  refereed `V2.Sound.campaign`), and
- `CollisionBound24` at constrained external work `U + 513 * Q + 98,595,259,726 * k` and proved
  allowance `f1CollisionAllowance24 N = 199 * N + 421 * N^2`,

PROVES:
1. Deterministically on EVERY sample `ω : Ω`: no double spend (`Nodup`), B1 marker occupancy,
   native-SOL vault custody (`AllNativeVaultsSafe24`), physical vault-to-ledger lamport linkage,
   and checkpoint root provenance.
2. Probabilistically: the probability that exact UTXO conservation OR physical native-SOL vault
   solvency fails (`¬ FundsConservedAndSolvent24 (run ω) (extW ω)`) is at most
   `v2FundsCampaignBound U Q k N = Q * readLimit + k * submitLimit + J (Q + 1369 * k) + epsP2Coll24 (v2FundsPoseidonWork U Q k N)`.
3. Reference single-submission bound `V2.Sound.R < V2.Sound.unit133` (`< 2^-133`). -/
theorem theoremA5_V2_pin2_campaign {Ω : Type} [Fintype Ω]
    {program_id system : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (U Q k N : ℕ)
    (run : Ω → PinnedV2PoolRun24 program_id system ops masterKey natives nv)
    (extW : Ω → Nat → Option SpendWitness24)
    (hLen : ∀ ω, (run ω).events.length ≤ N)
    (hO5 : O5_CampaignCpiBridge Q k ops (fun ω => (run ω).events) extW)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (Finset.univ.filter fun ω : Ω => P ω))
      ops.ownerKey (NotePreimage24.commit ops) (fun pr => ops.nodeCompress pr.1 pr.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun ω => ledgerQueries24 ops (run ω).events (extW ω))) :
    (∀ ω, (committedMarkerNullifiers24 (run ω).markerTxs).Nodup ∧
          (ledgerNullifiers24 (run ω).events).Nodup ∧
          AllNativeVaultsSafe24 program_id natives (run ω).sAfter ∧
          AuthenticAnchors24 ops (run ω).events) ∧
    V2.Sound.prob (Finset.univ.filter fun ω : Ω =>
      ¬ FundsConservedAndSolvent24 (run ω) (extW ω)) ≤
      v2FundsCampaignBound U Q k N ∧
    V2.Sound.R < V2.Sound.unit133 := by
  have hDet : ∀ ω,
      (committedMarkerNullifiers24 (run ω).markerTxs).Nodup ∧
      (ledgerNullifiers24 (run ω).events).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (run ω).sAfter ∧
      AuthenticAnchors24 ops (run ω).events := by
    intro ω
    have h := theoremA5_V2_pin2_deterministic hNe (run ω) (extW ω)
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  have hCk : ∀ ω, CheckpointLeavesBounded24 N (run ω).events := by
    intro ω ls hMem
    exact (genesis_forestTrace_checkpoint_leaves_le ops (run ω).forestSteps ls hMem).trans (hLen ω)
  have hFailSub :
      (Finset.univ.filter fun ω : Ω => ¬ FundsConservedAndSolvent24 (run ω) (extW ω)) ⊆
      (Finset.univ.filter fun ω : Ω =>
        MissingSpendWitness24 ops (run ω).events (extW ω) ∨
        SeqPoseidon2Break24 ops (run ω).events (extW ω)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    by_contra hNeither
    have ⟨h1, h2⟩ := not_or.mp hNeither
    have hD := (theoremA5_V2_pin2_deterministic hNe (run ω) (extW ω)).2.2.2.2.2.2 h1 h2
    exact hω hD
  have hComb := o5_o6_combined_campaign U Q k N ops (fun ω => (run ω).events) extW hLen hCk hO5 hColl
  have hProb : V2.Sound.prob (Finset.univ.filter fun ω : Ω =>
      ¬ FundsConservedAndSolvent24 (run ω) (extW ω)) ≤ v2FundsCampaignBound U Q k N :=
    (V2.Sound.prob_mono hFailSub).trans hComb
  exact ⟨hDet, hProb, R_lt_unit133⟩

/-- **Headline V2 Funds Theorem Against Pinned `V2-PIN-2` Pool (Byte-Oracle Path, ZERO `BCH25` Premise)**:
instantiates `O5` directly via refereed `V2.Cost2.v2_costed_campaign_byteOracle_proved`
(`BCHLink/Cost.lean:37`, `REFEREE-BCHLINK.md` ACCEPT) and `O6` via `CollisionBound24` at constrained
work `t = v2FundsPoseidonWork U Q k N`. -/
theorem theoremA5_V2_pin2_byteOracle
    {program_id system : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {ops : HashOps24} {masterKey : solana_pubkey.Pubkey}
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (u : Exchange.User) (k U Q N : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope) (scan : Scan)
    (run : Exchange.Words Q → PinnedV2PoolRun24 program_id system ops masterKey natives nv)
    (extW : Exchange.Words Q → Nat → Option SpendWitness24)
    (hLen : ∀ y, (run y).events.length ≤ N)
    (hO5 : O5_ByteOracleCpiBridge u k Q p env scan ops (fun y => (run y).events) extW)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q => P y))
      ops.ownerKey (NotePreimage24.commit ops) (fun pr => ops.nodeCompress pr.1 pr.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun y => ledgerQueries24 ops (run y).events (extW y))) :
    (∀ y, (committedMarkerNullifiers24 (run y).markerTxs).Nodup ∧
          (ledgerNullifiers24 (run y).events).Nodup ∧
          AllNativeVaultsSafe24 program_id natives (run y).sAfter ∧
          AuthenticAnchors24 ops (run y).events) ∧
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      ¬ FundsConservedAndSolvent24 (run y) (extW y)) ≤
      Q * (factor * readLimit) + J Q + epsP2Coll24 (v2FundsPoseidonWork U Q k N) ∧
    factor * readLimit < V2.Sound.R ∧
    V2.Sound.R < V2.Sound.unit133 := by
  have hDet : ∀ y,
      (committedMarkerNullifiers24 (run y).markerTxs).Nodup ∧
      (ledgerNullifiers24 (run y).events).Nodup ∧
      AllNativeVaultsSafe24 program_id natives (run y).sAfter ∧
      AuthenticAnchors24 ops (run y).events := by
    intro y
    have h := theoremA5_V2_pin2_deterministic hNe (run y) (extW y)
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  have hCk : ∀ y, CheckpointLeavesBounded24 N (run y).events := by
    intro y ls hMem
    exact (genesis_forestTrace_checkpoint_leaves_le ops (run y).forestSteps ls hMem).trans (hLen y)
  have hFailSub :
      (V2.Sound.event fun y : Exchange.Words Q => ¬ FundsConservedAndSolvent24 (run y) (extW y)) ⊆
      (V2.Sound.event fun y : Exchange.Words Q =>
        MissingSpendWitness24 ops (run y).events (extW y) ∨
        SeqPoseidon2Break24 ops (run y).events (extW y)) := by
    intro y hy
    simp only [V2.Sound.event, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_contra hNeither
    have ⟨h1, h2⟩ := not_or.mp hNeither
    have hD := (theoremA5_V2_pin2_deterministic hNe (run y) (extW y)).2.2.2.2.2.2 h1 h2
    exact hy hD
  have hComb := o5_o6_combined_byteOracle u k U Q N p env scan ops
    (fun y => (run y).events) extW hLen hCk hO5 hColl
  have hFac := (o5_reduction_byteOracle u k Q p env scan ops (fun y => (run y).events) extW hO5).2.2
  exact ⟨hDet, (V2.Sound.prob_mono hFailSub).trans hComb, hFac, R_lt_unit133⟩

#print axioms theoremA5_V2_pin2_deterministic
#print axioms theoremA5_V2_pin2_campaign
#print axioms theoremA5_V2_pin2_byteOracle

end V2.Funds2.TheoremA5V2Pin2
