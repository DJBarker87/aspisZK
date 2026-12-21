import Sound.Campaign
import Sound.Charges
import Sound.Model
import Sound.Record
import funds.DoubleSpend
import funds.BoundedCollision
import funds.MerkleForest24
import funds.UtxoConservation24

/-!
# Theorem A5-V2: Aspis V2 Funds Conservation, No Double Spend, and No Unearned Payout

Ported from V1 `proofs/end-to-end/E2ETheoremA5.lean`, `E2ETheoremA4.lean`,
`E2ECampaignConservation.lean`, and `E2EAssembly.lean` (branch `e2e-sound`, commit
`0cc6729ce69`). Replaces V1's `(Q + k) / 2^100` soundness term with the proved V2
per-submission and campaign soundness terms from `docs/v2-128/PROOF128.md` and
`docs/v2-128/lean436/` (`V2.Sound.readLimit`, `V2.Sound.submitLimit`, `V2.Sound.J`,
`V2.Sound.unit133`), together with V2's width-24 Poseidon2 bound `epsP2Coll24`.

Target not yet established: the six open implementation and composition obligations
(`V2FundsOpenObligations`) remain explicitly listed hypotheses until V2 verifier accepted-run
refinement, V2 pool (`ASQ2`) settlement refinement, width-24 pool lifecycle (`initialize`,
`deposit`, `checkpoint`), and shared-oracle campaign transport are closed.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace V2.Funds.TheoremA5V2

open V2.Sound
open V2.Funds.DoubleSpend
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24

/-- V2 combined campaign funds soundness bound (`PROOF128.md` §"Combined campaign bound", `h = 0`,
and `Sound.Campaign`):
- `Q`: adversary SHA-256 oracle queries,
- `A`: additional shared SHA-256 calls outside verifier and adversary,
- `k`: verifier submissions (`1369` SHA calls per submission),
- `t`: total width-24 Poseidon2 work budget (including extractor lookups). -/
noncomputable def v2FundsSoundBound (Q A k t : Nat) : ℚ :=
  ((Q + A : Nat) : ℚ) * V2.Sound.readLimit +
  (k : ℚ) * V2.Sound.submitLimit +
  V2.Sound.J (Q + A + 1369 * k) +
  epsP2Coll24 t

theorem v2FundsSoundBound_nonneg (Q A k t : Nat) : 0 ≤ v2FundsSoundBound Q A k t := by
  unfold v2FundsSoundBound V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
  have hP := epsP2Coll24_nonneg t
  positivity

/-- Single-submission (`Q = 0, A = 0, k = 1`) V2 funds bound lies strictly below
`2^-133 + epsP2Coll24 t` without grinding, replacing V1's `2^-100` headline term. -/
theorem v2FundsSoundBound_single_lt (t : Nat) :
    v2FundsSoundBound 0 0 1 t < V2.Sound.unit133 + epsP2Coll24 t := by
  unfold v2FundsSoundBound
  have hSha : V2.Sound.J 1369 ≤ (1 / 10) * V2.Sound.unit133 := V2.Sound.sha_one
  have hSub : V2.Sound.submitLimit = (7 / 10) * V2.Sound.unit133 := rfl
  have hPos : 0 < V2.Sound.unit133 := V2.Sound.unit_pos
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul,
    Nat.mul_one]
  linarith

/-- Concrete probability-measure interface over a campaign sample space `Ω`. -/
structure CampaignProb (Ω : Type) where
  prob : (Ω → Prop) → ℚ
  mono : ∀ {E F : Ω → Prop}, (∀ ω, E ω → F ω) → prob E ≤ prob F
  union_le : ∀ (E F : Ω → Prop), prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F

/-- Deterministic native SOL vault custody invariant (matching V1 `AspisRefine.NativeSol`):
the vault remains Pool-owned with zero data and lamports at or above its rent-exempt floor. -/
structure NativeVaultSpec24 (Key : Type) where
  vaultKey : Key
  rentMin : Nat
  rentPos : 0 < rentMin

def NativeVaultCustody24 {State Key : Type}
    (vaultPoolOwned : State → Key → Prop)
    (vaultLamports : State → Key → Nat)
    (natives : List (NativeVaultSpec24 Key)) (s : State) : Prop :=
  ∀ nv ∈ natives, vaultPoolOwned s nv.vaultKey ∧ nv.rentMin ≤ vaultLamports s nv.vaultKey

/-- Extraction-failure event on a campaign sample `ω`: some committed V2 terminal spend
lacks a valid extracted `SpendRelation24` witness. -/
def ExtractionFailure24 {Ω : Type} (ops : HashOps24)
    (events : Ω → List LedgerEvent24) (extW : Ω → Nat → Option SpendWitness24) (ω : Ω) : Prop :=
  ∃ (i : Nat) (hi : i < (events ω).length) (laneId : Fin 8) (pub : PublicPayment24),
    (events ω)[i]'hi = .terminal laneId pub ∧
    ¬ ∃ w, extW ω i = some w ∧ SpendRelation24 ops pub w

/-- Combined V2 funds bad event (`TheoremA5V2Bad`):
1. extraction fails on a committed `ASQ2` terminal spend, OR
2. a note is spent twice (`¬ Nodup`), OR
3. exact UTXO conservation fails, OR
4. total withdrawals plus fees exceed total deposits (unearned payout). -/
def TheoremA5V2Bad {Ω : Type} (ops : HashOps24)
    (events : Ω → List LedgerEvent24) (extW : Ω → Nat → Option SpendWitness24) (ω : Ω) : Prop :=
  ExtractionFailure24 ops events extW ω ∨
  ¬ (spentNotesList24 ops (events ω) (extW ω)).Nodup ∨
  totalDeposited24 (events ω) ≠
    totalWithdrawn24 (events ω) + totalFees24 (events ω) + unspentValue24 ops (events ω) (extW ω) ∨
  totalDeposited24 (events ω) < totalWithdrawn24 (events ω) + totalFees24 (events ω)

/-- **Explicit Open Obligations for Theorem A5-V2**.
Every remaining open obligation between V2-PIN-1's extracted verifier/pool code and a
closed end-to-end V2 funds theorem is listed here as a separate named field (no bundled
opaque assumptions). -/
structure V2FundsOpenObligations
    {Ω State Tx Root Key : Type}
    (μ : CampaignProb Ω)
    (ops : HashOps24)
    (Q A k t : Nat)
    -- Transaction and marker-state projection (Pool `ASQ2` refinement boundary):
    (txs : Ω → List Tx)
    (initialState afterState : Ω → State)
    (txPre txPost txEntry txTentative : Tx → State)
    (txCommitted : Tx → Bool)
    (txRoots : Tx → List Root)
    (rootPre rootPost : Root → State)
    (rootNullifier : Root → Option Digest24)
    (occupied : State → Key → Prop)
    (markerKey : Digest24 → Key)
    -- Native SOL vault custody projection:
    (vaultPoolOwned : State → Key → Prop)
    (vaultLamports : State → Key → Nat)
    (natives : List (NativeVaultSpec24 Key))
    -- Single-master ledger projection and extracted witnesses:
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24) : Prop where
  /-- **Obligation O1 (Pool `ASQ2` nullifier-marker refinement + adopted runtime rows)**:
  Transaction threading, preprocessing preservation, uncommitted rollback, and `ASQ2`
  marker occupancy checks (`classify_marker_24`, `prepare_marker_account_24`,
  `verify_return_and_write_state_w24`). -/
  o1_txThread : ∀ ω, Sequence txPre txPost (txs ω) (initialState ω) (afterState ω)
  o1_commAfter : ∀ ω, ∀ t ∈ txs ω, txCommitted t = true → txPost t = txTentative t
  o1_commPreprocess : ∀ ω, ∀ t ∈ txs ω, txCommitted t = true → ∀ key,
    occupied (txPre t) key → occupied (txEntry t) key
  o1_commThread : ∀ ω, ∀ t ∈ txs ω, txCommitted t = true →
    Sequence rootPre rootPost (txRoots t) (txEntry t) (txTentative t)
  o1_rootS1_pre : ∀ ω, ∀ t ∈ txs ω, txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
    rootNullifier r = some n → ¬ occupied (rootPre r) (markerKey n)
  o1_rootS1_post : ∀ ω, ∀ t ∈ txs ω, txCommitted t = true → ∀ r ∈ txRoots t, ∀ n,
    rootNullifier r = some n → occupied (rootPost r) (markerKey n)
  o1_rootS2 : ∀ ω, ∀ t ∈ txs ω, txCommitted t = true → ∀ r ∈ txRoots t, ∀ key,
    occupied (rootPre r) key → occupied (rootPost r) key
  o1_s3_uncommitted : ∀ ω, ∀ t ∈ txs ω, txCommitted t = false → ∀ key,
    occupied (txPre t) key → occupied (txPost t) key
  /-- **Obligation O2 (Ledger projection alignment)**:
  The single-master ledger's `ledgerNullifiers24` is a sublist of (or equals) the committed
  transaction nullifiers produced by `ASQ2` roots. -/
  o2_ledgerNullifiers_sub : ∀ ω,
    (committedNullifiersMulti txCommitted txRoots rootNullifier (txs ω)).Nodup →
    (ledgerNullifiers24 (events ω)).Nodup
  /-- **Obligation O3 (Pool `ASQ2` native SOL vault custody refinement)**:
  Every tracked native SOL vault keeps Pool ownership and its rent-exempt lamport floor
  across `initialState ω → afterState ω` (via `plan_native_withdrawal_transfer_from_identity_v1`
  and `transfer_lamports_v1`). -/
  o3_nativeVaultCustody : ∀ ω,
    NativeVaultCustody24 vaultPoolOwned vaultLamports natives (initialState ω) →
    NativeVaultCustody24 vaultPoolOwned vaultLamports natives (afterState ω)
  o3_initialVaults : ∀ ω, NativeVaultCustody24 vaultPoolOwned vaultLamports natives (initialState ω)
  /-- **Obligation O4 (Width-24 pool lifecycle and checkpoint root history)**:
  Width-24 `initialize`, `deposit`, `checkpoint` (currently absent from V2-PIN-1 `aspis_pool.so`)
  together with `ASQ2` establish `hAuthenticAnchors`: every committed terminal anchor equals
  a strictly earlier 8-lane forest global root built from strictly earlier leaves. -/
  o4_authenticAnchors : ∀ ω (i : Nat) (hi : i < (events ω).length) (laneId : Fin 8) (pub : PublicPayment24),
    (events ω)[i]'hi = .terminal laneId pub →
    ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List Digest24),
      (events ω)[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
      pub.anchorRoot = forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves ∧
      ∀ (lane : Fin 8) (leaf : Digest24), leaf ∈ laneLeaves lane →
        ∃ (eIdx : Nat) (he : eIdx < cIdx),
          ((events ω)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf ops = some leaf
  /-- **Obligation O5 (V2 verifier accepted-run refinement + shared-oracle extraction bound)**:
  Connecting `AspisV2` (`r1_pool_adapter_w24` + `f5w24_one_tx`) to `V2.Sound.RO.Exchange.Strict.Run.Online`
  and `V2.Sound.fresh_campaign`: extraction failure across the campaign has probability at most
  `(Q + A) * readLimit + k * submitLimit + J (Q + A + 1369 * k)`. -/
  o5_extractionSound :
    μ.prob (ExtractionFailure24 ops events extW) ≤
      ((Q + A : Nat) : ℚ) * V2.Sound.readLimit +
      (k : ℚ) * V2.Sound.submitLimit +
      V2.Sound.J (Q + A + 1369 * k)
  /-- **Obligation O6 (Option B3 width-24 Poseidon2 CR and pair-leaf zero-preimage bound)**:
  Decomposes the total Poseidon2-24 work budget `t = external + allowance`, charges the
  ledger transcript `ledgerQueries24` (covering `ownerKey`, `noteCommit`, internal `nodeCompress`
  at `0x41531005`, and level-0 `pairLeafCompress` at `0x41531006`), and asserts the generic
  `CollisionBound24` bound `epsP2Coll24 (external + allowance)`. -/
  o6_poseidon2Bound :
    ∃ (external allowance : Nat), external + allowance = t ∧
      (∀ ω, charge24 (ledgerQueries24 ops (events ω) (extW ω)) ≤ allowance) ∧
      CollisionBound24 μ.prob
        ops.ownerKey
        (NotePreimage24.commit ops)
        (fun p => ops.nodeCompress p.1 p.2)
        (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
        external allowance (fun ω => ledgerQueries24 ops (events ω) (extW ω))

/-- Connect `SeqPoseidon2Break24` directly to `epsP2Coll24` via `seqPoseidon2Break24_imp_found24`
and `BoundedCollision.CollisionBound24` (including `pairLeafCompress` at `0x41531006`). -/
theorem poseidon2Break_prob_le_epsP2Coll24
    {Ω : Type} (μ : CampaignProb Ω) (ops : HashOps24)
    (events : Ω → List LedgerEvent24) (extW : Ω → Nat → Option SpendWitness24)
    (external allowance : Nat)
    (hCharge : ∀ ω, charge24 (ledgerQueries24 ops (events ω) (extW ω)) ≤ allowance)
    (hBound : CollisionBound24 μ.prob
      ops.ownerKey
      (NotePreimage24.commit ops)
      (fun p => ops.nodeCompress p.1 p.2)
      (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
      external allowance (fun ω => ledgerQueries24 ops (events ω) (extW ω))) :
    μ.prob (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤
      epsP2Coll24 (external + allowance) := by
  calc μ.prob (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω))
      ≤ μ.prob (fun ω => wins24 ops.ownerKey (NotePreimage24.commit ops)
          (fun p => ops.nodeCompress p.1 p.2)
          (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
          allowance (ledgerQueries24 ops (events ω) (extW ω))) :=
        μ.mono fun ω h => ⟨hCharge ω, seqPoseidon2Break24_imp_found24 ops _ _ h⟩
    _ ≤ epsP2Coll24 (external + allowance) := hBound

/-- **Theorem A5-V2 (`theoremA5_V2`)**:
Establishes all four Aspis V2 funds properties under `V2FundsOpenObligations`:
1. **Nullifier uniqueness** (deterministic across every sample `ω` and every committed tx/root).
2. **Native SOL vault rent-exempt custody** (deterministic across every sample `ω`).
3. **Deterministic conservation, no double spend, and no unearned payout** on every sample `ω`
   where extraction succeeds and no width-24 Poseidon2 collision or node zero-preimage occurs.
4. **Probabilistic funds soundness bound** using the V2 `PROOF128.md` / `lean436` terms
   (`(Q + A) * readLimit + k * submitLimit + J (Q + A + 1369 * k) + epsP2Coll24 t`),
   together with the proved V2 per-submission STARK/IOP bound `V2.Sound.R < V2.Sound.unit133`. -/
theorem theoremA5_V2
    {Ω State Tx Root Key : Type}
    (μ : CampaignProb Ω)
    (ops : HashOps24)
    (Q A k t : Nat)
    (txs : Ω → List Tx)
    (initialState afterState : Ω → State)
    (txPre txPost txEntry txTentative : Tx → State)
    (txCommitted : Tx → Bool)
    (txRoots : Tx → List Root)
    (rootPre rootPost : Root → State)
    (rootNullifier : Root → Option Digest24)
    (occupied : State → Key → Prop)
    (markerKey : Digest24 → Key)
    (vaultPoolOwned : State → Key → Prop)
    (vaultLamports : State → Key → Nat)
    (natives : List (NativeVaultSpec24 Key))
    (events : Ω → List LedgerEvent24)
    (extW : Ω → Nat → Option SpendWitness24)
    (hObs : V2FundsOpenObligations μ ops Q A k t txs initialState afterState
      txPre txPost txEntry txTentative txCommitted txRoots rootPre rootPost
      rootNullifier occupied markerKey vaultPoolOwned vaultLamports natives events extW) :
    -- 1. Deterministic nullifier uniqueness and marker occupancy
    (∀ ω,
      (committedNullifiersMulti txCommitted txRoots rootNullifier (txs ω)).Nodup ∧
      SpentOccupied occupied markerKey
        (committedNullifiersMulti txCommitted txRoots rootNullifier (txs ω)) (afterState ω)) ∧
    -- 2. Deterministic native SOL vault rent-exempt custody
    (∀ ω, NativeVaultCustody24 vaultPoolOwned vaultLamports natives (afterState ω)) ∧
    -- 3. Deterministic no-double-spend, exact UTXO conservation, and no unearned payout
    (∀ ω, ¬ ExtractionFailure24 ops events extW ω → ¬ SeqPoseidon2Break24 ops (events ω) (extW ω) →
      (spentNotesList24 ops (events ω) (extW ω)).Nodup ∧
      totalDeposited24 (events ω) =
        totalWithdrawn24 (events ω) + totalFees24 (events ω) + unspentValue24 ops (events ω) (extW ω) ∧
      totalWithdrawn24 (events ω) + totalFees24 (events ω) ≤ totalDeposited24 (events ω)) ∧
    -- 4. Probabilistic funds failure bound (V2 `PROOF128.md` / `lean436` terms)
    μ.prob (TheoremA5V2Bad ops events extW) ≤ v2FundsSoundBound Q A k t ∧
    -- 5. V2 per-submission STARK/IOP term strictly below 2^-133 without grinding
    V2.Sound.R < V2.Sound.unit133 := by
  have hNull : ∀ ω,
      (committedNullifiersMulti txCommitted txRoots rootNullifier (txs ω)).Nodup ∧
      SpentOccupied occupied markerKey
        (committedNullifiersMulti txCommitted txRoots rootNullifier (txs ω)) (afterState ω) :=
    fun ω => no_double_spend_multi txPre txPost txEntry txTentative txCommitted txRoots
      rootPre rootPost rootNullifier occupied markerKey (txs ω) (initialState ω) (afterState ω)
      (hObs.o1_txThread ω) (hObs.o1_commAfter ω) (hObs.o1_commPreprocess ω)
      (hObs.o1_commThread ω) (hObs.o1_rootS1_pre ω) (hObs.o1_rootS1_post ω)
      (hObs.o1_rootS2 ω) (hObs.o1_s3_uncommitted ω)
  have hCustody : ∀ ω, NativeVaultCustody24 vaultPoolOwned vaultLamports natives (afterState ω) :=
    fun ω => hObs.o3_nativeVaultCustody ω (hObs.o3_initialVaults ω)
  have hDet : ∀ ω, ¬ ExtractionFailure24 ops events extW ω →
      ¬ SeqPoseidon2Break24 ops (events ω) (extW ω) →
      (spentNotesList24 ops (events ω) (extW ω)).Nodup ∧
      totalDeposited24 (events ω) =
        totalWithdrawn24 (events ω) + totalFees24 (events ω) + unspentValue24 ops (events ω) (extW ω) ∧
      totalWithdrawn24 (events ω) + totalFees24 (events ω) ≤ totalDeposited24 (events ω) := by
    intro ω hNoExt hNoP2
    have hSpendValid : ∀ (i : Nat) (hi : i < (events ω).length) (laneId : Fin 8) (pub : PublicPayment24),
        (events ω)[i]'hi = .terminal laneId pub →
        ∃ w, extW ω i = some w ∧ SpendRelation24 ops pub w := by
      intro i hi laneId pub hEv
      by_contra hMiss
      exact hNoExt ⟨i, hi, laneId, pub, hEv, hMiss⟩
    have hHyp : LedgerHypotheses24 ops (events ω) (extW ω) :=
      { hSpendValid := hSpendValid
        hNullifiersNodup := hObs.o2_ledgerNullifiers_sub ω (hNull ω).1
        hAuthenticAnchors := hObs.o4_authenticAnchors ω }
    exact ⟨spentNotes_nodup_24 ops hHyp hNoP2,
           utxo_conservation_exact_24 ops hHyp hNoP2,
           no_unearned_payout_24 ops hHyp hNoP2⟩
  have hIncl : ∀ ω, TheoremA5V2Bad ops events extW ω →
      ExtractionFailure24 ops events extW ω ∨ SeqPoseidon2Break24 ops (events ω) (extW ω) := by
    intro ω hBad
    by_cases hExt : ExtractionFailure24 ops events extW ω
    · exact Or.inl hExt
    · by_cases hP2 : SeqPoseidon2Break24 ops (events ω) (extW ω)
      · exact Or.inr hP2
      · exfalso
        obtain ⟨hNd, hEq, hLe⟩ := hDet ω hExt hP2
        rcases hBad with hE | hN | hC | hU
        · exact hExt hE
        · exact hN hNd
        · exact hC hEq
        · exact Nat.not_lt.mpr hLe hU
  have hO6 : μ.prob (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) ≤ epsP2Coll24 t := by
    obtain ⟨external, allowance, hSum, hCharge, hBound⟩ := hObs.o6_poseidon2Bound
    simpa [hSum] using poseidon2Break_prob_le_epsP2Coll24 μ ops events extW external allowance hCharge hBound
  have hProb : μ.prob (TheoremA5V2Bad ops events extW) ≤ v2FundsSoundBound Q A k t := by
    calc μ.prob (TheoremA5V2Bad ops events extW)
        ≤ μ.prob (fun ω => ExtractionFailure24 ops events extW ω ∨
            SeqPoseidon2Break24 ops (events ω) (extW ω)) := μ.mono hIncl
      _ ≤ μ.prob (ExtractionFailure24 ops events extW) +
            μ.prob (fun ω => SeqPoseidon2Break24 ops (events ω) (extW ω)) := μ.union_le _ _
      _ ≤ ((Q + A : Nat) : ℚ) * V2.Sound.readLimit +
            (k : ℚ) * V2.Sound.submitLimit +
            V2.Sound.J (Q + A + 1369 * k) + epsP2Coll24 t :=
            add_le_add hObs.o5_extractionSound hO6
      _ = v2FundsSoundBound Q A k t := rfl
  exact ⟨hNull, hCustody, hDet, hProb, (V2.Sound.stark_terms .queries).2⟩

#print axioms v2FundsSoundBound_nonneg
#print axioms v2FundsSoundBound_single_lt
#print axioms poseidon2Break_prob_le_epsP2Coll24
#print axioms theoremA5_V2

end V2.Funds.TheoremA5V2
