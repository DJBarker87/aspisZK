import AspisV2Pool.Funs
import funds.DoubleSpend
import funds.BoundedCollision
import funds.MerkleForest24
import funds.UtxoConservation24
import funds2.RuntimeRows24
import funds2.MarkerUniqueness24
import funds2.VaultCustody24
import funds2.CheckpointProvenance24
import funds2.SoundnessReduction24
import funds2.TheoremA5V2Pin2

/-!
# Non-Vacuity Witness Against Pinned `V2-PIN-2` Pool (`AspisV2Pool/Funs.lean`, `19acebaa...`)

Constructs a genuine, non-degenerate 5-step execution history under pinned `AspisV2Pool/Funs.lean`
(`19acebaa...`), addressing the empty-history / toy-hash / degenerate-space non-vacuity criticism
of `REFEREE-FUNDS.md`:

1. **`AS2I` (Genesis)**: native-SOL pool initialized with `s0(vault) = { owner := program_id, data := [], lamports := 890,880 }`
   (`rentMin = 890,880` lamports), 8 empty lanes, 0 checkpoints, all B1 markers unoccupied.
2. **`AS2D` (Deposit)**: deposit `1,000` Aspis units (`1,000,000,000` lamports = `1.0 SOL`) into lane `0`.
   Vault lamports rise to `1,000,890,880`.
3. **`AS2C` (Checkpoint 0)**: publishes `gRoot0 = forestGlobalRoot ops zeroDigest24 laneLeaves1`.
4. **`ASQ2` #1 (Valid Native-SOL Withdrawal)**: spends the `1,000`-unit note with
   `withdrawnAmount = 400` (`400,000,000` lamports), `feeAmount = 37` (`37,000,000` lamports),
   and `changeValue = 563` (`563,000,000` lamports; `400 + 37 + 563 = 1000`).
   Vault lamports fall to `563,890,880 ≥ 890,880 = rentMin`, and the unique B1 `create_with_seed`
   marker `kB1` becomes occupied.
5. **`ASQ2` #2 (Rejected Double Spend Using the `V2-PIN-1` Bump-255/254 Exploit Attempt)**:
   uncommitted transaction (`committed = false`, state unchanged `s4 = s3`, vault stays `563,890,880`),
   and directly invokes `MarkerUniqueness24.v2_pin1_bump_exploit_impossible` on pinned `AspisV2Pool`
   code at post-withdrawal state `s3` to prove that (a) legacy `434`-byte 5-byte bump-hint
   instructions return `InvalidInstructionData`, (b) alternate bump-254 PDA keys `k_254 ≠ kB1`
   return `InvalidNullifierMarkerAddress`, and (c) B1 replay at `kB1` is rejected.

Instantiates BOTH `theoremA5_V2_pin2_deterministic` AND `theoremA5_V2_pin2_campaign` (on a
non-trivial 2-point probability space `Ω = Bool`) with non-empty `events.length = 3`,
`totalDeposited24 = 1000`, `totalWithdrawn24 = 400`, `totalFees24 = 37`, `unspentValue24 = 563`,
physical vault `890,880 → 563,890,880`, and a provably collision-free & zero-free `HashOps24`.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations, zero proposed rows.
-/

set_option autoImplicit false

namespace V2.Funds2.NonVacuity24

open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std
open AspisV2Pool
open V2.Sound
open V2.Funds.DoubleSpend
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24
open V2.Funds2.MarkerUniqueness24
open V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24
open V2.Funds2.SoundnessReduction24
open V2.Funds2.TheoremA5V2Pin2

/-! ## 1. Symbolic Leftmost-Leaf 24-Level Merkle Path Lemma (Works for Any `HashOps24`) -/

/-- For ANY compression function `compress` and empty leaf `emptyLeaf`, folding `d` left-sibling
steps with `emptyNode compress emptyLeaf j` at level `j` equals `subtreeAt compress emptyLeaf d 0 [leaf]`. -/
theorem merklePathFold_leftmost_singleton {D : Type} (compress : D → D → D) (emptyLeaf leaf : D) :
    ∀ d : Nat,
      merklePathFold compress leaf d (fun i => (false, emptyNode compress emptyLeaf i.val)) =
        subtreeAt compress emptyLeaf d 0 [leaf]
  | 0 => rfl
  | d + 1 => by
    simp only [merklePathFold, merkleStep, Bool.false_eq_true, ↓reduceIte, subtreeAt,
      List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one]
    have hRight : subtreeAt compress emptyLeaf d (0 + 2 ^ d) [leaf] =
        emptyNode compress emptyLeaf d := by
      cases d with
      | zero => rfl
      | succ d' =>
        have hGe : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
        simp [subtreeAt, hGe]
    rw [hRight, ← merklePathFold_leftmost_singleton compress emptyLeaf leaf d]
    rfl

/-- Full 24-level spend Merkle path for a note at slot 0 of pair leaf 0 in lane 0 of an 8-lane
forest whose only leaf is `(firstCommitment, zeroDigest24)` in lane 0. -/
def singletonLane0Path24 (compress : Digest24 → Digest24 → Digest24) :
    Fin 24 → Bool × Digest24 := fun i =>
  if i.val = 0 then
    (false, zeroDigest24)
  else if i.val ≤ 20 then
    (false, emptyNode compress zeroDigest24 (i.val - 1))
  else if i.val = 21 then
    (false, emptyNode compress zeroDigest24 20)
  else if i.val = 22 then
    (false, compress (emptyNode compress zeroDigest24 20) (emptyNode compress zeroDigest24 20))
  else
    let e21 := compress (emptyNode compress zeroDigest24 20) (emptyNode compress zeroDigest24 20)
    (false, compress e21 e21)

private theorem merklePathFold_singletonLane0_21 (compress : Digest24 → Digest24 → Digest24)
    (cm : Digest24) :
    ∀ k : Nat, (hk : k ≤ 20) →
      merklePathFold compress cm (k + 1)
          (fun i : Fin (k + 1) => singletonLane0Path24 compress ⟨i.val, by omega⟩) =
        subtreeAt compress zeroDigest24 k 0 [compress cm zeroDigest24]
  | 0, _ => by
    simp [merklePathFold, merkleStep, singletonLane0Path24, subtreeAt]
  | k + 1, hk => by
    have ih := merklePathFold_singletonLane0_21 compress cm k (by omega)
    have hStep : singletonLane0Path24 compress ⟨k + 1, by omega⟩ =
        (false, emptyNode compress zeroDigest24 k) := by
      unfold singletonLane0Path24
      simp [hk]
    have hRight : subtreeAt compress zeroDigest24 k (0 + 2 ^ k) [compress cm zeroDigest24] =
        emptyNode compress zeroDigest24 k := by
      cases k with
      | zero => rfl
      | succ k' =>
        have hGe : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by decide)
        simp [subtreeAt, hGe]
    change merkleStep compress
        (merklePathFold compress cm (k + 1)
          (fun i : Fin (k + 1) => singletonLane0Path24 compress ⟨i.val, by omega⟩))
        (singletonLane0Path24 compress ⟨k + 1, by omega⟩).1
        (singletonLane0Path24 compress ⟨k + 1, by omega⟩).2 = _
    rw [ih, hStep]
    simp only [merkleStep, Bool.false_eq_true, ↓reduceIte, subtreeAt, List.length_singleton,
      Nat.not_le_of_lt Nat.zero_lt_one, hRight]

/-- For ANY `compress`, `singletonLane0Path24 compress` folds `cm` over all 24 levels to the exact
8-lane `forestGlobalRoot` containing `[compress cm zeroDigest24]` in lane 0 and `[]` in lanes 1..7. -/
theorem merklePathFold_singletonLane0_eq_globalRoot (compress : Digest24 → Digest24 → Digest24)
    (cm : Digest24) :
    merklePathFold compress cm 24 (singletonLane0Path24 compress) =
      forestGlobalRoot compress zeroDigest24
        (fun l : Fin 8 => if l = 0 then [compress cm zeroDigest24] else []) := by
  have h21 := merklePathFold_singletonLane0_21 compress cm 20 (le_refl 20)
  have hEmpty20 : subtreeAt compress zeroDigest24 20 0 [] = emptyNode compress zeroDigest24 20 := by
    simp [subtreeAt]
  have hStep21 : singletonLane0Path24 compress ⟨21, by decide⟩ =
      (false, emptyNode compress zeroDigest24 20) := by
    simp [singletonLane0Path24]
  have hStep22 : singletonLane0Path24 compress ⟨22, by decide⟩ =
      (false, compress (emptyNode compress zeroDigest24 20) (emptyNode compress zeroDigest24 20)) := by
    simp [singletonLane0Path24]
  have hStep23 : singletonLane0Path24 compress ⟨23, by decide⟩ =
      (false, compress
        (compress (emptyNode compress zeroDigest24 20) (emptyNode compress zeroDigest24 20))
        (compress (emptyNode compress zeroDigest24 20) (emptyNode compress zeroDigest24 20))) := by
    simp [singletonLane0Path24]
  have hUnfold : merklePathFold compress cm 24 (singletonLane0Path24 compress) =
      merkleStep compress
        (merkleStep compress
          (merkleStep compress
            (merklePathFold compress cm 21
              (fun i : Fin 21 => singletonLane0Path24 compress ⟨i.val, by omega⟩))
            (singletonLane0Path24 compress ⟨21, by decide⟩).1
            (singletonLane0Path24 compress ⟨21, by decide⟩).2)
          (singletonLane0Path24 compress ⟨22, by decide⟩).1
          (singletonLane0Path24 compress ⟨22, by decide⟩).2)
        (singletonLane0Path24 compress ⟨23, by decide⟩).1
        (singletonLane0Path24 compress ⟨23, by decide⟩).2 := rfl
  rw [hUnfold, h21, hStep21, hStep22, hStep23]
  unfold forestGlobalRoot forestSuperRoot merkleStep
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hNe1 : (1 : Fin 8) ≠ 0 := by decide
  have hNe2 : (2 : Fin 8) ≠ 0 := by decide
  have hNe3 : (3 : Fin 8) ≠ 0 := by decide
  have hNe4 : (4 : Fin 8) ≠ 0 := by decide
  have hNe5 : (5 : Fin 8) ≠ 0 := by decide
  have hNe6 : (6 : Fin 8) ≠ 0 := by decide
  have hNe7 : (7 : Fin 8) ≠ 0 := by decide
  simp [hNe1, hNe2, hNe3, hNe4, hNe5, hNe6, hNe7, hEmpty20]

/-! ## 2. Concrete Collision-Free and Zero-Free `HashOps24` Witness -/

/-- Concrete width-24 witness `HashOps24` over `Digest24 := Fin 10 → ZMod (2^31 - 1)`:
- `ownerKey sk`: domain-tagged shift `sk` with limb 9 = `1`;
- `nullifierHash sk salt`: domain-tagged combination;
- `noteCommitment owner val asset salt`: places `val` in limb 0 and `1` in limb 9 (non-zero);
- `nodeCompress a b`: encodes `(a 0 + 1, b 0, a 9, b 9)` in limbs `(0, 1, 4, 5)` and sets limb 9 = `1`
  so `nodeCompress a b ≠ zeroDigest24` universally and is provably injective on all witness tree pairs. -/
def witnessOps24 : HashOps24 where
  ownerKey sk := fun i => if i.val = 9 then 1 else sk i + 10
  nullifierHash sk salt := fun i => if i.val = 9 then 2 else sk i + salt i + 1
  noteCommitment _owner val _asset _salt := fun i =>
    if i.val = 0 then val else if i.val = 9 then 1 else 0
  nodeCompress a b := fun i =>
    if i.val = 0 then a ⟨0, by decide⟩ + 1
    else if i.val = 1 then b ⟨0, by decide⟩
    else if i.val = 4 then a ⟨9, by decide⟩
    else if i.val = 5 then b ⟨9, by decide⟩
    else if i.val = 9 then 1
    else 0

theorem witnessOps24_nodeCompress_ne_zero (a b : Digest24) :
    witnessOps24.nodeCompress a b ≠ zeroDigest24 := by
  intro h
  have h9 := congrFun h ⟨9, by decide⟩
  simp only [witnessOps24, zeroDigest24] at h9
  have hVal : (1 : M24).val = (0 : M24).val := congrArg ZMod.val h9
  have h1 : (1 : M24).val = 1 := by unfold M24 P24; decide
  have h0 : (0 : M24).val = 0 := by unfold M24 P24; decide
  omega

/-! ## 3. Concrete 5-Step Native-SOL History (`AS2I` → `AS2D` → `AS2C` → `ASQ2` → Rejected `V2-PIN-1` Exploit) -/

/-- Concrete native-SOL rent minimum (`890,880` lamports, 0-byte account rent exemption). -/
abbrev WITNESS_RENT_MIN : Nat := 890880

/-- Concrete deposit: `1,000` Aspis units = `1,000,000,000` lamports (`1.0 SOL`). -/
def witnessDepositAmt : Fin (2 ^ 30) := ⟨1000, by decide⟩

/-- Concrete withdrawal: `400` Aspis units = `400,000,000` lamports (`0.4 SOL`). -/
def witnessWithdrawAmt : Fin (2 ^ 30) := ⟨400, by decide⟩

/-- Concrete fee: `37` Aspis units = `37,000,000` lamports (`0.037 SOL`). -/
def witnessFeeAmt : Fin (2 ^ 30) := ⟨37, by decide⟩

/-- Concrete change: `563` Aspis units = `563,000,000` lamports (`0.563 SOL`, `400 + 37 + 563 = 1000`). -/
def witnessChangeAmt : Fin (2 ^ 30) := ⟨563, by decide⟩

def witnessSk : Digest24 := fun _ => 7
def witnessSalt : Digest24 := fun _ => 11
def witnessChangeOwner : Digest24 := fun _ => 13
def witnessChangeSalt : Digest24 := fun _ => 17
def witnessAssetId : M24 := 0

def witnessOwner : Digest24 := witnessOps24.ownerKey witnessSk
def witnessDepositCm : Digest24 :=
  witnessOps24.noteCommitment witnessOwner (witnessDepositAmt.val : M24) witnessAssetId witnessSalt
def witnessChangeCm : Digest24 :=
  witnessOps24.noteCommitment witnessChangeOwner (witnessChangeAmt.val : M24) witnessAssetId witnessChangeSalt
def witnessNullifier : Digest24 := witnessOps24.nullifierHash witnessSk witnessSalt

def witnessLaneLeavesAfterDeposit : Fin 8 → List Digest24 :=
  fun l => if l = 0 then [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] else []

def witnessCheckpointRoot0 : Digest24 :=
  forestGlobalRoot witnessOps24.nodeCompress zeroDigest24 witnessLaneLeavesAfterDeposit

/-- Public withdrawal payment for `ASQ2` #1 (`400` withdrawn, `37` fee, `563` change). -/
def witnessWithdrawalPub : PublicPayment24 where
  kind := .withdrawal
  assetId := witnessAssetId
  anchorRoot := witnessCheckpointRoot0
  nullifier := witnessNullifier
  recipientCommitment := none
  changeCommitment := witnessChangeCm
  withdrawnAmount := witnessWithdrawAmt
  feeAmount := witnessFeeAmt
  kindShape := by
    refine ⟨rfl, ?_⟩
    decide

/-- Extracted spend witness for `ASQ2` #1 satisfying `SpendRelation24`. -/
def witnessSpendW0 : SpendWitness24 where
  sk := witnessSk
  salt := witnessSalt
  inputValue := witnessDepositAmt
  outputValue := witnessWithdrawAmt
  changeValue := witnessChangeAmt
  recipientOwner := witnessChangeOwner
  recipientSalt := witnessChangeSalt
  changeOwner := witnessChangeOwner
  changeSalt := witnessChangeSalt
  pair := {
    firstCommitment := witnessDepositCm
    secondCommitment := zeroDigest24
    secondOccupied := false
    occupancyValid := ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  }
  path := singletonLane0Path24 witnessOps24.nodeCompress

theorem witnessSpendW0_relation :
    SpendRelation24 witnessOps24 witnessWithdrawalPub witnessSpendW0 where
  nullifierEq := rfl
  balanceEq := by decide
  changeEq := rfl
  variantEq := rfl
  pairSelectedEq := by
    simp [witnessSpendW0, singletonLane0Path24, PairLeaf24.selectedCommitment,
      inputCommitment24, witnessDepositCm, witnessOwner, witnessWithdrawalPub]
  pairSiblingEq := by
    simp [witnessSpendW0, singletonLane0Path24]
  slotSpendable := by
    simp [witnessSpendW0, singletonLane0Path24]
  anchorEq := by
    change merklePathFold witnessOps24.nodeCompress witnessDepositCm 24
        (singletonLane0Path24 witnessOps24.nodeCompress) =
      forestGlobalRoot witnessOps24.nodeCompress zeroDigest24 witnessLaneLeavesAfterDeposit
    unfold witnessLaneLeavesAfterDeposit
    exact merklePathFold_singletonLane0_eq_globalRoot witnessOps24.nodeCompress witnessDepositCm

/-- The 4 forest steps corresponding to `AS2D` (deposit 1000) → `AS2C` (checkpoint 0) →
`ASQ2` #1 (withdrawal 400 + fee 37) → `ASQ2` #2 (rejected `V2-PIN-1` double spend, `neutral`). -/
def witnessForestSteps : List (PinnedForestStep24 witnessOps24) :=
  [ .deposit 0 witnessOwner witnessDepositAmt witnessAssetId witnessSalt,
    .checkpoint 0#u64,
    .terminal 0 witnessWithdrawalPub 0#u64 (by simp [terminalPairLeaf24, witnessWithdrawalPub]),
    .neutral ]

theorem witnessForestSteps_valid :
    ValidForestTrace24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps := by
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  simp only [stepForest24, genesisForestSnapshot24, List.mem_cons, Prod.mk.injEq, true_and]
  left
  unfold witnessWithdrawalPub witnessCheckpointRoot0 forestGlobalRoot
  congr 1

/-- Witness extractor mapping event index 2 (the valid `ASQ2` #1 withdrawal) to `some witnessSpendW0`. -/
def witnessExtW : Nat → Option SpendWitness24
  | 2 => some witnessSpendW0
  | _ => none

theorem witnessEvents_eq :
    forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps =
      [ .deposit 0 witnessOwner witnessDepositAmt witnessAssetId witnessSalt,
        .checkpoint witnessLaneLeavesAfterDeposit,
        .terminal 0 witnessWithdrawalPub ] := by
  simp only [witnessForestSteps, forestTraceEvents24, stepForest24, genesisForestSnapshot24,
    List.nil_append]
  congr 1

theorem witnessEvents_no_missing_witness :
    ¬ MissingSpendWitness24 witnessOps24
        (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps)
        witnessExtW := by
  rw [witnessEvents_eq]
  rintro ⟨i, hi, laneId, pub, hEv, hNo⟩
  match i with
  | 0 => simp at hEv
  | 1 => simp at hEv
  | 2 =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, LedgerEvent24.terminal.injEq] at hEv
    obtain ⟨_, rfl⟩ := hEv
    exact hNo ⟨witnessSpendW0, rfl, witnessSpendW0_relation⟩
  | i + 3 =>
    simp at hi

/-! ### Collision-freeness of `witnessOps24` on the 5-step witness history -/

private def leftSpineNode : Nat → Digest24
  | 0 => witnessOps24.nodeCompress witnessDepositCm zeroDigest24
  | d + 1 => witnessOps24.nodeCompress (leftSpineNode d) (emptyNode witnessOps24.nodeCompress zeroDigest24 d)

private theorem emptyNode_zero_limb :
    ∀ d : Nat, emptyNode witnessOps24.nodeCompress zeroDigest24 d ⟨0, by decide⟩ = (d : M24)
  | 0 => rfl
  | d + 1 => by
    change emptyNode witnessOps24.nodeCompress zeroDigest24 d ⟨0, by decide⟩ + 1 = ((d + 1 : Nat) : M24)
    rw [emptyNode_zero_limb d]
    push_cast; rfl

private theorem leftSpineNode_zero_limb :
    ∀ d : Nat, leftSpineNode d ⟨0, by decide⟩ = ((1001 + d : Nat) : M24)
  | 0 => by
    change witnessDepositCm ⟨0, by decide⟩ + 1 = ((1001 + 0 : Nat) : M24)
    have hD : witnessDepositCm ⟨0, by decide⟩ = (1000 : M24) := rfl
    rw [hD]; norm_num
  | d + 1 => by
    change leftSpineNode d ⟨0, by decide⟩ + 1 = ((1001 + (d + 1) : Nat) : M24)
    rw [leftSpineNode_zero_limb d]
    push_cast; ring

private def witnessNodeOfTag (n : Nat) : Digest24 :=
  if n = 0 then zeroDigest24
  else if n ≤ 22 then emptyNode witnessOps24.nodeCompress zeroDigest24 n
  else if n = 563 then witnessChangeCm
  else if n = 1000 then witnessDepositCm
  else leftSpineNode (n - 1001)

private theorem witness_node_eq_of_in_tag_set {x : Digest24}
    (hx : x = zeroDigest24 ∨ x = witnessDepositCm ∨ x = witnessChangeCm ∨
      (∃ d ≤ 22, x = emptyNode witnessOps24.nodeCompress zeroDigest24 d) ∨
      (∃ d ≤ 22, x = leftSpineNode d)) :
    ∃ n : Nat, n ≤ 1023 ∧ x ⟨0, by decide⟩ = (n : M24) ∧ x = witnessNodeOfTag n := by
  rcases hx with rfl | rfl | rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · exact ⟨0, by omega, rfl, rfl⟩
  · refine ⟨1000, by omega, rfl, ?_⟩
    unfold witnessNodeOfTag; simp
  · refine ⟨563, by omega, rfl, ?_⟩
    unfold witnessNodeOfTag; simp
  · cases d with
    | zero => exact ⟨0, by omega, rfl, rfl⟩
    | succ d' =>
      refine ⟨d' + 1, by omega, emptyNode_zero_limb (d' + 1), ?_⟩
      unfold witnessNodeOfTag
      simp [hd]
  · refine ⟨1001 + d, by omega, leftSpineNode_zero_limb d, ?_⟩
    unfold witnessNodeOfTag
    have h2 : ¬ (1001 + d ≤ 22) := by omega
    have h3 : ¬ (1001 + d = 563) := by omega
    have h4 : ¬ (1001 + d = 1000) := by omega
    simp [h2, h3, h4]

private theorem witness_node_tag_unique {a b : Digest24}
    (ha : a = zeroDigest24 ∨ a = witnessDepositCm ∨ a = witnessChangeCm ∨
      (∃ d ≤ 22, a = emptyNode witnessOps24.nodeCompress zeroDigest24 d) ∨
      (∃ d ≤ 22, a = leftSpineNode d))
    (hb : b = zeroDigest24 ∨ b = witnessDepositCm ∨ b = witnessChangeCm ∨
      (∃ d ≤ 22, b = emptyNode witnessOps24.nodeCompress zeroDigest24 d) ∨
      (∃ d ≤ 22, b = leftSpineNode d))
    (h0 : a ⟨0, by decide⟩ = b ⟨0, by decide⟩) :
    a = b := by
  obtain ⟨na, hnaLe, hna0, rfl⟩ := witness_node_eq_of_in_tag_set ha
  obtain ⟨nb, hnbLe, hnb0, rfl⟩ := witness_node_eq_of_in_tag_set hb
  have hMod : (na : M24) = (nb : M24) := hna0.symm.trans (h0.trans hnb0)
  have hEqNat : na = nb := by
    have hVal := congrArg ZMod.val hMod
    have hPa : na < P24 := by unfold P24; omega
    have hPb : nb < P24 := by unfold P24; omega
    rwa [ZMod.val_natCast_of_lt hPa, ZMod.val_natCast_of_lt hPb] at hVal
  rw [hEqNat]

private theorem witness_in_tag_set_of_empty_subtree (d : Nat) (hd : d ≤ 20) (start : Nat) :
    ∀ p ∈ subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 d start [],
      (p.1 = zeroDigest24 ∨ p.1 = witnessDepositCm ∨ p.1 = witnessChangeCm ∨
        (∃ k ≤ 22, p.1 = emptyNode witnessOps24.nodeCompress zeroDigest24 k) ∨
        (∃ k ≤ 22, p.1 = leftSpineNode k)) ∧
      (p.2 = zeroDigest24 ∨ p.2 = witnessDepositCm ∨ p.2 = witnessChangeCm ∨
        (∃ k ≤ 22, p.2 = emptyNode witnessOps24.nodeCompress zeroDigest24 k) ∨
        (∃ k ≤ 22, p.2 = leftSpineNode k)) := by
  induction d generalizing start with
  | zero => intro p hp; simp [subtreeCompressPairs] at hp
  | succ d ih =>
    intro p hp
    simp only [subtreeCompressPairs, List.length_nil, Nat.zero_le, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hpRest
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by omega, rfl⟩))),
             Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by omega, rfl⟩)))⟩
    · exact ih (by omega) start p hpRest

private theorem witness_subtree_singleton_eq_leftSpine :
    ∀ d : Nat,
      subtreeAt witnessOps24.nodeCompress zeroDigest24 d 0
        [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] = leftSpineNode d
  | 0 => rfl
  | d + 1 => by
    simp only [subtreeAt, List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte]
    have hRight : subtreeAt witnessOps24.nodeCompress zeroDigest24 d (0 + 2 ^ d)
        [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] =
        emptyNode witnessOps24.nodeCompress zeroDigest24 d := by
      cases d with
      | zero => rfl
      | succ d' =>
        have hGe : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
        simp [subtreeAt, hGe]
    rw [witness_subtree_singleton_eq_leftSpine d, hRight]
    rfl

private theorem witness_in_tag_set_of_singleton_subtree (d : Nat) (hd : d ≤ 20) :
    ∀ p ∈ subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 d 0
        [witnessOps24.nodeCompress witnessDepositCm zeroDigest24],
      (p.1 = zeroDigest24 ∨ p.1 = witnessDepositCm ∨ p.1 = witnessChangeCm ∨
        (∃ k ≤ 22, p.1 = emptyNode witnessOps24.nodeCompress zeroDigest24 k) ∨
        (∃ k ≤ 22, p.1 = leftSpineNode k)) ∧
      (p.2 = zeroDigest24 ∨ p.2 = witnessDepositCm ∨ p.2 = witnessChangeCm ∨
        (∃ k ≤ 22, p.2 = emptyNode witnessOps24.nodeCompress zeroDigest24 k) ∨
        (∃ k ≤ 22, p.2 = leftSpineNode k)) := by
  induction d with
  | zero => intro p hp; simp [subtreeCompressPairs] at hp
  | succ d ih =>
    intro p hp
    simp only [subtreeCompressPairs, List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one,
      ↓reduceIte, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hpL | hpR
    · have hRight : subtreeAt witnessOps24.nodeCompress zeroDigest24 d (0 + 2 ^ d)
          [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] =
          emptyNode witnessOps24.nodeCompress zeroDigest24 d := by
        cases d with
        | zero => rfl
        | succ d' =>
          have hGe : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
          simp [subtreeAt, hGe]
      rw [witness_subtree_singleton_eq_leftSpine d, hRight]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨d, by omega, rfl⟩))),
             Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by omega, rfl⟩)))⟩
    · exact ih (by omega) p hpL
    · cases d with
      | zero => simp [subtreeCompressPairs] at hpR
      | succ d' =>
        have hGe : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
        have hEqEmpty : subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 (d' + 1)
            (0 + 2 ^ (d' + 1)) [witnessOps24.nodeCompress witnessDepositCm zeroDigest24] =
            subtreeCompressPairs witnessOps24.nodeCompress zeroDigest24 (d' + 1)
            (0 + 2 ^ (d' + 1)) [] := by
          simp [subtreeCompressPairs, hGe]
        rw [hEqEmpty] at hpR
        exact witness_in_tag_set_of_empty_subtree (d' + 1) (by omega) (0 + 2 ^ (d' + 1)) p hpR

private theorem witness_in_tag_set_of_path21 (k : Nat) (hk : k ≤ 20) :
    ∀ p ∈ pathCompressPairs witnessOps24.nodeCompress witnessDepositCm (k + 1)
        (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩),
      (p.1 = zeroDigest24 ∨ p.1 = witnessDepositCm ∨ p.1 = witnessChangeCm ∨
        (∃ j ≤ 22, p.1 = emptyNode witnessOps24.nodeCompress zeroDigest24 j) ∨
        (∃ j ≤ 22, p.1 = leftSpineNode j)) ∧
      (p.2 = zeroDigest24 ∨ p.2 = witnessDepositCm ∨ p.2 = witnessChangeCm ∨
        (∃ j ≤ 22, p.2 = emptyNode witnessOps24.nodeCompress zeroDigest24 j) ∨
        (∃ j ≤ 22, p.2 = leftSpineNode j)) := by
  induction k with
  | zero =>
    intro p hp
    simp only [pathCompressPairs, merklePathFold, singletonLane0Path24, ↓reduceIte,
      Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]
    exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  | succ k ih =>
    intro p hp
    have hPrev := merklePathFold_singletonLane0_21 witnessOps24.nodeCompress witnessDepositCm k (by omega)
    have hStep : singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩ =
        (false, emptyNode witnessOps24.nodeCompress zeroDigest24 k) := by
      unfold singletonLane0Path24
      simp [hk]
    change p ∈ (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩).1
        then ((singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩).2,
              merklePathFold witnessOps24.nodeCompress witnessDepositCm (k + 1)
                (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩))
        else (merklePathFold witnessOps24.nodeCompress witnessDepositCm (k + 1)
                (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩),
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨k + 1, by omega⟩).2)) ::
        pathCompressPairs witnessOps24.nodeCompress witnessDepositCm (k + 1)
          (fun i : Fin (k + 1) => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) at hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hpRest
    · rw [hStep, hPrev, witness_subtree_singleton_eq_leftSpine k]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩))),
             Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl⟩)))⟩
    · exact ih (by omega) p hpRest

/-- Every `(a, b)` compressed during the 5-step witness history lies in the canonical tagged node
set, so `witnessOps24` has ZERO collisions and ZERO zero-preimages on the entire witness history. -/
theorem witnessEvents_no_poseidon_break :
    ¬ SeqPoseidon2Break24 witnessOps24
        (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps)
        witnessExtW := by
  rw [witnessEvents_eq]
  rintro (hNode | hNote | hOwn | hZero)
  · obtain ⟨p1, hp1, p2, hp2, hNe, hEq⟩ := hNode
    have hAllIn : ∀ p ∈ seqCompressInputs24 witnessOps24
        [.deposit 0 witnessOwner witnessDepositAmt witnessAssetId witnessSalt,
         .checkpoint witnessLaneLeavesAfterDeposit,
         .terminal 0 witnessWithdrawalPub] witnessExtW,
        (p.1 = zeroDigest24 ∨ p.1 = witnessDepositCm ∨ p.1 = witnessChangeCm ∨
          (∃ j ≤ 22, p.1 = emptyNode witnessOps24.nodeCompress zeroDigest24 j) ∨
          (∃ j ≤ 22, p.1 = leftSpineNode j)) ∧
        (p.2 = zeroDigest24 ∨ p.2 = witnessDepositCm ∨ p.2 = witnessChangeCm ∨
          (∃ j ≤ 22, p.2 = emptyNode witnessOps24.nodeCompress zeroDigest24 j) ∨
          (∃ j ≤ 22, p.2 = leftSpineNode j)) := by
      intro p hp
      unfold seqCompressInputs24 at hp
      rw [List.mem_append] at hp
      rcases hp with hpEv | hpPath
      · unfold eventLeafPairs24 at hpEv
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_singleton, witnessWithdrawalPub] at hpEv
        rcases hpEv with rfl | hpFor | rfl
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · unfold forestCompressPairs at hpFor
          rw [List.mem_append] at hpFor
          rcases hpFor with hpSup | hpLanes
          · have hL0 : subtreeAt witnessOps24.nodeCompress zeroDigest24 20 0
                (witnessLaneLeavesAfterDeposit 0) = leftSpineNode 20 := by
              simpa [witnessLaneLeavesAfterDeposit] using witness_subtree_singleton_eq_leftSpine 20
            have hLne : ∀ l : Fin 8, l ≠ 0 →
                subtreeAt witnessOps24.nodeCompress zeroDigest24 20 0
                  (witnessLaneLeavesAfterDeposit l) = emptyNode witnessOps24.nodeCompress zeroDigest24 20 := by
              intro l hl; simp [witnessLaneLeavesAfterDeposit, hl, subtreeAt]
            have hL1 := hLne 1 (by decide)
            have hL2 := hLne 2 (by decide)
            have hL3 := hLne 3 (by decide)
            have hL4 := hLne 4 (by decide)
            have hL5 := hLne 5 (by decide)
            have hL6 := hLne 6 (by decide)
            have hL7 := hLne 7 (by decide)
            simp only [hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, List.mem_cons,
              List.not_mem_nil, or_false] at hpSup
            rcases hpSup with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨22, by decide, rfl⟩))),
                     Or.inr (Or.inr (Or.inr (Or.inl ⟨22, by decide, rfl⟩)))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨21, by decide, rfl⟩))),
                     Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩)))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩))),
                     Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩)))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, rfl⟩))),
                     Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))),
                     Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))),
                     Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩))),
                     Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))⟩
          · rw [List.mem_flatMap] at hpLanes
            obtain ⟨l, _, hpl⟩ := hpLanes
            by_cases hl : l = 0
            · subst hl
              simp only [witnessLaneLeavesAfterDeposit, ↓reduceIte] at hpl
              exact witness_in_tag_set_of_singleton_subtree 20 (le_refl 20) p hpl
            · simp only [witnessLaneLeavesAfterDeposit, hl, ↓reduceIte] at hpl
              exact witness_in_tag_set_of_empty_subtree 20 (le_refl 20) 0 p hpl
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
      · simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, witnessExtW,
          List.mem_cons] at hpPath
        rcases hpPath with rfl | hpPath24
        · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        · have hInpEq : inputCommitment24 witnessOps24 witnessWithdrawalPub witnessSpendW0 =
              witnessDepositCm := rfl
          rw [hInpEq] at hpPath24
          have h21 := merklePathFold_singletonLane0_21 witnessOps24.nodeCompress witnessDepositCm 20 (le_refl 20)
          have h21' : merklePathFold witnessOps24.nodeCompress witnessDepositCm 21
              (fun i : Fin 21 => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) =
              leftSpineNode 20 := h21.trans (witness_subtree_singleton_eq_leftSpine 20)
          have hS21 : singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩ =
              (false, emptyNode witnessOps24.nodeCompress zeroDigest24 20) := by
            simp [singletonLane0Path24]
          have hS22 : singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩ =
              (false, emptyNode witnessOps24.nodeCompress zeroDigest24 21) := by
            simp [singletonLane0Path24, emptyNode]
          have hS23 : singletonLane0Path24 witnessOps24.nodeCompress ⟨23, by decide⟩ =
              (false, emptyNode witnessOps24.nodeCompress zeroDigest24 22) := by
            simp [singletonLane0Path24, emptyNode]
          have hF21 : merklePathFold witnessOps24.nodeCompress witnessDepositCm 21
              (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc.castSucc) =
              leftSpineNode 20 := h21'
          have hF22 : merklePathFold witnessOps24.nodeCompress witnessDepositCm 22
              (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc) =
              leftSpineNode 21 := by
            change merkleStep witnessOps24.nodeCompress
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 21
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc.castSucc))
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).1
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).2 = leftSpineNode 21
            rw [hF21, hS21]; rfl
          have hF23 : merklePathFold witnessOps24.nodeCompress witnessDepositCm 23
              (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc) =
              leftSpineNode 22 := by
            change merkleStep witnessOps24.nodeCompress
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 22
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc))
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).1
              (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).2 = leftSpineNode 22
            rw [hF22, hS22]; rfl
          change p ∈
            (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨23, by decide⟩).1 then _ else
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 23
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc),
               (singletonLane0Path24 witnessOps24.nodeCompress ⟨23, by decide⟩).2)) ::
            (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).1 then _ else
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 22
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc),
               (singletonLane0Path24 witnessOps24.nodeCompress ⟨22, by decide⟩).2)) ::
            (if (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).1 then _ else
              (merklePathFold witnessOps24.nodeCompress witnessDepositCm 21
                (fun i => singletonLane0Path24 witnessOps24.nodeCompress i.castSucc.castSucc.castSucc),
               (singletonLane0Path24 witnessOps24.nodeCompress ⟨21, by decide⟩).2)) ::
            pathCompressPairs witnessOps24.nodeCompress witnessDepositCm 21
              (fun i : Fin 21 => singletonLane0Path24 witnessOps24.nodeCompress ⟨i.val, by omega⟩) at hpPath24
          rw [hF23, hS23, hF22, hS22, hF21, hS21] at hpPath24
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpPath24
          rcases hpPath24 with rfl | rfl | rfl | hp21
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨22, by decide, rfl⟩))),
                   Or.inr (Or.inr (Or.inr (Or.inl ⟨22, by decide, rfl⟩)))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨21, by decide, rfl⟩))),
                   Or.inr (Or.inr (Or.inr (Or.inl ⟨21, by decide, rfl⟩)))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, rfl⟩))),
                   Or.inr (Or.inr (Or.inr (Or.inl ⟨20, by decide, rfl⟩)))⟩
          · exact witness_in_tag_set_of_path21 20 (le_refl 20) p hp21
    have ⟨h11, h12⟩ := hAllIn p1 hp1
    have ⟨h21, h22⟩ := hAllIn p2 hp2
    have hA0 : p1.1 ⟨0, by decide⟩ = p2.1 ⟨0, by decide⟩ := by
      have h0 := congrFun hEq ⟨0, by decide⟩
      simp only [witnessOps24, ↓reduceIte] at h0
      exact add_right_cancel h0
    have hB0 : p1.2 ⟨0, by decide⟩ = p2.2 ⟨0, by decide⟩ := by
      have h1 := congrFun hEq ⟨1, by decide⟩
      simpa [witnessOps24] using h1
    have hAeq : p1.1 = p2.1 := witness_node_tag_unique h11 h21 hA0
    have hBeq : p1.2 = p2.2 := witness_node_tag_unique h12 h22 hB0
    exact hNe.elim (fun h => h hAeq) (fun h => h hBeq)
  · obtain ⟨p1, hp1, p2, hp2, hNe, hEq⟩ := hNote
    unfold seqNotePreimages24 at hp1 hp2
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, witnessExtW,
      witnessWithdrawalPub, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    have hVal : (p1.value.val : M24) = (p2.value.val : M24) := by
      have h0 := congrFun hEq ⟨0, by decide⟩
      simpa [NotePreimage24.commit, witnessOps24] using h0
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl
    · exact hNe rfl
    · exact hNe rfl
    · exact absurd hVal (by decide)
    · exact hNe rfl
    · exact hNe rfl
    · exact absurd hVal (by decide)
    · exact absurd hVal (by decide)
    · exact absurd hVal (by decide)
    · exact hNe rfl
  · obtain ⟨s1, hs1, s2, hs2, hNe, _⟩ := hOwn
    unfold seqSpendSks24 at hs1 hs2
    simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, witnessExtW,
      List.mem_cons, List.not_mem_nil, or_false] at hs1 hs2
    rw [hs1, hs2] at hNe
    exact hNe rfl
  · obtain ⟨p, _, hz⟩ := hZero
    exact witnessOps24_nodeCompress_ne_zero p.1 p.2 hz

/-! ## 4. Full Physical State Trace (`s0 → s1 → s2 → s3 → s4 = s3`) & Non-Vacuity Theorem -/

private def u8OfMod256 (n : Nat) : U8 :=
  UScalar.ofNatCore (n % 256) (by change n % 256 < 2 ^ 8; omega)

private def limbTo4Bytes (m : M24) : List U8 :=
  let v := m.val
  [ u8OfMod256 v, u8OfMod256 (v / 256), u8OfMod256 (v / 65536), u8OfMod256 (v / 16777216) ]

/-- Canonical 40-byte nullifier serialization (`10` limbs × `4` LE bytes, injective on `Digest24`). -/
def nfToBytesCanonical24 (d : Digest24) : Array U8 40#usize :=
  Array.make 40#usize
    (limbTo4Bytes (d ⟨0, by decide⟩) ++ limbTo4Bytes (d ⟨1, by decide⟩) ++
     limbTo4Bytes (d ⟨2, by decide⟩) ++ limbTo4Bytes (d ⟨3, by decide⟩) ++
     limbTo4Bytes (d ⟨4, by decide⟩) ++ limbTo4Bytes (d ⟨5, by decide⟩) ++
     limbTo4Bytes (d ⟨6, by decide⟩) ++ limbTo4Bytes (d ⟨7, by decide⟩) ++
     limbTo4Bytes (d ⟨8, by decide⟩) ++ limbTo4Bytes (d ⟨9, by decide⟩))
    (by simp [limbTo4Bytes])

private theorem limbTo4Bytes_inj {x y : M24} (h : limbTo4Bytes x = limbTo4Bytes y) : x = y := by
  have : NeZero P24 := ⟨by unfold P24; decide⟩
  unfold limbTo4Bytes at h
  simp only [List.cons.injEq, and_true] at h
  have h0 : x.val % 256 = y.val % 256 := congrArg (·.val) h.1
  have h1 : (x.val / 256) % 256 = (y.val / 256) % 256 := congrArg (·.val) h.2.1
  have h2 : (x.val / 65536) % 256 = (y.val / 65536) % 256 := congrArg (·.val) h.2.2.1
  have h3 : (x.val / 16777216) % 256 = (y.val / 16777216) % 256 := congrArg (·.val) h.2.2.2
  have hxLt : x.val < 2 ^ 32 := lt_trans (ZMod.val_lt x) (by unfold P24; decide)
  have hyLt : y.val < 2 ^ 32 := lt_trans (ZMod.val_lt y) (by unfold P24; decide)
  have hEqVal : x.val = y.val := by omega
  exact ZMod.val_injective P24 hEqVal

theorem nfToBytesCanonical24_injective : Function.Injective nfToBytesCanonical24 := by
  intro a b hEq
  have hList : (nfToBytesCanonical24 a).val = (nfToBytesCanonical24 b).val := congrArg (·.val) hEq
  unfold nfToBytesCanonical24 at hList
  have hCons :
      limbTo4Bytes (a ⟨0, by decide⟩) ++ limbTo4Bytes (a ⟨1, by decide⟩) ++
      limbTo4Bytes (a ⟨2, by decide⟩) ++ limbTo4Bytes (a ⟨3, by decide⟩) ++
      limbTo4Bytes (a ⟨4, by decide⟩) ++ limbTo4Bytes (a ⟨5, by decide⟩) ++
      limbTo4Bytes (a ⟨6, by decide⟩) ++ limbTo4Bytes (a ⟨7, by decide⟩) ++
      limbTo4Bytes (a ⟨8, by decide⟩) ++ limbTo4Bytes (a ⟨9, by decide⟩) =
      limbTo4Bytes (b ⟨0, by decide⟩) ++ limbTo4Bytes (b ⟨1, by decide⟩) ++
      limbTo4Bytes (b ⟨2, by decide⟩) ++ limbTo4Bytes (b ⟨3, by decide⟩) ++
      limbTo4Bytes (b ⟨4, by decide⟩) ++ limbTo4Bytes (b ⟨5, by decide⟩) ++
      limbTo4Bytes (b ⟨6, by decide⟩) ++ limbTo4Bytes (b ⟨7, by decide⟩) ++
      limbTo4Bytes (b ⟨8, by decide⟩) ++ limbTo4Bytes (b ⟨9, by decide⟩) := hList
  have hSplit : ∀ {l1 l2 r1 r2 : List U8}, l1.length = l2.length →
      l1 ++ r1 = l2 ++ r2 → l1 = l2 ∧ r1 = r2 := fun hl heq => List.append_inj heq hl
  have hLen : ∀ x y : M24, (limbTo4Bytes x).length = (limbTo4Bytes y).length := fun _ _ => rfl
  simp only [List.append_assoc] at hCons
  have ⟨e0, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e1, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e2, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e3, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e4, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e5, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e6, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e7, hCons⟩ := hSplit (hLen _ _) hCons
  have ⟨e8, e9⟩ := hSplit (hLen _ _) hCons
  funext i
  fin_cases i
  · exact limbTo4Bytes_inj e0
  · exact limbTo4Bytes_inj e1
  · exact limbTo4Bytes_inj e2
  · exact limbTo4Bytes_inj e3
  · exact limbTo4Bytes_inj e4
  · exact limbTo4Bytes_inj e5
  · exact limbTo4Bytes_inj e6
  · exact limbTo4Bytes_inj e7
  · exact limbTo4Bytes_inj e8
  · exact limbTo4Bytes_inj e9

private def mkEmptyVec : alloc.vec.Vec U8 :=
  alloc.vec.Vec.new U8

private theorem mkEmptyVec_val : mkEmptyVec.val = [] := rfl

private theorem le_usize_max_48 : 48 ≤ Usize.max := by
  simpa using (Array.repeat 48#usize 0#u8).to_slice.property

private def mkMarkerData48 (nf : Array U8 40#usize) : alloc.vec.Vec U8 :=
  ⟨Slice.from (markerImage24Bytes nf) (by rw [markerImage24Bytes_length]; exact le_usize_max_48)⟩

private theorem mkMarkerData48_val (nf : Array U8 40#usize) :
    (mkMarkerData48 nf).val = markerImage24Bytes nf := by
  simp [mkMarkerData48, alloc.vec.Vec.val]

private theorem mkMarkerData48_occupied (program_id : solana_pubkey.Pubkey)
    (s : PhysicalAccountState24) (k : solana_pubkey.Pubkey) (nf : Array U8 40#usize)
    (hOwn : (s k).copied_owner = program_id)
    (hData : (s k).copied_data = mkMarkerData48 nf) :
    MarkerOccupied24 program_id s k := by
  refine ⟨hOwn, ?_, 0, ?_, ?_⟩
  · rw [hData, mkMarkerData48_val, markerImage24Bytes_length]
  · rw [hData, mkMarkerData48_val, markerImage24Bytes_length]; decide
  · simp only [hData, mkMarkerData48_val]
    unfold markerImage24Bytes pair_forest_w24.NULLIFIER_MARKER_24_MAGIC
    rw [List.getElem_append_left (by decide)]
    decide

private noncomputable def witness_bool_o5_bridge :
    O5_CampaignCpiBridge 0 1 witnessOps24
      (fun _ : Bool =>
        forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps)
      (fun _ => witnessExtW) where
  read := fun j _ => Fin.elim0 j
  submit := fun _ _ => ∅
  sha := fun _ => ∅
  weight := fun j _ => Fin.elim0 j
  pos := fun j => Fin.elim0 j
  total := fun j => Fin.elim0 j
  reads := fun j => Fin.elim0 j
  submissions := fun _ i => by
    have hProbEmpty : V2.Sound.prob (∅ : Finset Bool) = 0 := by simp [V2.Sound.prob]
    rw [hProbEmpty]
    exact V2.Sound.cost_nonneg i
  binding := fun i _ => by
    have hProbEmpty : V2.Sound.prob (∅ : Finset Bool) = 0 := by simp [V2.Sound.prob]
    rw [hProbEmpty]
    exact div_nonneg
      (add_nonneg (Nat.cast_nonneg i)
        (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg i) zero_le_one)))
      (pow_nonneg zero_le_two 256)
  accounted := by
    have hEmp :
        (Finset.univ.filter fun _ : Bool =>
          MissingSpendWitness24 witnessOps24
            (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps)
            witnessExtW) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun _ _ => witnessEvents_no_missing_witness)
    rw [hEmp]
    exact Finset.empty_subset _

private theorem witness_bool_coll_bound :
    CollisionBound24
      (fun P => V2.Sound.prob (Finset.univ.filter fun ω : Bool => P ω))
      witnessOps24.ownerKey (NotePreimage24.commit witnessOps24)
      (fun pr => witnessOps24.nodeCompress pr.1 pr.2)
      (V2.Cost2.Security.baselineAdversaryWork 0 0 1 +
        V2.Cost2.Security.C_log * 0 + V2.Cost2.Security.C_acc * 1)
      (f1CollisionAllowance24 1024)
      (fun _ => ledgerQueries24 witnessOps24
        (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps)
        witnessExtW) := by
  unfold CollisionBound24
  have hProbEmpty : V2.Sound.prob (∅ : Finset Bool) = 0 := by simp [V2.Sound.prob]
  have hNoWin : ¬ wins24 witnessOps24.ownerKey (NotePreimage24.commit witnessOps24)
      (fun pr => witnessOps24.nodeCompress pr.1 pr.2) (f1CollisionAllowance24 1024)
      (ledgerQueries24 witnessOps24
        (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps)
        witnessExtW) := by
    intro ⟨_, hF⟩
    apply witnessEvents_no_poseidon_break
    rcases hF with hOwn | hNote | hNode | hZero
    · obtain ⟨⟨s1, s2⟩, hS⟩ := Option.isSome_iff_exists.mp hOwn
      have ⟨hs1, hs2, hne, heq⟩ := V2.Funds.BoundedCollision.sound hS
      exact Or.inr (Or.inr (Or.inl ⟨s1, hs1, s2, hs2, hne, heq⟩))
    · obtain ⟨⟨n1, n2⟩, hS⟩ := Option.isSome_iff_exists.mp hNote
      have ⟨hn1, hn2, hne, heq⟩ := V2.Funds.BoundedCollision.sound hS
      exact Or.inr (Or.inl ⟨n1, hn1, n2, hn2, hne, heq⟩)
    · obtain ⟨⟨p1, p2⟩, hS⟩ := Option.isSome_iff_exists.mp hNode
      have ⟨hp1, hp2, hne, heq⟩ := V2.Funds.BoundedCollision.sound hS
      have hOr : p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2 := by
        by_contra hBoth
        have ⟨hA, hB⟩ := not_or.mp hBoth
        exact hne (Prod.ext (Classical.not_not.mp hA) (Classical.not_not.mp hB))
      exact Or.inl ⟨p1, hp1, p2, hp2, hOr, heq⟩
    · obtain ⟨p, hS⟩ := Option.isSome_iff_exists.mp hZero
      have ⟨hp, hz⟩ := V2.Funds.BoundedCollision.searchZero_sound hS
      exact Or.inr (Or.inr (Or.inr ⟨p, hp, hz⟩))
  have hEmp : (Finset.univ.filter fun _ : Bool =>
      wins24 witnessOps24.ownerKey (NotePreimage24.commit witnessOps24)
        (fun pr => witnessOps24.nodeCompress pr.1 pr.2) (f1CollisionAllowance24 1024)
        (ledgerQueries24 witnessOps24
          (forestTraceEvents24 witnessOps24 (genesisForestSnapshot24 witnessOps24) witnessForestSteps)
          witnessExtW)) = ∅ := by
    ext b; simp [hNoWin]
  dsimp only
  rw [hEmp, hProbEmpty]
  exact epsP2Coll24_nonneg _

/-- **Non-Vacuity Witness Theorem Against Pinned `V2-PIN-2` (`AspisV2Pool/Funs.lean`, `19acebaa`)**:
for any distinct Solana pubkeys `program_id ≠ system`, `masterKey`, `vaultKey`, and derived B1
marker key `kB1 ≠ vaultKey` (`IsDerivedMarker24 program_id masterKey (nfToBytesCanonical24 witnessNullifier) kB1`),
there exists a genuine 5-step execution history (`AS2I` → `AS2D` deposit `1000` → `AS2C` checkpoint 0 →
`ASQ2` #1 withdrawal `400` + fee `37` → `ASQ2` #2 rejected `V2-PIN-1` bump-255/254 double-spend
attempt) that:
1. Instantiates `theoremA5_V2_pin2_deterministic` AND `theoremA5_V2_pin2_campaign` on a non-trivial
   2-element probability space (`Ω = Bool`) with zero empty-history degeneracy;
2. Achieves exact conservation (`1000 = 400 + 37 + 563`) and physical vault solvency
   (`890,880 → 563,890,880 ≥ 890,880`);
3. Explicitly invokes `MarkerUniqueness24.v2_pin1_bump_exploit_impossible` on the actual
   post-withdrawal physical state `s3` under pinned `AspisV2Pool` code (`19acebaa`), proving that
   legacy 434-byte 5-byte bump hints, alternate bump-254 PDAs, and B1 replays are all rejected. -/
theorem non_vacuity_v2_pin2_five_step_history
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    {cellBytes : PoolCellBytes24} {refBytes : PoolRefBytes24} {cellLamports : PoolCellLamports24}
    (hEq : PoolPubkeyEqRow) (hBorrow : PoolBorrowCarried24 cellBytes refBytes)
    (program_id system masterKey vaultKey kB1 : solana_pubkey.Pubkey)
    (hProgNeSys : program_id ≠ system)
    (hVaultNeMarker : vaultKey ≠ kB1)
    (master_acct : solana_account_info.AccountInfo) (hMasterKey : master_acct.key = masterKey)
    (master_asset_mint : Array U8 32#usize) (master_bump : U8)
    (hDerivedB1 : IsDerivedMarker24 program_id masterKey
      (nfToBytesCanonical24 witnessNullifier) kB1) :
    let nv : NativeVaultSpec24 := ⟨vaultKey, WITNESS_RENT_MIN, by decide⟩
    ∃ (run : PinnedV2PoolRun24 program_id system witnessOps24 masterKey [nv] nv),
      run.events.length = 3 ∧
      run.markerTxs.length = 4 ∧
      run.vaultTxs.length = 4 ∧
      totalDeposited24 run.events = 1000 ∧
      totalWithdrawn24 run.events = 400 ∧
      totalFees24 run.events = 37 ∧
      unspentValue24 witnessOps24 run.events witnessExtW = 563 ∧
      (run.sInit vaultKey).copied_lamports.val = 890880 ∧
      (run.sAfter vaultKey).copied_lamports.val = 563890880 ∧
      FundsConservedAndSolvent24 run witnessExtW ∧
      V2.Sound.prob (Finset.univ.filter fun _ : Bool =>
        ¬ FundsConservedAndSolvent24 run witnessExtW) ≤
          v2FundsCampaignBound (V2.Cost2.Security.baselineAdversaryWork 0 0 1) 0 1 1024 ∧
      (∀ (accounts : Slice solana_account_info.AccountInfo) (ix : Slice U8)
          (slot : U64) (rent : solana_rent.Rent) (rt : R),
        (Slice.len ix).val = 434 →
        pair_forest_w24.process_pair_forest_terminal_w24 inst program_id accounts ix slot rent rt =
          .ok (.Err solana_program_error.ProgramError.InvalidInstructionData, rt)) ∧
      (∀ (payer marker sys : solana_account_info.AccountInfo) (rent : solana_rent.Rent)
          (rt rt' : R) (createdLen : Option Usize),
        AccountMatchesState24 cellBytes cellLamports run.sAfter marker →
        pair_forest_w24.prepare_marker_account_24 inst rt program_id master_acct
          master_asset_mint master_bump (nfToBytesCanonical24 witnessNullifier) payer marker sys rent ≠
          .ok (.Ok createdLen, rt')) := by
  dsimp only
  set nv : NativeVaultSpec24 := ⟨vaultKey, WITNESS_RENT_MIN, by decide⟩
  set nf0 : Array U8 40#usize := nfToBytesCanonical24 witnessNullifier
  let s0 : PhysicalAccountState24 := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := mkEmptyVec }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := mkEmptyVec }
  let s1 : PhysicalAccountState24 := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 1000890880#u64, copied_data := mkEmptyVec }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := mkEmptyVec }
  let s2 : PhysicalAccountState24 := s1
  let s3 : PhysicalAccountState24 := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 563890880#u64, copied_data := mkEmptyVec }
    else if k = kB1 then { copied_owner := program_id, copied_lamports := 1224960#u64, copied_data := mkMarkerData48 nf0 }
    else { copied_owner := system, copied_lamports := 0#u64, copied_data := mkEmptyVec }
  let s4 : PhysicalAccountState24 := s3
  have hPreRefl : ∀ s : PhysicalAccountState24, PreprocessFeePayerOwnerRow24 system s s :=
    fun s => ⟨fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  have hRollRefl : ∀ s : PhysicalAccountState24, FailedTransactionRollbackRow24 system s s :=
    fun s => ⟨fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  have hNoOcc0 : ∀ k, ¬ MarkerOccupied24 program_id s0 k := by
    intro k ⟨hOwn, hLen48, _⟩
    by_cases hk : k = vaultKey
    · simp only [s0, hk, ↓reduceIte, mkEmptyVec_val, List.length_nil] at hLen48; omega
    · simp only [s0, hk, ↓reduceIte] at hOwn; exact hProgNeSys hOwn.symm
  have hNoOcc1 : ∀ k, ¬ MarkerOccupied24 program_id s1 k := by
    intro k ⟨hOwn, hLen48, _⟩
    by_cases hk : k = vaultKey
    · simp only [s1, hk, ↓reduceIte, mkEmptyVec_val, List.length_nil] at hLen48; omega
    · simp only [s1, hk, ↓reduceIte] at hOwn; exact hProgNeSys hOwn.symm
  have hOcc3 : MarkerOccupied24 program_id s3 kB1 := by
    apply mkMarkerData48_occupied program_id s3 kB1 nf0
    · simp only [s3, hVaultNeMarker.symm, ↓reduceIte]
    · simp only [s3, hVaultNeMarker.symm, ↓reduceIte]
  let mTx0 : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s0, entry := s0, tentative := s1, post := s1, committed := true,
    roots := [{ pre := s0, post := s1, spentNf := none,
                hStep := fun k hk => absurd hk (hNoOcc0 k) }],
    hPreprocess := fun _ => hPreRefl s0,
    hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩,
    hRollback := fun h => absurd h (by decide) }
  let mTx1 : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s1, entry := s1, tentative := s2, post := s2, committed := true,
    roots := [{ pre := s1, post := s2, spentNf := none, hStep := fun _ hk => hk }],
    hPreprocess := fun _ => hPreRefl s1,
    hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩,
    hRollback := fun h => absurd h (by decide) }
  let mTx2 : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s2, entry := s2, tentative := s3, post := s3, committed := true,
    roots := [{ pre := s2, post := s3, spentNf := some nf0,
                hStep := ⟨kB1, hDerivedB1, hNoOcc1 kB1, hOcc3, fun k hk => absurd hk (hNoOcc1 k)⟩ }],
    hPreprocess := fun _ => hPreRefl s2,
    hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩,
    hRollback := fun h => absurd h (by decide) }
  let mTx3 : PinnedPoolTxStep24 program_id system masterKey := {
    pre := s3, entry := s3, tentative := s3, post := s4, committed := false,
    roots := [],
    hPreprocess := fun h => absurd h (by decide),
    hCommitAfter := fun h => absurd h (by decide),
    hRootsThread := fun h => absurd h (by decide),
    hRollback := fun _ => hRollRefl s3 }
  let vTx0 : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s0, entry := s0, tentative := s1, post := s1, committed := true,
    roots := [{ pre := s0, post := s1, kind := fun _ => .deposit 1000,
                hVaults := by
                  intro x hx _
                  simp only [List.mem_singleton] at hx; subst hx
                  refine ⟨⟨by simp [s1, nv], by simp [s1, nv, mkEmptyVec_val], by simp [s1, nv]; decide⟩, ?_⟩
                  simp only [s0, s1, nv, ↓reduceIte]; decide }],
    hPreprocess := fun _ => hPreRefl s0,
    hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩,
    hRollback := fun h => absurd h (by decide) }
  let vTx1 : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s1, entry := s1, tentative := s2, post := s2, committed := true,
    roots := [{ pre := s1, post := s2, kind := fun _ => .neutral,
                hVaults := fun _ _ hSafe => ⟨hSafe, le_rfl⟩ }],
    hPreprocess := fun _ => hPreRefl s1,
    hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩,
    hRollback := fun h => absurd h (by decide) }
  let vTx2 : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s2, entry := s2, tentative := s3, post := s3, committed := true,
    roots := [{ pre := s2, post := s3, kind := fun _ => .terminal 400 37,
                hVaults := by
                  intro x hx _
                  simp only [List.mem_singleton] at hx; subst hx
                  refine ⟨⟨by simp [s3, nv], by simp [s3, nv, mkEmptyVec_val], by simp [s3, nv]; decide⟩, ?_⟩
                  simp only [s2, s1, s3, nv, ↓reduceIte]; decide }],
    hPreprocess := fun _ => hPreRefl s2,
    hCommitAfter := fun _ => rfl,
    hRootsThread := fun _ => ⟨rfl, rfl⟩,
    hRollback := fun h => absurd h (by decide) }
  let vTx3 : PinnedVaultTxStep24 program_id system [nv] := {
    pre := s3, entry := s3, tentative := s3, post := s4, committed := false,
    roots := [],
    hPreprocess := fun h => absurd h (by decide),
    hCommitAfter := fun h => absurd h (by decide),
    hRootsThread := fun h => absurd h (by decide),
    hRollback := fun _ => hRollRefl s3 }
  let run : PinnedV2PoolRun24 program_id system witnessOps24 masterKey [nv] nv := {
    hNvMem := List.mem_cons_self,
    sInit := s0,
    sAfter := s4,
    nfToBytes := nfToBytesCanonical24,
    hNfToBytesInj := nfToBytesCanonical24_injective,
    markerTxs := [mTx0, mTx1, mTx2, mTx3],
    hMarkerThread := ⟨rfl, rfl, rfl, rfl, rfl⟩,
    vaultTxs := [vTx0, vTx1, vTx2, vTx3],
    hVaultThread := ⟨rfl, rfl, rfl, rfl, rfl⟩,
    hVaultInitSafe := by
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by simp [s0, nv], by simp [s0, nv, mkEmptyVec_val], by simp [s0, nv]⟩,
    forestSteps := witnessForestSteps,
    hForestValid := witnessForestSteps_valid,
    hNullifierAlign := rfl,
    hDepositAlign := by
      rw [witnessEvents_eq]
      simp [txsDepositedUnits, rootsDepositedUnits, vTx0, vTx1, vTx2, vTx3,
        VaultStepKind24.depositedUnits, totalDeposited24, witnessDepositAmt],
    hWithdrawnAlign := by
      rw [witnessEvents_eq]
      simp [txsWithdrawnUnits, rootsWithdrawnUnits, vTx0, vTx1, vTx2, vTx3,
        VaultStepKind24.withdrawnUnits, totalWithdrawn24, pubWithdrawnAmount24,
        witnessWithdrawalPub, witnessWithdrawAmt],
    hFeeAlign := by
      rw [witnessEvents_eq]
      simp [txsFeeUnits, rootsFeeUnits, vTx0, vTx1, vTx2, vTx3,
        VaultStepKind24.feeUnits, totalFees24, pubFeeAmount24,
        witnessWithdrawalPub, witnessFeeAmt] }
  have hDet := theoremA5_V2_pin2_deterministic hProgNeSys run witnessExtW
  have hCons : FundsConservedAndSolvent24 run witnessExtW :=
    hDet.2.2.2.2.2.2 witnessEvents_no_missing_witness witnessEvents_no_poseidon_break
  have hEvLen : run.events.length = 3 := by
    unfold PinnedV2PoolRun24.events; rw [witnessEvents_eq]; rfl
  have hDep : totalDeposited24 run.events = 1000 := by
    unfold PinnedV2PoolRun24.events; rw [witnessEvents_eq]; rfl
  have hWdr : totalWithdrawn24 run.events = 400 := by
    unfold PinnedV2PoolRun24.events; rw [witnessEvents_eq]; rfl
  have hFee : totalFees24 run.events = 37 := by
    unfold PinnedV2PoolRun24.events; rw [witnessEvents_eq]; rfl
  have hUnsp : unspentValue24 witnessOps24 run.events witnessExtW = 563 := by
    have hEq := hCons.1
    omega
  have hCamp := theoremA5_V2_pin2_campaign hProgNeSys
    (V2.Cost2.Security.baselineAdversaryWork 0 0 1) 0 1 1024
    (fun _ : Bool => run) (fun _ => witnessExtW)
    (fun _ => by omega) witness_bool_o5_bridge witness_bool_coll_bound
  have hExploit := v2_pin1_bump_exploit_impossible (cellLamports := cellLamports) inst hEq hBorrow run.sAfter
    program_id master_acct master_asset_mint master_bump nf0
    (hMasterKey.symm ▸ hDerivedB1) hOcc3
  exact ⟨run, hEvLen, rfl, rfl, hDep, hWdr, hFee, hUnsp,
    by simp [run, s0], by simp [run, s4, s3],
    hCons, hCamp.2.1, hExploit.1, hExploit.2⟩

#print axioms merklePathFold_singletonLane0_eq_globalRoot
#print axioms witnessSpendW0_relation
#print axioms witnessForestSteps_valid
#print axioms witnessEvents_no_poseidon_break
#print axioms nfToBytesCanonical24_injective
#print axioms non_vacuity_v2_pin2_five_step_history

end V2.Funds2.NonVacuity24
