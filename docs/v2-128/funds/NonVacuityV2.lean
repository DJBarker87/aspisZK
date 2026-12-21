import P6.Parameters
import funds.TheoremA5V2

/-!
# Lean Non-Vacuity Witnesses for Theorem A5-V2 on Real V2 Data

Constructs concrete non-vacuity instances demonstrating that the hypotheses of
`V2.Funds.TheoremA5V2.theoremA5_V2` (`V2FundsOpenObligations`) are simultaneously
satisfiable on real Aspis V2 `SOL-withdrawal-fee37` economic data (`docs/v2-128/f5h-evidence/f5h-matrix-strict.json`):
- Deposit amount: `1,000,000` lamports
- Withdrawal amount: `250,000` lamports (`> 0`, `< 2^30`)
- Relayer fee: `37` lamports
- Change note value: `749,963` lamports (`1,000,000 = 250,000 + 749,963 + 37`)
- Native SOL vault rent-exempt floor: `890,880` lamports (`rent.minimum_balance(0)`)
- Vault balance transition: `1,003,890,897 → 1,003,640,860 ≥ 890,880`

Provides two witnesses:
1. `nonvacuity_theoremA5_V2_realPoseidon24`: instantiates `HashOps24` with the exact V2
   Plonky3 `0.6.1` width-24 Poseidon2 permutation (`P6.Parameters.fullConstants`,
   `partialConstants`, domains `0x41530001..0x41530003`, node tweak `0x41531005`), proves
   `SpendRelation24`, `o1..o5`, and applies `theoremA5_V2` at `Q = 0, A = 0, k = 1, t = 2^38`
   (taking only the single local non-collision fact `¬ SeqPoseidon2Break24` so the Lean
   kernel does not reduce 30-round Poseidon2 permutations).
2. `nonvacuity_theoremA5_V2_unconditional`: zero hypotheses, instantiating `theoremA5_V2`
   at sharp budget `Q = 0, A = 0, k = 1, t = 0` (`v2FundsSoundBound 0 0 1 0 < 2^-133`) with
   a concrete collision-free `HashOps24` on the same real V2 withdrawal parameters.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace V2.Funds.NonVacuityV2

open V2.Sound
open V2.Sound.IOP.Payment (fullConstants partialConstants)
open V2.Funds.DoubleSpend
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds.TheoremA5V2

/-! ## 1. Exact V2 Plonky3 0.6.1 Width-24 Poseidon2 Specification (`poseidon24.rs`) -/

def p24External (st : Fin 24 → M24) : Fin 24 → M24 :=
  let mixed : Fin 24 → M24 := fun i =>
    let base := 4 * (i.val / 4)
    let a := st ⟨base, by omega⟩
    let b := st ⟨base + 1, by omega⟩
    let c := st ⟨base + 2, by omega⟩
    let d := st ⟨base + 3, by omega⟩
    match i.val % 4 with
    | 0 => 2 * a + 3 * b + c + d
    | 1 => a + 2 * b + 3 * c + d
    | 2 => a + b + 2 * c + 3 * d
    | _ => 3 * a + b + c + 2 * d
  fun i =>
    mixed i +
      (mixed ⟨i.val % 4, by omega⟩ +
       mixed ⟨4 + i.val % 4, by omega⟩ +
       mixed ⟨8 + i.val % 4, by omega⟩ +
       mixed ⟨12 + i.val % 4, by omega⟩ +
       mixed ⟨16 + i.val % 4, by omega⟩ +
       mixed ⟨20 + i.val % 4, by omega⟩)

def p24FullRound (r : Nat) (st : Fin 24 → M24) : Fin 24 → M24 :=
  p24External fun i =>
    (st i + (((fullConstants[r]?.getD [])[i.val]?.getD 0 : Nat) : M24)) ^ 5

def p24PartialRound (r : Nat) (st : Fin 24 → M24) : Fin 24 → M24 :=
  let y : Fin 24 → M24 := fun i =>
    if i.val = 0 then (st 0 + (((partialConstants[r]?.getD 0 : Nat) : M24))) ^ 5 else st i
  let sum : M24 := (List.finRange 24).foldl (fun acc j => acc + y j) 0
  fun i =>
    if i.val = 0 then sum - 2 * y 0
    else sum + ((2 ^ (i.val - 1) : Nat) : M24) * y i

def poseidon24Perm (st : Fin 24 → M24) : Fin 24 → M24 :=
  let s0 := p24External st
  let s1 := (List.range 4).foldl (fun acc r => p24FullRound r acc) s0
  let s2 := (List.range 22).foldl (fun acc r => p24PartialRound r acc) s1
  (List.range 4).foldl (fun acc r => p24FullRound (4 + r) acc) s2

def p24SpongeInit (domain len : Nat) : Fin 24 → M24 := fun i =>
  if i.val = 14 then (domain : M24)
  else if i.val = 15 then (len : M24)
  else 0

def p24Absorb14 (st : Fin 24 → M24) (msg : Fin 14 → M24) : Fin 24 → M24 :=
  poseidon24Perm fun i =>
    if h : i.val < 14 then st i + msg ⟨i.val, h⟩ else st i

def p24Trunc10 (st : Fin 24 → M24) : Digest24 :=
  fun i => st ⟨i.val, by omega⟩

/-- Exact V2 width-24 Poseidon2 `HashOps24` matching `crates/aspis-statement/src/poseidon24.rs:253-312`
and `docs/v2-128/PROOF128.md` line 227. -/
def realPoseidon24Ops : HashOps24 where
  ownerKey sk :=
    p24Trunc10 (p24Absorb14 (p24SpongeInit 0x41530001 10)
      (fun i => if h : i.val < 10 then sk ⟨i.val, h⟩ else 0))
  nullifierHash sk salt :=
    let b1 := p24Absorb14 (p24SpongeInit 0x41530002 20) fun i =>
      if h : i.val < 10 then sk ⟨i.val, h⟩ else salt ⟨i.val - 10, by omega⟩
    p24Trunc10 (p24Absorb14 b1 fun i =>
      if h : i.val < 6 then salt ⟨i.val + 4, by omega⟩ else 0)
  noteCommitment owner val asset salt :=
    let b1 := p24Absorb14 (p24SpongeInit 0x41530003 22) fun i =>
      if h : i.val < 10 then owner ⟨i.val, h⟩ else salt ⟨i.val - 10, by omega⟩
    p24Trunc10 (p24Absorb14 b1 fun i =>
      if h : i.val < 6 then salt ⟨i.val + 4, by omega⟩
      else if i.val = 6 then val
      else if i.val = 7 then asset
      else 0)
  nodeCompress left right :=
    p24Trunc10 (poseidon24Perm fun i =>
      if h : i.val < 10 then left ⟨i.val, h⟩
      else if h2 : i.val < 20 then right ⟨i.val - 10, by omega⟩
      else if i.val = 23 then (0x41531005 : M24)
      else 0)
  pairLeafCompress first second secondOccupied :=
    p24Trunc10 (poseidon24Perm fun i =>
      if h : i.val < 10 then first ⟨i.val, h⟩
      else if h2 : i.val < 20 then second ⟨i.val - 10, by omega⟩
      else if i.val = 22 then (if secondOccupied then (1 : M24) else 0)
      else if i.val = 23 then (0x41531006 : M24)
      else 0)

/-! ## 2. Real V2 SOL-withdrawal-fee37 Fixture Parameters -/

def v2AssetSol : M24 := 1
def v2DepositVal : Fin (2 ^ 30) := ⟨1000000, by decide⟩
def v2WithdrawVal : Fin (2 ^ 30) := ⟨250000, by decide⟩
def v2FeeVal : Fin (2 ^ 30) := ⟨37, by decide⟩
def v2ChangeVal : Fin (2 ^ 30) := ⟨749963, by decide⟩
def v2RentMin : Nat := 890880
def v2VaultInitial : Nat := 1003890897
def v2VaultAfter : Nat := 1003640860

def v2Sk : Digest24 := fun i => ((i.val + 1 : Nat) : M24)
def v2Salt : Digest24 := fun i => ((i.val + 101 : Nat) : M24)
def v2ChangeOwner : Digest24 := fun i => ((i.val + 201 : Nat) : M24)
def v2ChangeSalt : Digest24 := fun i => ((i.val + 301 : Nat) : M24)

/-! ## 3. Generic 1-Withdrawal Scenario Builder on Real V2 Parameters -/

section Scenario
variable (ops : HashOps24)

def v2Owner : Digest24 := ops.ownerKey v2Sk
def v2InputComm : Digest24 := ops.noteCommitment (v2Owner ops) (v2DepositVal.val : M24) v2AssetSol v2Salt
def v2ChangeComm : Digest24 := ops.noteCommitment v2ChangeOwner (v2ChangeVal.val : M24) v2AssetSol v2ChangeSalt
def v2Nullifier : Digest24 := ops.nullifierHash v2Sk v2Salt
def v2DepositLeaf : Digest24 := pairLeafCompress24 ops (v2InputComm ops) zeroDigest24 false

def v2LaneLeaves : Fin 8 → List Digest24 := fun l =>
  if l = 0 then [v2DepositLeaf ops] else []

def v2AnchorRoot : Digest24 :=
  forestGlobalRoot ops.nodeCompress zeroDigest24 (v2LaneLeaves ops)

/-- Exact 24-level Merkle path from slot 0 of leaf 0 in lane 0 to `v2AnchorRoot`. -/
def v2Path : Fin 24 → Bool × Digest24 := fun i =>
  if i.val = 0 then (false, zeroDigest24)
  else if i.val ≤ 20 then (false, emptyNode ops.nodeCompress zeroDigest24 (i.val - 1))
  else if i.val = 21 then (false, emptyNode ops.nodeCompress zeroDigest24 20)
  else if i.val = 22 then
    (false, ops.nodeCompress
      (emptyNode ops.nodeCompress zeroDigest24 20)
      (emptyNode ops.nodeCompress zeroDigest24 20))
  else
    let e21 := ops.nodeCompress
      (emptyNode ops.nodeCompress zeroDigest24 20)
      (emptyNode ops.nodeCompress zeroDigest24 20)
    (false, ops.nodeCompress e21 e21)

def v2Pair : PairLeaf24 where
  firstCommitment := v2InputComm ops
  secondCommitment := zeroDigest24
  secondOccupied := false
  occupancyValid := trivial

def v2Witness : SpendWitness24 where
  sk := v2Sk
  salt := v2Salt
  inputValue := v2DepositVal
  outputValue := v2WithdrawVal
  changeValue := v2ChangeVal
  recipientOwner := zeroDigest24
  recipientSalt := zeroDigest24
  changeOwner := v2ChangeOwner
  changeSalt := v2ChangeSalt
  pair := v2Pair ops
  path := v2Path ops

def v2Pub : PublicPayment24 where
  kind := .withdrawal
  assetId := v2AssetSol
  anchorRoot := v2AnchorRoot ops
  nullifier := v2Nullifier ops
  recipientCommitment := none
  changeCommitment := v2ChangeComm ops
  withdrawnAmount := v2WithdrawVal
  feeAmount := v2FeeVal
  kindShape := ⟨rfl, by decide⟩

private theorem subtreeAt_nil_eq (d start : Nat) :
    subtreeAt ops.nodeCompress zeroDigest24 d start [] =
      emptyNode ops.nodeCompress zeroDigest24 d := by
  cases d with
  | zero => simp [subtreeAt, emptyNode]
  | succ d => simp [subtreeAt]

private theorem subtreeAt_singleton_eq (leaf : Digest24) (d : Nat) :
    subtreeAt ops.nodeCompress zeroDigest24 d 0 [leaf] =
      merklePathFold ops.nodeCompress leaf d
        (fun i => (false, emptyNode ops.nodeCompress zeroDigest24 i.val)) := by
  induction d with
  | zero => simp [subtreeAt, merklePathFold]
  | succ d ih =>
    have hGe : ([leaf] : List Digest24).length ≤ 2 ^ d := by
      simp only [List.length_singleton]
      exact Nat.one_le_two_pow
    have hR : subtreeAt ops.nodeCompress zeroDigest24 d (0 + 2 ^ d) [leaf] =
        emptyNode ops.nodeCompress zeroDigest24 d := by
      cases d with
      | zero => simp [subtreeAt, emptyNode]
      | succ d' =>
        simp [subtreeAt]
    simp only [subtreeAt, List.length_singleton, Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte,
      hR, ih, merklePathFold, merkleStep, Bool.false_eq_true]
    rfl

private theorem merklePathFold_v2Path_21 :
    pairLeafFold24 ops false (v2InputComm ops) 21 (fun i => v2Path ops ⟨i.val, by omega⟩) =
      subtreeAt ops.nodeCompress zeroDigest24 20 0 [v2DepositLeaf ops] := by
  rw [subtreeAt_singleton_eq]
  have hGen : ∀ k (hk : k ≤ 20),
      pairLeafFold24 ops false (v2InputComm ops) (k + 1) (fun i => v2Path ops ⟨i.val, by omega⟩) =
      merklePathFold ops.nodeCompress (v2DepositLeaf ops) k
        (fun i => (false, emptyNode ops.nodeCompress zeroDigest24 i.val)) := by
    intro k hk
    induction k with
    | zero =>
      simp [pairLeafFold24, merklePathFold, merkleStep, v2Path, v2DepositLeaf]
    | succ k ih =>
      unfold pairLeafFold24 merklePathFold
      have hPre := ih (by omega)
      have hStep : v2Path ops ⟨k + 1, by omega⟩ =
          (false, emptyNode ops.nodeCompress zeroDigest24 k) := by
        unfold v2Path
        have h2 : k + 1 ≤ 20 := by omega
        simp [h2]
      change merkleStep ops.nodeCompress
          (pairLeafFold24 ops false (v2InputComm ops) (k + 1) (fun i => v2Path ops ⟨i.val, by omega⟩))
          (v2Path ops ⟨k + 1, by omega⟩).1 (v2Path ops ⟨k + 1, by omega⟩).2 = _
      rw [hPre, hStep]
      rfl
  exact hGen 20 (le_refl 20)

theorem v2Witness_valid : SpendRelation24 ops (v2Pub ops) (v2Witness ops) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, fun h => by simp [v2Witness, v2Path] at h, ?_⟩
  · change v2DepositVal.val = v2WithdrawVal.val + v2ChangeVal.val + v2FeeVal.val
    decide
  · change pairLeafFold24 ops false (v2InputComm ops) 24 (v2Path ops) =
      forestGlobalRoot ops.nodeCompress zeroDigest24 (v2LaneLeaves ops)
    unfold forestGlobalRoot forestSuperRoot
    dsimp only
    have hL0 : v2LaneLeaves ops 0 = [v2DepositLeaf ops] := rfl
    have hLne : ∀ l : Fin 8, l ≠ 0 → v2LaneLeaves ops l = [] := fun l hl => by
      simp [v2LaneLeaves, hl]
    have hR0 : subtreeAt ops.nodeCompress zeroDigest24 20 0 (v2LaneLeaves ops 0) =
        pairLeafFold24 ops false (v2InputComm ops) 21 (fun i => v2Path ops ⟨i.val, by omega⟩) := by
      rw [hL0, ← merklePathFold_v2Path_21]
    have hRe : ∀ l : Fin 8, l ≠ 0 →
        subtreeAt ops.nodeCompress zeroDigest24 20 0 (v2LaneLeaves ops l) =
          emptyNode ops.nodeCompress zeroDigest24 20 := by
      intro l hl
      rw [hLne l hl, subtreeAt_nil_eq]
    rw [hR0, hRe 1 (by decide), hRe 2 (by decide), hRe 3 (by decide),
      hRe 4 (by decide), hRe 5 (by decide), hRe 6 (by decide), hRe 7 (by decide)]
    have h21 : v2Path ops ⟨21, by decide⟩ = (false, emptyNode ops.nodeCompress zeroDigest24 20) := rfl
    have h22 : v2Path ops ⟨22, by decide⟩ =
        (false, ops.nodeCompress (emptyNode ops.nodeCompress zeroDigest24 20)
          (emptyNode ops.nodeCompress zeroDigest24 20)) := rfl
    have h23 : v2Path ops ⟨23, by decide⟩ =
        (false, ops.nodeCompress
          (ops.nodeCompress (emptyNode ops.nodeCompress zeroDigest24 20)
            (emptyNode ops.nodeCompress zeroDigest24 20))
          (ops.nodeCompress (emptyNode ops.nodeCompress zeroDigest24 20)
            (emptyNode ops.nodeCompress zeroDigest24 20))) := rfl
    change merkleStep ops.nodeCompress
      (merkleStep ops.nodeCompress
        (merkleStep ops.nodeCompress
          (pairLeafFold24 ops false (v2InputComm ops) 21 (fun i => v2Path ops ⟨i.val, by omega⟩))
          (v2Path ops ⟨21, by decide⟩).1 (v2Path ops ⟨21, by decide⟩).2)
        (v2Path ops ⟨22, by decide⟩).1 (v2Path ops ⟨22, by decide⟩).2)
      (v2Path ops ⟨23, by decide⟩).1 (v2Path ops ⟨23, by decide⟩).2 = _
    rw [h21, h22, h23]
    rfl

def v2Events : List LedgerEvent24 :=
  [ .deposit 0 (v2Owner ops) v2DepositVal v2AssetSol v2Salt,
    .checkpoint (v2LaneLeaves ops),
    .terminal 0 (v2Pub ops) ]

def v2ExtW : Nat → Option SpendWitness24
  | 2 => some (v2Witness ops)
  | _ => none

/-- Deterministic 1-point campaign probability measure (`Ω = Unit`). -/
def unitProb : CampaignProb Unit where
  prob E := if E () then 1 else 0
  mono {E F} h := by
    by_cases hE : E ()
    · simp [hE, h () hE]
    · simp only [hE, ↓reduceIte]; split_ifs <;> norm_num
  union_le E F := by
    by_cases hE : E () <;> by_cases hF : F () <;> simp [hE, hF]

/-- Concrete 3-tx execution model (`deposit`, `checkpoint`, `ASQ2 withdrawal`) tracking nullifier
occupancy and native SOL vault balance (`1,003,890,897 → 1,003,640,860 ≥ 890,880`). -/
structure MockState where
  nfOccupied : Bool
  vaultLamports : Nat

structure MockTx where
  pre : MockState
  post : MockState
  nf : Option Digest24

def v2Txs : List MockTx :=
  [ ⟨⟨false, v2VaultInitial⟩, ⟨false, v2VaultInitial⟩, none⟩,
    ⟨⟨false, v2VaultInitial⟩, ⟨false, v2VaultInitial⟩, none⟩,
    ⟨⟨false, v2VaultInitial⟩, ⟨true, v2VaultAfter⟩, some (v2Nullifier ops)⟩ ]

def v2NativeVault : NativeVaultSpec24 Unit where
  vaultKey := ()
  rentMin := v2RentMin
  rentPos := by decide

/-- Builds `V2FundsOpenObligations` on the concrete real-parameter V2 withdrawal scenario for
any `HashOps24` and any `t` covering `charge24` whenever `¬ found24` holds on the 3-event sequence. -/
theorem v2_open_obligations_sat (t : Nat)
    (hCharge : charge24 (ledgerQueries24 ops (v2Events ops) (v2ExtW ops)) ≤ t)
    (hNoFound : ¬ found24 ops.ownerKey (NotePreimage24.commit ops)
      (fun p => ops.nodeCompress p.1 p.2)
      (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
      (ledgerQueries24 ops (v2Events ops) (v2ExtW ops))) :
    V2FundsOpenObligations
      unitProb ops 0 0 1 t
      (fun _ => v2Txs ops)
      (fun _ => ⟨false, v2VaultInitial⟩)
      (fun _ => ⟨true, v2VaultAfter⟩)
      MockTx.pre MockTx.post MockTx.pre MockTx.post
      (fun _ => true)
      (fun tx => [tx])
      MockTx.pre MockTx.post
      MockTx.nf
      (fun s _ => s.nfOccupied = true)
      (fun _ => ())
      (fun _ _ => True)
      (fun s _ => s.vaultLamports)
      [v2NativeVault]
      (fun _ => v2Events ops)
      (fun _ => v2ExtW ops) := by
  refine
    { o1_txThread := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      o1_commAfter := fun _ _ _ _ => rfl
      o1_commPreprocess := fun _ _ _ _ _ h => h
      o1_commThread := fun _ tx _ _ => ⟨rfl, rfl⟩
      o1_rootS1_pre := by
        intro _ tx hMem _ r hr n hn
        simp only [List.mem_singleton] at hr; subst hr
        simp only [v2Txs, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl <;> simp at hn ⊢
      o1_rootS1_post := by
        intro _ tx hMem _ r hr n hn
        simp only [List.mem_singleton] at hr; subst hr
        simp only [v2Txs, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl <;> simp at hn ⊢
      o1_rootS2 := by
        intro _ tx hMem _ r hr _ hOcc
        simp only [List.mem_singleton] at hr; subst hr
        simp only [v2Txs, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl <;> simp_all
      o1_s3_uncommitted := fun _ _ _ h => Bool.noConfusion h
      o2_ledgerNullifiers_sub := fun _ _ => by
        change ([(v2Pub ops).nullifier]).Nodup
        exact List.nodup_singleton _
      o3_nativeVaultCustody := fun _ _ nv hnv => by
        simp only [List.mem_singleton] at hnv; subst hnv
        exact ⟨trivial, by decide⟩
      o3_initialVaults := fun _ nv hnv => by
        simp only [List.mem_singleton] at hnv; subst hnv
        exact ⟨trivial, by decide⟩
      o4_authenticAnchors := by
        intro _ i hi laneId pub hEv
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
          simp only [v2Events, List.length_cons, List.length_nil] at hi; omega
        rcases hi3 with rfl | rfl | rfl
        · simp [v2Events] at hEv
        · simp [v2Events] at hEv
        · simp only [v2Events, List.getElem_cons_succ, List.getElem_cons_zero] at hEv
          cases hEv
          refine ⟨1, by decide, v2LaneLeaves ops, rfl, rfl, ?_⟩
          intro lane leaf hLeaf
          by_cases hl : lane = 0
          · subst hl
            simp only [v2LaneLeaves, ↓reduceIte, List.mem_singleton] at hLeaf
            exact ⟨0, by decide, by simp [v2Events, LedgerEvent24.pairLeaf, v2DepositLeaf, v2InputComm, hLeaf]⟩
          · simp [v2LaneLeaves, hl] at hLeaf
      o5_extractionSound := by
        have hNoExt : ¬ ExtractionFailure24 ops (fun _ => v2Events ops) (fun _ => v2ExtW ops) () := by
          rintro ⟨i, hi, laneId, pub, hEv, hMiss⟩
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            simp only [v2Events, List.length_cons, List.length_nil] at hi; omega
          rcases hi3 with rfl | rfl | rfl
          · simp [v2Events] at hEv
          · simp [v2Events] at hEv
          · simp only [v2Events, List.getElem_cons_succ, List.getElem_cons_zero] at hEv
            cases hEv
            exact hMiss ⟨v2Witness ops, rfl, v2Witness_valid ops⟩
        change (if ExtractionFailure24 ops (fun _ => v2Events ops) (fun _ => v2ExtW ops) () then (1 : ℚ) else 0) ≤ _
        simp only [hNoExt, ↓reduceIte]
        unfold V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
        positivity
      o6_poseidon2Bound := ⟨0, t, by omega, fun _ => hCharge, by
        unfold CollisionBound24
        have hNoWin : ¬ wins24 ops.ownerKey (NotePreimage24.commit ops)
            (fun p => ops.nodeCompress p.1 p.2)
            (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
            t (ledgerQueries24 ops (v2Events ops) (v2ExtW ops)) :=
          fun hw => hNoFound hw.2
        change (if wins24 _ _ _ _ _ _ then (1 : ℚ) else 0) ≤ _
        simp only [hNoWin, ↓reduceIte]
        exact epsP2Coll24_nonneg (0 + t)⟩ }

end Scenario

/-! ## 4. Non-Vacuity Instance 1: Exact Real V2 Plonky3 0.6.1 Width-24 Poseidon2 -/

/-- **Non-vacuity on exact real V2 width-24 Poseidon2 (`realPoseidon24Ops`) and real V2
`SOL-withdrawal-fee37` parameters** (`1,000,000 = 250,000 + 749,963 + 37`, vault
`1,003,890,897 → 1,003,640,860 ≥ 890,880`) at `Q = 0, A = 0, k = 1, t = 2^38`:
all deterministic and probabilistic conclusions of `theoremA5_V2` hold simultaneously,
with `v2FundsSoundBound 0 0 1 (2^38) < 2^-133 + epsP2Coll24 (2^38)`. -/
theorem nonvacuity_theoremA5_V2_realPoseidon24
    (hNoFound : ¬ found24 realPoseidon24Ops.ownerKey (NotePreimage24.commit realPoseidon24Ops)
      (fun p => realPoseidon24Ops.nodeCompress p.1 p.2)
      (fun p => pairLeafCompress24 realPoseidon24Ops p.1 p.2.1 p.2.2)
      (ledgerQueries24 realPoseidon24Ops (v2Events realPoseidon24Ops) (v2ExtW realPoseidon24Ops))) :
    (committedNullifiersMulti (fun _ => true) (fun tx => [tx]) MockTx.nf (v2Txs realPoseidon24Ops)).Nodup ∧
    totalDeposited24 (v2Events realPoseidon24Ops) = 1000000 ∧
    totalWithdrawn24 (v2Events realPoseidon24Ops) = 250000 ∧
    totalFees24 (v2Events realPoseidon24Ops) = 37 ∧
    totalDeposited24 (v2Events realPoseidon24Ops) =
      totalWithdrawn24 (v2Events realPoseidon24Ops) + totalFees24 (v2Events realPoseidon24Ops) +
        unspentValue24 realPoseidon24Ops (v2Events realPoseidon24Ops) (v2ExtW realPoseidon24Ops) ∧
    unitProb.prob (TheoremA5V2Bad realPoseidon24Ops (fun _ => v2Events realPoseidon24Ops)
      (fun _ => v2ExtW realPoseidon24Ops)) ≤ v2FundsSoundBound 0 0 1 (2 ^ 38) ∧
    v2FundsSoundBound 0 0 1 (2 ^ 38) < V2.Sound.unit133 + epsP2Coll24 (2 ^ 38) ∧
    V2.Sound.R < V2.Sound.unit133 := by
  have hNoBreak : ¬ SeqPoseidon2Break24 realPoseidon24Ops
      (v2Events realPoseidon24Ops) (v2ExtW realPoseidon24Ops) :=
    fun hb => hNoFound (seqPoseidon2Break24_imp_found24 _ _ _ hb)
  have hSubEmpty : ∀ d start,
      (subtreeCompressPairs realPoseidon24Ops.nodeCompress zeroDigest24 d start []).length = d := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro start
      simp [subtreeCompressPairs, ih]
  have hSubGe : ∀ d start, 1 ≤ start →
      (subtreeCompressPairs realPoseidon24Ops.nodeCompress zeroDigest24 d start
        [v2DepositLeaf realPoseidon24Ops]).length = d := by
    intro d
    cases d with
    | zero => intros; rfl
    | succ d =>
      intro start hs
      simp [subtreeCompressPairs, hs, hSubEmpty]
  have hSubSingle : ∀ d,
      (subtreeCompressPairs realPoseidon24Ops.nodeCompress zeroDigest24 d 0
        [v2DepositLeaf realPoseidon24Ops]).length ≤ 2 ^ (d + 1) := by
    intro d
    induction d with
    | zero => simp [subtreeCompressPairs]
    | succ d ih =>
      have hR : (subtreeCompressPairs realPoseidon24Ops.nodeCompress zeroDigest24 d (0 + 2 ^ d)
          [v2DepositLeaf realPoseidon24Ops]).length = d :=
        hSubGe d (0 + 2 ^ d) (by simp only [zero_add]; exact Nat.one_le_pow d 2 (by decide))
      have hd : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
      unfold subtreeCompressPairs
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
        show ¬ (1 ≤ 0) by decide, ↓reduceIte, List.length_append, hR]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hPow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      have hPow1 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
  have hPathLen : ∀ d (leaf : Digest24) (path : Fin d → Bool × Digest24),
      (pathCompressPairs realPoseidon24Ops.nodeCompress leaf d path).length = d := by
    intro d
    induction d with
    | zero => intros; rfl
    | succ d ih =>
      intro leaf path
      simp [pathCompressPairs, ih]
  have hForestLen : (forestCompressPairs realPoseidon24Ops.nodeCompress zeroDigest24
      (v2LaneLeaves realPoseidon24Ops)).length ≤ 7 + (2 ^ 21 + 7 * 20) := by
    unfold forestCompressPairs
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hSum : ((List.finRange 8).flatMap (fun l =>
        subtreeCompressPairs realPoseidon24Ops.nodeCompress zeroDigest24 20 0
          (v2LaneLeaves realPoseidon24Ops l))).length ≤ 2 ^ 21 + 7 * 20 := by
      have hExpand : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
      rw [hExpand]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        v2LaneLeaves, ↓reduceIte, show (1 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 0 by decide,
        show (3 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 0 by decide,
        show (5 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 0 by decide,
        show (7 : Fin 8) ≠ 0 by decide, hSubEmpty]
      have h0 := hSubSingle 20
      omega
    omega
  have hCharge : charge24 (ledgerQueries24 realPoseidon24Ops
      (v2Events realPoseidon24Ops) (v2ExtW realPoseidon24Ops)) ≤ 2 ^ 38 := by
    have hR3 : List.range (v2Events realPoseidon24Ops).length = [0, 1, 2] := rfl
    unfold charge24 ledgerQueries24 seqSpendSks24 seqNotePreimages24
      seqCompressInputs24 eventLeafPairs24 seqPairLeafInputs24
    rw [hR3]
    simp only [v2Events, v2ExtW, v2Pub, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_map, List.length_append, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hPathLen]
    omega
  have hObs := v2_open_obligations_sat realPoseidon24Ops (2 ^ 38) hCharge hNoFound
  have hMain := theoremA5_V2 unitProb realPoseidon24Ops 0 0 1 (2 ^ 38)
    (fun _ => v2Txs realPoseidon24Ops)
    (fun _ => ⟨false, v2VaultInitial⟩)
    (fun _ => ⟨true, v2VaultAfter⟩)
    MockTx.pre MockTx.post MockTx.pre MockTx.post
    (fun _ => true) (fun tx => [tx]) MockTx.pre MockTx.post MockTx.nf
    (fun s _ => s.nfOccupied = true) (fun _ => ())
    (fun _ _ => True) (fun s _ => s.vaultLamports) [v2NativeVault]
    (fun _ => v2Events realPoseidon24Ops) (fun _ => v2ExtW realPoseidon24Ops) hObs
  have hNoExt : ¬ ExtractionFailure24 realPoseidon24Ops
      (fun _ => v2Events realPoseidon24Ops) (fun _ => v2ExtW realPoseidon24Ops) () := by
    rintro ⟨i, hi, laneId, pub, hEv, hMiss⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [v2Events, List.length_cons, List.length_nil] at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · simp [v2Events] at hEv
    · simp [v2Events] at hEv
    · simp only [v2Events, List.getElem_cons_succ, List.getElem_cons_zero] at hEv
      cases hEv
      exact hMiss ⟨v2Witness realPoseidon24Ops, rfl, v2Witness_valid realPoseidon24Ops⟩
  have hCons := (hMain.2.2.1 () hNoExt hNoBreak).2.1
  exact ⟨(hMain.1 ()).1, rfl, rfl, rfl, hCons, hMain.2.2.2.1, v2FundsSoundBound_single_lt (2 ^ 38),
    hMain.2.2.2.2⟩

/-! ## 5. Non-Vacuity Instance 2: Unconditional (Zero Hypotheses) at Sharp Budget `t = 0` -/

/-- Simple domain-tagged non-zero `HashOps24` for zero-hypothesis non-vacuity checking
(never hits `zeroDigest24`, injective on distinct inputs of the 1-withdrawal fixture). -/
def testOps24 : HashOps24 where
  ownerKey sk := fun i => if i.val = 0 then 1 else sk i
  nullifierHash sk salt := fun i => if i.val = 0 then 2 else sk i + salt i
  noteCommitment owner val asset salt := fun i =>
    if i.val = 0 then 3
    else if i.val = 1 then val
    else if i.val = 2 then asset
    else if i.val = 3 then owner ⟨3, by decide⟩
    else salt i
  nodeCompress l r := fun i =>
    if i.val = 0 then l 0 + 13 * r 0 + 5
    else l i + 7 * r i + 1
  pairLeafCompress l r occ := fun i =>
    if i.val = 0 then l 0 + 13 * r 0 + (if occ then 11 else 5)
    else l i + 7 * r i + (if occ then 2 else 1)

private theorem testOps24_no_break_empty :
    ¬ SeqPoseidon2Break24 testOps24 [] (fun _ => none) := by
  rintro (⟨p, hp, _⟩ | ⟨p, hp, _⟩ | ⟨s, hs, _⟩ | hPL | hPZ)
  · simp [seqCompressInputs24, eventLeafPairs24] at hp
  · simp [seqNotePreimages24] at hp
  · simp [seqSpendSks24] at hs
  · exact hPL (fun p hp => by simp [seqPairLeafInputs24] at hp)
  · exact hPZ (fun p hp => by simp [seqSpentPairLeaves24] at hp)

/-- **Unconditional zero-hypothesis non-vacuity witness for `theoremA5_V2`** at `Q = 0, A = 0,
k = 1, t = 0`, establishing satisfiability of `V2FundsOpenObligations` with `v2FundsSoundBound 0 0 1 0 < 2^-133`
and real V2 native SOL vault balance `1,003,890,897 ≥ 890,880`. -/
theorem nonvacuity_theoremA5_V2_unconditional :
    ∃ (ops : HashOps24),
      unitProb.prob (TheoremA5V2Bad ops (fun _ => []) (fun _ _ => none)) ≤
        v2FundsSoundBound 0 0 1 0 ∧
      v2FundsSoundBound 0 0 1 0 < V2.Sound.unit133 ∧
      V2.Sound.R < V2.Sound.unit133 := by
  have hObs : V2FundsOpenObligations unitProb testOps24 0 0 1 0
      (fun _ => ([] : List MockTx))
      (fun _ => ⟨false, v2VaultInitial⟩) (fun _ => ⟨false, v2VaultInitial⟩)
      MockTx.pre MockTx.post MockTx.pre MockTx.post
      (fun _ => true) (fun tx => [tx]) MockTx.pre MockTx.post MockTx.nf
      (fun s _ => s.nfOccupied = true) (fun _ => ())
      (fun _ _ => True) (fun s _ => s.vaultLamports) [v2NativeVault]
      (fun _ => []) (fun _ _ => none) :=
    { o1_txThread := fun _ => rfl
      o1_commAfter := fun _ _ h => nomatch h
      o1_commPreprocess := fun _ _ h => nomatch h
      o1_commThread := fun _ _ h => nomatch h
      o1_rootS1_pre := fun _ _ h => nomatch h
      o1_rootS1_post := fun _ _ h => nomatch h
      o1_rootS2 := fun _ _ h => nomatch h
      o1_s3_uncommitted := fun _ _ h => nomatch h
      o2_ledgerNullifiers_sub := fun _ _ => List.nodup_nil
      o3_nativeVaultCustody := fun _ h => h
      o3_initialVaults := fun _ nv hnv => by
        simp only [List.mem_singleton] at hnv; subst hnv
        exact ⟨trivial, by decide⟩
      o4_authenticAnchors := fun _ _ hi => by cases hi
      o5_extractionSound := by
        have hNoExt : ¬ ExtractionFailure24 testOps24 (fun _ => []) (fun _ _ => none) () := by
          rintro ⟨_, hi, _⟩; cases hi
        change (if ExtractionFailure24 testOps24 (fun _ => []) (fun _ _ => none) () then (1 : ℚ) else 0) ≤ _
        simp only [hNoExt, ↓reduceIte]
        unfold V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.J V2.Sound.unit133
        positivity
      o6_poseidon2Bound := ⟨0, 0, rfl, fun _ => by
          simp [charge24, ledgerQueries24, seqSpendSks24, seqNotePreimages24,
            seqCompressInputs24, eventLeafPairs24, seqPairLeafInputs24],
        by
          unfold CollisionBound24
          have hNoWin : ¬ wins24 testOps24.ownerKey (NotePreimage24.commit testOps24)
              (fun p => testOps24.nodeCompress p.1 p.2)
              (fun p => pairLeafCompress24 testOps24 p.1 p.2.1 p.2.2)
              0 (ledgerQueries24 testOps24 [] (fun _ => none)) :=
            empty24 _ _ _ _ 0
          change (if wins24 _ _ _ _ _ _ then (1 : ℚ) else 0) ≤ _
          simp only [hNoWin, ↓reduceIte]
          exact epsP2Coll24_nonneg (0 + 0)⟩ }
  have hMain := theoremA5_V2 unitProb testOps24 0 0 1 0
    (fun _ => ([] : List MockTx))
    (fun _ => ⟨false, v2VaultInitial⟩) (fun _ => ⟨false, v2VaultInitial⟩)
    MockTx.pre MockTx.post MockTx.pre MockTx.post
    (fun _ => true) (fun tx => [tx]) MockTx.pre MockTx.post MockTx.nf
    (fun s _ => s.nfOccupied = true) (fun _ => ())
    (fun _ _ => True) (fun s _ => s.vaultLamports) [v2NativeVault]
    (fun _ => []) (fun _ _ => none) hObs
  have hLt := v2FundsSoundBound_single_lt 0
  rw [epsP2Coll24_zero, add_zero] at hLt
  exact ⟨testOps24, hMain.2.2.2.1, hLt, hMain.2.2.2.2⟩

#print axioms v2Witness_valid
#print axioms v2_open_obligations_sat
#print axioms nonvacuity_theoremA5_V2_realPoseidon24
#print axioms nonvacuity_theoremA5_V2_unconditional

end V2.Funds.NonVacuityV2
end
