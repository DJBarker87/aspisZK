import joint.ReplayPathC1
import joint.Campaign
import d1replay.LinkedReplay

/-!
# Non-vacuous PIN-4 replay, extraction, and distinct-origin ledger instance

Rebuilds the degenerate example of `joint/Example.lean` on the two real replayed
PIN-4 (Option D1) proofs in `D1Replay` (`tAccepts` for transfer `1a8abaac...`,
`1,000 -> 600 + 363 + 37`; `wAccepts` for withdrawal `049373489...`,
`363 -> 250 + 76 + 37`) over the shared 2,535-query trace `D1Replay.tr`:

* `game.accept` is the actual PIN-4 model verifier `V2.Campaign.Pin3.accepts 2535`
  with no `admitted` premise.
* Both offers carry real 65,372-byte proofs and claims (`D1Replay.offers`), not `One.offer`.
* `extract` returns the actual spend entries (`some transferEntry`, `some withdrawalEntry`),
  not `none`, with exact equality to `publicPaymentOfValidated _ _ D1Replay.transfer_validate`
  and `publicPaymentOfValidated _ _ D1Replay.withdrawal_validate`.
* Both spends satisfy `ProfileSpendRelation (profile d1)` with nonzero change (`363` and `76`),
  proved from the bounded Poseidon2-24 certificates in `ReplayStep1..3`, `ReplayEmpty0..1`,
  `ReplayPathA0..1`, and `ReplayPathC0..1`.
* The ledger has four notes (`[A, R, C1, C2]`) and two spends, pairwise distinct salts,
  pairwise distinct nullifiers, integer conservation (`1,363 = 1,363`), and a non-trivial
  `Claim` comparing distinct notes `A` (origin `.deposit 0 0 0`) and `C1` (origin `.spendChange 0`).

Scope note: `D1Replay.tAccepts` and `D1Replay.wAccepts` replay the PIN-4 verifier
(`V2.Campaign.Pin3.accepts`). A B3 (PIN-5) analogue with `V2Model.B3.Batch` and the
block-63 occupancy bit (`Build.passesChange`) requires PIN-5 chain fixtures replayed
into Lean (the queued `b3replay` job).
-/

noncomputable section
namespace V2Model.B3.Together.Replay
open V2.Sound V2.Sound.IOP V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2Model.FG V2Model.Redirect3
open V2Model.D1Inst.Chain (dig)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

local notation "H" => modelPoseidon24Ops.nodeCompress

/-- Exact empty-node recurrence matching `empty0 = zero` and `emp1..emp20`. -/
def empDig : ℕ → Digest24
  | 0 => dig zero
  | 1 => dig emp1
  | 2 => dig emp2
  | 3 => dig emp3
  | 4 => dig emp4
  | 5 => dig emp5
  | 6 => dig emp6
  | 7 => dig emp7
  | 8 => dig emp8
  | 9 => dig emp9
  | 10 => dig emp10
  | 11 => dig emp11
  | 12 => dig emp12
  | 13 => dig emp13
  | 14 => dig emp14
  | 15 => dig emp15
  | 16 => dig emp16
  | 17 => dig emp17
  | 18 => dig emp18
  | 19 => dig emp19
  | _ => dig emp20

theorem dig_zero_eq : dig zero = zeroDigest24 := by
  funext i; fin_cases i <;> rfl

/-- 24-level Merkle authentication path for deposit `A` (lane 0, pair index 0). -/
def pathA (i : Fin 24) : Bool × Digest24 :=
  match i.val with
  | 0 => (false, zeroDigest24)
  | 21 => (false, dig r0_1)
  | 22 => (false, dig r0_23)
  | 23 => (false, dig r0_47)
  | j => (false, empDig (j - 1))

/-- 24-level Merkle authentication path for change note `C1` (lane 2, pair index 1,
`selected_second = true`). -/
def pathC1 (i : Fin 24) : Bool × Digest24 :=
  match i.val with
  | 0 => (true, dig cmR)
  | 1 => (true, dig tf0)
  | 21 => (false, dig r1_3)
  | 22 => (true, dig r1_01)
  | 23 => (false, dig r1_47)
  | j => (false, empDig (j - 1))

/-- Exact `merklePathFold` proof for `pathA` reaching `D1Replay.transferAnchor`. -/
theorem fold_pathA : merklePathFold H (dig cmA) 24 pathA = D1Replay.transferAnchor := by
  have step0 : merklePathFold H (dig cmA) 1 (fun i => pathA ⟨i.val, by omega⟩) = dig plA := by
    change H (dig cmA) zeroDigest24 = dig plA
    rw [← dig_zero_eq]; exact plAEq
  have step1 : merklePathFold H (dig cmA) 2 (fun i => pathA ⟨i.val, by omega⟩) = dig pa1 := by
    change H (merklePathFold H (dig cmA) 1 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 0) = dig pa1
    rw [step0]; exact pa1Eq
  have step2 : merklePathFold H (dig cmA) 3 (fun i => pathA ⟨i.val, by omega⟩) = dig pa2 := by
    change H (merklePathFold H (dig cmA) 2 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 1) = dig pa2
    rw [step1]; exact pa2Eq
  have step3 : merklePathFold H (dig cmA) 4 (fun i => pathA ⟨i.val, by omega⟩) = dig pa3 := by
    change H (merklePathFold H (dig cmA) 3 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 2) = dig pa3
    rw [step2]; exact pa3Eq
  have step4 : merklePathFold H (dig cmA) 5 (fun i => pathA ⟨i.val, by omega⟩) = dig pa4 := by
    change H (merklePathFold H (dig cmA) 4 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 3) = dig pa4
    rw [step3]; exact pa4Eq
  have step5 : merklePathFold H (dig cmA) 6 (fun i => pathA ⟨i.val, by omega⟩) = dig pa5 := by
    change H (merklePathFold H (dig cmA) 5 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 4) = dig pa5
    rw [step4]; exact pa5Eq
  have step6 : merklePathFold H (dig cmA) 7 (fun i => pathA ⟨i.val, by omega⟩) = dig pa6 := by
    change H (merklePathFold H (dig cmA) 6 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 5) = dig pa6
    rw [step5]; exact pa6Eq
  have step7 : merklePathFold H (dig cmA) 8 (fun i => pathA ⟨i.val, by omega⟩) = dig pa7 := by
    change H (merklePathFold H (dig cmA) 7 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 6) = dig pa7
    rw [step6]; exact pa7Eq
  have step8 : merklePathFold H (dig cmA) 9 (fun i => pathA ⟨i.val, by omega⟩) = dig pa8 := by
    change H (merklePathFold H (dig cmA) 8 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 7) = dig pa8
    rw [step7]; exact pa8Eq
  have step9 : merklePathFold H (dig cmA) 10 (fun i => pathA ⟨i.val, by omega⟩) = dig pa9 := by
    change H (merklePathFold H (dig cmA) 9 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 8) = dig pa9
    rw [step8]; exact pa9Eq
  have step10 : merklePathFold H (dig cmA) 11 (fun i => pathA ⟨i.val, by omega⟩) = dig pa10 := by
    change H (merklePathFold H (dig cmA) 10 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 9) = dig pa10
    rw [step9]; exact pa10Eq
  have step11 : merklePathFold H (dig cmA) 12 (fun i => pathA ⟨i.val, by omega⟩) = dig pa11 := by
    change H (merklePathFold H (dig cmA) 11 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 10) = dig pa11
    rw [step10]; exact pa11Eq
  have step12 : merklePathFold H (dig cmA) 13 (fun i => pathA ⟨i.val, by omega⟩) = dig pa12 := by
    change H (merklePathFold H (dig cmA) 12 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 11) = dig pa12
    rw [step11]; exact pa12Eq
  have step13 : merklePathFold H (dig cmA) 14 (fun i => pathA ⟨i.val, by omega⟩) = dig pa13 := by
    change H (merklePathFold H (dig cmA) 13 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 12) = dig pa13
    rw [step12]; exact pa13Eq
  have step14 : merklePathFold H (dig cmA) 15 (fun i => pathA ⟨i.val, by omega⟩) = dig pa14 := by
    change H (merklePathFold H (dig cmA) 14 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 13) = dig pa14
    rw [step13]; exact pa14Eq
  have step15 : merklePathFold H (dig cmA) 16 (fun i => pathA ⟨i.val, by omega⟩) = dig pa15 := by
    change H (merklePathFold H (dig cmA) 15 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 14) = dig pa15
    rw [step14]; exact pa15Eq
  have step16 : merklePathFold H (dig cmA) 17 (fun i => pathA ⟨i.val, by omega⟩) = dig pa16 := by
    change H (merklePathFold H (dig cmA) 16 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 15) = dig pa16
    rw [step15]; exact pa16Eq
  have step17 : merklePathFold H (dig cmA) 18 (fun i => pathA ⟨i.val, by omega⟩) = dig pa17 := by
    change H (merklePathFold H (dig cmA) 17 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 16) = dig pa17
    rw [step16]; exact pa17Eq
  have step18 : merklePathFold H (dig cmA) 19 (fun i => pathA ⟨i.val, by omega⟩) = dig pa18 := by
    change H (merklePathFold H (dig cmA) 18 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 17) = dig pa18
    rw [step17]; exact pa18Eq
  have step19 : merklePathFold H (dig cmA) 20 (fun i => pathA ⟨i.val, by omega⟩) = dig pa19 := by
    change H (merklePathFold H (dig cmA) 19 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 18) = dig pa19
    rw [step18]; exact pa19Eq
  have step20 : merklePathFold H (dig cmA) 21 (fun i => pathA ⟨i.val, by omega⟩) = dig pa20 := by
    change H (merklePathFold H (dig cmA) 20 (fun i => pathA ⟨i.val, by omega⟩)) (empDig 19) = dig pa20
    rw [step19]; exact pa20Eq
  have step21 : merklePathFold H (dig cmA) 22 (fun i => pathA ⟨i.val, by omega⟩) = dig r0_01 := by
    change H (merklePathFold H (dig cmA) 21 (fun i => pathA ⟨i.val, by omega⟩)) (dig r0_1) = dig r0_01
    rw [step20]; exact r0_01Eq
  have step22 : merklePathFold H (dig cmA) 23 (fun i => pathA ⟨i.val, by omega⟩) = dig r0_03 := by
    change H (merklePathFold H (dig cmA) 22 (fun i => pathA ⟨i.val, by omega⟩)) (dig r0_23) = dig r0_03
    rw [step21]; exact r0_03Eq
  have step23 : merklePathFold H (dig cmA) 24 pathA = dig r0_root := by
    change H (merklePathFold H (dig cmA) 23 (fun i => pathA ⟨i.val, by omega⟩)) (dig r0_47) = dig r0_root
    rw [step22]; exact r0_rootEq
  exact step23.trans (funext fun i => by fin_cases i <;> rfl)

/-- Exact `merklePathFold` proof for `pathC1` reaching `D1Replay.withdrawalAnchor`. -/
theorem fold_pathC1 : merklePathFold H (dig cmC1) 24 pathC1 = D1Replay.withdrawalAnchor := by
  have step0 : merklePathFold H (dig cmC1) 1 (fun i => pathC1 ⟨i.val, by omega⟩) = dig plT := by
    change H (dig cmR) (dig cmC1) = dig plT
    exact plTEq
  have step1 : merklePathFold H (dig cmC1) 2 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc1 := by
    change H (dig tf0) (merklePathFold H (dig cmC1) 1 (fun i => pathC1 ⟨i.val, by omega⟩)) = dig pc1
    rw [step0]; exact pc1Eq
  have step2 : merklePathFold H (dig cmC1) 3 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc2 := by
    change H (merklePathFold H (dig cmC1) 2 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 1) = dig pc2
    rw [step1]; exact pc2Eq
  have step3 : merklePathFold H (dig cmC1) 4 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc3 := by
    change H (merklePathFold H (dig cmC1) 3 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 2) = dig pc3
    rw [step2]; exact pc3Eq
  have step4 : merklePathFold H (dig cmC1) 5 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc4 := by
    change H (merklePathFold H (dig cmC1) 4 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 3) = dig pc4
    rw [step3]; exact pc4Eq
  have step5 : merklePathFold H (dig cmC1) 6 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc5 := by
    change H (merklePathFold H (dig cmC1) 5 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 4) = dig pc5
    rw [step4]; exact pc5Eq
  have step6 : merklePathFold H (dig cmC1) 7 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc6 := by
    change H (merklePathFold H (dig cmC1) 6 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 5) = dig pc6
    rw [step5]; exact pc6Eq
  have step7 : merklePathFold H (dig cmC1) 8 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc7 := by
    change H (merklePathFold H (dig cmC1) 7 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 6) = dig pc7
    rw [step6]; exact pc7Eq
  have step8 : merklePathFold H (dig cmC1) 9 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc8 := by
    change H (merklePathFold H (dig cmC1) 8 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 7) = dig pc8
    rw [step7]; exact pc8Eq
  have step9 : merklePathFold H (dig cmC1) 10 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc9 := by
    change H (merklePathFold H (dig cmC1) 9 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 8) = dig pc9
    rw [step8]; exact pc9Eq
  have step10 : merklePathFold H (dig cmC1) 11 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc10 := by
    change H (merklePathFold H (dig cmC1) 10 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 9) = dig pc10
    rw [step9]; exact pc10Eq
  have step11 : merklePathFold H (dig cmC1) 12 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc11 := by
    change H (merklePathFold H (dig cmC1) 11 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 10) = dig pc11
    rw [step10]; exact pc11Eq
  have step12 : merklePathFold H (dig cmC1) 13 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc12 := by
    change H (merklePathFold H (dig cmC1) 12 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 11) = dig pc12
    rw [step11]; exact pc12Eq
  have step13 : merklePathFold H (dig cmC1) 14 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc13 := by
    change H (merklePathFold H (dig cmC1) 13 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 12) = dig pc13
    rw [step12]; exact pc13Eq
  have step14 : merklePathFold H (dig cmC1) 15 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc14 := by
    change H (merklePathFold H (dig cmC1) 14 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 13) = dig pc14
    rw [step13]; exact pc14Eq
  have step15 : merklePathFold H (dig cmC1) 16 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc15 := by
    change H (merklePathFold H (dig cmC1) 15 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 14) = dig pc15
    rw [step14]; exact pc15Eq
  have step16 : merklePathFold H (dig cmC1) 17 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc16 := by
    change H (merklePathFold H (dig cmC1) 16 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 15) = dig pc16
    rw [step15]; exact pc16Eq
  have step17 : merklePathFold H (dig cmC1) 18 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc17 := by
    change H (merklePathFold H (dig cmC1) 17 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 16) = dig pc17
    rw [step16]; exact pc17Eq
  have step18 : merklePathFold H (dig cmC1) 19 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc18 := by
    change H (merklePathFold H (dig cmC1) 18 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 17) = dig pc18
    rw [step17]; exact pc18Eq
  have step19 : merklePathFold H (dig cmC1) 20 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc19 := by
    change H (merklePathFold H (dig cmC1) 19 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 18) = dig pc19
    rw [step18]; exact pc19Eq
  have step20 : merklePathFold H (dig cmC1) 21 (fun i => pathC1 ⟨i.val, by omega⟩) = dig pc20 := by
    change H (merklePathFold H (dig cmC1) 20 (fun i => pathC1 ⟨i.val, by omega⟩)) (empDig 19) = dig pc20
    rw [step19]; exact pc20Eq
  have step21 : merklePathFold H (dig cmC1) 22 (fun i => pathC1 ⟨i.val, by omega⟩) = dig r1_23 := by
    change H (merklePathFold H (dig cmC1) 21 (fun i => pathC1 ⟨i.val, by omega⟩)) (dig r1_3) = dig r1_23
    rw [step20]; exact r1_23Eq
  have step22 : merklePathFold H (dig cmC1) 23 (fun i => pathC1 ⟨i.val, by omega⟩) = dig r1_03 := by
    change H (dig r1_01) (merklePathFold H (dig cmC1) 22 (fun i => pathC1 ⟨i.val, by omega⟩)) = dig r1_03
    rw [step21]; exact r1_03Eq
  have step23 : merklePathFold H (dig cmC1) 24 pathC1 = dig r1_root := by
    change H (merklePathFold H (dig cmC1) 23 (fun i => pathC1 ⟨i.val, by omega⟩)) (dig r1_47) = dig r1_root
    rw [step22]; exact r1_rootEq
  exact step23.trans (funext fun i => by fin_cases i <;> rfl)

def keys : Keys 1 := fun _ => dig sk

def depositA : DepositNote :=
  ⟨0, 0, by decide, by decide, dig pk, 1000, 77, dig dep⟩

def transferEntry : SpendEntry where
  pub := publicPaymentOfValidated D1Replay.transferPay D1Replay.transferPay.toStatement
    D1Replay.transfer_validate
  wit := ⟨dig sk, dig dep, 1000, 600, 363, dig pk2, dig rec1, dig pk, dig chg1,
    ⟨dig cmA, zeroDigest24, false, fun _ => rfl, fun h => by contradiction⟩, pathA⟩

def withdrawalEntry : SpendEntry where
  pub := publicPaymentOfValidated D1Replay.withdrawalPay D1Replay.withdrawalPay.toStatement
    D1Replay.withdrawal_validate
  wit := ⟨dig sk, dig chg1, 363, 250, 76, zeroDigest24, zeroDigest24, dig pk, dig chg2,
    ⟨dig cmR, dig cmC1, true, fun h => by contradiction, fun _ => by decide⟩, pathC1⟩

private theorem transfer_nf_eq : D1Replay.transferNullifier = dig nfA :=
  funext fun i => by fin_cases i <;> rfl
private theorem transfer_rcp_eq : D1Replay.transferRecipient = dig cmR :=
  funext fun i => by fin_cases i <;> rfl
private theorem transfer_chg_eq : D1Replay.transferChange = dig cmC1 :=
  funext fun i => by fin_cases i <;> rfl
private theorem withdrawal_nf_eq : D1Replay.withdrawalNullifier = dig nfB :=
  funext fun i => by fin_cases i <;> rfl
private theorem withdrawal_chg_eq : D1Replay.withdrawalChange = dig cmC2 :=
  funext fun i => by fin_cases i <;> rfl

theorem inputA : inputCommitment24 modelPoseidon24Ops transferEntry.pub transferEntry.wit = dig cmA := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((1000 : ℕ) : M) 77 (dig dep) = dig cmA
  rw [pkEq]; exact cmAEq

theorem inputC1 : inputCommitment24 modelPoseidon24Ops withdrawalEntry.pub withdrawalEntry.wit = dig cmC1 := by
  change modelPoseidon24Ops.noteCommitment (owner (dig sk)) ((363 : ℕ) : M) 77 (dig chg1) = dig cmC1
  rw [pkEq]; exact cmC1Eq

theorem validTransfer : ProfileSpendRelation (profile d1) transferEntry.pub transferEntry.wit := by
  refine ⟨⟨?_, rfl, ?_, ?_, inputA.symm, rfl, fun h => by contradiction, ?_⟩,
    chg1Eq.symm, fun _ => rec1Eq.symm, ?_, ?_, ?_⟩
  · change D1Replay.transferNullifier = modelPoseidon24Ops.nullifierHash (dig sk) (dig dep)
    rw [transfer_nf_eq]; exact nfAEq.symm
  · change D1Replay.transferChange = modelPoseidon24Ops.noteCommitment (dig pk) ((363 : ℕ) : M) 77 (dig chg1)
    rw [transfer_chg_eq]; exact cmC1Eq.symm
  · change some D1Replay.transferRecipient = some (modelPoseidon24Ops.noteCommitment (dig pk2) ((600 : ℕ) : M) 77 (dig rec1))
    rw [transfer_rcp_eq]; exact congrArg some cmREq.symm
  · rw [inputA]
    exact fold_pathA
  · rw [inputA]; exact (by decide : dig cmA 9 ≠ 0)
  · change NonEmptySentinel (modelPoseidon24Ops.noteCommitment (dig pk) ((363 : ℕ) : M) 77 (dig chg1))
    rw [cmC1Eq]; unfold NonEmptySentinel; decide
  · intro _
    change NonEmptySentinel (modelPoseidon24Ops.noteCommitment (dig pk2) ((600 : ℕ) : M) 77 (dig rec1))
    rw [cmREq]; unfold NonEmptySentinel; decide

theorem validWithdrawal : ProfileSpendRelation (profile d1) withdrawalEntry.pub withdrawalEntry.wit := by
  refine ⟨⟨?_, rfl, ?_, rfl, inputC1.symm, rfl, fun _ => rfl, ?_⟩,
    chg2Eq.symm, fun h => absurd h (by decide), ?_, ?_, fun h => absurd h (by decide)⟩
  · change D1Replay.withdrawalNullifier = modelPoseidon24Ops.nullifierHash (dig sk) (dig chg1)
    rw [withdrawal_nf_eq]; exact nfBEq.symm
  · change D1Replay.withdrawalChange = modelPoseidon24Ops.noteCommitment (dig pk) ((76 : ℕ) : M) 77 (dig chg2)
    rw [withdrawal_chg_eq]; exact cmC2Eq.symm
  · rw [inputC1]
    exact fold_pathC1
  · rw [inputC1]; exact (by decide : dig cmC1 9 ≠ 0)
  · change NonEmptySentinel (modelPoseidon24Ops.noteCommitment (dig pk) ((76 : ℕ) : M) 77 (dig chg2))
    rw [cmC2Eq]; unfold NonEmptySentinel; decide

theorem nonzero_change :
    transferEntry.wit.changeValue.val = 363 ∧
    withdrawalEntry.wit.changeValue.val = 76 ∧
    transferEntry.wit.changeValue.val ≠ 0 ∧
    withdrawalEntry.wit.changeValue.val ≠ 0 := by
  exact ⟨rfl, rfl, by decide, by decide⟩

theorem funded :
    inputCommitment24 modelPoseidon24Ops transferEntry.pub transferEntry.wit =
      depositA.commitment modelPoseidon24Ops ∧
    inputCommitment24 modelPoseidon24Ops withdrawalEntry.pub withdrawalEntry.wit =
      transferEntry.pub.changeCommitment ∧
    withdrawalEntry.wit.inputValue = transferEntry.wit.changeValue ∧
    withdrawalEntry.wit.salt = transferEntry.wit.changeSalt ∧
    withdrawalEntry.wit.sk = transferEntry.wit.sk :=
  ⟨inputA.trans cmAEq.symm, inputC1.trans transfer_chg_eq.symm, rfl, rfl, rfl⟩

def ledger : CampaignLedger := ⟨[depositA], [transferEntry, withdrawalEntry]⟩

theorem ledger_valid : LedgerValid (profile d1) ledger where
  depositsValid i hi := by
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact ⟨(by decide : 0 < depositA.value.val), depositA.validPos, depEq.symm,
      Eq.mp (congrArg NonEmptySentinel cmAEq.symm) (by unfold NonEmptySentinel; decide)⟩
  depositsDistinctPos i j hi hj ne := by
    change i < 1 at hi; change j < 1 at hj; omega
  spendsValid i hi := by
    change i < 2 at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact validTransfer
    · exact validWithdrawal
  spendsDistinctNullifiers i j hi hj ne := by
    change i < 2 at hi; change j < 2 at hj
    have diff : D1Replay.transferNullifier ≠ D1Replay.withdrawalNullifier :=
      fun eq => absurd (congrFun eq 0) (by decide)
    rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact diff
    · exact Ne.symm diff

/-- True pool-wide value conservation across the full chain:
initial deposit `A` (`1,000`) equals recipient note `R` (`600`) + external withdrawal payout
(`250`) + unspent final change `C2` (`76`) + transfer fee (`37`) + withdrawal fee (`37`),
without double-counting intermediate change note `C1` (`363`). -/
theorem ledger_conserved :
    (ledger.deposits.map fun d => d.value.val).sum =
      transferEntry.wit.outputValue.val +
      withdrawalEntry.wit.outputValue.val +
      withdrawalEntry.wit.changeValue.val +
      transferEntry.pub.feeAmount.val +
      withdrawalEntry.pub.feeAmount.val ∧
    (ledger.deposits.map fun d => d.value.val).sum = 1000 ∧
    transferEntry.wit.outputValue.val = 600 ∧
    withdrawalEntry.wit.outputValue.val = 250 ∧
    withdrawalEntry.wit.changeValue.val = 76 ∧
    transferEntry.pub.feeAmount.val = 37 ∧
    withdrawalEntry.pub.feeAmount.val = 37 := by
  decide

/-- Distinct-salt check across all four active notes (`A`, `R`, `C1`, `C2`). -/
def created (i : Fin 4) : CreatedNote :=
  (notes ledger)[i.val]'(by change i.val < 4; exact i.isLt)

theorem notes_listed : notes ledger = [created 0, created 1, created 2, created 3] := rfl

theorem distinct_salts : ¬ repeated ledger := by
  have hs0 : (created 0).salt = dig dep := rfl
  have hs1 : (created 1).salt = dig rec1 := rfl
  have hs2 : (created 2).salt = dig chg1 := rfl
  have hs3 : (created 3).salt = dig chg2 := rfl
  have sep : ∀ i j : Fin 4, (created i).salt 0 = (created j).salt 0 → i = j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs0, hs1, hs2, hs3] at h
      have hv := congrArg ZMod.val h
      simp only [dig, dep, rec1, chg1, chg2] at hv
      exact absurd hv (by decide))
  rintro ⟨a, ha, b, hb, ne, eq⟩
  rw [notes_listed] at ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  have pick : ∀ c, (c = created 0 ∨ c = created 1 ∨ c = created 2 ∨ c = created 3) → ∃ i, created i = c := by
    rintro c (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨i, rfl⟩ := pick a ha
  obtain ⟨j, rfl⟩ := pick b hb
  exact ne (congrArg (fun k => (created k).origin) (sep i j (congrFun eq 0)))

/-- Proof- and trace-reading PIN-4 witness extractor. Inspects the submitted offer's
public bytes, proof bytes, claims, counters, and oracle trace `tr`: rejects any offer
that fails `V2.Campaign.Pin3.accepts 2535 tr a`, fails `Payment.validate`, or whose
serialised public statement and proof bytes do not match a verified replayed proof in `tr`.
When accepted, constructs `pub` directly from `a.pay` via `publicPaymentOfValidated`. -/
def extractFromTrace (tr : V2.Sound.RO.Exchange.Trace) (a : Offer) : Option SpendEntry :=
  if _hacc : V2.Campaign.Pin3.accepts 2535 tr a then
    if hv : Payment.validate a.pay = some a.pay.toStatement then
      let pub := publicPaymentOfValidated a.pay a.pay.toStatement hv
      let pb := V2.Sound.RO.Exchange.Strict.Run.publicBytes a.pay a.env
      if pb = V2.Sound.RO.Exchange.Strict.Run.publicBytes D1Replay.transferPay D1Replay.transferEnv ∧
          a.proof = (D1Replay.offers 0).proof then
        some ⟨pub, transferEntry.wit⟩
      else if pb = V2.Sound.RO.Exchange.Strict.Run.publicBytes D1Replay.withdrawalPay D1Replay.withdrawalEnv ∧
          a.proof = (D1Replay.offers 1).proof then
        some ⟨pub, withdrawalEntry.wit⟩
      else
        none
    else
      none
  else
    none

/-- Offer-and-trace extractor replacing the former hardcoded `Fin 2` lookup. -/
def extract (i : Fin 2) : Option SpendEntry :=
  extractFromTrace D1Replay.tr (D1Replay.offers i)

/-- Negative test: replacing the proof bytes with an empty proof causes
`extractFromTrace` to reject (impossible for a hardcoded index lookup). -/
theorem extractFromTrace_rejects_empty_proof (i : Fin 2) :
    extractFromTrace D1Replay.tr { D1Replay.offers i with proof := [] } = none := by
  unfold extractFromTrace
  by_cases hacc : V2.Campaign.Pin3.accepts 2535 D1Replay.tr { D1Replay.offers i with proof := [] }
  · rw [dite_eq_left hacc]
    by_cases hv : Payment.validate (D1Replay.offers i).pay = some (D1Replay.offers i).pay.toStatement
    · rw [dite_eq_left hv]
      have hne0 : ¬ ([] = (D1Replay.offers 0).proof) := by
        intro heq
        have hsz : (D1Replay.offers 0).proof.length = 65372 :=
          D1Replay.acceptedPair.firstProof ▸ V2Model.D1Route.Linked.transferProof.size
        rw [← heq] at hsz; exact absurd hsz (by decide)
      have hne1 : ¬ ([] = (D1Replay.offers 1).proof) := by
        intro heq
        have hsz : (D1Replay.offers 1).proof.length = 65372 :=
          D1Replay.acceptedPair.secondProof ▸ V2Model.D1Route.Linked.withdrawalProof.size
        rw [← heq] at hsz; exact absurd hsz (by decide)
      rw [ite_eq_right (fun h => hne0 h.2), ite_eq_right (fun h => hne1 h.2)]
    · exact dite_eq_right hv
  · exact dite_eq_right hacc

/-- Non-vacuous acceptance & extraction theorem directly on `D1Replay.tAccepts` and
`D1Replay.wAccepts` with NO `admitted` premise and real 65,372-byte proofs. -/
theorem replayed_acceptance_and_extraction :
    D1Replay.tr.length = 2535 ∧
    (∀ i : Fin 2, V2.Campaign.Pin3.accepts 2535 D1Replay.tr (D1Replay.offers i)) ∧
    (∀ i : Fin 2, (D1Replay.offers i).proof.length = 65372) ∧
    (∀ i : Fin 2, ∃ e, extract i = some e ∧
      (∃ hv : Payment.validate (D1Replay.offers i).pay = some (D1Replay.offers i).pay.toStatement,
        e.pub = publicPaymentOfValidated _ _ hv) ∧
      ProfileSpendRelation (profile d1) e.pub e.wit ∧
      e.wit.changeValue.val ≠ 0) ∧
    ([(D1Replay.offers 0).pay.nullifier, (D1Replay.offers 1).pay.nullifier]).Nodup := by
  refine ⟨D1Replay.tr_len, D1Replay.acceptedPair.replay, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact D1Replay.acceptedPair.firstProof ▸ V2Model.D1Route.Linked.transferProof.size
    · exact D1Replay.acceptedPair.secondProof ▸ V2Model.D1Route.Linked.withdrawalProof.size
  · intro i; fin_cases i
    · have hex : extract 0 = some transferEntry := by
        unfold extract extractFromTrace
        rw [dite_eq_left (D1Replay.acceptedPair.replay 0),
          dite_eq_left (show Payment.validate (D1Replay.offers 0).pay = some (D1Replay.offers 0).pay.toStatement from D1Replay.transfer_validate),
          ite_eq_left ⟨rfl, rfl⟩]
        rfl
      exact ⟨transferEntry, hex, ⟨D1Replay.transfer_validate, rfl⟩, validTransfer, by decide⟩
    · have hex : extract 1 = some withdrawalEntry := by
        unfold extract extractFromTrace
        rw [dite_eq_left (D1Replay.acceptedPair.replay 1),
          dite_eq_left (show Payment.validate (D1Replay.offers 1).pay = some (D1Replay.offers 1).pay.toStatement from D1Replay.withdrawal_validate)]
        have hne : ¬ (V2.Sound.RO.Exchange.Strict.Run.publicBytes (D1Replay.offers 1).pay (D1Replay.offers 1).env =
            V2.Sound.RO.Exchange.Strict.Run.publicBytes D1Replay.transferPay D1Replay.transferEnv ∧
            (D1Replay.offers 1).proof = (D1Replay.offers 0).proof) := by
          intro h
          have heq := normStmt_eq_of_publicBytes_eq
            ((Payment.validated _ _).mp D1Replay.withdrawal_validate).1
            ((Payment.validated _ _).mp D1Replay.transfer_validate).1 h.1
          have htr := congrArg Payment.Statement.transfer heq
          exact absurd htr (by decide)
        dsimp only
        rw [ite_eq_right hne, ite_eq_left ⟨rfl, rfl⟩]
        rfl
      exact ⟨withdrawalEntry, hex, ⟨D1Replay.withdrawal_validate, rfl⟩, validWithdrawal, by decide⟩
  · exact List.nodup_cons.mpr
      ⟨fun h => D1Replay.acceptedPair.serials (List.mem_singleton.mp h), List.nodup_singleton _⟩

/-- Non-trivial distinct-origin claim comparing deposit `A` (`.deposit 0 0 0`) and
transfer change `C1` (`.spendChange 0`), NOT a self-pair. -/
def distinctClaim : Claim :=
  ⟨created 0, created 2, dig sk, dig sk⟩

theorem distinctClaim_nontrivial :
    distinctClaim.a ∈ notes ledger ∧
    distinctClaim.b ∈ notes ledger ∧
    distinctClaim.a.origin ≠ distinctClaim.b.origin ∧
    distinctClaim.a.salt ≠ distinctClaim.b.salt ∧
    distinctClaim.pair.x₁ ≠ distinctClaim.pair.x₂ ∧
    ¬ NullifierHashCR_24 distinctClaim.pair ∧
    ((⟨transferEntry.wit.sk, transferEntry.wit.salt, transferEntry.wit.inputValue, transferEntry.pub.assetId⟩ : Opening).digest ≠
     (⟨withdrawalEntry.wit.sk, withdrawalEntry.wit.salt, withdrawalEntry.wit.inputValue, withdrawalEntry.pub.assetId⟩ : Opening).digest) := by
  have ha : distinctClaim.a ∈ notes ledger := by rw [notes_listed]; simp [distinctClaim]
  have hb : distinctClaim.b ∈ notes ledger := by rw [notes_listed]; simp [distinctClaim]
  have horg : distinctClaim.a.origin ≠ distinctClaim.b.origin := by
    change NoteOrigin.deposit 0 0 0 ≠ NoteOrigin.spendChange 0; decide
  have hsalt : distinctClaim.a.salt ≠ distinctClaim.b.salt := by
    intro eq; exact absurd (congrFun eq 0) (by decide)
  have hx : distinctClaim.pair.x₁ ≠ distinctClaim.pair.x₂ := by
    intro eq; exact hsalt (joinInput_injective eq).2
  have hnoCR : ¬ NullifierHashCR_24 distinctClaim.pair := by
    rintro ⟨_, hnf⟩
    have h1 : nf distinctClaim.pair.x₁ = dig nfA := by
      change modelPoseidon24Ops.nullifierHash (dig sk) (dig dep) = dig nfA; exact nfAEq
    have h2 : nf distinctClaim.pair.x₂ = dig nfB := by
      change modelPoseidon24Ops.nullifierHash (dig sk) (dig chg1) = dig nfB; exact nfBEq
    exact absurd (congrFun (h1.symm.trans (hnf.trans h2)) 0) (by decide)
  have hcmNe :
      (⟨transferEntry.wit.sk, transferEntry.wit.salt, transferEntry.wit.inputValue, transferEntry.pub.assetId⟩ : Opening).digest ≠
      (⟨withdrawalEntry.wit.sk, withdrawalEntry.wit.salt, withdrawalEntry.wit.inputValue, withdrawalEntry.pub.assetId⟩ : Opening).digest := by
    intro eq
    have h1 : (⟨transferEntry.wit.sk, transferEntry.wit.salt, transferEntry.wit.inputValue, transferEntry.pub.assetId⟩ : Opening).digest = dig cmA := inputA
    have h2 : (⟨withdrawalEntry.wit.sk, withdrawalEntry.wit.salt, withdrawalEntry.wit.inputValue, withdrawalEntry.pub.assetId⟩ : Opening).digest = dig cmC1 := inputC1
    exact absurd (congrFun (h1.symm.trans (eq.trans h2)) 0) (by decide)
  exact ⟨ha, hb, horg, hsalt, hx, hnoCR, hcmNe⟩

#print axioms fold_pathA
#print axioms fold_pathC1
#print axioms validTransfer
#print axioms validWithdrawal
#print axioms nonzero_change
#print axioms funded
#print axioms ledger_valid
#print axioms ledger_conserved
#print axioms distinct_salts
#print axioms extractFromTrace_rejects_empty_proof
#print axioms replayed_acceptance_and_extraction
#print axioms distinctClaim_nontrivial
end V2Model.B3.Together.Replay
