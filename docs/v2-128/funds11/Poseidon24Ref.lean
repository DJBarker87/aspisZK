import AspisV2Pool.Funs
import SelectorsRefine
import P6.Poseidon
import P7.Validation
import funds.MerkleForest24
import funds.UtxoConservation24
import model.SpendRelation
import funds11.EmptyRoots24

/-!
# Byte-Level Width-24 Poseidon2 Refinement for `V2-PIN-5` Pool (`AspisV2Pool` `5b6689ea`)

Reuses the symbolic round-indexed Poseidon2-24 refinement (`full_round_24_pool_spec`,
`internal_round_24_pool_spec`, `permute24_pool_spec` via `aeneas_loop_spec` — zero unrolled
evaluation and zero `rfl`/`decide` on 30-round terms) on pinned `V2-PIN-5` `AspisV2Pool/Funs.lean`
(`5b6689ea`), proves exact equivalence with `V2.ZK.P15.blockState`, `V2Model.modelPoseidon24Ops`,
and `V2Model.v2FaerieSaltSpec.depositSalt`, and establishes:

1. `merkle_node_compress_24_pool_spec` (unconditional `DigestM31Match` to `modelPoseidon24Ops.nodeCompress`).
2. `pair_leaf_compress_24_pool_spec` (Option B3, unconditional `DigestM31Match` to
   `pairLeafCompress24 modelPoseidon24Ops` for both `secondOccupied = false` and `true`).
3. `derive_deposit_salt_24_pool_spec` (`DigestM31Match` to `v2FaerieSaltSpec.depositSalt`).
4. `note_commitment_24_pool_spec` (canonical `DigestM31Match` to `modelPoseidon24Ops.noteCommitment`).
5. `pair_forest_global_root_24_pool_spec` (unconditional `DigestM31Match` to
   `forestSuperRoot modelPoseidon24Ops.nodeCompress`).
6. `append_one_24_pool_preserves_invariant` and `verifier_afterstate_preserves_invariant`
   (against `modelPoseidon24Ops.nodeCompress` via `EmptyRoots24.pair_empty_roots_24_eq_emptyNode`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Funds11.Poseidon24Ref

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2Model
open V2.Funds11.EmptyRoots24

/-- Convert a pinned 10-limb `M31` array (`Array aspis_core.field.M31 10#usize`) to a mathematical
`Digest24 := Fin 10 → ZMod P24`. -/
def digest24OfArray (a : Array aspis_core.field.M31 10#usize) : Digest24 :=
  fun i => ((a.val[i.val]'(by have h := a.property; change a.val.length = 10 at h; omega)).val : M24)

theorem digest24OfArray_zero :
    digest24OfArray (Array.repeat 10#usize aspis_core.field.M31.ZERO) = zeroDigest24 := by
  funext i
  unfold digest24OfArray zeroDigest24 aspis_core.field.M31.ZERO
  fin_cases i <;> rfl
/-! ## 1. Mathematical Width-24 Plonky3 Poseidon2 Over `M24 := ZMod (2^31 - 1)` -/

/-- Exact 24-lane state over `M24 := ZMod (2^31 - 1)`. -/
abbrev State24 := Fin 24 → M24

/-- External linear layer in six groups of four lanes, matching `P6/Poseidon.lean` (`external`)
and `AspisV2Pool.pair_forest_w24.external_linear_24_pool`. -/
def extLinear24 (z : State24) : State24 :=
  let mixed : Fin 24 → M24 := fun i =>
    let j := 4 * (i.val / 4)
    let a := z ⟨j, by omega⟩
    let b := z ⟨j + 1, by omega⟩
    let c := z ⟨j + 2, by omega⟩
    let d := z ⟨j + 3, by omega⟩
    match i.val % 4 with
    | 0 => 2 * a + 3 * b + c + d
    | 1 => a + 2 * b + 3 * c + d
    | 2 => a + b + 2 * c + 3 * d
    | _ => 3 * a + b + c + 2 * d
  fun i => mixed i + ∑ g : Fin 6, mixed ⟨4 * g.val + i.val % 4, by omega⟩

/-- Internal linear layer matching `P6/Poseidon.lean` (`partialRound`) and
`AspisV2Pool.pair_forest_w24.internal_linear_24_pool`. -/
def intLinear24 (z : State24) : State24 :=
  let s : M24 := ∑ j : Fin 24, z j
  fun i => if i.val = 0 then s - 2 * z ⟨0, by decide⟩ else s + (2 : M24) ^ (i.val - 1) * z i

/-- Round constants from `P6/Parameters.lean` cast into `M24`. -/
def extRc24 (r : Nat) (i : Fin 24) : M24 :=
  (((V2.Sound.IOP.Payment.fullConstants[r]?.getD [])[i.val]?.getD 0 : Nat) : M24)

def intRc24 (r : Nat) : M24 :=
  ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : M24)

def fullRound24 (rc : Fin 24 → M24) (z : State24) : State24 :=
  extLinear24 (fun i => (z i + rc i) ^ 5)

def internalRound24 (rc : M24) (z : State24) : State24 :=
  intLinear24 (fun i => if i.val = 0 then (z i + rc) ^ 5 else z i)

def applyFullRounds24 (start : Nat) : Nat → State24 → State24
  | 0, z => z
  | n + 1, z => applyFullRounds24 (start + 1) n (fullRound24 (extRc24 start) z)

def applyInternalRounds24 (start : Nat) : Nat → State24 → State24
  | 0, z => z
  | n + 1, z => applyInternalRounds24 (start + 1) n (internalRound24 (intRc24 start) z)

/-- Full 30-round (`R_F = 8`, `R_P = 22`) Plonky3 width-24 Poseidon2 permutation over `M24`. -/
def permute24 (z : State24) : State24 :=
  let z0 := extLinear24 z
  let z1 := applyFullRounds24 0 4 z0
  let z2 := applyInternalRounds24 0 22 z1
  applyFullRounds24 4 4 z2

def digestOfState24 (z : State24) : Digest24 :=
  fun i => z ⟨i.val, by omega⟩


/-! ## 1b. Exact Algebraic Equivalence Between `permute24` and `V2.ZK.P15.blockState` / `modelPoseidon24Ops` -/

private theorem externalM_eq_extLinear24 (z : V2.ZK.P15.StateM) (i : Fin 24) :
    V2.ZK.P15.externalM z i.val = extLinear24 (fun j : Fin 24 => z j.val) i := by
  unfold V2.ZK.P15.externalM extLinear24
  rfl

private theorem fullM_eq_fullRound24 (r : Nat) (z : V2.ZK.P15.StateM) (i : Fin 24) :
    V2.ZK.P15.fullM r z i.val = fullRound24 (extRc24 r) (fun j : Fin 24 => z j.val) i := by
  unfold V2.ZK.P15.fullM fullRound24 extRc24
  exact externalM_eq_extLinear24 _ i

private theorem partialRoundM_eq_internalRound24 (r : Nat) (z : V2.ZK.P15.StateM) (i : Fin 24) :
    V2.ZK.P15.partialRoundM r z (z 0) i.val =
      internalRound24 (intRc24 r) (fun j : Fin 24 => z j.val) i := by
  unfold V2.ZK.P15.partialRoundM internalRound24 intLinear24 intRc24
  dsimp only
  have hY : ∀ j : Fin 24,
      (if j.val = 0 then (z 0 + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.M)) ^ 5
       else z j.val) =
      (if j.val = 0 then (z j.val + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.M)) ^ 5
       else z j.val) := by
    intro j
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj]
  have hSum : (∑ j : Fin 24,
        if j.val = 0 then (z 0 + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.M)) ^ 5
        else z j.val) =
      ∑ j : Fin 24,
        if j.val = 0 then (z j.val + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.M)) ^ 5
        else z j.val :=
    Finset.sum_congr rfl fun j _ => hY j
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact congrArg (· - 2 * (z 0 + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.M)) ^ 5) hSum
  · simp only [hi, ↓reduceIte]
    exact congrArg (· + (2 : V2.Sound.M) ^ (i.val - 1) * z i.val) hSum

private theorem applyFullRounds24_2 (r : Nat) (z : State24) :
    applyFullRounds24 r 2 z = fullRound24 (extRc24 (r + 1)) (fullRound24 (extRc24 r) z) := rfl

private theorem applyFullRounds24_4 (r : Nat) (z : State24) :
    applyFullRounds24 r 4 z =
      fullRound24 (extRc24 (r + 3)) (fullRound24 (extRc24 (r + 2))
        (fullRound24 (extRc24 (r + 1)) (fullRound24 (extRc24 r) z))) := rfl

private theorem applyInternalRounds24_2 (r : Nat) (z : State24) :
    applyInternalRounds24 r 2 z =
      internalRound24 (intRc24 (r + 1)) (internalRound24 (intRc24 r) z) := rfl

private theorem applyInternalRounds24_4 (r : Nat) (z : State24) :
    applyInternalRounds24 r 4 z =
      internalRound24 (intRc24 (r + 3)) (internalRound24 (intRc24 (r + 2))
        (internalRound24 (intRc24 (r + 1)) (internalRound24 (intRc24 r) z))) := rfl

private theorem applyInternalRounds24_add (start a b : Nat) (z : State24) :
    applyInternalRounds24 start (a + b) z =
      applyInternalRounds24 (start + a) b (applyInternalRounds24 start a z) := by
  induction a generalizing start z with
  | zero => simp [applyInternalRounds24]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [applyInternalRounds24]
    rw [ih (start + 1) (internalRound24 (intRc24 start) z)]
    rw [show start + 1 + a = start + (a + 1) by omega]

private def toState24 (s : V2.ZK.P15.StateM) : State24 := fun i => s i.val

/-- Symbolic equivalence between `V2.ZK.P15.blockState init abs 11` and `permute24`:
holds for EVERY `init, abs : StateM` without unfolding any round arithmetic. -/
theorem blockState_eq_permute24 (init abs : V2.ZK.P15.StateM) :
    (fun i : Fin 24 => V2.ZK.P15.blockState init abs 11 i.val) =
      permute24 (fun i : Fin 24 => if i.val < 14 then init i.val + abs i.val else init i.val) := by
  let s0 : State24 := fun i => if i.val < 14 then init i.val + abs i.val else init i.val
  have hExt : ∀ s : V2.ZK.P15.StateM, toState24 (V2.ZK.P15.externalM s) = extLinear24 (toState24 s) :=
    fun s => funext fun i => externalM_eq_extLinear24 s i
  have hFull : ∀ (r : Nat) (s : V2.ZK.P15.StateM),
      toState24 (V2.ZK.P15.fullM r s) = fullRound24 (extRc24 r) (toState24 s) :=
    fun r s => funext fun i => fullM_eq_fullRound24 r s i
  have hStep : ∀ (r : Nat) (s : V2.ZK.P15.StateM),
      toState24 (V2.ZK.P15.partialRoundM r s (s 0)) = internalRound24 (intRc24 r) (toState24 s) :=
    fun r s => funext fun i => partialRoundM_eq_internalRound24 r s i
  have hQuad : ∀ (r0 : Nat) (s : V2.ZK.P15.StateM),
      toState24 (V2.ZK.P15.quadNext r0 s) = applyInternalRounds24 r0 4 (toState24 s) := by
    intro r0 s
    rw [applyInternalRounds24_4]
    unfold V2.ZK.P15.quadNext
    dsimp only
    rw [hStep (r0 + 3), hStep (r0 + 2), hStep (r0 + 1), hStep r0]
  have hPair : ∀ (r0 : Nat) (s : V2.ZK.P15.StateM),
      toState24 (V2.ZK.P15.pairNext r0 s) = applyInternalRounds24 r0 2 (toState24 s) := by
    intro r0 s
    rw [applyInternalRounds24_2]
    unfold V2.ZK.P15.pairNext
    dsimp only
    rw [hStep (r0 + 1), hStep r0]
  have hb1 : V2.ZK.P15.blockState init abs 1 =
      V2.ZK.P15.fullM 1 (V2.ZK.P15.fullM 0 (V2.ZK.P15.externalM fun k => if k < 14 then init k + abs k else init k)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb2 : V2.ZK.P15.blockState init abs 2 =
      V2.ZK.P15.fullM 3 (V2.ZK.P15.fullM 2 (V2.ZK.P15.blockState init abs 1)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb3 : V2.ZK.P15.blockState init abs 3 = V2.ZK.P15.quadNext 0 (V2.ZK.P15.blockState init abs 2) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb4 : V2.ZK.P15.blockState init abs 4 = V2.ZK.P15.quadNext 4 (V2.ZK.P15.blockState init abs 3) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb5 : V2.ZK.P15.blockState init abs 5 = V2.ZK.P15.quadNext 8 (V2.ZK.P15.blockState init abs 4) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb6 : V2.ZK.P15.blockState init abs 6 = V2.ZK.P15.quadNext 12 (V2.ZK.P15.blockState init abs 5) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb7 : V2.ZK.P15.blockState init abs 7 = V2.ZK.P15.pairNext 16 (V2.ZK.P15.blockState init abs 6) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb8 : V2.ZK.P15.blockState init abs 8 = V2.ZK.P15.pairNext 18 (V2.ZK.P15.blockState init abs 7) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb9 : V2.ZK.P15.blockState init abs 9 = V2.ZK.P15.pairNext 20 (V2.ZK.P15.blockState init abs 8) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb10 : V2.ZK.P15.blockState init abs 10 =
      V2.ZK.P15.fullM 5 (V2.ZK.P15.fullM 4 (V2.ZK.P15.blockState init abs 9)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have hb11 : V2.ZK.P15.blockState init abs 11 =
      V2.ZK.P15.fullM 7 (V2.ZK.P15.fullM 6 (V2.ZK.P15.blockState init abs 10)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
  have h1 : toState24 (V2.ZK.P15.blockState init abs 1) =
      fullRound24 (extRc24 1) (fullRound24 (extRc24 0) (extLinear24 s0)) := by
    rw [hb1, hFull, hFull, hExt]; rfl
  have h2 : toState24 (V2.ZK.P15.blockState init abs 2) =
      applyFullRounds24 0 4 (extLinear24 s0) := by
    rw [hb2, hFull, hFull, h1, applyFullRounds24_4]
  have h3 : toState24 (V2.ZK.P15.blockState init abs 3) =
      applyInternalRounds24 0 4 (applyFullRounds24 0 4 (extLinear24 s0)) := by
    rw [hb3, hQuad, h2]
  have h4 : toState24 (V2.ZK.P15.blockState init abs 4) =
      applyInternalRounds24 0 8 (applyFullRounds24 0 4 (extLinear24 s0)) := by
    rw [hb4, hQuad, h3, ← applyInternalRounds24_add 0 4 4]
  have h5 : toState24 (V2.ZK.P15.blockState init abs 5) =
      applyInternalRounds24 0 12 (applyFullRounds24 0 4 (extLinear24 s0)) := by
    rw [hb5, hQuad, h4, ← applyInternalRounds24_add 0 8 4]
  have h6 : toState24 (V2.ZK.P15.blockState init abs 6) =
      applyInternalRounds24 0 16 (applyFullRounds24 0 4 (extLinear24 s0)) := by
    rw [hb6, hQuad, h5, ← applyInternalRounds24_add 0 12 4]
  have h7 : toState24 (V2.ZK.P15.blockState init abs 7) =
      applyInternalRounds24 0 18 (applyFullRounds24 0 4 (extLinear24 s0)) := by
    rw [hb7, hPair, h6, ← applyInternalRounds24_add 0 16 2]
  have h8 : toState24 (V2.ZK.P15.blockState init abs 8) =
      applyInternalRounds24 0 20 (applyFullRounds24 0 4 (extLinear24 s0)) := by
    rw [hb8, hPair, h7, ← applyInternalRounds24_add 0 18 2]
  have h9 : toState24 (V2.ZK.P15.blockState init abs 9) =
      applyInternalRounds24 0 22 (applyFullRounds24 0 4 (extLinear24 s0)) := by
    rw [hb9, hPair, h8, ← applyInternalRounds24_add 0 20 2]
  have h10 : toState24 (V2.ZK.P15.blockState init abs 10) =
      fullRound24 (extRc24 5) (fullRound24 (extRc24 4) (toState24 (V2.ZK.P15.blockState init abs 9))) := by
    rw [hb10, hFull, hFull]
  change toState24 (V2.ZK.P15.blockState init abs 11) = permute24 s0
  rw [hb11, hFull, hFull, h10, h9]
  unfold permute24
  rw [applyFullRounds24_4 4]

theorem modelNodeCompress_eq_permute24 (left right : Digest24) :
    modelPoseidon24Ops.nodeCompress left right =
      digestOfState24 (permute24 fun i : Fin 24 =>
        if h : i.val < 10 then left ⟨i.val, h⟩
        else if h2 : i.val < 20 then right ⟨i.val - 10, by omega⟩
        else if i.val = 23 then (0x41531005 : M24)
        else 0) := by
  funext i
  unfold modelPoseidon24Ops digestOfState24
  dsimp only
  have h : V2.ZK.P15.blockState
      (fun k =>
        if hk : k < 10 then left ⟨k, hk⟩
        else if hk2 : k < 20 then right ⟨k - 10, by omega⟩
        else if k = 23 then (0x41531005 : V2.Sound.M)
        else 0)
      (fun _ => 0) 11 i.val =
      permute24 (fun j : Fin 24 =>
        if j.val < 14 then
          (if hk : j.val < 10 then left ⟨j.val, hk⟩
           else if hk2 : j.val < 20 then right ⟨j.val - 10, by omega⟩
           else if j.val = 23 then (0x41531005 : M24)
           else 0) + 0
        else
          (if hk : j.val < 10 then left ⟨j.val, hk⟩
           else if hk2 : j.val < 20 then right ⟨j.val - 10, by omega⟩
           else if j.val = 23 then (0x41531005 : M24)
           else 0)) ⟨i.val, by omega⟩ :=
    congrFun (blockState_eq_permute24 _ _) ⟨i.val, by omega⟩
  refine h.trans ?_
  apply congrFun (congrArg permute24 ?_) ⟨i.val, by omega⟩
  funext j
  by_cases h14 : j.val < 14 <;> simp [h14]

theorem modelPairLeafCompress_eq_permute24 (first second : Digest24) (occ : Bool) :
    pairLeafCompress24 modelPoseidon24Ops first second occ =
      digestOfState24 (permute24 fun i : Fin 24 =>
        if h : i.val < 10 then first ⟨i.val, h⟩
        else if h2 : i.val < 20 then second ⟨i.val - 10, by omega⟩
        else if i.val = 22 then (if occ then (1 : M24) else 0)
        else if i.val = 23 then (0x41531006 : M24)
        else 0) := by
  funext i
  unfold pairLeafCompress24 modelPoseidon24Ops digestOfState24
  dsimp only
  have h : V2.ZK.P15.blockState
      (fun k =>
        if hk : k < 10 then first ⟨k, hk⟩
        else if hk2 : k < 20 then second ⟨k - 10, by omega⟩
        else if k = 22 then (if occ then (1 : V2.Sound.M) else 0)
        else if k = 23 then (0x41531006 : V2.Sound.M)
        else 0)
      (fun _ => 0) 11 i.val =
      permute24 (fun j : Fin 24 =>
        if j.val < 14 then
          (if hk : j.val < 10 then first ⟨j.val, hk⟩
           else if hk2 : j.val < 20 then second ⟨j.val - 10, by omega⟩
           else if j.val = 22 then (if occ then (1 : M24) else 0)
           else if j.val = 23 then (0x41531006 : M24)
           else 0) + 0
        else
          (if hk : j.val < 10 then first ⟨j.val, hk⟩
           else if hk2 : j.val < 20 then second ⟨j.val - 10, by omega⟩
           else if j.val = 22 then (if occ then (1 : M24) else 0)
           else if j.val = 23 then (0x41531006 : M24)
           else 0)) ⟨i.val, by omega⟩ :=
    congrFun (blockState_eq_permute24 _ _) ⟨i.val, by omega⟩
  refine h.trans ?_
  apply congrFun (congrArg permute24 ?_) ⟨i.val, by omega⟩
  funext j
  by_cases h14 : j.val < 14 <;> simp [h14]

theorem modelDepositSalt_eq_permute24 (lane pairIdx : Nat) :
    v2FaerieSaltSpec.depositSalt lane pairIdx =
      digestOfState24 (permute24 fun i : Fin 24 =>
        if i.val = 15 then (2 : M24)
        else if i.val = 14 then (0x41530006 : M24)
        else if i.val = 1 then (pairIdx : M24)
        else if i.val = 0 then (lane : M24)
        else 0) := by
  funext i
  unfold v2FaerieSaltSpec digestOfState24
  dsimp only
  have h : V2.ZK.P15.blockState
      (fun k => if k = 14 then (0x41530006 : V2.Sound.M) else if k = 15 then (2 : V2.Sound.M) else 0)
      (fun k => if k = 0 then (lane : V2.Sound.M) else if k = 1 then (pairIdx : V2.Sound.M) else 0)
      11 i.val =
      permute24 (fun j : Fin 24 =>
        if j.val < 14 then
          (if j.val = 14 then (0x41530006 : M24) else if j.val = 15 then (2 : M24) else 0) +
            (if j.val = 0 then (lane : M24) else if j.val = 1 then (pairIdx : M24) else 0)
        else
          (if j.val = 14 then (0x41530006 : M24) else if j.val = 15 then (2 : M24) else 0)) ⟨i.val, by omega⟩ :=
    congrFun (blockState_eq_permute24 _ _) ⟨i.val, by omega⟩
  refine h.trans ?_
  apply congrFun (congrArg permute24 ?_) ⟨i.val, by omega⟩
  funext j
  by_cases h15 : j.val = 15
  · simp [h15]
  · by_cases h14 : j.val = 14
    · simp [h14]
    · by_cases h1 : j.val = 1
      · simp [h1]
      · by_cases h0 : j.val = 0
        · simp [h0]
        · by_cases hlt : j.val < 14 <;> simp [h15, h14, h1, h0, hlt]

theorem modelNoteCommitment_eq_permute24 (owner : Digest24) (val assetId : M24) (salt : Digest24) :
    modelPoseidon24Ops.noteCommitment owner val assetId salt =
      let b1 : State24 := fun i =>
        if h : i.val < 10 then owner ⟨i.val, h⟩
        else if h2 : i.val < 14 then salt ⟨i.val - 10, by omega⟩
        else if i.val = 14 then (0x41530003 : M24)
        else if i.val = 15 then (22 : M24)
        else 0
      let mid := permute24 b1
      let b2 : State24 := fun i =>
        if h : i.val < 6 then mid i + salt ⟨i.val + 4, by omega⟩
        else if i.val = 6 then mid i + val
        else if i.val = 7 then mid i + assetId
        else mid i
      digestOfState24 (permute24 b2) := by
  funext i
  unfold modelPoseidon24Ops digestOfState24
  dsimp only
  let init1 : V2.ZK.P15.StateM := fun k => if k = 14 then (0x41530003 : V2.Sound.M) else if k = 15 then (22 : V2.Sound.M) else 0
  let abs1 : V2.ZK.P15.StateM := fun k => if hk : k < 10 then owner ⟨k, hk⟩ else if hk2 : k < 14 then salt ⟨k - 10, by omega⟩ else 0
  let midM : V2.ZK.P15.StateM := V2.ZK.P15.blockState init1 abs1 11
  let abs2 : V2.ZK.P15.StateM := fun k => if hk : k < 6 then salt ⟨k + 4, by omega⟩ else if k = 6 then val else if k = 7 then assetId else 0
  have hMid : (fun j : Fin 24 => (midM j.val : M24)) =
      permute24 (fun j : Fin 24 =>
        if h : j.val < 10 then owner ⟨j.val, h⟩
        else if h2 : j.val < 14 then salt ⟨j.val - 10, by omega⟩
        else if j.val = 14 then (0x41530003 : M24)
        else if j.val = 15 then (22 : M24)
        else 0) := by
    refine (blockState_eq_permute24 init1 abs1).trans ?_
    apply congrArg permute24; funext j
    by_cases h10 : j.val < 10
    · have h14 : j.val < 14 := by omega
      have hn14 : j.val ≠ 14 := by omega
      have hn15 : j.val ≠ 15 := by omega
      simp only [init1, abs1, h10, h14, hn14, hn15, ↓reduceIte, ↓reduceDIte]
      change (0 : M24) + owner ⟨j.val, h10⟩ = owner ⟨j.val, h10⟩
      rw [zero_add]
    · by_cases h14 : j.val < 14
      · have hn14 : j.val ≠ 14 := by omega
        have hn15 : j.val ≠ 15 := by omega
        simp only [init1, abs1, h10, h14, hn14, hn15, ↓reduceIte, ↓reduceDIte]
        change (0 : M24) + salt ⟨j.val - 10, by omega⟩ = salt ⟨j.val - 10, by omega⟩
        rw [zero_add]
      · simp only [init1, h10, h14, ↓reduceIte, ↓reduceDIte]
        rfl
  have h2 : V2.ZK.P15.blockState midM abs2 11 i.val =
      permute24 (fun j : Fin 24 =>
        if j.val < 14 then (midM j.val : M24) + (abs2 j.val : M24) else (midM j.val : M24)) ⟨i.val, by omega⟩ :=
    congrFun (blockState_eq_permute24 midM abs2) ⟨i.val, by omega⟩
  refine h2.trans ?_
  apply congrFun (congrArg permute24 ?_) ⟨i.val, by omega⟩
  funext j
  have hmj : (midM j.val : M24) = (permute24 fun k : Fin 24 =>
      if h : k.val < 10 then owner ⟨k.val, h⟩
      else if h2 : k.val < 14 then salt ⟨k.val - 10, by omega⟩
      else if k.val = 14 then (0x41530003 : M24)
      else if k.val = 15 then (22 : M24)
      else 0) j := congrFun hMid j
  rw [hmj]
  by_cases h6 : j.val < 6
  · have h14 : j.val < 14 := by omega
    simp only [abs2, h6, h14, ↓reduceIte, ↓reduceDIte]
    rfl
  · by_cases he6 : j.val = 6
    · simp only [abs2, he6, show 6 < 14 by decide, show ¬ (6 < 6) by decide, ↓reduceIte, ↓reduceDIte]
      rfl
    · by_cases he7 : j.val = 7
      · simp only [abs2, he7, show 7 < 14 by decide, show ¬ (7 < 6) by decide,
          show ¬ (7 = 6) by decide, ↓reduceIte, ↓reduceDIte]
        rfl
      · by_cases h14 : j.val < 14
        · simp only [abs2, h6, he6, he7, h14, ↓reduceIte, ↓reduceDIte]
          change _ + (0 : M24) = _
          rw [add_zero]
        · simp only [h6, he6, he7, h14, ↓reduceIte, ↓reduceDIte]
/-! ## 2. Exact `M31` Arithmetic Refinement Lemmas Over Pinned `AspisV2Pool` -/

/-- Canonicality predicate: a `U32` `M31` limb lies strictly below `P24 = 2^31 - 1`. -/
def IsCanonicalM31 (x : aspis_core.field.M31) : Prop := x.val < P24

/-- Every limb of a 24-element array is canonical (`< P24`). -/
def StateCanonical (st : Array aspis_core.field.M31 24#usize) : Prop :=
  ∀ i : Fin 24,
    (st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega)).val < P24

/-- Every limb of a 10-element digest array is canonical (`< P24`). -/
def DigestCanonical (d : Array aspis_core.field.M31 10#usize) : Prop :=
  ∀ i : Fin 10,
    (d.val[i.val]'(by have h := d.property; change d.val.length = 10 at h; omega)).val < P24

/-- Project a 24-element `AspisV2Pool` M31 array to `State24`. -/
def state24OfArray (st : Array aspis_core.field.M31 24#usize) : State24 :=
  fun i => ((st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega)).val : M24)

theorem m31_P_val : aspis_core.field.P.val = P24 := by
  unfold aspis_core.field.P P24
  rfl

private theorem two_pow_31_cast_m24 : ((2 ^ 31 : Nat) : M24) = 1 := by
  have h : (2 ^ 31 : Nat) = P24 + 1 := by unfold P24; rfl
  rw [h, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private theorem p24_cast_zero : (P24 : M24) = 0 := by
  change ((V2.Sound.p : Nat) : ZMod V2.Sound.p) = 0
  exact ZMod.natCast_self _

private theorem reduce_step_cast (n : Nat) :
    ((n % 2 ^ 31 + n / 2 ^ 31 : Nat) : M24) = (n : M24) := by
  have hDiv := Nat.div_add_mod n (2 ^ 31)
  have h1 : (n : M24) = ((2 ^ 31 * (n / 2 ^ 31) + n % 2 ^ 31 : Nat) : M24) := by
    rw [hDiv]
  rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_mul, two_pow_31_cast_m24, one_mul, add_comm]

private theorem u32_size_eq : UScalar.size .U32 = 2 ^ 32 := by
  simp [UScalar.size_def, UScalarTy.U32_numBits_eq]

private theorem u64_size_eq : UScalar.size .U64 = 2 ^ 64 := by
  simp [UScalar.size_def, UScalarTy.U64_numBits_eq]

private theorem u64_and_P_val (x : U64) :
    (x &&& (UScalar.cast .U64 aspis_core.field.P)).val = x.val % 2 ^ 31 := by
  have hP : (UScalar.cast .U64 aspis_core.field.P).val = 2 ^ 31 - 1 := by
    unfold aspis_core.field.P; decide
  have hAnd : (x &&& (UScalar.cast .U64 aspis_core.field.P)).val =
      x.val &&& (UScalar.cast .U64 aspis_core.field.P).val :=
    BitVec.toNat_and x.bv (UScalar.cast .U64 aspis_core.field.P).bv
  rw [hAnd, hP]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 31

private theorem u64_shr_31_val (x : U64) :
    (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := by
  simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
  change (x.bv >>> (31 % 64)).toNat = x.bv.toNat / 2 ^ 31
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Exact specification of `aspis_core.field.reduce_u64` for all `x.val < 2^62`:
returns a canonical `M31` (`< P24`) whose cast to `M24` equals `(x.val : M24)`. -/
theorem reduce_u64_spec (x : U64) (hx : x.val < 2 ^ 62) :
    ∃ y : U32,
      aspis_core.field.reduce_u64 x = .ok y ∧
      y.val < P24 ∧
      (y.val : M24) = (x.val : M24) := by
  unfold aspis_core.field.reduce_u64
  simp only [lift, bind_ok]
  set x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P) (U64.wrapping_shr x 31#u32)
  have hx1 : x1.val = x.val % 2 ^ 31 + x.val / 2 ^ 31 := by
    rw [U64.wrapping_add_val_eq, u64_and_P_val, u64_shr_31_val, u64_size_eq]
    have hMod : x.val % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have hDiv : x.val / 2 ^ 31 < 2 ^ 31 := Nat.div_lt_of_lt_mul hx
    exact Nat.mod_eq_of_lt (by omega)
  have hx1Lt : x1.val < 2 ^ 32 := by
    have hMod : x.val % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have hDiv : x.val / 2 ^ 31 < 2 ^ 31 := Nat.div_lt_of_lt_mul hx
    omega
  set x2 := U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P) (U64.wrapping_shr x1 31#u32)
  have hx2 : x2.val = x1.val % 2 ^ 31 + x1.val / 2 ^ 31 := by
    rw [U64.wrapping_add_val_eq, u64_and_P_val, u64_shr_31_val, u64_size_eq]
    have hMod : x1.val % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have hDiv : x1.val / 2 ^ 31 < 2 := Nat.div_lt_of_lt_mul (by omega)
    exact Nat.mod_eq_of_lt (by omega)
  have hx2Lt : x2.val < 2 * P24 := by
    have hMod : x1.val % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    have hDiv : x1.val / 2 ^ 31 < 2 := Nat.div_lt_of_lt_mul (by omega)
    unfold P24; omega
  set x3 : U32 := UScalar.cast .U32 x2
  have hx3 : x3.val = x2.val := by
    change (BitVec.setWidth 32 x2.bv).toNat = x2.bv.toNat
    rw [BitVec.toNat_setWidth]
    have hx2bv : x2.bv.toNat = x2.val := rfl
    rw [hx2bv]
    exact Nat.mod_eq_of_lt (by unfold P24 at hx2Lt; omega)
  have hx2Cast : (x2.val : M24) = (x.val : M24) := by
    rw [hx2, reduce_step_cast, hx1, reduce_step_cast]
  by_cases hGe : x3 ≥ aspis_core.field.P
  · simp only [hGe, ↓reduceIte]
    have hGeNat : P24 ≤ x3.val := by
      have h1 : aspis_core.field.P.val ≤ x3.val := (UScalar.le_equiv _ _).mp hGe
      rwa [m31_P_val] at h1
    have hSub : (U32.wrapping_sub x3 aspis_core.field.P).val = x3.val - P24 := by
      rw [U32.wrapping_sub_val_eq, m31_P_val, u32_size_eq]
      rw [show x3.val + (2 ^ 32 - P24) = (x3.val - P24) + 2 ^ 32 by unfold P24 at hx2Lt hGeNat ⊢; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold P24 at hx2Lt hGeNat ⊢; omega)]
    refine ⟨U32.wrapping_sub x3 aspis_core.field.P, rfl, by omega, ?_⟩
    rw [hSub, ← hx2Cast, ← hx3]
    have hEq : x3.val = (x3.val - P24) + P24 := by omega
    conv => rhs; rw [hEq]
    rw [Nat.cast_add, p24_cast_zero, add_zero]
  · simp only [hGe, ↓reduceIte]
    have hLt : x3.val < P24 := by
      have hNot : ¬ (aspis_core.field.P.val ≤ x3.val) := fun h => hGe ((UScalar.le_equiv _ _).mpr h)
      rw [m31_P_val] at hNot
      omega
    exact ⟨x3, rfl, hLt, by rw [hx3, hx2Cast]⟩

theorem reduce_u62_spec (x : U64) (hx : x.val < 2 ^ 62) :
    ∃ y : aspis_core.field.M31,
      aspis_core.field.M31.reduce_u62 x = .ok y ∧
      y.val < P24 ∧
      (y.val : M24) = (x.val : M24) := by
  obtain ⟨y, hy, hCan, hCast⟩ := reduce_u64_spec x hx
  refine ⟨y, ?_, hCan, hCast⟩
  unfold aspis_core.field.M31.reduce_u62
  rw [hy, bind_ok]

theorem m31_add_spec {a b : aspis_core.field.M31} (ha : a.val < P24) (hb : b.val < P24) :
    ∃ c : aspis_core.field.M31,
      aspis_core.field.M31.add a b = .ok c ∧
      c.val < P24 ∧
      (c.val : M24) = (a.val : M24) + (b.val : M24) := by
  unfold aspis_core.field.M31.add
  simp only [lift, bind_ok]
  set s := U32.wrapping_add a b
  have hs : s.val = a.val + b.val := by
    rw [U32.wrapping_add_val_eq, u32_size_eq]
    unfold P24 at ha hb; omega
  by_cases hGe : s ≥ aspis_core.field.P
  · simp only [hGe, ↓reduceIte]
    have hGeNat : P24 ≤ s.val := by
      have h1 : aspis_core.field.P.val ≤ s.val := (UScalar.le_equiv _ _).mp hGe
      rwa [m31_P_val] at h1
    have hSub : (U32.wrapping_sub s aspis_core.field.P).val = s.val - P24 := by
      rw [U32.wrapping_sub_val_eq, m31_P_val, u32_size_eq]
      rw [show s.val + (2 ^ 32 - P24) = (s.val - P24) + 2 ^ 32 by unfold P24 at ha hb hGeNat ⊢; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold P24 at ha hb hGeNat ⊢; omega)]
    refine ⟨U32.wrapping_sub s aspis_core.field.P, rfl, by omega, ?_⟩
    rw [hSub, ← Nat.cast_add]
    have hEq : a.val + b.val = (s.val - P24) + P24 := by omega
    rw [hEq, Nat.cast_add, p24_cast_zero, add_zero]
  · simp only [hGe, ↓reduceIte]
    have hLt : s.val < P24 := by
      have hNot : ¬ (aspis_core.field.P.val ≤ s.val) := fun h => hGe ((UScalar.le_equiv _ _).mpr h)
      rw [m31_P_val] at hNot
      omega
    exact ⟨s, rfl, hLt, by rw [hs, Nat.cast_add]⟩

/-- Counterexample demonstrating that `M31.add` on non-canonical `U32` inputs (`≥ P24`)
wraps modulo `2^32` and therefore does NOT match addition in `ZMod P24`:
`M31.add 10 (2^32 - 1) = 9`, whereas `(10 + (2^32 - 1) : M24) = 11 ≠ 9`. -/
theorem m31_add_noncanonical_counterexample :
    ∃ a b c : aspis_core.field.M31,
      aspis_core.field.M31.add a b = .ok c ∧
      (c.val : M24) ≠ (a.val : M24) + (b.val : M24) := by
  refine ⟨10#u32, 4294967295#u32, 9#u32, ?_, ?_⟩
  · unfold aspis_core.field.M31.add aspis_core.field.P
    simp only [lift, bind_ok]
    have hAdd : U32.wrapping_add 10#u32 4294967295#u32 = 9#u32 := by
      apply UScalar.eq_of_val_eq
      rw [U32.wrapping_add_val_eq, u32_size_eq]; decide
    rw [hAdd]
    have hLt : ¬ (9#u32 ≥ 2147483647#u32) := by decide
    simp only [hLt, ↓reduceIte]
  · decide

theorem m31_mul_spec {a b : aspis_core.field.M31} (ha : a.val < P24) (hb : b.val < P24) :
    ∃ c : aspis_core.field.M31,
      aspis_core.field.M31.mul a b = .ok c ∧
      c.val < P24 ∧
      (c.val : M24) = (a.val : M24) * (b.val : M24) := by
  unfold aspis_core.field.M31.mul
  simp only [lift, bind_ok]
  have ha64 : (UScalar.cast .U64 a).val = a.val := by
    change (BitVec.setWidth 64 a.bv).toNat = a.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans a.bv.isLt (by decide))
  have hb64 : (UScalar.cast .U64 b).val = b.val := by
    change (BitVec.setWidth 64 b.bv).toNat = b.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans b.bv.isLt (by decide))
  have hProd : (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
    rw [U64.wrapping_mul_val_eq, ha64, hb64, u64_size_eq]
    have hLt : a.val * b.val < 2 ^ 62 := by
      have h1 : a.val < 2 ^ 31 := by unfold P24 at ha; omega
      have h2 : b.val < 2 ^ 31 := by unfold P24 at hb; omega
      have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      omega
    exact Nat.mod_eq_of_lt (by omega)
  have hLt62 : (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val < 2 ^ 62 := by
    rw [hProd]
    have h1 : a.val < 2 ^ 31 := by unfold P24 at ha; omega
    have h2 : b.val < 2 ^ 31 := by unfold P24 at hb; omega
    have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    omega
  obtain ⟨c, hc, hCan, hCast⟩ := reduce_u64_spec _ hLt62
  rw [hc, bind_ok]
  refine ⟨c, rfl, hCan, ?_⟩
  rw [hCast, hProd, Nat.cast_mul]

theorem sbox5_pool_spec {x : aspis_core.field.M31} (hx : x.val < P24) :
    ∃ y : aspis_core.field.M31,
      pair_forest_w24.sbox5_pool x = .ok y ∧
      y.val < P24 ∧
      (y.val : M24) = (x.val : M24) ^ 5 := by
  unfold pair_forest_w24.sbox5_pool
  obtain ⟨x2, hx2, hx2Can, hx2Cast⟩ := m31_mul_spec hx hx
  rw [hx2, bind_ok]
  obtain ⟨x4, hx4, hx4Can, hx4Cast⟩ := m31_mul_spec hx2Can hx2Can
  rw [hx4, bind_ok]
  obtain ⟨x5, hx5, hx5Can, hx5Cast⟩ := m31_mul_spec hx4Can hx
  rw [hx5]
  refine ⟨x5, rfl, hx5Can, ?_⟩
  rw [hx5Cast, hx4Cast, hx2Cast]
  ring

/-! ## 3. Helper Lemmas for Pinned `Array` Indexing, Updating, and `loop` Unrolling -/

private theorem array_index_usize_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

private theorem array_from_val {α : Type} {n : Usize} (l : List α) (hl : l.length = n.val) :
    (Array.from l hl).val = l :=
  Array.from_val l hl

private theorem usize_max_ge_32 : 2 ^ 32 - 1 ≤ Usize.max := by
  have h : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq with
    | inl h32 => rw [h32]
    | inr h64 => rw [h64]; decide
  rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
  omega

private theorem ne_add_four_mul {k c m : Nat} (h : k % 4 ≠ c) (hc : c < 4) : k ≠ 4 * m + c := by
  omega

private theorem eq_mod_four_cases {k c : Nat} (hk : k < 24) (h : k % 4 = c) :
    k = c ∨ k = 4 + c ∨ k = 8 + c ∨ k = 12 + c ∨ k = 16 + c ∨ k = 20 + c := by
  omega

private theorem fin24_col (g : Fin 6) (c : Nat) (hc : c < 4) : 4 * g.val + c < 24 := by
  omega

private theorem bind_eq_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind_tc_ok, bind_tc_div]

private theorem array_update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n,
      Array.update a i x = .ok a' ∧
      a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, array_from_val _ _⟩

private theorem cast_u64_u32_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans x.bv.isLt (by decide))

private theorem u64_wadd_exact {a b : U64} (h : a.val + b.val < 2 ^ 64) :
    (U64.wrapping_add a b).val = a.val + b.val := by
  rw [U64.wrapping_add_val_eq, u64_size_eq]
  exact Nat.mod_eq_of_lt h

private theorem u64_wmul_exact {a b : U64} (h : a.val * b.val < 2 ^ 64) :
    (U64.wrapping_mul a b).val = a.val * b.val := by
  rw [U64.wrapping_mul_val_eq, u64_size_eq]
  exact Nat.mod_eq_of_lt h

private theorem u64_wsub_exact {a b : U64} (h : b.val ≤ a.val) :
    (U64.wrapping_sub a b).val = a.val - b.val := by
  rw [U64.wrapping_sub_val_eq, u64_size_eq]
  have ha : a.val < 2 ^ 64 := by
    have h1 := a.hBounds; rwa [UScalarTy.U64_numBits_eq] at h1
  rw [show a.val + (2 ^ 64 - b.val) = (a.val - b.val) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem u64_wshl_exact {a : U64} {sh : U32} (hsh : sh.val < 64)
    (h : a.val * 2 ^ sh.val < 2 ^ 64) :
    (U64.wrapping_shl a sh).val = a.val * 2 ^ sh.val := by
  simp only [U64.wrapping_shl, UScalar.wrapping_shl, UScalar.val, UScalarTy.U64_numBits_eq]
  change (a.bv <<< (sh.val % 64)).toNat = a.val * 2 ^ sh.val
  rw [Nat.mod_eq_of_lt hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

private theorem usize_size_ge_32 : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq with
  | inl h32 => rw [h32]
  | inr h64 => rw [h64]; decide

private theorem usize_wadd_exact {a b : Usize} (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have hB := usize_size_ge_32
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_wmul_exact {a b : Usize} (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  have hB := usize_size_ge_32
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_wsub_exact {a b : Usize} (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- General bounded induction lemma for Aeneas `loop` when the loop terminates in `n` steps. -/
theorem aeneas_loop_spec {α β : Type} (body : α → Result (ControlFlow α β))
    (P : Nat → α → Prop) (Q : β → Prop)
    (hStep : ∀ n x, P (n + 1) x → ∃ x', body x = .ok (.cont x') ∧ P n x')
    (hDone : ∀ x, P 0 x → ∃ y, body x = .ok (.done y) ∧ Q y) :
    ∀ n x, P n x → ∃ y, loop body x = .ok y ∧ Q y := by
  intro n
  induction n with
  | zero =>
    intro x hx
    obtain ⟨y, hBody, hQ⟩ := hDone x hx
    refine ⟨y, ?_, hQ⟩
    rw [loop.eq_1, hBody, bind_ok]
  | succ n ih =>
    intro x hx
    obtain ⟨x', hBody, hx'⟩ := hStep n x hx
    obtain ⟨y, hLoop, hQ⟩ := ih x' hx'
    refine ⟨y, ?_, hQ⟩
    rw [loop.eq_1, hBody, bind_ok]
    exact hLoop

/-! ## 4. External Linear Layer, Internal Linear Layer, Full Round, Internal Round, and `permute24_pool` -/

private def extMixed24 (z : State24) (i : Fin 24) : M24 :=
  let j := 4 * (i.val / 4)
  let a := z ⟨j, by omega⟩
  let b := z ⟨j + 1, by omega⟩
  let c := z ⟨j + 2, by omega⟩
  let d := z ⟨j + 3, by omega⟩
  match i.val % 4 with
  | 0 => 2 * a + 3 * b + c + d
  | 1 => a + 2 * b + 3 * c + d
  | 2 => a + b + 2 * c + 3 * d
  | _ => 3 * a + b + c + 2 * d

/-- `external_linear_24_pool_loop0` applies the 4x4 MDS block to each of the 6 groups of 4 lanes,
reducing EVERY lane to canonical `< P24` even if the input `st` had non-canonical `U32` entries! -/
theorem external_linear_24_pool_loop0_spec (st0 : Array aspis_core.field.M31 24#usize) :
    ∃ st1 : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.external_linear_24_pool_loop0 st0 0#usize = .ok st1 ∧
      StateCanonical st1 ∧
      (∀ i : Fin 24, state24OfArray st1 i = extMixed24 (state24OfArray st0) i) := by
  let P : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
    let st := p.1
    let g := p.2
    g.val + rem = 6 ∧
    (∀ i : Fin 24, i.val < 4 * g.val →
      (st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega)).val < P24 ∧
      state24OfArray st i = extMixed24 (state24OfArray st0) i) ∧
    (∀ i : Fin 24, 4 * g.val ≤ i.val →
      st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega) =
      st0.val[i.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega))
  have hLoop := aeneas_loop_spec
    (fun (st, g) => pair_forest_w24.external_linear_24_pool_loop0.body st g)
    P
    (fun st1 => StateCanonical st1 ∧ ∀ i : Fin 24, state24OfArray st1 i = extMixed24 (state24OfArray st0) i)
    ?_ ?_ 6 (st0, 0#usize)
    ⟨rfl, fun i hi => by change i.val < 4 * 0 at hi; omega, fun i _ => rfl⟩
  · exact hLoop
  · intro rem ⟨st, g⟩ ⟨hg, hDone, hRest⟩
    dsimp only at hg hDone hRest
    have hLt : g.val < 6 := by omega
    have hCond : g < 6#usize := hLt
    unfold pair_forest_w24.external_linear_24_pool_loop0.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    set s := Usize.wrapping_mul 4#usize g
    have hs : s.val = 4 * g.val := usize_wmul_exact (by change 4 * g.val < 2 ^ 32; omega)
    set s1 := Usize.wrapping_add s 1#usize
    set s2 := Usize.wrapping_add s 2#usize
    set s3 := Usize.wrapping_add s 3#usize
    have hs1 : s1.val = 4 * g.val + 1 := by
      have := usize_wadd_exact (a := s) (b := 1#usize) (by change s.val + 1 < 2 ^ 32; omega)
      change s1.val = s.val + 1 at this; omega
    have hs2 : s2.val = 4 * g.val + 2 := by
      have := usize_wadd_exact (a := s) (b := 2#usize) (by change s.val + 2 < 2 ^ 32; omega)
      change s2.val = s.val + 2 at this; omega
    have hs3 : s3.val = 4 * g.val + 3 := by
      have := usize_wadd_exact (a := s) (b := 3#usize) (by change s.val + 3 < 2 ^ 32; omega)
      change s3.val = s.val + 3 at this; omega
    rw [array_index_usize_ok st s (by change s.val < 24; omega), bind_ok]
    rw [array_index_usize_ok st s1 (by change s1.val < 24; omega), bind_ok]
    rw [array_index_usize_ok st s2 (by change s2.val < 24; omega), bind_ok]
    rw [array_index_usize_ok st s3 (by change s3.val < 24; omega), bind_ok]
    set m0 := st.val[s.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set m1 := st.val[s1.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set m2 := st.val[s2.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set m3 := st.val[s3.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    have hm0 : m0 = st0.val[4 * g.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨4 * g.val, by omega⟩ (by dsimp only; omega); simp only [m0, hs]; exact this
    have hm1 : m1 = st0.val[4 * g.val + 1]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨4 * g.val + 1, by omega⟩ (by dsimp only; omega); simp only [m1, hs1]; exact this
    have hm2 : m2 = st0.val[4 * g.val + 2]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨4 * g.val + 2, by omega⟩ (by dsimp only; omega); simp only [m2, hs2]; exact this
    have hm3 : m3 = st0.val[4 * g.val + 3]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨4 * g.val + 3, by omega⟩ (by dsimp only; omega); simp only [m3, hs3]; exact this
    have hB0 : m0.val < 2 ^ 32 := by have h := m0.hBounds; rwa [UScalarTy.U32_numBits_eq] at h
    have hB1 : m1.val < 2 ^ 32 := by have h := m1.hBounds; rwa [UScalarTy.U32_numBits_eq] at h
    have hB2 : m2.val < 2 ^ 32 := by have h := m2.hBounds; rwa [UScalarTy.U32_numBits_eq] at h
    have hB3 : m3.val < 2 ^ 32 := by have h := m3.hBounds; rwa [UScalarTy.U32_numBits_eq] at h
    have hc0 : (UScalar.cast .U64 m0).val = m0.val := cast_u64_u32_val m0
    have hc1 : (UScalar.cast .U64 m1).val = m1.val := cast_u64_u32_val m1
    have hc2 : (UScalar.cast .U64 m2).val = m2.val := cast_u64_u32_val m2
    have hc3 : (UScalar.cast .U64 m3).val = m3.val := cast_u64_u32_val m3
    have h2m0 : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m0)).val = 2 * m0.val := by
      have := u64_wmul_exact (a := 2#u64) (b := UScalar.cast .U64 m0) (by change 2 * _ < 2 ^ 64; omega)
      simpa [hc0] using this
    have h3m0 : (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m0)).val = 3 * m0.val := by
      have := u64_wmul_exact (a := 3#u64) (b := UScalar.cast .U64 m0) (by change 3 * _ < 2 ^ 64; omega)
      simpa [hc0] using this
    have h2m1 : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m1)).val = 2 * m1.val := by
      have := u64_wmul_exact (a := 2#u64) (b := UScalar.cast .U64 m1) (by change 2 * _ < 2 ^ 64; omega)
      simpa [hc1] using this
    have h3m1 : (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m1)).val = 3 * m1.val := by
      have := u64_wmul_exact (a := 3#u64) (b := UScalar.cast .U64 m1) (by change 3 * _ < 2 ^ 64; omega)
      simpa [hc1] using this
    have h2m2 : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m2)).val = 2 * m2.val := by
      have := u64_wmul_exact (a := 2#u64) (b := UScalar.cast .U64 m2) (by change 2 * _ < 2 ^ 64; omega)
      simpa [hc2] using this
    have h3m2 : (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m2)).val = 3 * m2.val := by
      have := u64_wmul_exact (a := 3#u64) (b := UScalar.cast .U64 m2) (by change 3 * _ < 2 ^ 64; omega)
      simpa [hc2] using this
    have h2m3 : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m3)).val = 2 * m3.val := by
      have := u64_wmul_exact (a := 2#u64) (b := UScalar.cast .U64 m3) (by change 2 * _ < 2 ^ 64; omega)
      simpa [hc3] using this
    have h3m3 : (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m3)).val = 3 * m3.val := by
      have := u64_wmul_exact (a := 3#u64) (b := UScalar.cast .U64 m3) (by change 3 * _ < 2 ^ 64; omega)
      simpa [hc3] using this
    have hv0 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m0))
        (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m1))) (UScalar.cast .U64 m2)) (UScalar.cast .U64 m3)).val =
        2 * m0.val + 3 * m1.val + m2.val + m3.val := by
      rw [u64_wadd_exact, u64_wadd_exact, u64_wadd_exact, h2m0, h3m1, hc2, hc3]
      · rw [h2m0, h3m1]; omega
      · rw [u64_wadd_exact (by rw [h2m0, h3m1]; omega), h2m0, h3m1, hc2]; omega
      · rw [u64_wadd_exact (by rw [u64_wadd_exact (by rw [h2m0, h3m1]; omega), h2m0, h3m1, hc2]; omega),
            u64_wadd_exact (by rw [h2m0, h3m1]; omega), h2m0, h3m1, hc2, hc3]; omega
    have hv1 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 m0)
        (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m1))) (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m2))) (UScalar.cast .U64 m3)).val =
        m0.val + 2 * m1.val + 3 * m2.val + m3.val := by
      rw [u64_wadd_exact, u64_wadd_exact, u64_wadd_exact, hc0, h2m1, h3m2, hc3]
      · rw [hc0, h2m1]; omega
      · rw [u64_wadd_exact (by rw [hc0, h2m1]; omega), hc0, h2m1, h3m2]; omega
      · rw [u64_wadd_exact (by rw [u64_wadd_exact (by rw [hc0, h2m1]; omega), hc0, h2m1, h3m2]; omega),
            u64_wadd_exact (by rw [hc0, h2m1]; omega), hc0, h2m1, h3m2, hc3]; omega
    have hv2 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 m0) (UScalar.cast .U64 m1))
        (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m2))) (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m3))).val =
        m0.val + m1.val + 2 * m2.val + 3 * m3.val := by
      rw [u64_wadd_exact, u64_wadd_exact, u64_wadd_exact, hc0, hc1, h2m2, h3m3]
      · rw [hc0, hc1]; omega
      · rw [u64_wadd_exact (by rw [hc0, hc1]; omega), hc0, hc1, h2m2]; omega
      · rw [u64_wadd_exact (by rw [u64_wadd_exact (by rw [hc0, hc1]; omega), hc0, hc1, h2m2]; omega),
            u64_wadd_exact (by rw [hc0, hc1]; omega), hc0, hc1, h2m2, h3m3]; omega
    have hv3 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_mul 3#u64 (UScalar.cast .U64 m0))
        (UScalar.cast .U64 m1)) (UScalar.cast .U64 m2)) (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m3))).val =
        3 * m0.val + m1.val + m2.val + 2 * m3.val := by
      rw [u64_wadd_exact, u64_wadd_exact, u64_wadd_exact, h3m0, hc1, hc2, h2m3]
      · rw [h3m0, hc1]; omega
      · rw [u64_wadd_exact (by rw [h3m0, hc1]; omega), h3m0, hc1, hc2]; omega
      · rw [u64_wadd_exact (by rw [u64_wadd_exact (by rw [h3m0, hc1]; omega), h3m0, hc1, hc2]; omega),
            u64_wadd_exact (by rw [h3m0, hc1]; omega), h3m0, hc1, hc2, h2m3]; omega
    obtain ⟨r0, hr0, hr0Can, hr0Cast⟩ := reduce_u62_spec _ (by rw [hv0]; omega)
    rw [hr0, bind_ok]
    obtain ⟨st1, hst1, hst1Val⟩ := array_update_ok st s r0 (by change s.val < 24; omega)
    rw [hst1, bind_ok]
    obtain ⟨r1, hr1, hr1Can, hr1Cast⟩ := reduce_u62_spec _ (by rw [hv1]; omega)
    rw [hr1, bind_ok]
    obtain ⟨st2, hst2, hst2Val⟩ := array_update_ok st1 s1 r1 (by change s1.val < 24; omega)
    rw [hst2, bind_ok]
    obtain ⟨r2, hr2, hr2Can, hr2Cast⟩ := reduce_u62_spec _ (by rw [hv2]; omega)
    rw [hr2, bind_ok]
    obtain ⟨st3, hst3, hst3Val⟩ := array_update_ok st2 s2 r2 (by change s2.val < 24; omega)
    rw [hst3, bind_ok]
    obtain ⟨r3, hr3, hr3Can, hr3Cast⟩ := reduce_u62_spec _ (by rw [hv3]; omega)
    rw [hr3, bind_ok]
    obtain ⟨st4, hst4, hst4Val⟩ := array_update_ok st3 s3 r3 (by change s3.val < 24; omega)
    rw [hst4, bind_ok]
    have hg1 : (Usize.wrapping_add g 1#usize).val = g.val + 1 :=
      usize_wadd_exact (by change g.val + 1 < 2 ^ 32; omega)
    refine ⟨(st4, Usize.wrapping_add g 1#usize), rfl, ?_, ?_, ?_⟩
    · dsimp only; omega
    · intro i hi
      dsimp only at hi ⊢
      have hst4At : ∀ (k : Nat) (hk : k < 24),
          st4.val[k]'(by have h := st4.property; change st4.val.length = 24 at h; omega) =
            if k = 4 * g.val + 3 then r3
            else if k = 4 * g.val + 2 then r2
            else if k = 4 * g.val + 1 then r1
            else if k = 4 * g.val then r0
            else st.val[k]'(by have h := st.property; change st.val.length = 24 at h; omega) := by
        intro k hk
        simp only [hst4Val, hst3Val, hst2Val, hst1Val, hs3, hs2, hs1, hs]
        by_cases h3 : k = 4 * g.val + 3
        · subst h3; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega)]; simp only [h3, ↓reduceIte]
          by_cases h2 : k = 4 * g.val + 2
          · subst h2; simp [List.getElem_set_self]
          · rw [List.getElem_set_ne (by omega)]; simp only [h2, ↓reduceIte]
            by_cases h1 : k = 4 * g.val + 1
            · subst h1; simp [List.getElem_set_self]
            · rw [List.getElem_set_ne (by omega)]; simp only [h1, ↓reduceIte]
              by_cases h0 : k = 4 * g.val
              · subst h0; simp [List.getElem_set_self]
              · rw [List.getElem_set_ne (by omega)]; simp only [h0, ↓reduceIte]
      by_cases hOld : i.val < 4 * g.val
      · have hEq := hst4At i.val i.isLt
        have hn3 : i.val ≠ 4 * g.val + 3 := by omega
        have hn2 : i.val ≠ 4 * g.val + 2 := by omega
        have hn1 : i.val ≠ 4 * g.val + 1 := by omega
        have hn0 : i.val ≠ 4 * g.val := by omega
        simp only [hn3, hn2, hn1, hn0, ↓reduceIte] at hEq
        obtain ⟨hC, hM⟩ := hDone i hOld
        exact ⟨by rw [hEq]; exact hC, by unfold state24OfArray at hM ⊢; rw [hEq]; exact hM⟩
      · have hRange : 4 * g.val ≤ i.val ∧ i.val < 4 * g.val + 4 := by omega
        have hDiv : i.val / 4 = g.val := by omega
        have hEq := hst4At i.val i.isLt
        have hCast0 : (r0.val : M24) = 2 * (m0.val : M24) + 3 * (m1.val : M24) + (m2.val : M24) + (m3.val : M24) := by
          rw [hr0Cast, hv0]; push_cast; ring
        have hCast1 : (r1.val : M24) = (m0.val : M24) + 2 * (m1.val : M24) + 3 * (m2.val : M24) + (m3.val : M24) := by
          rw [hr1Cast, hv1]; push_cast; ring
        have hCast2 : (r2.val : M24) = (m0.val : M24) + (m1.val : M24) + 2 * (m2.val : M24) + 3 * (m3.val : M24) := by
          rw [hr2Cast, hv2]; push_cast; ring
        have hCast3 : (r3.val : M24) = 3 * (m0.val : M24) + (m1.val : M24) + (m2.val : M24) + 2 * (m3.val : M24) := by
          rw [hr3Cast, hv3]; push_cast; ring
        have hRem : i.val = 4 * g.val ∨ i.val = 4 * g.val + 1 ∨ i.val = 4 * g.val + 2 ∨ i.val = 4 * g.val + 3 := by omega
        rcases hRem with h0 | h1 | h2 | h3
        · have hn3 : i.val ≠ 4 * g.val + 3 := by omega
          have hn2 : i.val ≠ 4 * g.val + 2 := by omega
          have hn1 : i.val ≠ 4 * g.val + 1 := by omega
          have hVal : st4.val[i.val]'(by have h := st4.property; change st4.val.length = 24 at h; omega) = r0 := by
            rw [hEq]; simp only [hn3, hn2, hn1, ↓reduceIte]; simp only [h0, ↓reduceIte]
          refine ⟨by rw [hVal]; exact hr0Can, ?_⟩
          unfold state24OfArray extMixed24
          rw [hVal, hCast0, hm0, hm1, hm2, hm3]
          simp only [hDiv, show i.val % 4 = 0 by omega]
        · have hn3 : i.val ≠ 4 * g.val + 3 := by omega
          have hn2 : i.val ≠ 4 * g.val + 2 := by omega
          have hVal : st4.val[i.val]'(by have h := st4.property; change st4.val.length = 24 at h; omega) = r1 := by
            rw [hEq]; simp only [hn3, hn2, ↓reduceIte]; simp only [h1, ↓reduceIte]
          refine ⟨by rw [hVal]; exact hr1Can, ?_⟩
          unfold state24OfArray extMixed24
          rw [hVal, hCast1, hm0, hm1, hm2, hm3]
          simp only [hDiv, show i.val % 4 = 1 by omega]
        · have hn3 : i.val ≠ 4 * g.val + 3 := by omega
          have hVal : st4.val[i.val]'(by have h := st4.property; change st4.val.length = 24 at h; omega) = r2 := by
            rw [hEq]; simp only [hn3, ↓reduceIte]; simp only [h2, ↓reduceIte]
          refine ⟨by rw [hVal]; exact hr2Can, ?_⟩
          unfold state24OfArray extMixed24
          rw [hVal, hCast2, hm0, hm1, hm2, hm3]
          simp only [hDiv, show i.val % 4 = 2 by omega]
        · have hVal : st4.val[i.val]'(by have h := st4.property; change st4.val.length = 24 at h; omega) = r3 := by
            rw [hEq]; simp only [h3, ↓reduceIte]
          refine ⟨by rw [hVal]; exact hr3Can, ?_⟩
          unfold state24OfArray extMixed24
          rw [hVal, hCast3, hm0, hm1, hm2, hm3]
          simp only [hDiv, show i.val % 4 = 3 by omega]
    · intro i hi
      dsimp only at hi ⊢
      simp only [hst4Val, hst3Val, hst2Val, hst1Val, hs3, hs2, hs1, hs]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      exact hRest i (by omega)
  · intro ⟨st, g⟩ ⟨hg, hDone, _⟩
    dsimp only at hg hDone
    have hg6 : g.val = 6 := by omega
    have hCond : ¬ (g < 6#usize) := by show ¬ (g.val < 6); omega
    unfold pair_forest_w24.external_linear_24_pool_loop0.body
    simp only [hCond, ↓reduceIte]
    exact ⟨st, rfl, fun i => (hDone i (by omega)).1, fun i => (hDone i (by omega)).2⟩

set_option maxHeartbeats 800000 in
/-- `external_linear_24_pool_loop1` adds the column sum across the 6 groups of 4 lanes. -/
theorem external_linear_24_pool_loop1_spec (st0 : Array aspis_core.field.M31 24#usize)
    (hCan0 : StateCanonical st0) :
    ∃ st1 : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.external_linear_24_pool_loop1 st0 0#usize = .ok st1 ∧
      StateCanonical st1 ∧
      (∀ i : Fin 24, state24OfArray st1 i =
        state24OfArray st0 i + ∑ g : Fin 6, state24OfArray st0 ⟨4 * g.val + i.val % 4, by omega⟩) := by
  let P : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
    let st := p.1
    let col := p.2
    col.val + rem = 4 ∧
    StateCanonical st ∧
    (∀ i : Fin 24, i.val % 4 < col.val →
      state24OfArray st i =
        state24OfArray st0 i + ∑ g : Fin 6, state24OfArray st0 ⟨4 * g.val + i.val % 4, by omega⟩) ∧
    (∀ i : Fin 24, col.val ≤ i.val % 4 →
      st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega) =
      st0.val[i.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega))
  have hLoop := aeneas_loop_spec
    (fun (st, col) => pair_forest_w24.external_linear_24_pool_loop1.body st col)
    P
    (fun st1 => StateCanonical st1 ∧ ∀ i : Fin 24,
      state24OfArray st1 i =
        state24OfArray st0 i + ∑ g : Fin 6, state24OfArray st0 ⟨4 * g.val + i.val % 4, by omega⟩)
    ?_ ?_ 4 (st0, 0#usize)
    ⟨rfl, hCan0, fun i hi => by change i.val % 4 < 0 at hi; omega, fun i _ => rfl⟩
  · exact hLoop
  · intro rem ⟨st, col⟩ ⟨hcol, hCan, hDone, hRest⟩
    dsimp only at hcol hCan hDone hRest
    have hLt : col.val < 4 := by omega
    have hCond : col < 4#usize := hLt
    unfold pair_forest_w24.external_linear_24_pool_loop1.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    have hi4 : (Usize.wrapping_add 4#usize col).val = 4 + col.val :=
      usize_wadd_exact (by change 4 + col.val < 2 ^ 32; omega)
    have hi8 : (Usize.wrapping_add 8#usize col).val = 8 + col.val :=
      usize_wadd_exact (by change 8 + col.val < 2 ^ 32; omega)
    have hi12 : (Usize.wrapping_add 12#usize col).val = 12 + col.val :=
      usize_wadd_exact (by change 12 + col.val < 2 ^ 32; omega)
    have hi16 : (Usize.wrapping_add 16#usize col).val = 16 + col.val :=
      usize_wadd_exact (by change 16 + col.val < 2 ^ 32; omega)
    have hi20 : (Usize.wrapping_add 20#usize col).val = 20 + col.val :=
      usize_wadd_exact (by change 20 + col.val < 2 ^ 32; omega)
    rw [array_index_usize_ok st col (by change col.val < 24; omega), bind_ok]
    rw [array_index_usize_ok st (Usize.wrapping_add 4#usize col) (by change _ < 24; omega), bind_ok]
    rw [array_index_usize_ok st (Usize.wrapping_add 8#usize col) (by change _ < 24; omega), bind_ok]
    rw [array_index_usize_ok st (Usize.wrapping_add 12#usize col) (by change _ < 24; omega), bind_ok]
    rw [array_index_usize_ok st (Usize.wrapping_add 16#usize col) (by change _ < 24; omega), bind_ok]
    rw [array_index_usize_ok st (Usize.wrapping_add 20#usize col) (by change _ < 24; omega), bind_ok]
    set v0 := st.val[col.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set v1 := st.val[(Usize.wrapping_add 4#usize col).val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set v2 := st.val[(Usize.wrapping_add 8#usize col).val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set v3 := st.val[(Usize.wrapping_add 12#usize col).val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set v4 := st.val[(Usize.wrapping_add 16#usize col).val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set v5 := st.val[(Usize.wrapping_add 20#usize col).val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    have hv0Eq : v0 = st0.val[col.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨col.val, by omega⟩ (by dsimp only; omega); exact this
    have hv1Eq : v1 = st0.val[4 + col.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨4 + col.val, by omega⟩ (by dsimp only; omega); simp only [v1, hi4]; exact this
    have hv2Eq : v2 = st0.val[8 + col.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨8 + col.val, by omega⟩ (by dsimp only; omega); simp only [v2, hi8]; exact this
    have hv3Eq : v3 = st0.val[12 + col.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨12 + col.val, by omega⟩ (by dsimp only; omega); simp only [v3, hi12]; exact this
    have hv4Eq : v4 = st0.val[16 + col.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨16 + col.val, by omega⟩ (by dsimp only; omega); simp only [v4, hi16]; exact this
    have hv5Eq : v5 = st0.val[20 + col.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) := by
      have := hRest ⟨20 + col.val, by omega⟩ (by dsimp only; omega); simp only [v5, hi20]; exact this
    have hB0 : v0.val < P24 := hCan ⟨col.val, by omega⟩
    have hB1 : v1.val < P24 := by simpa [v1, hi4] using hCan ⟨4 + col.val, by omega⟩
    have hB2 : v2.val < P24 := by simpa [v2, hi8] using hCan ⟨8 + col.val, by omega⟩
    have hB3 : v3.val < P24 := by simpa [v3, hi12] using hCan ⟨12 + col.val, by omega⟩
    have hB4 : v4.val < P24 := by simpa [v4, hi16] using hCan ⟨16 + col.val, by omega⟩
    have hB5 : v5.val < P24 := by simpa [v5, hi20] using hCan ⟨20 + col.val, by omega⟩
    have hP24 : P24 = 2 ^ 31 - 1 := rfl
    have hc0 : (UScalar.cast .U64 v0).val = v0.val := cast_u64_u32_val v0
    have hc1 : (UScalar.cast .U64 v1).val = v1.val := cast_u64_u32_val v1
    have hc2 : (UScalar.cast .U64 v2).val = v2.val := cast_u64_u32_val v2
    have hc3 : (UScalar.cast .U64 v3).val = v3.val := cast_u64_u32_val v3
    have hc4 : (UScalar.cast .U64 v4).val = v4.val := cast_u64_u32_val v4
    have hc5 : (UScalar.cast .U64 v5).val = v5.val := cast_u64_u32_val v5
    set s01 := U64.wrapping_add (UScalar.cast .U64 v0) (UScalar.cast .U64 v1)
    have hs01 : s01.val = v0.val + v1.val := by rw [u64_wadd_exact (by rw [hc0, hc1]; omega), hc0, hc1]
    set s02 := U64.wrapping_add s01 (UScalar.cast .U64 v2)
    have hs02 : s02.val = v0.val + v1.val + v2.val := by rw [u64_wadd_exact (by rw [hs01, hc2]; omega), hs01, hc2]
    set s03 := U64.wrapping_add s02 (UScalar.cast .U64 v3)
    have hs03 : s03.val = v0.val + v1.val + v2.val + v3.val := by rw [u64_wadd_exact (by rw [hs02, hc3]; omega), hs02, hc3]
    set s04 := U64.wrapping_add s03 (UScalar.cast .U64 v4)
    have hs04 : s04.val = v0.val + v1.val + v2.val + v3.val + v4.val := by rw [u64_wadd_exact (by rw [hs03, hc4]; omega), hs03, hc4]
    set sumU64 := U64.wrapping_add s04 (UScalar.cast .U64 v5)
    have hSumVal : sumU64.val = v0.val + v1.val + v2.val + v3.val + v4.val + v5.val := by
      rw [u64_wadd_exact (by rw [hs04, hc5]; omega), hs04, hc5]
    have hSumCast : (sumU64.val : M24) = ∑ g : Fin 6, state24OfArray st0 ⟨4 * g.val + col.val, by omega⟩ := by
      rw [hSumVal, Fin.sum_univ_six]
      unfold state24OfArray
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 by rfl,
        show (4 : Fin 6).val = 4 by rfl, show (5 : Fin 6).val = 5 by rfl,
        Nat.mul_zero, Nat.zero_add, hv0Eq, hv1Eq, hv2Eq, hv3Eq, hv4Eq, hv5Eq]
      push_cast; ring
    have hs0 : (U64.wrapping_add (UScalar.cast .U64 v0) sumU64).val = v0.val + sumU64.val :=
      u64_wadd_exact (by rw [hc0, hSumVal]; omega)
    obtain ⟨r0, hr0, hr0Can, hr0Cast⟩ := reduce_u62_spec _ (by rw [hs0, hSumVal]; omega)
    rw [hr0, bind_ok]
    obtain ⟨st1, hst1, hst1Val⟩ := array_update_ok st col r0 (by change col.val < 24; omega)
    rw [hst1, bind_ok]
    rw [array_index_usize_ok st1 (Usize.wrapping_add 4#usize col) (by change _ < 24; omega), bind_ok]
    have hm7 : st1.val[(Usize.wrapping_add 4#usize col).val]'(by have h := st1.property; change st1.val.length = 24 at h; omega) = v1 := by
      simp only [hst1Val]; rw [List.getElem_set_ne (by omega)]
    rw [hm7]
    have hs1 : (U64.wrapping_add (UScalar.cast .U64 v1) sumU64).val = v1.val + sumU64.val :=
      u64_wadd_exact (by rw [hc1, hSumVal]; omega)
    obtain ⟨r1, hr1, hr1Can, hr1Cast⟩ := reduce_u62_spec _ (by rw [hs1, hSumVal]; omega)
    rw [hr1, bind_ok]
    obtain ⟨st2, hst2, hst2Val⟩ := array_update_ok st1 (Usize.wrapping_add 4#usize col) r1 (by change _ < 24; omega)
    rw [hst2, bind_ok]
    rw [array_index_usize_ok st2 (Usize.wrapping_add 8#usize col) (by change _ < 24; omega), bind_ok]
    have hm9 : st2.val[(Usize.wrapping_add 8#usize col).val]'(by have h := st2.property; change st2.val.length = 24 at h; omega) = v2 := by
      simp only [hst2Val, hst1Val]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hm9]
    have hs2 : (U64.wrapping_add (UScalar.cast .U64 v2) sumU64).val = v2.val + sumU64.val :=
      u64_wadd_exact (by rw [hc2, hSumVal]; omega)
    obtain ⟨r2, hr2, hr2Can, hr2Cast⟩ := reduce_u62_spec _ (by rw [hs2, hSumVal]; omega)
    rw [hr2, bind_ok]
    obtain ⟨st3, hst3, hst3Val⟩ := array_update_ok st2 (Usize.wrapping_add 8#usize col) r2 (by change _ < 24; omega)
    rw [hst3, bind_ok]
    rw [array_index_usize_ok st3 (Usize.wrapping_add 12#usize col) (by change _ < 24; omega), bind_ok]
    have hm11 : st3.val[(Usize.wrapping_add 12#usize col).val]'(by have h := st3.property; change st3.val.length = 24 at h; omega) = v3 := by
      simp only [hst3Val, hst2Val, hst1Val]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hm11]
    have hs3 : (U64.wrapping_add (UScalar.cast .U64 v3) sumU64).val = v3.val + sumU64.val :=
      u64_wadd_exact (by rw [hc3, hSumVal]; omega)
    obtain ⟨r3, hr3, hr3Can, hr3Cast⟩ := reduce_u62_spec _ (by rw [hs3, hSumVal]; omega)
    rw [hr3, bind_ok]
    obtain ⟨st4, hst4, hst4Val⟩ := array_update_ok st3 (Usize.wrapping_add 12#usize col) r3 (by change _ < 24; omega)
    rw [hst4, bind_ok]
    rw [array_index_usize_ok st4 (Usize.wrapping_add 16#usize col) (by change _ < 24; omega), bind_ok]
    have hm13 : st4.val[(Usize.wrapping_add 16#usize col).val]'(by have h := st4.property; change st4.val.length = 24 at h; omega) = v4 := by
      simp only [hst4Val, hst3Val, hst2Val, hst1Val]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hm13]
    have hs4 : (U64.wrapping_add (UScalar.cast .U64 v4) sumU64).val = v4.val + sumU64.val :=
      u64_wadd_exact (by rw [hc4, hSumVal]; omega)
    obtain ⟨r4, hr4, hr4Can, hr4Cast⟩ := reduce_u62_spec _ (by rw [hs4, hSumVal]; omega)
    rw [hr4, bind_ok]
    obtain ⟨st5, hst5, hst5Val⟩ := array_update_ok st4 (Usize.wrapping_add 16#usize col) r4 (by change _ < 24; omega)
    rw [hst5, bind_ok]
    rw [array_index_usize_ok st5 (Usize.wrapping_add 20#usize col) (by change _ < 24; omega), bind_ok]
    have hm15 : st5.val[(Usize.wrapping_add 20#usize col).val]'(by have h := st5.property; change st5.val.length = 24 at h; omega) = v5 := by
      simp only [hst5Val, hst4Val, hst3Val, hst2Val, hst1Val]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hm15]
    have hs5 : (U64.wrapping_add (UScalar.cast .U64 v5) sumU64).val = v5.val + sumU64.val :=
      u64_wadd_exact (by rw [hc5, hSumVal]; omega)
    obtain ⟨r5, hr5, hr5Can, hr5Cast⟩ := reduce_u62_spec _ (by rw [hs5, hSumVal]; omega)
    rw [hr5, bind_ok]
    obtain ⟨st6, hst6, hst6Val⟩ := array_update_ok st5 (Usize.wrapping_add 20#usize col) r5 (by change _ < 24; omega)
    rw [hst6, bind_ok]
    have hcol1 : (Usize.wrapping_add col 1#usize).val = col.val + 1 :=
      usize_wadd_exact (by change col.val + 1 < 2 ^ 32; omega)
    have hst6At : ∀ (k : Nat) (hk : k < 24),
        st6.val[k]'(by have h := st6.property; change st6.val.length = 24 at h; omega) =
          if k = 20 + col.val then r5
          else if k = 16 + col.val then r4
          else if k = 12 + col.val then r3
          else if k = 8 + col.val then r2
          else if k = 4 + col.val then r1
          else if k = col.val then r0
          else st.val[k]'(by have h := st.property; change st.val.length = 24 at h; omega) := by
      intro k hk
      simp only [hst6Val, hst5Val, hst4Val, hst3Val, hst2Val, hst1Val, hi20, hi16, hi12, hi8, hi4]
      by_cases h5 : k = 20 + col.val
      · subst h5; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]; simp only [h5, ↓reduceIte]
        by_cases h4 : k = 16 + col.val
        · subst h4; simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (by omega)]; simp only [h4, ↓reduceIte]
          by_cases h3 : k = 12 + col.val
          · subst h3; simp [List.getElem_set_self]
          · rw [List.getElem_set_ne (by omega)]; simp only [h3, ↓reduceIte]
            by_cases h2 : k = 8 + col.val
            · subst h2; simp [List.getElem_set_self]
            · rw [List.getElem_set_ne (by omega)]; simp only [h2, ↓reduceIte]
              by_cases h1 : k = 4 + col.val
              · subst h1; simp [List.getElem_set_self]
              · rw [List.getElem_set_ne (by omega)]; simp only [h1, ↓reduceIte]
                by_cases h0 : k = col.val
                · subst h0; simp [List.getElem_set_self]
                · rw [List.getElem_set_ne (by omega)]; simp only [h0, ↓reduceIte]
    have hst6NeCol : ∀ (k : Nat) (hk : k < 24), k % 4 ≠ col.val →
        st6.val[k]'(by have h := st6.property; change st6.val.length = 24 at h; omega) =
        st.val[k]'(by have h := st.property; change st.val.length = 24 at h; omega) := by
      intro k hk hne
      have hEq := hst6At k hk
      have hn5 : k ≠ 20 + col.val := ne_add_four_mul (m := 5) hne hLt
      have hn4 : k ≠ 16 + col.val := ne_add_four_mul (m := 4) hne hLt
      have hn3 : k ≠ 12 + col.val := ne_add_four_mul (m := 3) hne hLt
      have hn2 : k ≠ 8 + col.val := ne_add_four_mul (m := 2) hne hLt
      have hn1 : k ≠ 4 + col.val := ne_add_four_mul (m := 1) hne hLt
      have hn0 : k ≠ col.val := by simpa using ne_add_four_mul (m := 0) hne hLt
      rw [hEq]
      simp only [hn5, hn4, hn3, hn2, hn1, hn0, ↓reduceIte]
    refine ⟨(st6, Usize.wrapping_add col 1#usize), rfl, by dsimp only; omega, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      rw [hst6At i.val i.isLt]
      by_cases h5 : i.val = 20 + col.val
      · simp only [h5, ↓reduceIte]; exact hr5Can
      · simp only [h5, ↓reduceIte]
        by_cases h4 : i.val = 16 + col.val
        · simp only [h4, ↓reduceIte]; exact hr4Can
        · simp only [h4, ↓reduceIte]
          by_cases h3 : i.val = 12 + col.val
          · simp only [h3, ↓reduceIte]; exact hr3Can
          · simp only [h3, ↓reduceIte]
            by_cases h2 : i.val = 8 + col.val
            · simp only [h2, ↓reduceIte]; exact hr2Can
            · simp only [h2, ↓reduceIte]
              by_cases h1 : i.val = 4 + col.val
              · simp only [h1, ↓reduceIte]; exact hr1Can
              · simp only [h1, ↓reduceIte]
                by_cases h0 : i.val = col.val
                · simp only [h0, ↓reduceIte]; exact hr0Can
                · simp only [h0, ↓reduceIte]; exact hCan i
    · intro i hi
      dsimp only at hi ⊢
      by_cases hOld : i.val % 4 < col.val
      · have hEq := hst6NeCol i.val i.isLt (by omega)
        unfold state24OfArray
        rw [hEq]
        exact hDone i hOld
      · have hModEq : i.val % 4 = col.val := by omega
        have hCases := eq_mod_four_cases i.isLt hModEq
        have hEq := hst6At i.val i.isLt
        have hFinMod : (∑ g : Fin 6, state24OfArray st0 ⟨4 * g.val + i.val % 4, fin24_col g _ (Nat.mod_lt _ (by decide))⟩) =
            (∑ g : Fin 6, state24OfArray st0 ⟨4 * g.val + col.val, fin24_col g _ hLt⟩) := by
          apply Finset.sum_congr rfl
          intro g _
          exact congrArg (state24OfArray st0) (Fin.ext (by dsimp only; rw [hModEq]))
        rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
        · have hn5 : i.val ≠ 20 + col.val := by rw [h0]; omega
          have hn4 : i.val ≠ 16 + col.val := by rw [h0]; omega
          have hn3 : i.val ≠ 12 + col.val := by rw [h0]; omega
          have hn2 : i.val ≠ 8 + col.val := by rw [h0]; omega
          have hn1 : i.val ≠ 4 + col.val := by rw [h0]; omega
          have hVal : st6.val[i.val]'(by have h := st6.property; change st6.val.length = 24 at h; omega) = r0 := by
            rw [hEq]; simp only [hn5, hn4, hn3, hn2, hn1, ↓reduceIte]; simp only [h0, ↓reduceIte]
          rw [hFinMod]; unfold state24OfArray; rw [hVal, hr0Cast, hs0, Nat.cast_add, hSumCast, hv0Eq]
          congr 1; simp only [h0]
        · have hn5 : i.val ≠ 20 + col.val := by rw [h1]; omega
          have hn4 : i.val ≠ 16 + col.val := by rw [h1]; omega
          have hn3 : i.val ≠ 12 + col.val := by rw [h1]; omega
          have hn2 : i.val ≠ 8 + col.val := by rw [h1]; omega
          have hVal : st6.val[i.val]'(by have h := st6.property; change st6.val.length = 24 at h; omega) = r1 := by
            rw [hEq]; simp only [hn5, hn4, hn3, hn2, ↓reduceIte]; simp only [h1, ↓reduceIte]
          rw [hFinMod]; unfold state24OfArray; rw [hVal, hr1Cast, hs1, Nat.cast_add, hSumCast, hv1Eq]
          congr 1; simp only [h1]
        · have hn5 : i.val ≠ 20 + col.val := by rw [h2]; omega
          have hn4 : i.val ≠ 16 + col.val := by rw [h2]; omega
          have hn3 : i.val ≠ 12 + col.val := by rw [h2]; omega
          have hVal : st6.val[i.val]'(by have h := st6.property; change st6.val.length = 24 at h; omega) = r2 := by
            rw [hEq]; simp only [hn5, hn4, hn3, ↓reduceIte]; simp only [h2, ↓reduceIte]
          rw [hFinMod]; unfold state24OfArray; rw [hVal, hr2Cast, hs2, Nat.cast_add, hSumCast, hv2Eq]
          congr 1; simp only [h2]
        · have hn5 : i.val ≠ 20 + col.val := by rw [h3]; omega
          have hn4 : i.val ≠ 16 + col.val := by rw [h3]; omega
          have hVal : st6.val[i.val]'(by have h := st6.property; change st6.val.length = 24 at h; omega) = r3 := by
            rw [hEq]; simp only [hn5, hn4, ↓reduceIte]; simp only [h3, ↓reduceIte]
          rw [hFinMod]; unfold state24OfArray; rw [hVal, hr3Cast, hs3, Nat.cast_add, hSumCast, hv3Eq]
          congr 1; simp only [h3]
        · have hn5 : i.val ≠ 20 + col.val := by rw [h4]; omega
          have hVal : st6.val[i.val]'(by have h := st6.property; change st6.val.length = 24 at h; omega) = r4 := by
            rw [hEq]; simp only [hn5, ↓reduceIte]; simp only [h4, ↓reduceIte]
          rw [hFinMod]; unfold state24OfArray; rw [hVal, hr4Cast, hs4, Nat.cast_add, hSumCast, hv4Eq]
          congr 1; simp only [h4]
        · have hVal : st6.val[i.val]'(by have h := st6.property; change st6.val.length = 24 at h; omega) = r5 := by
            rw [hEq]; simp only [h5, ↓reduceIte]
          rw [hFinMod]; unfold state24OfArray; rw [hVal, hr5Cast, hs5, Nat.cast_add, hSumCast, hv5Eq]
          congr 1; simp only [h5]
    · intro i hi
      dsimp only at hi ⊢
      rw [hst6NeCol i.val i.isLt (by omega)]
      exact hRest i (by omega)
  · intro ⟨st, col⟩ ⟨hcol, hCan, hDone, _⟩
    dsimp only at hcol hCan hDone
    have hCond : ¬ (col < 4#usize) := by show ¬ (col.val < 4); omega
    unfold pair_forest_w24.external_linear_24_pool_loop1.body
    simp only [hCond, ↓reduceIte]
    exact ⟨st, rfl, hCan, fun i => hDone i (by omega)⟩

/-- Unconditional specification of `external_linear_24_pool`: works for ANY 24-limb `M31` array
(canonical or not), producing a canonical output matching `extLinear24`. -/
theorem external_linear_24_pool_spec (st0 : Array aspis_core.field.M31 24#usize) :
    ∃ st2 : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.external_linear_24_pool st0 = .ok st2 ∧
      StateCanonical st2 ∧
      state24OfArray st2 = extLinear24 (state24OfArray st0) := by
  unfold pair_forest_w24.external_linear_24_pool
  obtain ⟨st1, h0, hCan1, hMix⟩ := external_linear_24_pool_loop0_spec st0
  rw [h0, bind_ok]
  obtain ⟨st2, h1, hCan2, hAdd⟩ := external_linear_24_pool_loop1_spec st1 hCan1
  rw [h1]
  refine ⟨st2, rfl, hCan2, ?_⟩
  funext i
  rw [hAdd i, hMix i]
  unfold extLinear24 extMixed24
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact hMix ⟨4 * g.val + i.val % 4, by omega⟩

/-- Exact specification of `internal_linear_24_pool` on canonical 24-limb states. -/
theorem internal_linear_24_pool_spec (st0 : Array aspis_core.field.M31 24#usize)
    (hCan0 : StateCanonical st0) :
    ∃ st1 : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.internal_linear_24_pool st0 = .ok st1 ∧
      StateCanonical st1 ∧
      state24OfArray st1 = intLinear24 (state24OfArray st0) := by
  unfold pair_forest_w24.internal_linear_24_pool
  -- Loop 0: sum of all 24 lanes as U64
  let elemVal : Fin 24 → Nat := fun j =>
    (st0.val[j.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega)).val
  let P0 : Nat → (U64 × Usize) → Prop := fun rem p =>
    let sum := p.1
    let i := p.2
    i.val + rem = 24 ∧
    sum.val = ∑ j : Fin 24, if j.val < i.val then elemVal j else 0
  have hLoop0 := aeneas_loop_spec
    (fun (sum, i) => pair_forest_w24.internal_linear_24_pool_loop0.body st0 sum i)
    P0
    (fun sum => sum.val = ∑ j : Fin 24, elemVal j)
    ?_ ?_ 24 (0#u64, 0#usize)
    ⟨rfl, by simp⟩
  · obtain ⟨sum, hSumLoop, hSumVal⟩ := hLoop0
    unfold pair_forest_w24.internal_linear_24_pool_loop0
    rw [hSumLoop, bind_ok]
    have hSumBound : sum.val < 24 * P24 := by
      rw [hSumVal]
      have hEach : ∀ j ∈ (Finset.univ : Finset (Fin 24)), elemVal j < P24 := fun j _ => hCan0 j
      have hLt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hEach
      simpa using hLt
    have hSumCast : (sum.val : M24) = ∑ j : Fin 24, state24OfArray st0 j := by
      rw [hSumVal, Nat.cast_sum]
      rfl
    rw [array_index_usize_ok st0 0#usize (by decide), bind_ok]
    simp only [lift, bind_ok]
    set m0 := st0.val[(0#usize).val]'(by have h := st0.property; change 0 < st0.val.length; change st0.val.length = 24 at h; omega)
    have hm0Can : m0.val < P24 := hCan0 ⟨0, by decide⟩
    have hm0LeSum : m0.val ≤ sum.val := by
      rw [hSumVal]
      exact Finset.single_le_sum (f := elemVal) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by decide⟩)
    have hP64 : (UScalar.cast .U64 aspis_core.field.P).val = P24 := by
      rw [cast_u64_u32_val, m31_P_val]
    have hP24 : P24 = 2 ^ 31 - 1 := rfl
    have hLane0Val : (U64.wrapping_sub (U64.wrapping_add sum (U64.wrapping_mul 2#u64 (UScalar.cast .U64 aspis_core.field.P)))
        (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m0))).val = sum.val + 2 * P24 - 2 * m0.val := by
      have h2P : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 aspis_core.field.P)).val = 2 * P24 := by
        have := u64_wmul_exact (a := 2#u64) (b := UScalar.cast .U64 aspis_core.field.P)
          (by rw [hP64]; change 2 * P24 < 2 ^ 64; omega)
        simpa [hP64] using this
      have h2m0 : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 m0)).val = 2 * m0.val := by
        have := u64_wmul_exact (a := 2#u64) (b := UScalar.cast .U64 m0)
          (by rw [cast_u64_u32_val]; change 2 * m0.val < 2 ^ 64; omega)
        simpa [cast_u64_u32_val] using this
      have hAdd : (U64.wrapping_add sum (U64.wrapping_mul 2#u64 (UScalar.cast .U64 aspis_core.field.P))).val =
          sum.val + 2 * P24 := by
        rw [u64_wadd_exact (by rw [h2P]; omega), h2P]
      rw [u64_wsub_exact (by rw [hAdd, h2m0]; omega), hAdd, h2m0]
    obtain ⟨r0, hr0, hr0Can, hr0Cast⟩ := reduce_u62_spec _ (by rw [hLane0Val]; omega)
    rw [hr0, bind_ok]
    obtain ⟨a0, ha0, ha0Val⟩ := array_update_ok st0 0#usize r0 (by decide)
    rw [ha0, bind_ok]
    have hr0Math : (r0.val : M24) = (∑ j : Fin 24, state24OfArray st0 j) - 2 * state24OfArray st0 ⟨0, by decide⟩ := by
      rw [hr0Cast, hLane0Val, ← hSumCast]
      have hSub : sum.val + 2 * P24 = (sum.val + 2 * P24 - 2 * m0.val) + 2 * m0.val := by omega
      have hCastEq : ((sum.val + 2 * P24 : Nat) : M24) =
          (((sum.val + 2 * P24 - 2 * m0.val : Nat) : M24) + (2 * m0.val : M24)) := by
        conv => lhs; rw [hSub]
        push_cast; rfl
      have hZero : ((2 * P24 : Nat) : M24) = 0 := by
        rw [Nat.cast_mul, p24_cast_zero, mul_zero]
      have hLhs : ((sum.val + 2 * P24 : Nat) : M24) = (sum.val : M24) := by
        rw [Nat.cast_add, hZero, add_zero]
      rw [hLhs] at hCastEq
      change ((sum.val + 2 * P24 - 2 * m0.val : Nat) : M24) = (sum.val : M24) - 2 * (m0.val : M24)
      linear_combination -hCastEq
    -- Loop 1: lanes 1..23
    have hShifts : ∀ (k : Nat) (hk : k < 23),
        (aspis_statement.poseidon24.INTERNAL_SHIFTS_24.val[k]'(by
          have h := aspis_statement.poseidon24.INTERNAL_SHIFTS_24.property
          change aspis_statement.poseidon24.INTERNAL_SHIFTS_24.val.length = 23 at h; omega)).val = k := by
      intro k hk
      unfold aspis_statement.poseidon24.INTERNAL_SHIFTS_24
      interval_cases k <;> rfl
    let P1 : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
      let st := p.1
      let lane := p.2
      1 ≤ lane.val ∧ lane.val + rem = 24 ∧
      StateCanonical st ∧
      (∀ i : Fin 24, i.val < lane.val → state24OfArray st i = intLinear24 (state24OfArray st0) i) ∧
      (∀ i : Fin 24, lane.val ≤ i.val →
        st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega) =
        st0.val[i.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega))
    have hLoop1 := aeneas_loop_spec
      (fun (st, lane) => pair_forest_w24.internal_linear_24_pool_loop1.body sum st lane)
      P1
      (fun st1 => StateCanonical st1 ∧ state24OfArray st1 = intLinear24 (state24OfArray st0))
      ?_ ?_ 23 (a0, 1#usize)
      ⟨by dsimp only; decide, by dsimp only; decide,
       fun i => by
         simp only [ha0Val]
         by_cases hi0 : i.val = 0
         · simp [hi0, List.getElem_set_self, hr0Can]
         · rw [List.getElem_set_ne (by change 0 ≠ i.val; omega)]; exact hCan0 i,
       fun i hi => by
         change i.val < 1 at hi
         have hi0 : i.val = 0 := by omega
         have hiEq : i = ⟨0, by decide⟩ := Fin.ext hi0
         subst hiEq
         unfold state24OfArray intLinear24
         simp only [ha0Val, ↓reduceIte]
         have hGet : (st0.val.set (0#usize).val r0)[0]'(by have h := st0.property; simp [h]) = r0 :=
           List.getElem_set_self _
         rw [hGet, hr0Math]
         rfl,
       fun i hi => by
         change 1 ≤ i.val at hi
         simp only [ha0Val]
         rw [List.getElem_set_ne (by change 0 ≠ i.val; omega)]⟩
    · unfold pair_forest_w24.internal_linear_24_pool_loop1
      exact hLoop1
    · intro rem ⟨st, lane⟩ ⟨hl1, hlrem, hCan, hDone, hRest⟩
      dsimp only at hl1 hlrem hCan hDone hRest
      have hLt : lane.val < 24 := by omega
      have hCond : lane < 24#usize := hLt
      unfold pair_forest_w24.internal_linear_24_pool_loop1.body
      simp only [hCond, ↓reduceIte, lift, bind_ok]
      have hSub : (Usize.wrapping_sub lane 1#usize).val = lane.val - 1 :=
        usize_wsub_exact (by change 1 ≤ lane.val; omega)
      rw [array_index_usize_ok aspis_statement.poseidon24.INTERNAL_SHIFTS_24
            (Usize.wrapping_sub lane 1#usize) (by change _ < 23; omega), bind_ok]
      rw [array_index_usize_ok st lane (by change lane.val < 24; omega), bind_ok]
      set shU8 := aspis_statement.poseidon24.INTERNAL_SHIFTS_24.val[(Usize.wrapping_sub lane 1#usize).val]'(by
        have h := aspis_statement.poseidon24.INTERNAL_SHIFTS_24.property
        change aspis_statement.poseidon24.INTERNAL_SHIFTS_24.val.length = 23 at h; omega)
      have hShVal : (core.convert.num.FromU32U8.from shU8).val = lane.val - 1 := by
        unfold core.convert.num.FromU32U8.from
        change (BitVec.setWidth 32 shU8.bv).toNat = lane.val - 1
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans shU8.bv.isLt (by decide))]
        have hS := hShifts (lane.val - 1) (by omega)
        simpa [shU8, hSub] using hS
      set ml := st.val[lane.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
      have hmlEq : ml = st0.val[lane.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) :=
        hRest ⟨lane.val, by omega⟩ (le_refl _)
      have hmlCan : ml.val < P24 := hCan ⟨lane.val, by omega⟩
      have hPowLe : 2 ^ (lane.val - 1) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
      have hShlBound : ml.val * 2 ^ (lane.val - 1) < 2 ^ 53 := by
        have h1 : ml.val < 2 ^ 31 := by omega
        calc ml.val * 2 ^ (lane.val - 1) < 2 ^ 31 * 2 ^ 22 := by
              exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
                (Nat.mul_le_mul_left _ hPowLe)
          _ = 2 ^ 53 := by decide
      have hShl : (U64.wrapping_shl (UScalar.cast .U64 ml) (core.convert.num.FromU32U8.from shU8)).val =
          ml.val * 2 ^ (lane.val - 1) := by
        rw [u64_wshl_exact (by rw [hShVal]; omega) (by rw [cast_u64_u32_val, hShVal]; omega),
            cast_u64_u32_val, hShVal]
      have hAddVal : (U64.wrapping_add sum (U64.wrapping_shl (UScalar.cast .U64 ml)
          (core.convert.num.FromU32U8.from shU8))).val = sum.val + ml.val * 2 ^ (lane.val - 1) := by
        rw [u64_wadd_exact (a := sum) (by rw [hShl]; omega), hShl]
      obtain ⟨rl, hrl, hrlCan, hrlCast⟩ := reduce_u62_spec _ (by rw [hAddVal]; omega)
      rw [hrl, bind_ok]
      obtain ⟨st', hst', hst'Val⟩ := array_update_ok st lane rl (by change lane.val < 24; omega)
      rw [hst', bind_ok]
      have hLane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
        usize_wadd_exact (by change lane.val + 1 < 2 ^ 32; omega)
      refine ⟨(st', Usize.wrapping_add lane 1#usize), rfl, by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
      · intro i
        dsimp only; simp only [hst'Val]
        by_cases hi : i.val = lane.val
        · simp [hi, List.getElem_set_self, hrlCan]
        · rw [List.getElem_set_ne (by omega)]; exact hCan i
      · intro i hi
        dsimp only at hi ⊢
        by_cases hOld : i.val < lane.val
        · unfold state24OfArray
          simp only [hst'Val]
          rw [List.getElem_set_ne (by omega)]
          exact hDone i hOld
        · have hiEq : i.val = lane.val := by omega
          unfold state24OfArray intLinear24
          simp only [hst'Val, hiEq, List.getElem_set_self, show lane.val ≠ 0 by omega, ↓reduceIte]
          rw [hrlCast, hAddVal, Nat.cast_add, hSumCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hmlEq]
          unfold state24OfArray
          ring
      · intro i hi
        dsimp only at hi ⊢
        simp only [hst'Val]
        rw [List.getElem_set_ne (by omega)]
        exact hRest i (by omega)
    · intro ⟨st, lane⟩ ⟨_, hlrem, hCan, hDone, _⟩
      dsimp only at hlrem hCan hDone
      have hCond : ¬ (lane < 24#usize) := by show ¬ (lane.val < 24); omega
      unfold pair_forest_w24.internal_linear_24_pool_loop1.body
      simp only [hCond, ↓reduceIte]
      exact ⟨st, rfl, hCan, funext fun i => hDone i (by omega)⟩
  · intro rem ⟨sum, i⟩ ⟨hi, hSum⟩
    dsimp only at hi hSum
    have hLt : i.val < 24 := by omega
    have hCond : i < 24#usize := hLt
    unfold pair_forest_w24.internal_linear_24_pool_loop0.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    rw [array_index_usize_ok st0 i (by change i.val < 24; omega), bind_ok]
    set mi := st0.val[i.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega)
    have hSumLt64 : sum.val + mi.val < 2 ^ 64 := by
      have h24 : sum.val ≤ 24 * P24 := by
        rw [hSum]
        calc (∑ j : Fin 24, if j.val < i.val then elemVal j else 0)
            ≤ ∑ _ : Fin 24, P24 := Finset.sum_le_sum fun j _ => by
              split_ifs
              · exact le_of_lt (hCan0 j)
              · exact Nat.zero_le _
          _ = 24 * P24 := by simp
      have hmi : mi.val < P24 := hCan0 ⟨i.val, by omega⟩
      unfold P24 at h24 hmi; omega
    have hAdd : (U64.wrapping_add sum (UScalar.cast .U64 mi)).val = sum.val + mi.val := by
      rw [u64_wadd_exact (by rw [cast_u64_u32_val]; exact hSumLt64), cast_u64_u32_val]
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wadd_exact (by change i.val + 1 < 2 ^ 32; omega)
    refine ⟨(U64.wrapping_add sum (UScalar.cast .U64 mi), Usize.wrapping_add i 1#usize), rfl,
      by change (Usize.wrapping_add i 1#usize).val + rem = 24; rw [hi1]; omega, ?_⟩
    dsimp only
    rw [hAdd, hSum, hi1]
    have hSplit : ∀ j : Fin 24,
        (if j.val < i.val + 1 then elemVal j else 0) =
        (if j.val < i.val then elemVal j else 0) +
        (if j = ⟨i.val, by omega⟩ then mi.val else 0) := by
      intro j
      by_cases hlt : j.val < i.val
      · have hne : j ≠ ⟨i.val, by omega⟩ := fun h => by
          have hEqVal : j.val = i.val := congrArg Fin.val h
          omega
        simp [hlt, show j.val < i.val + 1 by omega, hne]
      · by_cases heq : j.val = i.val
        · have hjEq : j = ⟨i.val, by omega⟩ := Fin.ext heq
          subst hjEq
          simp [elemVal, mi]
        · have hne : j ≠ ⟨i.val, by omega⟩ := fun h => heq (congrArg Fin.val h)
          simp [hlt, show ¬ (j.val < i.val + 1) by omega, hne]
    simp_rw [hSplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  · intro ⟨sum, i⟩ ⟨hi, hSum⟩
    dsimp only at hi hSum
    have hi24 : i.val = 24 := by omega
    have hCond : ¬ (i < 24#usize) := by show ¬ (i.val < 24); omega
    unfold pair_forest_w24.internal_linear_24_pool_loop0.body
    simp only [hCond, ↓reduceIte]
    refine ⟨sum, rfl, ?_⟩
    rw [hSum]
    apply Finset.sum_congr rfl
    intro j _
    simp [hi24, j.isLt]

/-- Exact specification of `full_round_24_pool` on canonical 24-limb states and canonical round constants. -/
theorem full_round_24_pool_spec (st0 : Array aspis_core.field.M31 24#usize)
    (rc : Array U32 24#usize) (hCan0 : StateCanonical st0)
    (hRcCan : ∀ i : Fin 24, (rc.val[i.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)).val < P24) :
    ∃ st2 : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.full_round_24_pool st0 rc = .ok st2 ∧
      StateCanonical st2 ∧
      state24OfArray st2 = fullRound24 (fun i =>
        ((rc.val[i.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)).val : M24))
        (state24OfArray st0) := by
  unfold pair_forest_w24.full_round_24_pool
  let P : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
    let st := p.1
    let i := p.2
    i.val + rem = 24 ∧
    StateCanonical st ∧
    (∀ j : Fin 24, j.val < i.val →
      state24OfArray st j = (state24OfArray st0 j +
        ((rc.val[j.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)).val : M24)) ^ 5) ∧
    (∀ j : Fin 24, i.val ≤ j.val →
      st.val[j.val]'(by have h := st.property; change st.val.length = 24 at h; omega) =
      st0.val[j.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega))
  have hLoop := aeneas_loop_spec
    (fun (st, i) => pair_forest_w24.full_round_24_pool_loop.body rc st i)
    P
    (fun st1 => StateCanonical st1 ∧ state24OfArray st1 = fun j : Fin 24 =>
      (state24OfArray st0 j +
        ((rc.val[j.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)).val : M24)) ^ 5)
    ?_ ?_ 24 (st0, 0#usize)
    ⟨rfl, hCan0, fun j hj => by change j.val < 0 at hj; omega, fun j _ => rfl⟩
  · obtain ⟨st1, hL, _, hSt1⟩ := hLoop
    unfold pair_forest_w24.full_round_24_pool_loop
    rw [hL, bind_ok]
    obtain ⟨st2, hExt, hCan2, hExtEq⟩ := external_linear_24_pool_spec st1
    rw [hExt]
    exact ⟨st2, rfl, hCan2, by rw [hExtEq, hSt1]; rfl⟩
  · intro rem ⟨st, i⟩ ⟨hi, hCan, hDone, hRest⟩
    dsimp only at hi hCan hDone hRest
    have hLt : i.val < 24 := by omega
    have hCond : i < 24#usize := hLt
    unfold pair_forest_w24.full_round_24_pool_loop.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    rw [array_index_usize_ok st i (by change i.val < 24; omega), bind_ok]
    rw [array_index_usize_ok rc i (by change i.val < 24; omega), bind_ok]
    set mi := st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set rci := rc.val[i.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)
    have hmiEq : mi = st0.val[i.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) :=
      hRest ⟨i.val, by omega⟩ (le_refl _)
    obtain ⟨m1, hm1, hm1Can, hm1Cast⟩ := m31_add_spec (hCan ⟨i.val, by omega⟩) (hRcCan ⟨i.val, by omega⟩)
    rw [hm1, bind_ok]
    obtain ⟨m2, hm2, hm2Can, hm2Cast⟩ := sbox5_pool_spec hm1Can
    rw [hm2, bind_ok]
    obtain ⟨st', hst', hst'Val⟩ := array_update_ok st i m2 (by change i.val < 24; omega)
    rw [hst', bind_ok]
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wadd_exact (by change i.val + 1 < 2 ^ 32; omega)
    refine ⟨(st', Usize.wrapping_add i 1#usize), rfl, by dsimp only; omega, ?_, ?_, ?_⟩
    · intro j
      dsimp only; simp only [hst'Val]
      by_cases hj : j.val = i.val
      · simp [hj, List.getElem_set_self, hm2Can]
      · rw [List.getElem_set_ne (by omega)]; exact hCan j
    · intro j hj
      dsimp only at hj ⊢
      by_cases hOld : j.val < i.val
      · unfold state24OfArray; simp only [hst'Val]; rw [List.getElem_set_ne (by omega)]; exact hDone j hOld
      · have hjEq : j.val = i.val := by omega
        unfold state24OfArray
        simp only [hst'Val, hjEq, List.getElem_set_self, hm2Cast, hm1Cast]
        change ((mi.val : M24) + ((rc.val[i.val]'_).val : M24)) ^ 5 = _
        rw [hmiEq]
    · intro j hj
      dsimp only at hj ⊢
      simp only [hst'Val]; rw [List.getElem_set_ne (by omega)]; exact hRest j (by omega)
  · intro ⟨st, i⟩ ⟨hi, hCan, hDone, _⟩
    dsimp only at hi hCan hDone
    have hCond : ¬ (i < 24#usize) := by show ¬ (i.val < 24); omega
    unfold pair_forest_w24.full_round_24_pool_loop.body
    simp only [hCond, ↓reduceIte]
    exact ⟨st, rfl, hCan, funext fun j => hDone j (by omega)⟩

/-- Exact specification of `internal_round_24_pool` on canonical 24-limb states. -/
theorem internal_round_24_pool_spec (st0 : Array aspis_core.field.M31 24#usize)
    (rc : U32) (hCan0 : StateCanonical st0) (hRcCan : rc.val < P24) :
    ∃ st2 : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.internal_round_24_pool st0 rc = .ok st2 ∧
      StateCanonical st2 ∧
      state24OfArray st2 = internalRound24 (rc.val : M24) (state24OfArray st0) := by
  unfold pair_forest_w24.internal_round_24_pool
  rw [array_index_usize_ok st0 0#usize (by decide), bind_ok]
  have hCan0_0 : (st0.val[(0#usize).val]'(by have h := st0.property; change 0 < st0.val.length; change st0.val.length = 24 at h; omega)).val < P24 :=
    hCan0 ⟨0, by decide⟩
  obtain ⟨m1, hm1, hm1Can, hm1Cast⟩ := m31_add_spec hCan0_0 hRcCan
  rw [hm1, bind_ok]
  obtain ⟨m2, hm2, hm2Can, hm2Cast⟩ := sbox5_pool_spec hm1Can
  rw [hm2, bind_ok]
  obtain ⟨st1, hst1, hst1Val⟩ := array_update_ok st0 0#usize m2 (by decide)
  rw [hst1, bind_ok]
  have hCan1 : StateCanonical st1 := by
    intro j
    simp only [hst1Val]
    by_cases hj : j.val = 0
    · simp [hj, List.getElem_set_self, hm2Can]
    · rw [List.getElem_set_ne (by change 0 ≠ j.val; omega)]; exact hCan0 j
  obtain ⟨st2, hInt, hCan2, hIntEq⟩ := internal_linear_24_pool_spec st1 hCan1
  rw [hInt]
  refine ⟨st2, rfl, hCan2, ?_⟩
  rw [hIntEq]
  unfold internalRound24
  congr 1
  funext j
  unfold state24OfArray
  simp only [hst1Val]
  by_cases hj : j.val = 0
  · simp [hj, List.getElem_set_self, hm2Cast, hm1Cast]
  · simp only [hj, ↓reduceIte]; rw [List.getElem_set_ne (by change 0 ≠ j.val; omega)]

/-! ### Exact Constant Table Agreement Between `AspisV2Pool` and `P6/Parameters.lean` -/

private theorem ext_initial_rc_match (r : Fin 4) (i : Fin 24) :
    let arr := aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val[r.val]'(by
      have h := aspis_statement.poseidon24.EXTERNAL_INITIAL_24.property
      change aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val.length = 4 at h; omega)
    let v := arr.val[i.val]'(by have h := arr.property; change arr.val.length = 24 at h; omega)
    v.val < P24 ∧ (v.val : M24) = extRc24 r.val i := by
  have hNat :
      ∀ (r : Fin 4) (i : Fin 24),
        let arr := aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val[r.val]'(by
          have h := aspis_statement.poseidon24.EXTERNAL_INITIAL_24.property
          change aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val.length = 4 at h; omega)
        let v := arr.val[i.val]'(by have h := arr.property; change arr.val.length = 24 at h; omega)
        v.val < P24 ∧ v.val = (V2.Sound.IOP.Payment.fullConstants[r.val]?.getD [])[i.val]?.getD 0 := by
    unfold aspis_statement.poseidon24.EXTERNAL_INITIAL_24 V2.Sound.IOP.Payment.fullConstants P24
    decide
  obtain ⟨h1, h2⟩ := hNat r i
  exact ⟨h1, by unfold extRc24; rw [h2]⟩

private theorem ext_final_rc_match (r : Fin 4) (i : Fin 24) :
    let arr := aspis_statement.poseidon24.EXTERNAL_FINAL_24.val[r.val]'(by
      have h := aspis_statement.poseidon24.EXTERNAL_FINAL_24.property
      change aspis_statement.poseidon24.EXTERNAL_FINAL_24.val.length = 4 at h; omega)
    let v := arr.val[i.val]'(by have h := arr.property; change arr.val.length = 24 at h; omega)
    v.val < P24 ∧ (v.val : M24) = extRc24 (4 + r.val) i := by
  have hNat :
      ∀ (r : Fin 4) (i : Fin 24),
        let arr := aspis_statement.poseidon24.EXTERNAL_FINAL_24.val[r.val]'(by
          have h := aspis_statement.poseidon24.EXTERNAL_FINAL_24.property
          change aspis_statement.poseidon24.EXTERNAL_FINAL_24.val.length = 4 at h; omega)
        let v := arr.val[i.val]'(by have h := arr.property; change arr.val.length = 24 at h; omega)
        v.val < P24 ∧ v.val = (V2.Sound.IOP.Payment.fullConstants[4 + r.val]?.getD [])[i.val]?.getD 0 := by
    unfold aspis_statement.poseidon24.EXTERNAL_FINAL_24 V2.Sound.IOP.Payment.fullConstants P24
    decide
  obtain ⟨h1, h2⟩ := hNat r i
  exact ⟨h1, by unfold extRc24; rw [h2]⟩

private theorem internal_rc_match (r : Fin 22) :
    let v := aspis_statement.poseidon24.INTERNAL_24.val[r.val]'(by
      have h := aspis_statement.poseidon24.INTERNAL_24.property
      change aspis_statement.poseidon24.INTERNAL_24.val.length = 22 at h; omega)
    v.val < P24 ∧ (v.val : M24) = intRc24 r.val := by
  have hNat :
      ∀ (r : Fin 22),
        let v := aspis_statement.poseidon24.INTERNAL_24.val[r.val]'(by
          have h := aspis_statement.poseidon24.INTERNAL_24.property
          change aspis_statement.poseidon24.INTERNAL_24.val.length = 22 at h; omega)
        v.val < P24 ∧ v.val = V2.Sound.IOP.Payment.partialConstants[r.val]?.getD 0 := by
    unfold aspis_statement.poseidon24.INTERNAL_24 V2.Sound.IOP.Payment.partialConstants P24
    decide
  obtain ⟨h1, h2⟩ := hNat r
  exact ⟨h1, by unfold intRc24; rw [h2]⟩

/-- Unconditional specification of pinned `AspisV2Pool.pair_forest_w24.permute24_pool`:
for ANY 24-limb `M31` array `st`, `permute24_pool st` succeeds with a canonical output `stOut`
whose `State24` equals `permute24 (state24OfArray st)`. -/
theorem permute24_pool_spec (st : Array aspis_core.field.M31 24#usize) :
    ∃ stOut : Array aspis_core.field.M31 24#usize,
      pair_forest_w24.permute24_pool st = .ok stOut ∧
      StateCanonical stOut ∧
      state24OfArray stOut = permute24 (state24OfArray st) := by
  unfold pair_forest_w24.permute24_pool
  obtain ⟨st1, hExt, hCan1, hEq1⟩ := external_linear_24_pool_spec st
  rw [hExt, bind_ok]
  -- Loop 0: 4 initial full rounds
  let P0 : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
    p.2.val + rem = 4 ∧ StateCanonical p.1 ∧
    applyFullRounds24 p.2.val rem (state24OfArray p.1) = applyFullRounds24 0 4 (extLinear24 (state24OfArray st))
  have hL0 := aeneas_loop_spec
    (fun (s, r) => pair_forest_w24.permute24_pool_loop0.body s r)
    P0 (fun s => StateCanonical s ∧ state24OfArray s = applyFullRounds24 0 4 (extLinear24 (state24OfArray st)))
    ?_ ?_ 4 (st1, 0#usize) ⟨rfl, hCan1, by dsimp only; rw [hEq1]; rfl⟩
  · obtain ⟨st2, h2, hCan2, hEq2⟩ := hL0
    unfold pair_forest_w24.permute24_pool_loop0
    rw [h2, bind_ok]
    -- Loop 1: 22 internal rounds
    let P1 : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
      p.2.val + rem = 22 ∧ StateCanonical p.1 ∧
      applyInternalRounds24 p.2.val rem (state24OfArray p.1) =
        applyInternalRounds24 0 22 (applyFullRounds24 0 4 (extLinear24 (state24OfArray st)))
    have hL1 := aeneas_loop_spec
      (fun (s, r) => pair_forest_w24.permute24_pool_loop1.body s r)
      P1 (fun s => StateCanonical s ∧ state24OfArray s =
        applyInternalRounds24 0 22 (applyFullRounds24 0 4 (extLinear24 (state24OfArray st))))
      ?_ ?_ 22 (st2, 0#usize) ⟨rfl, hCan2, by dsimp only; rw [hEq2]; rfl⟩
    · obtain ⟨st3, h3, hCan3, hEq3⟩ := hL1
      unfold pair_forest_w24.permute24_pool_loop1
      rw [h3, bind_ok]
      -- Loop 2: 4 final full rounds
      let P2 : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
        p.2.val + rem = 4 ∧ StateCanonical p.1 ∧
        applyFullRounds24 (4 + p.2.val) rem (state24OfArray p.1) =
          permute24 (state24OfArray st)
      have hL2 := aeneas_loop_spec
        (fun (s, r) => pair_forest_w24.permute24_pool_loop2.body s r)
        P2 (fun s => StateCanonical s ∧ state24OfArray s = permute24 (state24OfArray st))
        ?_ ?_ 4 (st3, 0#usize) ⟨rfl, hCan3, by dsimp only; unfold permute24; rw [hEq3]; rfl⟩
      · unfold pair_forest_w24.permute24_pool_loop2
        exact hL2
      · intro rem ⟨s, r⟩ ⟨hr, hCan, hInv⟩
        dsimp only at hr hCan hInv
        have hLt : r.val < 4 := by omega
        have hCond : r < 4#usize := hLt
        unfold pair_forest_w24.permute24_pool_loop2.body
        simp only [hCond, ↓reduceIte, lift, bind_ok]
        rw [array_index_usize_ok aspis_statement.poseidon24.EXTERNAL_FINAL_24 r (by change r.val < 4; omega), bind_ok]
        have hRcCan : ∀ i : Fin 24, _ < P24 := fun i => (ext_final_rc_match ⟨r.val, hLt⟩ i).1
        obtain ⟨s', hs', hCan', hEq'⟩ := full_round_24_pool_spec s _ hCan hRcCan
        rw [hs', bind_ok]
        have hr1 : (Usize.wrapping_add r 1#usize).val = r.val + 1 :=
          usize_wadd_exact (by change r.val + 1 < 2 ^ 32; omega)
        refine ⟨(s', Usize.wrapping_add r 1#usize), rfl, by dsimp only; omega, hCan', ?_⟩
        dsimp only
        rw [hEq', hr1]
        have hFun : (fun i : Fin 24 =>
            (((aspis_statement.poseidon24.EXTERNAL_FINAL_24.val[r.val]'(by
              have h := aspis_statement.poseidon24.EXTERNAL_FINAL_24.property
              change aspis_statement.poseidon24.EXTERNAL_FINAL_24.val.length = 4 at h; omega)).val[i.val]'(by
              have h := (aspis_statement.poseidon24.EXTERNAL_FINAL_24.val[r.val]'(by
                have h := aspis_statement.poseidon24.EXTERNAL_FINAL_24.property
                change aspis_statement.poseidon24.EXTERNAL_FINAL_24.val.length = 4 at h; omega)).property
              change _ = 24 at h; omega)).val : M24)) = extRc24 (4 + r.val) :=
          funext fun i => (ext_final_rc_match ⟨r.val, hLt⟩ i).2
        rw [hFun, show 4 + (r.val + 1) = (4 + r.val) + 1 by omega]
        exact hInv
      · intro ⟨s, r⟩ ⟨hr, hCan, hInv⟩
        dsimp only at hr hCan hInv
        have hCond : ¬ (r < 4#usize) := by show ¬ (r.val < 4); omega
        unfold pair_forest_w24.permute24_pool_loop2.body
        simp only [hCond, ↓reduceIte]
        exact ⟨s, rfl, hCan, by simpa [applyFullRounds24] using hInv⟩
    · intro rem ⟨s, r⟩ ⟨hr, hCan, hInv⟩
      dsimp only at hr hCan hInv
      have hLt : r.val < 22 := by omega
      have hCond : r < 22#usize := hLt
      unfold pair_forest_w24.permute24_pool_loop1.body
      simp only [hCond, ↓reduceIte, lift, bind_ok]
      rw [array_index_usize_ok aspis_statement.poseidon24.INTERNAL_24 r (by change r.val < 22; omega), bind_ok]
      obtain ⟨hRcCan, hRcEq⟩ := internal_rc_match ⟨r.val, hLt⟩
      obtain ⟨s', hs', hCan', hEq'⟩ := internal_round_24_pool_spec s _ hCan hRcCan
      rw [hs', bind_ok]
      have hr1 : (Usize.wrapping_add r 1#usize).val = r.val + 1 :=
        usize_wadd_exact (by change r.val + 1 < 2 ^ 32; omega)
      refine ⟨(s', Usize.wrapping_add r 1#usize), rfl, by dsimp only; omega, hCan', ?_⟩
      dsimp only
      rw [hEq', hRcEq, hr1]
      exact hInv
    · intro ⟨s, r⟩ ⟨hr, hCan, hInv⟩
      dsimp only at hr hCan hInv
      have hCond : ¬ (r < 22#usize) := by show ¬ (r.val < 22); omega
      unfold pair_forest_w24.permute24_pool_loop1.body
      simp only [hCond, ↓reduceIte]
      exact ⟨s, rfl, hCan, by simpa [applyInternalRounds24] using hInv⟩
  · intro rem ⟨s, r⟩ ⟨hr, hCan, hInv⟩
    dsimp only at hr hCan hInv
    have hLt : r.val < 4 := by omega
    have hCond : r < 4#usize := hLt
    unfold pair_forest_w24.permute24_pool_loop0.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    rw [array_index_usize_ok aspis_statement.poseidon24.EXTERNAL_INITIAL_24 r (by change r.val < 4; omega), bind_ok]
    have hRcCan : ∀ i : Fin 24, _ < P24 := fun i => (ext_initial_rc_match ⟨r.val, hLt⟩ i).1
    obtain ⟨s', hs', hCan', hEq'⟩ := full_round_24_pool_spec s _ hCan hRcCan
    rw [hs', bind_ok]
    have hr1 : (Usize.wrapping_add r 1#usize).val = r.val + 1 :=
      usize_wadd_exact (by change r.val + 1 < 2 ^ 32; omega)
    refine ⟨(s', Usize.wrapping_add r 1#usize), rfl, by dsimp only; omega, hCan', ?_⟩
    dsimp only
    rw [hEq', hr1]
    have hFun : (fun i : Fin 24 =>
        (((aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val[r.val]'(by
          have h := aspis_statement.poseidon24.EXTERNAL_INITIAL_24.property
          change aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val.length = 4 at h; omega)).val[i.val]'(by
          have h := (aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val[r.val]'(by
            have h := aspis_statement.poseidon24.EXTERNAL_INITIAL_24.property
            change aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val.length = 4 at h; omega)).property
          change _ = 24 at h; omega)).val : M24)) = extRc24 r.val :=
      funext fun i => (ext_initial_rc_match ⟨r.val, hLt⟩ i).2
    rw [hFun]
    exact hInv
  · intro ⟨s, r⟩ ⟨hr, hCan, hInv⟩
    dsimp only at hr hCan hInv
    have hCond : ¬ (r < 4#usize) := by show ¬ (r.val < 4); omega
    unfold pair_forest_w24.permute24_pool_loop0.body
    simp only [hCond, ↓reduceIte]
    exact ⟨s, rfl, hCan, by simpa [applyFullRounds24] using hInv⟩

private theorem digest_from_state_24_spec (st : Array aspis_core.field.M31 24#usize) :
    ∃ d : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.digest_from_state_24 st = .ok d ∧
      digest24OfArray d = digestOfState24 (state24OfArray st) ∧
      (StateCanonical st → DigestCanonical d) := by
  unfold pair_forest_w24.digest_from_state_24
  rw [array_index_usize_ok st 0#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 1#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 2#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 3#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 4#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 5#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 6#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 7#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 8#usize (by decide), bind_ok]
  rw [array_index_usize_ok st 9#usize (by decide), bind_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · funext i
    unfold digest24OfArray digestOfState24 state24OfArray
    fin_cases i <;> rfl
  · intro hCan i
    fin_cases i
    · exact hCan ⟨0, by decide⟩
    · exact hCan ⟨1, by decide⟩
    · exact hCan ⟨2, by decide⟩
    · exact hCan ⟨3, by decide⟩
    · exact hCan ⟨4, by decide⟩
    · exact hCan ⟨5, by decide⟩
    · exact hCan ⟨6, by decide⟩
    · exact hCan ⟨7, by decide⟩
    · exact hCan ⟨8, by decide⟩
    · exact hCan ⟨9, by decide⟩


/-! ## 4b. Equivalence Between `DigestCanonical ∧ digest24OfArray = d` and `DigestM31Match` -/

theorem digestM31Match_iff (a : Array aspis_core.field.M31 10#usize) (d : Digest24) :
    V2.Refine.OnlineProof.DigestM31Match a d ↔ DigestCanonical a ∧ digest24OfArray a = d := by
  constructor
  · intro hM
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · obtain ⟨m, hm, hCan, _⟩ := hM i
      have hlt : i.val < a.val.length := by have h := a.property; change a.val.length = 10 at h; omega
      have hmEq : a.val[i.val]'hlt = m := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt]; exact hm)
      rw [hmEq]; exact hCan
    · obtain ⟨m, hm, _, hAbs⟩ := hM i
      have hlt : i.val < a.val.length := by have h := a.property; change a.val.length = 10 at h; omega
      have hmEq : a.val[i.val]'hlt = m := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt]; exact hm)
      unfold digest24OfArray
      rw [hmEq]; exact hAbs
  · rintro ⟨hCan, hEq⟩ i
    have hlt : i.val < a.val.length := by have h := a.property; change a.val.length = 10 at h; omega
    refine ⟨a.val[i.val]'hlt, List.getElem?_eq_getElem hlt, hCan i, ?_⟩
    have hi := congrFun hEq i
    exact hi

theorem digestM31Match_of_canonical {a : Array aspis_core.field.M31 10#usize} {d : Digest24}
    (hCan : DigestCanonical a) (hEq : digest24OfArray a = d) :
    V2.Refine.OnlineProof.DigestM31Match a d :=
  (digestM31Match_iff a d).mpr ⟨hCan, hEq⟩
private theorem bind_step_ok {α β : Type} {x : Result α} {a : α} {f : α → Result β}
    (hx : x = .ok a) : (do let y ← x; f y) = f a := by
  rw [hx, bind_ok]

private theorem array_index_usize_ok_nat {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (k : Nat) (hk : i.val = k) (hi : k < n.val) :
    Array.index_usize a i = .ok (a.val[k]'(by have h := a.property; omega)) := by
  subst hk
  exact array_index_usize_ok a i hi

theorem merkle_node_compress_24_pool_spec
    (l r : Array aspis_core.field.M31 10#usize) :
    ∃ out : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.merkle_node_compress_24_pool l r = .ok out ∧
      DigestCanonical out ∧
      digest24OfArray out = modelPoseidon24Ops.nodeCompress (digest24OfArray l) (digest24OfArray r) := by
  -- Evaluate the two slice copies on the 24-element zero array cleanly
  have hRepVal : (Array.repeat 24#usize aspis_core.field.M31.ZERO).val =
      List.replicate 24 aspis_core.field.M31.ZERO := by
    unfold Array.repeat
    exact array_from_val _ _
  have hCopy1 :
      ∃ (s : Slice aspis_core.field.M31)
        (back1 : Slice aspis_core.field.M31 → Array aspis_core.field.M31 24#usize)
        (s2 : Slice aspis_core.field.M31),
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.M31))
          (Array.repeat 24#usize aspis_core.field.M31.ZERO) { «end» := 10#usize } = .ok (s, back1) ∧
        core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
          s (Array.to_slice l) = .ok s2 ∧
        (back1 s2).val = l.val ++ List.replicate 14 aspis_core.field.M31.ZERO := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      core.slice.index.Slice.index_mut core.slice.Slice.copy_from_slice Array.to_slice
    dsimp only
    have hUsizeMax : 24 ≤ Usize.max := le_trans (by decide : 24 ≤ 2 ^ 32 - 1) usize_max_ge_32
    have hLe1 : (10#usize).val ≤ (Slice.from (Array.repeat 24#usize aspis_core.field.M31.ZERO).val
        (by rw [hRepVal]; simpa using hUsizeMax)).length := by
      change 10 ≤ (Array.repeat 24#usize aspis_core.field.M31.ZERO).val.length
      rw [hRepVal]; decide
    simp only [hLe1, ↓reduceIte, bind_tc_ok]
    have hSlice1Val : List.slice 0 (10#usize).val (Array.repeat 24#usize aspis_core.field.M31.ZERO).val =
        List.replicate 10 aspis_core.field.M31.ZERO := by
      rw [hRepVal]; rfl
    refine ⟨_, _, Slice.from l.val (by rw [l.property]; exact le_trans (by decide : 10 ≤ 2 ^ 32 - 1) usize_max_ge_32), rfl, ?_, ?_⟩
    · rw [ite_eq_left_iff]
      intro hNe
      exfalso
      apply hNe
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val]
      rw [hSlice1Val, List.length_replicate, l.property]; rfl
    · unfold Array.from_slice
      simp only [Slice.from_val]
      have hSetVal : (Array.repeat 24#usize aspis_core.field.M31.ZERO).val.setSlice! 0 l.val =
          l.val ++ List.replicate 14 aspis_core.field.M31.ZERO := by
        rw [hRepVal]
        simp only [List.setSlice!]
        have hl : l.val.length = 10 := l.property
        simp [hl]
      have hSetLen : ((Array.repeat 24#usize aspis_core.field.M31.ZERO).val.setSlice! 0 l.val).length = (24#usize).val := by
        rw [hSetVal, List.length_append, l.property, List.length_replicate]; rfl
      simp only [hSetLen, ↓reduceDIte]
      rw [array_from_val, hSetVal]
  obtain ⟨s, back1, s2, hIdx1, hS2, hst1Val⟩ := hCopy1
  set st1 := back1 s2
  have hCopy2 :
      ∃ (s3 : Slice aspis_core.field.M31)
        (back2 : Slice aspis_core.field.M31 → Array aspis_core.field.M31 24#usize)
        (s5 : Slice aspis_core.field.M31),
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.M31))
          st1 { start := 10#usize, «end» := 20#usize } = .ok (s3, back2) ∧
        core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
          s3 (Array.to_slice r) = .ok s5 ∧
        (back2 s5).val = l.val ++ r.val ++ List.replicate 4 aspis_core.field.M31.ZERO := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      core.slice.index.Slice.index_mut core.slice.Slice.copy_from_slice Array.to_slice
    dsimp only
    have hLenSt1 : st1.val.length = 24 := by
      have h := st1.property; change st1.val.length = 24 at h; exact h
    have hUsizeMax : 24 ≤ Usize.max := le_trans (by decide : 24 ≤ 2 ^ 32 - 1) usize_max_ge_32
    have hCond2a : 10#usize ≤ 20#usize := (UScalar.le_equiv _ _).mpr (by decide)
    have hCond2b : (20#usize).val ≤ (Slice.from st1.val (by omega)).length := by
      simp only [Slice.length, Slice.from_val]; change 20 ≤ st1.val.length; omega
    simp only [hCond2a, hCond2b, and_self, ↓reduceIte, bind_tc_ok]
    have hSlice2Len : (List.slice (10#usize).val (20#usize).val st1.val).length = 10 := by
      simp [List.slice, hLenSt1]
    refine ⟨_, _, Slice.from r.val (by rw [r.property]; exact le_trans (by decide : 10 ≤ 2 ^ 32 - 1) usize_max_ge_32), rfl, ?_, ?_⟩
    · rw [ite_eq_left_iff]
      intro hNe
      exfalso
      apply hNe
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val]
      rw [hSlice2Len, r.property]; rfl
    · unfold Array.from_slice
      simp only [Slice.from_val]
      have hSetVal2 : st1.val.setSlice! (10#usize).val r.val =
          l.val ++ r.val ++ List.replicate 4 aspis_core.field.M31.ZERO := by
        rw [hst1Val]
        simp only [List.setSlice!]
        have hl : l.val.length = 10 := l.property
        have hr : r.val.length = 10 := r.property
        have h10 : (10#usize).val = 10 := rfl
        rw [h10, List.length_append, hl, List.length_replicate, hr]
        rw [show min 10 (10 + 14 - 10) = 10 by decide]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [List.take_of_length_le (by omega)]
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl]
        rw [show 10 + 10 - 10 = 10 by decide, List.drop_replicate]
      have hSetLen2 : (st1.val.setSlice! (10#usize).val r.val).length = (24#usize).val := by
        rw [hSetVal2, List.length_append, List.length_append, l.property, r.property, List.length_replicate]; rfl
      simp only [hSetLen2, ↓reduceDIte]
      rw [array_from_val, hSetVal2]
  obtain ⟨s3, back2, s5, hIdx2, hS5, hst2Val⟩ := hCopy2
  set st2 := back2 s5
  have hExec : pair_forest_w24.merkle_node_compress_24_pool l r =
      (do
        let st3 ← Array.update st2 23#usize aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
        let st4 ← pair_forest_w24.permute24_pool st3
        pair_forest_w24.digest_from_state_24 st4) := by
    unfold pair_forest_w24.merkle_node_compress_24_pool
    refine (bind_step_ok hIdx1).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice l) = .ok (Array.to_slice l) from rfl)).trans ?_
    refine (bind_step_ok hS2).trans ?_
    refine (bind_step_ok hIdx2).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice r) = .ok (Array.to_slice r) from rfl)).trans ?_
    refine (bind_step_ok hS5).trans ?_
    rfl
  rw [hExec]
  obtain ⟨st3, hst3, hst3Val⟩ := array_update_ok st2 23#usize
    aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK (by decide)
  rw [hst3, bind_ok]
  obtain ⟨st4, hPerm, hCan4, hPermEq⟩ := permute24_pool_spec st3
  rw [hPerm, bind_ok]
  obtain ⟨out, hDig, hDigEq, hDigCan⟩ := digest_from_state_24_spec st4
  rw [hDig]
  refine ⟨out, rfl, hDigCan hCan4, ?_⟩
  rw [hDigEq, hPermEq, modelNodeCompress_eq_permute24]
  apply congrArg digestOfState24
  apply congrArg permute24
  funext i
  unfold state24OfArray digest24OfArray
  have hlLen : l.val.length = 10 := l.property
  have hrLen : r.val.length = 10 := r.property
  have hTweak : aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val = 0x41531005 := by
    unfold aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK; rfl
  have hZero : aspis_core.field.M31.ZERO.val = 0 := by
    unfold aspis_core.field.M31.ZERO; rfl
  simp only [hst3Val]
  by_cases h23 : i.val = 23
  · simp [h23, List.getElem_set_self, hTweak]
  · rw [List.getElem_set_ne (by change 23 ≠ i.val; omega)]
    by_cases h10 : i.val < 10
    · simp only [h10, ↓reduceDIte]
      simp [hst2Val, List.getElem_append_left, hlLen, h10]
    · by_cases h20 : i.val < 20
      · simp only [h10, h20, ↓reduceDIte]
        have h1 : (l.val ++ r.val).length = 20 := by rw [List.length_append, hlLen, hrLen]
        simp only [hst2Val]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp [hlLen]
      · simp only [h10, h20, h23, ↓reduceDIte, ↓reduceIte]
        have h1 : (l.val ++ r.val).length = 20 := by rw [List.length_append, hlLen, hrLen]
        simp only [hst2Val]
        rw [List.getElem_append_right (by omega), List.getElem_replicate]
        simp [hZero]

theorem merkle_node_compress_24_pool_match
    (l r : Array aspis_core.field.M31 10#usize) :
    ∃ out : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.merkle_node_compress_24_pool l r = .ok out ∧
      V2.Refine.OnlineProof.DigestM31Match out
        (modelPoseidon24Ops.nodeCompress (digest24OfArray l) (digest24OfArray r)) := by
  obtain ⟨out, hOk, hCan, hEq⟩ := merkle_node_compress_24_pool_spec l r
  exact ⟨out, hOk, digestM31Match_of_canonical hCan hEq⟩

/-- Unconditional Option B3 specification of pinned `V2-PIN-5`
`AspisV2Pool.pair_forest_w24.pair_leaf_compress_24_pool`: for ANY two 10-limb `M31` arrays
`first`, `second` and occupancy bit `occ : Bool`, returns a canonical digest matching
`pairLeafCompress24 modelPoseidon24Ops (digest24OfArray first) (digest24OfArray second) occ`. -/
theorem pair_leaf_compress_24_pool_spec
    (first second : Array aspis_core.field.M31 10#usize) (occ : Bool) :
    ∃ out : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.pair_leaf_compress_24_pool first second occ = .ok out ∧
      DigestCanonical out ∧
      digest24OfArray out =
        pairLeafCompress24 modelPoseidon24Ops (digest24OfArray first) (digest24OfArray second) occ := by
  have hRepVal : (Array.repeat 24#usize aspis_core.field.M31.ZERO).val =
      List.replicate 24 aspis_core.field.M31.ZERO := by
    unfold Array.repeat; exact array_from_val _ _
  have hCopy1 :
      ∃ (s : Slice aspis_core.field.M31)
        (back1 : Slice aspis_core.field.M31 → Array aspis_core.field.M31 24#usize)
        (s2 : Slice aspis_core.field.M31),
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.M31))
          (Array.repeat 24#usize aspis_core.field.M31.ZERO) { «end» := 10#usize } = .ok (s, back1) ∧
        core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
          s (Array.to_slice first) = .ok s2 ∧
        (back1 s2).val = first.val ++ List.replicate 14 aspis_core.field.M31.ZERO := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      core.slice.index.Slice.index_mut core.slice.Slice.copy_from_slice Array.to_slice
    dsimp only
    have hUsizeMax : 24 ≤ Usize.max := le_trans (by decide : 24 ≤ 2 ^ 32 - 1) usize_max_ge_32
    have hLe1 : (10#usize).val ≤ (Slice.from (Array.repeat 24#usize aspis_core.field.M31.ZERO).val
        (by rw [hRepVal]; simpa using hUsizeMax)).length := by
      change 10 ≤ (Array.repeat 24#usize aspis_core.field.M31.ZERO).val.length
      rw [hRepVal]; decide
    simp only [hLe1, ↓reduceIte, bind_tc_ok]
    have hSlice1Val : List.slice 0 (10#usize).val (Array.repeat 24#usize aspis_core.field.M31.ZERO).val =
        List.replicate 10 aspis_core.field.M31.ZERO := by rw [hRepVal]; rfl
    refine ⟨_, _, Slice.from first.val (by rw [first.property]; exact le_trans (by decide : 10 ≤ 2 ^ 32 - 1) usize_max_ge_32), rfl, ?_, ?_⟩
    · rw [ite_eq_left_iff]; intro hNe; exfalso; apply hNe
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val]
      rw [hSlice1Val, List.length_replicate, first.property]; rfl
    · unfold Array.from_slice; simp only [Slice.from_val]
      have hSetVal : (Array.repeat 24#usize aspis_core.field.M31.ZERO).val.setSlice! 0 first.val =
          first.val ++ List.replicate 14 aspis_core.field.M31.ZERO := by
        rw [hRepVal]; simp only [List.setSlice!]; have hf : first.val.length = 10 := first.property; simp [hf]
      have hSetLen : ((Array.repeat 24#usize aspis_core.field.M31.ZERO).val.setSlice! 0 first.val).length = (24#usize).val := by
        rw [hSetVal, List.length_append, first.property, List.length_replicate]; rfl
      simp only [hSetLen, ↓reduceDIte]; rw [array_from_val, hSetVal]
  obtain ⟨s, back1, s2, hIdx1, hS2, hst1Val⟩ := hCopy1
  set st1 := back1 s2
  have hCopy2 :
      ∃ (s3 : Slice aspis_core.field.M31)
        (back2 : Slice aspis_core.field.M31 → Array aspis_core.field.M31 24#usize)
        (s5 : Slice aspis_core.field.M31),
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.M31))
          st1 { start := 10#usize, «end» := 20#usize } = .ok (s3, back2) ∧
        core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
          s3 (Array.to_slice second) = .ok s5 ∧
        (back2 s5).val = first.val ++ second.val ++ List.replicate 4 aspis_core.field.M31.ZERO := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      core.slice.index.Slice.index_mut core.slice.Slice.copy_from_slice Array.to_slice
    dsimp only
    have hLenSt1 : st1.val.length = 24 := by
      have h := st1.property; change st1.val.length = 24 at h; exact h
    have hUsizeMax : 24 ≤ Usize.max := le_trans (by decide : 24 ≤ 2 ^ 32 - 1) usize_max_ge_32
    have hCond2a : 10#usize ≤ 20#usize := (UScalar.le_equiv _ _).mpr (by decide)
    have hCond2b : (20#usize).val ≤ (Slice.from st1.val (by omega)).length := by
      simp only [Slice.length, Slice.from_val]; change 20 ≤ st1.val.length; omega
    simp only [hCond2a, hCond2b, and_self, ↓reduceIte, bind_tc_ok]
    have hSlice2Len : (List.slice (10#usize).val (20#usize).val st1.val).length = 10 := by
      simp [List.slice, hLenSt1]
    refine ⟨_, _, Slice.from second.val (by rw [second.property]; exact le_trans (by decide : 10 ≤ 2 ^ 32 - 1) usize_max_ge_32), rfl, ?_, ?_⟩
    · rw [ite_eq_left_iff]; intro hNe; exfalso; apply hNe
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val]
      rw [hSlice2Len, second.property]; rfl
    · unfold Array.from_slice; simp only [Slice.from_val]
      have hSetVal2 : st1.val.setSlice! (10#usize).val second.val =
          first.val ++ second.val ++ List.replicate 4 aspis_core.field.M31.ZERO := by
        rw [hst1Val]; simp only [List.setSlice!]
        have hf : first.val.length = 10 := first.property
        have hs : second.val.length = 10 := second.property
        have h10 : (10#usize).val = 10 := rfl
        rw [h10, List.length_append, hf, List.length_replicate, hs]
        rw [show min 10 (10 + 14 - 10) = 10 by decide]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [List.take_of_length_le (by omega)]
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hf]
        rw [show 10 + 10 - 10 = 10 by decide, List.drop_replicate]
      have hSetLen2 : (st1.val.setSlice! (10#usize).val second.val).length = (24#usize).val := by
        rw [hSetVal2, List.length_append, List.length_append, first.property, second.property, List.length_replicate]; rfl
      simp only [hSetLen2, ↓reduceDIte]; rw [array_from_val, hSetVal2]
  obtain ⟨s3, back2, s5, hIdx2, hS5, hst2Val⟩ := hCopy2
  set st2 := back2 s5
  let occWord : aspis_core.field.M31 := if occ then aspis_core.field.M31.ONE else aspis_core.field.M31.ZERO
  have hExec : pair_forest_w24.pair_leaf_compress_24_pool first second occ =
      (do
        let st3 ← Array.update st2 22#usize occWord
        let st4 ← Array.update st3 23#usize pair_forest_w24.PAIR_LEAF_COMPRESSION_TWEAK_24
        let st5 ← pair_forest_w24.permute24_pool st4
        pair_forest_w24.digest_from_state_24 st5) := by
    unfold pair_forest_w24.pair_leaf_compress_24_pool
    refine (bind_step_ok hIdx1).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice first) = .ok (Array.to_slice first) from rfl)).trans ?_
    refine (bind_step_ok hS2).trans ?_
    refine (bind_step_ok hIdx2).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice second) = .ok (Array.to_slice second) from rfl)).trans ?_
    refine (bind_step_ok hS5).trans ?_
    cases occ <;> simp [occWord, st2, bind_ok]
  rw [hExec]
  obtain ⟨st3, hst3, hst3Val⟩ := array_update_ok st2 22#usize occWord (by decide)
  rw [hst3, bind_ok]
  obtain ⟨st4, hst4, hst4Val⟩ := array_update_ok st3 23#usize
    pair_forest_w24.PAIR_LEAF_COMPRESSION_TWEAK_24 (by decide)
  rw [hst4, bind_ok]
  obtain ⟨st5, hPerm, hCan5, hPermEq⟩ := permute24_pool_spec st4
  rw [hPerm, bind_ok]
  obtain ⟨out, hDig, hDigEq, hDigCan⟩ := digest_from_state_24_spec st5
  rw [hDig]
  refine ⟨out, rfl, hDigCan hCan5, ?_⟩
  rw [hDigEq, hPermEq, modelPairLeafCompress_eq_permute24]
  apply congrArg digestOfState24
  apply congrArg permute24
  funext i
  unfold state24OfArray digest24OfArray
  have hfLen : first.val.length = 10 := first.property
  have hsLen : second.val.length = 10 := second.property
  have hTweak : pair_forest_w24.PAIR_LEAF_COMPRESSION_TWEAK_24.val = 0x41531006 := by
    unfold pair_forest_w24.PAIR_LEAF_COMPRESSION_TWEAK_24; rfl
  have hZero : aspis_core.field.M31.ZERO.val = 0 := by unfold aspis_core.field.M31.ZERO; rfl
  have hOne : aspis_core.field.M31.ONE.val = 1 := by unfold aspis_core.field.M31.ONE; rfl
  simp only [hst4Val]
  by_cases h23 : i.val = 23
  · simp [h23, List.getElem_set_self, hTweak]
  · rw [List.getElem_set_ne (by change 23 ≠ i.val; omega)]
    simp only [hst3Val]
    by_cases h22 : i.val = 22
    · simp only [h22, show ¬ (22 < 10) by decide,
        show ¬ (22 < 20) by decide, ↓reduceDIte, ↓reduceIte]
      cases occ <;> simp [occWord, hOne, hZero]
    · rw [List.getElem_set_ne (by change 22 ≠ i.val; omega)]
      by_cases h10 : i.val < 10
      · simp only [h10, ↓reduceDIte]
        simp [hst2Val, List.getElem_append_left, hfLen, h10]
      · by_cases h20 : i.val < 20
        · simp only [h10, h20, ↓reduceDIte]
          have h1 : (first.val ++ second.val).length = 20 := by rw [List.length_append, hfLen, hsLen]
          simp only [hst2Val]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp [hfLen]
        · simp only [h10, h20, h22, h23, ↓reduceDIte, ↓reduceIte]
          have h1 : (first.val ++ second.val).length = 20 := by rw [List.length_append, hfLen, hsLen]
          simp only [hst2Val]
          rw [List.getElem_append_right (by omega), List.getElem_replicate]
          simp [hZero]

theorem pair_leaf_compress_24_pool_match
    (first second : Array aspis_core.field.M31 10#usize) (occ : Bool) :
    ∃ out : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.pair_leaf_compress_24_pool first second occ = .ok out ∧
      V2.Refine.OnlineProof.DigestM31Match out
        (pairLeafCompress24 modelPoseidon24Ops (digest24OfArray first) (digest24OfArray second) occ) := by
  obtain ⟨out, hOk, hCan, hEq⟩ := pair_leaf_compress_24_pool_spec first second occ
  exact ⟨out, hOk, digestM31Match_of_canonical hCan hEq⟩
private theorem array_update_set_spec {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (k : Nat) (hk : i.val = k) (hi : k < n.val) :
    ∃ a' : Array α n, Array.update a i v = .ok a' ∧
      (∀ (j : Nat) (hj : j < n.val),
        a'.val[j]'(by have h := a'.property; omega) =
          if j = k then v else a.val[j]'(by have h := a.property; omega)) := by
  obtain ⟨a', hOk, hVal⟩ := array_update_ok a i v (by omega)
  refine ⟨a', hOk, fun j hj => ?_⟩
  by_cases hje : j = k
  · subst hje; simp [hVal, hk]
  · simp [hVal, hk, hje, List.getElem_set_ne (Ne.symm hje)]


/-- Exact specification of pinned `V2-PIN-5` `AspisV2Pool.pair_forest_w24.derive_deposit_salt_24_pool`:
for every `lane_id : U8` and `leaf_index : U64` with `leaf_index.val < 2^20`, produces a canonical
10-limb digest matching `V2Model.v2FaerieSaltSpec.depositSalt lane_id.val leaf_index.val`. -/
theorem derive_deposit_salt_24_pool_spec (lane : U8) (idx : U64) (hi : idx.val < 2 ^ 20) :
    ∃ salt : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.derive_deposit_salt_24_pool lane idx = .ok salt ∧
      DigestCanonical salt ∧
      digest24OfArray salt = v2FaerieSaltSpec.depositSalt lane.val idx.val := by
  have rate : aspis_statement.poseidon24.POSEIDON24_RATE = 14#usize := by
    unfold aspis_statement.poseidon24.POSEIDON24_RATE; rfl
  have plus : Usize.wrapping_add 14#usize 1#usize = 15#usize := by
    apply UScalar.eq_of_val_eq; rw [usize_wadd_exact (by decide)]; rfl
  have hl : (core.convert.num.FromU32U8.from lane).val = lane.val := by
    unfold core.convert.num.FromU32U8.from
    change (BitVec.setWidth 32 lane.bv).toNat = lane.bv.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans lane.bv.isLt (by decide))]
  have hx : (UScalar.cast .U32 idx).val = idx.val := by
    change (BitVec.setWidth 32 idx.bv).toNat = idx.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_trans hi (by decide))
  let z := Array.repeat 24#usize aspis_core.field.M31.ZERO
  obtain ⟨s1, h1, v1⟩ := array_update_set_spec z 0#usize (core.convert.num.FromU32U8.from lane) 0 rfl (by decide)
  obtain ⟨s2, h2, v2⟩ := array_update_set_spec s1 1#usize (UScalar.cast .U32 idx) 1 rfl (by decide)
  obtain ⟨s3, h3, v3⟩ := array_update_set_spec s2 14#usize pair_forest_w24.DOMAIN_DEPOSIT_SALT_24 14 rfl (by decide)
  obtain ⟨s4, h4, v4⟩ := array_update_set_spec s3 15#usize 2#u32 15 rfl (by decide)
  obtain ⟨out, hout, can, eq⟩ := permute24_pool_spec s4
  obtain ⟨d, hd, ed, cd⟩ := digest_from_state_24_spec out
  refine ⟨d, ?_, cd can, ?_⟩
  · unfold pair_forest_w24.derive_deposit_salt_24_pool
    rw [rate, plus]
    refine (bind_step_ok (show lift (core.convert.num.FromU32U8.from lane) = .ok _ from rfl)).trans ?_
    refine (bind_step_ok h1).trans ?_
    refine (bind_step_ok (show lift (UScalar.cast .U32 idx) = .ok _ from rfl)).trans ?_
    refine (bind_step_ok h2).trans ?_
    refine (bind_step_ok h3).trans ?_
    refine (bind_step_ok (show lift (15#usize) = .ok 15#usize from rfl)).trans ?_
    refine (bind_step_ok h4).trans ?_
    refine (bind_step_ok hout).trans ?_
    exact hd
  · rw [ed, eq, modelDepositSalt_eq_permute24]
    apply congrArg digestOfState24
    apply congrArg permute24
    funext j
    unfold state24OfArray
    have hz : z.val = List.replicate 24 aspis_core.field.M31.ZERO := by
      unfold z Array.repeat; exact Array.from_val _ _
    have dom : pair_forest_w24.DOMAIN_DEPOSIT_SALT_24.val = 0x41530006 := by
      unfold pair_forest_w24.DOMAIN_DEPOSIT_SALT_24; rfl
    rw [v4 j.val j.isLt, v3 j.val j.isLt, v2 j.val j.isLt, v1 j.val j.isLt]
    simp only [hz, List.getElem_replicate, apply_ite UScalar.val, hl, hx, dom,
      aspis_core.field.M31.ZERO]
    split_ifs <;> norm_num

theorem derive_deposit_salt_24_pool_match (lane : U8) (idx : U64) (hi : idx.val < 2 ^ 20) :
    ∃ salt : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.derive_deposit_salt_24_pool lane idx = .ok salt ∧
      V2.Refine.OnlineProof.DigestM31Match salt (v2FaerieSaltSpec.depositSalt lane.val idx.val) := by
  obtain ⟨salt, hOk, hCan, hEq⟩ := derive_deposit_salt_24_pool_spec lane idx hi
  exact ⟨salt, hOk, digestM31Match_of_canonical hCan hEq⟩
set_option maxHeartbeats 600000 in
/-- **Headline Item (2b)**: Direct proof of `note_commitment_24_pool` correspondence against
pinned `AspisV2Pool.pair_forest_w24.note_commitment_24_pool` (`19acebaa...`) for all canonical
`value`, `asset_id`, and `salt`. -/
theorem note_commitment_24_pool_spec
    (owner_key : Array aspis_core.field.M31 10#usize) (value : U32)
    (asset_id : aspis_core.field.M31) (salt : Array aspis_core.field.M31 10#usize)
    (hValCan : value.val < P24) (hAssetCan : asset_id.val < P24) (hSaltCan : DigestCanonical salt) :
    ∃ cm : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.note_commitment_24_pool owner_key value asset_id salt = .ok cm ∧
      DigestCanonical cm ∧
      digest24OfArray cm =
        modelPoseidon24Ops.noteCommitment (digest24OfArray owner_key) (value.val : M24)
          (asset_id.val : M24) (digest24OfArray salt) := by
  have hOK : owner_key.val.length = 10 := owner_key.property
  have hSL : salt.val.length = 10 := salt.property
  let okAt (k : Nat) (hk : k < 10) : aspis_core.field.M31 := owner_key.val[k]'(by omega)
  let slAt (k : Nat) (hk : k < 10) : aspis_core.field.M31 := salt.val[k]'(by omega)
  have hRate : aspis_statement.poseidon24.POSEIDON24_RATE = 14#usize := by
    unfold aspis_statement.poseidon24.POSEIDON24_RATE; rfl
  have hDom : pair_forest_w24.DOMAIN_NOTE_24.val = 0x41530003 := by
    unfold pair_forest_w24.DOMAIN_NOTE_24; rfl
  have hRate1 : Usize.wrapping_add aspis_statement.poseidon24.POSEIDON24_RATE 1#usize = 15#usize := by
    rw [hRate]; apply UScalar.eq_of_val_eq; rw [usize_wadd_exact (by decide)]; rfl
  -- Pre-allocate all 16 block-1 updates without unfolding note_commitment_24_pool
  let st0 := Array.repeat 24#usize aspis_core.field.M31.ZERO
  obtain ⟨st1, h1, h1at⟩ := array_update_set_spec st0 0#usize (okAt 0 (by decide)) 0 rfl (by decide)
  obtain ⟨st2, h2, h2at⟩ := array_update_set_spec st1 1#usize (okAt 1 (by decide)) 1 rfl (by decide)
  obtain ⟨st3, h3, h3at⟩ := array_update_set_spec st2 2#usize (okAt 2 (by decide)) 2 rfl (by decide)
  obtain ⟨st4, h4, h4at⟩ := array_update_set_spec st3 3#usize (okAt 3 (by decide)) 3 rfl (by decide)
  obtain ⟨st5, h5, h5at⟩ := array_update_set_spec st4 4#usize (okAt 4 (by decide)) 4 rfl (by decide)
  obtain ⟨st6, h6, h6at⟩ := array_update_set_spec st5 5#usize (okAt 5 (by decide)) 5 rfl (by decide)
  obtain ⟨st7, h7, h7at⟩ := array_update_set_spec st6 6#usize (okAt 6 (by decide)) 6 rfl (by decide)
  obtain ⟨st8, h8, h8at⟩ := array_update_set_spec st7 7#usize (okAt 7 (by decide)) 7 rfl (by decide)
  obtain ⟨st9, h9, h9at⟩ := array_update_set_spec st8 8#usize (okAt 8 (by decide)) 8 rfl (by decide)
  obtain ⟨st10, h10, h10at⟩ := array_update_set_spec st9 9#usize (okAt 9 (by decide)) 9 rfl (by decide)
  obtain ⟨st11, h11, h11at⟩ := array_update_set_spec st10 10#usize (slAt 0 (by decide)) 10 rfl (by decide)
  obtain ⟨st12, h12, h12at⟩ := array_update_set_spec st11 11#usize (slAt 1 (by decide)) 11 rfl (by decide)
  obtain ⟨st13, h13, h13at⟩ := array_update_set_spec st12 12#usize (slAt 2 (by decide)) 12 rfl (by decide)
  obtain ⟨st14, h14, h14at⟩ := array_update_set_spec st13 13#usize (slAt 3 (by decide)) 13 rfl (by decide)
  obtain ⟨st15, h15, h15at⟩ := array_update_set_spec st14 14#usize pair_forest_w24.DOMAIN_NOTE_24 14 rfl (by decide)
  obtain ⟨st16, h16, h16at⟩ := array_update_set_spec st15 15#usize 22#u32 15 rfl (by decide)
  -- First permutation
  obtain ⟨st17, hPerm1, hCan17, hPerm1Eq⟩ := permute24_pool_spec st16
  have h17Len : st17.val.length = 24 := st17.property
  let s17At (k : Nat) (hk : k < 24) : aspis_core.field.M31 := st17.val[k]'(by omega)
  have hCan17At : ∀ (k : Nat) (hk : k < 24), (s17At k hk).val < P24 :=
    fun k hk => hCan17 ⟨k, hk⟩
  have hSaltAt : ∀ (k : Nat) (hk : k < 10), (slAt k hk).val < P24 :=
    fun k hk => hSaltCan ⟨k, hk⟩
  -- Second block additions and updates
  obtain ⟨a0, ha0, _, ha0Cast⟩ := m31_add_spec (hCan17At 0 (by decide)) (hSaltAt 4 (by decide))
  obtain ⟨st18, h18, h18at⟩ := array_update_set_spec st17 0#usize a0 0 rfl (by decide)
  obtain ⟨a1, ha1, _, ha1Cast⟩ := m31_add_spec (hCan17At 1 (by decide)) (hSaltAt 5 (by decide))
  obtain ⟨st19, h19, h19at⟩ := array_update_set_spec st18 1#usize a1 1 rfl (by decide)
  obtain ⟨a2, ha2, _, ha2Cast⟩ := m31_add_spec (hCan17At 2 (by decide)) (hSaltAt 6 (by decide))
  obtain ⟨st20, h20, h20at⟩ := array_update_set_spec st19 2#usize a2 2 rfl (by decide)
  obtain ⟨a3, ha3, _, ha3Cast⟩ := m31_add_spec (hCan17At 3 (by decide)) (hSaltAt 7 (by decide))
  obtain ⟨st21, h21, h21at⟩ := array_update_set_spec st20 3#usize a3 3 rfl (by decide)
  obtain ⟨a4, ha4, _, ha4Cast⟩ := m31_add_spec (hCan17At 4 (by decide)) (hSaltAt 8 (by decide))
  obtain ⟨st22, h22, h22at⟩ := array_update_set_spec st21 4#usize a4 4 rfl (by decide)
  obtain ⟨a5, ha5, _, ha5Cast⟩ := m31_add_spec (hCan17At 5 (by decide)) (hSaltAt 9 (by decide))
  obtain ⟨st23, h23, h23at⟩ := array_update_set_spec st22 5#usize a5 5 rfl (by decide)
  obtain ⟨a6, ha6, _, ha6Cast⟩ := m31_add_spec (hCan17At 6 (by decide)) hValCan
  obtain ⟨st24, h24, h24at⟩ := array_update_set_spec st23 6#usize a6 6 rfl (by decide)
  obtain ⟨a7, ha7, _, ha7Cast⟩ := m31_add_spec (hCan17At 7 (by decide)) hAssetCan
  obtain ⟨st25, h25, h25at⟩ := array_update_set_spec st24 7#usize a7 7 rfl (by decide)
  -- Second permutation and digest extraction
  obtain ⟨st26, hPerm2, hCan26, hPerm2Eq⟩ := permute24_pool_spec st25
  obtain ⟨cm, hDig, hDigEq, hDigCan⟩ := digest_from_state_24_spec st26
  -- Step-by-step execution proof (peeling head binds only)
  have hRun : pair_forest_w24.note_commitment_24_pool owner_key value asset_id salt = .ok cm := by
    unfold pair_forest_w24.note_commitment_24_pool
    refine (bind_step_ok (array_index_usize_ok owner_key 0#usize (by decide))).trans ?_
    refine (bind_step_ok h1).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 1#usize (by decide))).trans ?_
    refine (bind_step_ok h2).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 2#usize (by decide))).trans ?_
    refine (bind_step_ok h3).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 3#usize (by decide))).trans ?_
    refine (bind_step_ok h4).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 4#usize (by decide))).trans ?_
    refine (bind_step_ok h5).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 5#usize (by decide))).trans ?_
    refine (bind_step_ok h6).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 6#usize (by decide))).trans ?_
    refine (bind_step_ok h7).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 7#usize (by decide))).trans ?_
    refine (bind_step_ok h8).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 8#usize (by decide))).trans ?_
    refine (bind_step_ok h9).trans ?_
    refine (bind_step_ok (array_index_usize_ok owner_key 9#usize (by decide))).trans ?_
    refine (bind_step_ok h10).trans ?_
    refine (bind_step_ok (array_index_usize_ok salt 0#usize (by decide))).trans ?_
    refine (bind_step_ok h11).trans ?_
    refine (bind_step_ok (array_index_usize_ok salt 1#usize (by decide))).trans ?_
    refine (bind_step_ok h12).trans ?_
    refine (bind_step_ok (array_index_usize_ok salt 2#usize (by decide))).trans ?_
    refine (bind_step_ok h13).trans ?_
    refine (bind_step_ok (array_index_usize_ok salt 3#usize (by decide))).trans ?_
    refine (bind_step_ok h14).trans ?_
    refine (bind_step_ok (by rw [hRate]; exact h15)).trans ?_
    refine (bind_step_ok (show lift (Usize.wrapping_add aspis_statement.poseidon24.POSEIDON24_RATE 1#usize) = .ok 15#usize by rw [hRate1]; rfl)).trans ?_
    refine (bind_step_ok h16).trans ?_
    refine (bind_step_ok hPerm1).trans ?_
    refine (bind_step_ok (array_index_usize_ok_nat st17 0#usize 0 rfl (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok_nat salt 4#usize 4 rfl (by decide))).trans ?_
    refine (bind_step_ok ha0).trans ?_
    refine (bind_step_ok h18).trans ?_
    refine (bind_step_ok (by rw [array_index_usize_ok_nat st18 1#usize 1 rfl (by decide), h18at 1 (by decide)])).trans ?_
    refine (bind_step_ok (array_index_usize_ok_nat salt 5#usize 5 rfl (by decide))).trans ?_
    refine (bind_step_ok ha1).trans ?_
    refine (bind_step_ok h19).trans ?_
    refine (bind_step_ok (by rw [array_index_usize_ok_nat st19 2#usize 2 rfl (by decide), h19at 2 (by decide), show (if 2 = 1 then a1 else _) = _ from rfl, h18at 2 (by decide)])).trans ?_
    refine (bind_step_ok (array_index_usize_ok_nat salt 6#usize 6 rfl (by decide))).trans ?_
    refine (bind_step_ok ha2).trans ?_
    refine (bind_step_ok h20).trans ?_
    refine (bind_step_ok (by rw [array_index_usize_ok_nat st20 3#usize 3 rfl (by decide), h20at 3 (by decide), show (if 3 = 2 then a2 else _) = _ from rfl, h19at 3 (by decide), show (if 3 = 1 then a1 else _) = _ from rfl, h18at 3 (by decide)])).trans ?_
    refine (bind_step_ok (array_index_usize_ok_nat salt 7#usize 7 rfl (by decide))).trans ?_
    refine (bind_step_ok ha3).trans ?_
    refine (bind_step_ok h21).trans ?_
    refine (bind_step_ok (by rw [array_index_usize_ok_nat st21 4#usize 4 rfl (by decide), h21at 4 (by decide), show (if 4 = 3 then a3 else _) = _ from rfl, h20at 4 (by decide), show (if 4 = 2 then a2 else _) = _ from rfl, h19at 4 (by decide), show (if 4 = 1 then a1 else _) = _ from rfl, h18at 4 (by decide)])).trans ?_
    refine (bind_step_ok (array_index_usize_ok_nat salt 8#usize 8 rfl (by decide))).trans ?_
    refine (bind_step_ok ha4).trans ?_
    refine (bind_step_ok h22).trans ?_
    refine (bind_step_ok (by rw [array_index_usize_ok_nat st22 5#usize 5 rfl (by decide), h22at 5 (by decide), show (if 5 = 4 then a4 else _) = _ from rfl, h21at 5 (by decide), show (if 5 = 3 then a3 else _) = _ from rfl, h20at 5 (by decide), show (if 5 = 2 then a2 else _) = _ from rfl, h19at 5 (by decide), show (if 5 = 1 then a1 else _) = _ from rfl, h18at 5 (by decide)])).trans ?_
    refine (bind_step_ok (array_index_usize_ok_nat salt 9#usize 9 rfl (by decide))).trans ?_
    refine (bind_step_ok ha5).trans ?_
    refine (bind_step_ok h23).trans ?_
    refine (bind_step_ok (by rw [array_index_usize_ok_nat st23 6#usize 6 rfl (by decide), h23at 6 (by decide), show (if 6 = 5 then a5 else _) = _ from rfl, h22at 6 (by decide), show (if 6 = 4 then a4 else _) = _ from rfl, h21at 6 (by decide), show (if 6 = 3 then a3 else _) = _ from rfl, h20at 6 (by decide), show (if 6 = 2 then a2 else _) = _ from rfl, h19at 6 (by decide), show (if 6 = 1 then a1 else _) = _ from rfl, h18at 6 (by decide)])).trans ?_
    refine (bind_step_ok ha6).trans ?_
    refine (bind_step_ok h24).trans ?_
    refine (bind_step_ok (by rw [array_index_usize_ok_nat st24 7#usize 7 rfl (by decide), h24at 7 (by decide), show (if 7 = 6 then a6 else _) = _ from rfl, h23at 7 (by decide), show (if 7 = 5 then a5 else _) = _ from rfl, h22at 7 (by decide), show (if 7 = 4 then a4 else _) = _ from rfl, h21at 7 (by decide), show (if 7 = 3 then a3 else _) = _ from rfl, h20at 7 (by decide), show (if 7 = 2 then a2 else _) = _ from rfl, h19at 7 (by decide), show (if 7 = 1 then a1 else _) = _ from rfl, h18at 7 (by decide)])).trans ?_
    refine (bind_step_ok ha7).trans ?_
    refine (bind_step_ok h25).trans ?_
    refine (bind_step_ok hPerm2).trans ?_
    exact hDig
  refine ⟨cm, hRun, hDigCan hCan26, ?_⟩
  rw [hDigEq, hPerm2Eq]
  -- Match block 1 state pointwise using h1at..h16at
  have hSt0At : ∀ (j : Nat) (hj : j < 24),
      (st0.val[j]'(by have h := st0.property; change st0.val.length = 24 at h; omega)).val = 0 := by
    intro j hj
    have hRep24 : st0.val = List.replicate 24 aspis_core.field.M31.ZERO := by
      unfold st0 Array.repeat; exact array_from_val _ _
    simp only [hRep24, List.getElem_replicate]
    unfold aspis_core.field.M31.ZERO; rfl
  have hB1 : state24OfArray st16 = fun i : Fin 24 =>
      if h : i.val < 10 then digest24OfArray owner_key ⟨i.val, h⟩
      else if h2 : i.val < 14 then digest24OfArray salt ⟨i.val - 10, by omega⟩
      else if i.val = 14 then (0x41530003 : M24)
      else if i.val = 15 then (22 : M24)
      else 0 := by
    funext i
    unfold state24OfArray digest24OfArray
    rw [h16at i.val i.isLt]
    by_cases h15e : i.val = 15
    · simp [h15e]
    simp only [h15e, ↓reduceIte]; rw [h15at i.val i.isLt]
    by_cases h14e : i.val = 14
    · simp [h14e, hDom]
    simp only [h14e, ↓reduceIte]; rw [h14at i.val i.isLt]
    by_cases h13e : i.val = 13
    · simp [h13e, slAt]
    simp only [h13e, ↓reduceIte]; rw [h13at i.val i.isLt]
    by_cases h12e : i.val = 12
    · simp [h12e, slAt]
    simp only [h12e, ↓reduceIte]; rw [h12at i.val i.isLt]
    by_cases h11e : i.val = 11
    · simp [h11e, slAt]
    simp only [h11e, ↓reduceIte]; rw [h11at i.val i.isLt]
    by_cases h10e : i.val = 10
    · simp [h10e, slAt]
    simp only [h10e, ↓reduceIte]; rw [h10at i.val i.isLt]
    by_cases h9e : i.val = 9
    · simp [h9e, okAt]
    simp only [h9e, ↓reduceIte]; rw [h9at i.val i.isLt]
    by_cases h8e : i.val = 8
    · simp [h8e, okAt]
    simp only [h8e, ↓reduceIte]; rw [h8at i.val i.isLt]
    by_cases h7e : i.val = 7
    · simp [h7e, okAt]
    simp only [h7e, ↓reduceIte]; rw [h7at i.val i.isLt]
    by_cases h6e : i.val = 6
    · simp [h6e, okAt]
    simp only [h6e, ↓reduceIte]; rw [h6at i.val i.isLt]
    by_cases h5e : i.val = 5
    · simp [h5e, okAt]
    simp only [h5e, ↓reduceIte]; rw [h5at i.val i.isLt]
    by_cases h4e : i.val = 4
    · simp [h4e, okAt]
    simp only [h4e, ↓reduceIte]; rw [h4at i.val i.isLt]
    by_cases h3e : i.val = 3
    · simp [h3e, okAt]
    simp only [h3e, ↓reduceIte]; rw [h3at i.val i.isLt]
    by_cases h2e : i.val = 2
    · simp [h2e, okAt]
    simp only [h2e, ↓reduceIte]; rw [h2at i.val i.isLt]
    by_cases h1e : i.val = 1
    · simp [h1e, okAt]
    simp only [h1e, ↓reduceIte]; rw [h1at i.val i.isLt]
    by_cases h0e : i.val = 0
    · simp [h0e, okAt]
    simp only [h0e, ↓reduceIte]
    have hGe16 : ¬ (i.val < 10) ∧ ¬ (i.val < 14) := by omega
    simp only [hGe16.1, hGe16.2, ↓reduceDIte]
    rw [hSt0At i.val i.isLt]; rfl
  -- Match block 2 state pointwise using h18at..h25at
  rw [modelNoteCommitment_eq_permute24]
  dsimp only
  apply congrArg digestOfState24
  apply congrArg permute24
  funext i
  rw [← hB1, ← hPerm1Eq]
  unfold state24OfArray digest24OfArray
  rw [h25at i.val i.isLt]
  by_cases h7e : i.val = 7
  · simp [h7e, ha7Cast, s17At]
  simp only [h7e, ↓reduceIte]; rw [h24at i.val i.isLt]
  by_cases h6e : i.val = 6
  · simp [h6e, ha6Cast, s17At]
  simp only [h6e, ↓reduceIte]; rw [h23at i.val i.isLt]
  by_cases h5e : i.val = 5
  · simp [h5e, ha5Cast, s17At, slAt]
  simp only [h5e, ↓reduceIte]; rw [h22at i.val i.isLt]
  by_cases h4e : i.val = 4
  · simp [h4e, ha4Cast, s17At, slAt]
  simp only [h4e, ↓reduceIte]; rw [h21at i.val i.isLt]
  by_cases h3e : i.val = 3
  · simp [h3e, ha3Cast, s17At, slAt]
  simp only [h3e, ↓reduceIte]; rw [h20at i.val i.isLt]
  by_cases h2e : i.val = 2
  · simp [h2e, ha2Cast, s17At, slAt]
  simp only [h2e, ↓reduceIte]; rw [h19at i.val i.isLt]
  by_cases h1e : i.val = 1
  · simp [h1e, ha1Cast, s17At, slAt]
  simp only [h1e, ↓reduceIte]; rw [h18at i.val i.isLt]
  by_cases h0e : i.val = 0
  · simp [h0e, ha0Cast, s17At, slAt]
  simp only [h0e, ↓reduceIte]
  have hGe8 : ¬ (i.val < 6) := by omega
  simp only [hGe8, ↓reduceDIte]


theorem note_commitment_24_pool_match
    (owner_key : Array aspis_core.field.M31 10#usize) (value : U32)
    (asset_id : aspis_core.field.M31) (salt : Array aspis_core.field.M31 10#usize)
    (hValCan : value.val < P24) (hAssetCan : asset_id.val < P24) (hSaltCan : DigestCanonical salt) :
    ∃ cm : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.note_commitment_24_pool owner_key value asset_id salt = .ok cm ∧
      V2.Refine.OnlineProof.DigestM31Match cm
        (modelPoseidon24Ops.noteCommitment (digest24OfArray owner_key) (value.val : M24)
          (asset_id.val : M24) (digest24OfArray salt)) := by
  obtain ⟨cm, hOk, hCan, hEq⟩ := note_commitment_24_pool_spec owner_key value asset_id salt hValCan hAssetCan hSaltCan
  exact ⟨cm, hOk, digestM31Match_of_canonical hCan hEq⟩

/-- Unconditional specification of pinned `V2-PIN-5`
`AspisV2Pool.pair_forest_w24.pair_forest_global_root_24_pool`: computes the exact 3-level
super-tree over 8 lane roots as a canonical digest matching
`forestSuperRoot modelPoseidon24Ops.nodeCompress`. -/
theorem pair_forest_global_root_24_pool_spec
    (lane_roots : Array (Array aspis_core.field.M31 10#usize) 8#usize) :
    ∃ g : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.pair_forest_global_root_24_pool lane_roots = .ok g ∧
      DigestCanonical g ∧
      digest24OfArray g =
        forestSuperRoot modelPoseidon24Ops.nodeCompress
          (fun l : Fin 8 =>
            digest24OfArray (lane_roots.val[l.val]'(by
              have h := lane_roots.property; change lane_roots.val.length = 8 at h; omega))) := by
  unfold pair_forest_w24.pair_forest_global_root_24_pool
  rw [array_index_usize_ok lane_roots 0#usize (by decide), bind_ok]
  rw [array_index_usize_ok lane_roots 1#usize (by decide), bind_ok]
  obtain ⟨l1_0, hl1_0, _, h10⟩ := merkle_node_compress_24_pool_spec _ _
  rw [hl1_0, bind_ok]
  rw [array_index_usize_ok lane_roots 2#usize (by decide), bind_ok]
  rw [array_index_usize_ok lane_roots 3#usize (by decide), bind_ok]
  obtain ⟨l1_1, hl1_1, _, h11⟩ := merkle_node_compress_24_pool_spec _ _
  rw [hl1_1, bind_ok]
  rw [array_index_usize_ok lane_roots 4#usize (by decide), bind_ok]
  rw [array_index_usize_ok lane_roots 5#usize (by decide), bind_ok]
  obtain ⟨l1_2, hl1_2, _, h12⟩ := merkle_node_compress_24_pool_spec _ _
  rw [hl1_2, bind_ok]
  rw [array_index_usize_ok lane_roots 6#usize (by decide), bind_ok]
  rw [array_index_usize_ok lane_roots 7#usize (by decide), bind_ok]
  obtain ⟨l1_3, hl1_3, _, h13⟩ := merkle_node_compress_24_pool_spec _ _
  rw [hl1_3, bind_ok]
  obtain ⟨l2_0, hl2_0, _, h20⟩ := merkle_node_compress_24_pool_spec l1_0 l1_1
  rw [hl2_0, bind_ok]
  obtain ⟨l2_1, hl2_1, _, h21⟩ := merkle_node_compress_24_pool_spec l1_2 l1_3
  rw [hl2_1, bind_ok]
  obtain ⟨g, hg, hCanG, hEqG⟩ := merkle_node_compress_24_pool_spec l2_0 l2_1
  rw [hg]
  refine ⟨g, rfl, hCanG, ?_⟩
  unfold forestSuperRoot
  rw [hEqG, h20, h21, h10, h11, h12, h13]
  rfl

theorem pair_forest_global_root_24_pool_match
    (lane_roots : Array (Array aspis_core.field.M31 10#usize) 8#usize) :
    ∃ g : Array aspis_core.field.M31 10#usize,
      pair_forest_w24.pair_forest_global_root_24_pool lane_roots = .ok g ∧
      V2.Refine.OnlineProof.DigestM31Match g
        (forestSuperRoot modelPoseidon24Ops.nodeCompress
          (fun l : Fin 8 =>
            digest24OfArray (lane_roots.val[l.val]'(by
              have h := lane_roots.property; change lane_roots.val.length = 8 at h; omega)))) := by
  obtain ⟨g, hOk, hCan, hEq⟩ := pair_forest_global_root_24_pool_spec lane_roots
  exact ⟨g, hOk, digestM31Match_of_canonical hCan hEq⟩

/-! ## 6. 20-Level Incremental Merkle Tree Frontier Invariant (`append_one_24_pool` & Verifier Afterstate) -/
/-! ## 1. Arithmetic Helpers for Binary Tree Blocks and Binary Increment (`n + 1`) -/

/-- Smallest `j < 20` with `n.testBit j = false`, or `20` if all bits `0..19` are set.
Matches `V2.Sound.IOP.Payment.carry` (`P6/Lanes.lean`). -/
def carryOf (n : Nat) : Nat :=
  ((List.range 20).find? (fun j => !(n.testBit j))).getD 20

private theorem find?_range_eq_some_iff (m : Nat) (p : Nat → Bool) (k : Nat) :
    (List.range m).find? p = some k ↔ k < m ∧ p k = true ∧ ∀ j < k, p j = false := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    cases hFind : (List.range m).find? p with
    | some r =>
      have ⟨hrm, hpr, hlow⟩ := (ih r).mp hFind
      simp only [Option.some_or]
      constructor
      · intro h
        have hrk : r = k := Option.some.inj h
        subst hrk
        exact ⟨Nat.lt_succ_of_lt hrm, hpr, hlow⟩
      · rintro ⟨_, hpk, hlowK⟩
        have hEq : r = k := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hlowK r hlt; rw [hpr] at this; exact Bool.false_ne_true this.symm
          · have := hlow k hgt; rw [hpk] at this; exact Bool.false_ne_true this.symm
        rw [hEq]
    | none =>
      have hNone : ∀ j < m, p j = false := by
        intro j hjm
        have hmem : j ∈ List.range m := List.mem_range.mpr hjm
        exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hFind j hmem)
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      by_cases hpm : p m = true
      · simp only [hpm]
        constructor
        · intro h
          have hmk : m = k := Option.some.inj h
          subst hmk
          exact ⟨Nat.lt_succ_self m, hpm, hNone⟩
        · rintro ⟨hk, hpk, hlowK⟩
          have hmk : m = k := by
            by_contra hne
            have hlt : k < m := by omega
            have := hNone k hlt; rw [hpk] at this; exact Bool.false_ne_true this.symm
          rw [hmk]
      · have hpmF : p m = false := Bool.eq_false_iff.mpr hpm
        simp only [hpmF]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro ⟨hk, hpk, _⟩
          have hlt : k < m ∨ k = m := by omega
          rcases hlt with h1 | rfl
          · exfalso; have := hNone k h1; rw [hpk] at this; exact Bool.false_ne_true this.symm
          · exfalso; rw [hpmF] at hpk; exact Bool.false_ne_true hpk

private theorem carryOf_spec (n : Nat) :
    carryOf n ≤ 20 ∧
    (∀ j < carryOf n, n.testBit j = true) ∧
    (carryOf n < 20 → n.testBit (carryOf n) = false) := by
  unfold carryOf
  cases hFind : (List.range 20).find? (fun j => !(n.testBit j)) with
  | some c =>
    have ⟨hc20, hpc, hlow⟩ := (find?_range_eq_some_iff 20 (fun j => !(n.testBit j)) c).mp hFind
    simp only [Option.getD_some]
    refine ⟨Nat.le_of_lt hc20, ?_, ?_⟩
    · intro j hj
      have h1 := hlow j hj
      cases hb : n.testBit j <;> simp [hb] at h1 ⊢
    · intro _
      cases hb : n.testBit c <;> simp [hb] at hpc ⊢
  | none =>
    simp only [Option.getD_none]
    refine ⟨le_refl 20, ?_, fun h => absurd h (Nat.lt_irrefl 20)⟩
    intro j hj
    have h1 := List.find?_eq_none.mp hFind j (List.mem_range.mpr hj)
    cases hb : n.testBit j <;> simp [hb] at h1 ⊢

theorem carryOf_unique (n c : Nat) (hc : c ≤ 20)
    (hBelow : ∀ j < c, n.testBit j = true)
    (hAt : c < 20 → n.testBit c = false) :
    carryOf n = c := by
  obtain ⟨hc', hBelow', hAt'⟩ := carryOf_spec n
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hAt' (by omega)
    have h2 := hBelow (carryOf n) hlt
    rw [h1] at h2; exact Bool.false_ne_true h2
  · have h1 := hAt (by omega)
    have h2 := hBelow' c hgt
    rw [h1] at h2; exact Bool.false_ne_true h2

theorem testBit_iff_div_mod (n j : Nat) :
    n.testBit j = true ↔ (n / 2 ^ j) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ j) % 2 with
  | zero => simp
  | succ k =>
    have hk : (n / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk0 : k = 0 := by omega
    subst hk0; simp

theorem testBit_false_iff_div_mod (n j : Nat) :
    n.testBit j = false ↔ (n / 2 ^ j) % 2 = 0 := by
  have hMod : (n / 2 ^ j) % 2 = 0 ∨ (n / 2 ^ j) % 2 = 1 := by omega
  have hT := testBit_iff_div_mod n j
  cases hb : n.testBit j <;> simp [hb] at hT ⊢ <;> omega

theorem blockStart_succ_eq_of_testBit_false (n j : Nat) (h : n.testBit j = false) :
    (n / 2 ^ (j + 1)) * 2 ^ (j + 1) = (n / 2 ^ j) * 2 ^ j := by
  have hEven : (n / 2 ^ j) % 2 = 0 := (testBit_false_iff_div_mod n j).mp h
  have hDiv : n / 2 ^ (j + 1) = (n / 2 ^ j) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hDiv, Nat.pow_succ]
  have h2 : ((n / 2 ^ j) / 2) * 2 = n / 2 ^ j := by omega
  calc (n / 2 ^ j) / 2 * (2 ^ j * 2)
      = ((n / 2 ^ j) / 2 * 2) * 2 ^ j := by ring
    _ = (n / 2 ^ j) * 2 ^ j := by rw [h2]

theorem blockStart_succ_add_eq_of_testBit_true (n j : Nat) (h : n.testBit j = true) :
    (n / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j = (n / 2 ^ j) * 2 ^ j := by
  have hOdd : (n / 2 ^ j) % 2 = 1 := (testBit_iff_div_mod n j).mp h
  have hDiv : n / 2 ^ (j + 1) = (n / 2 ^ j) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hDiv, Nat.pow_succ]
  have h2 : ((n / 2 ^ j) / 2) * 2 + 1 = n / 2 ^ j := by omega
  calc (n / 2 ^ j) / 2 * (2 ^ j * 2) + 2 ^ j
      = ((n / 2 ^ j) / 2 * 2 + 1) * 2 ^ j := by ring
    _ = (n / 2 ^ j) * 2 ^ j := by rw [h2]

private theorem mod_pow_eq_all_ones_of_bits_true (n c : Nat)
    (hBelow : ∀ j < c, n.testBit j = true) :
    n % 2 ^ c = 2 ^ c - 1 := by
  induction c with
  | zero => simp [Nat.mod_one]
  | succ c ih =>
    have hModC : n % 2 ^ c = 2 ^ c - 1 := ih (fun j hj => hBelow j (Nat.lt_succ_of_lt hj))
    have hBitC : (n / 2 ^ c) % 2 = 1 := (testBit_iff_div_mod n c).mp (hBelow c (Nat.lt_succ_self c))
    have hPow : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    have hPos : 0 < 2 ^ c := Nat.pow_pos (by decide)
    have hSplit : n % (2 ^ c * 2) = n % 2 ^ c + 2 ^ c * ((n / 2 ^ c) % 2) := Nat.mod_mul
    rw [hPow, hSplit, hModC, hBitC]
    omega

theorem succ_div_pow_eq_of_gt_carry {n c k : Nat}
    (hBelow : ∀ j < c, n.testBit j = true) (hAt : n.testBit c = false) (hk : c < k) :
    (n + 1) / 2 ^ k = n / 2 ^ k := by
  have hModC : n % 2 ^ c = 2 ^ c - 1 := mod_pow_eq_all_ones_of_bits_true n c hBelow
  have hBitC : (n / 2 ^ c) % 2 = 0 := (testBit_false_iff_div_mod n c).mp hAt
  have hPosC : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hModC1 : n % 2 ^ (c + 1) = 2 ^ c - 1 := by
    rw [Nat.pow_succ, Nat.mod_mul, hModC, hBitC, Nat.mul_zero, Nat.add_zero]
  have hStepC1 : (n + 1) / 2 ^ (c + 1) = n / 2 ^ (c + 1) := by
    have hDiv := Nat.div_add_mod n (2 ^ (c + 1))
    have hPow : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    have hLt : n % 2 ^ (c + 1) + 1 < 2 ^ (c + 1) := by omega
    have hEq : n + 1 = 2 ^ (c + 1) * (n / 2 ^ (c + 1)) + (n % 2 ^ (c + 1) + 1) := by omega
    rw [hEq, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hLt, Nat.add_zero]
  have hDiff : k = (c + 1) + (k - (c + 1)) := by omega
  rw [hDiff, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hStepC1]

theorem succ_testBit_lt_carry {n c j : Nat}
    (hBelow : ∀ i < c, n.testBit i = true) (hj : j < c) :
    (n + 1).testBit j = false := by
  have hModC : n % 2 ^ c = 2 ^ c - 1 := mod_pow_eq_all_ones_of_bits_true n c hBelow
  have hPosC : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hDivC : 2 ^ (j + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
  have hModAdd : (n + 1) % 2 ^ c = 0 := by
    have hDiv := Nat.div_add_mod n (2 ^ c)
    have hEq : n + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
      have : 2 ^ c * (n / 2 ^ c) + (2 ^ c - 1) + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    rw [hEq, Nat.mul_mod_right]
  have hDvd : 2 ^ (j + 1) ∣ n + 1 := Nat.dvd_trans hDivC (Nat.dvd_of_mod_eq_zero hModAdd)
  rcases hDvd with ⟨q, hq⟩
  rw [testBit_false_iff_div_mod, hq, Nat.pow_succ]
  have hPosJ : 0 < 2 ^ j := Nat.pow_pos (by decide)
  rw [show 2 ^ j * 2 * q = 2 ^ j * (2 * q) by ring, Nat.mul_div_right _ hPosJ, Nat.mul_mod_right]

theorem succ_testBit_eq_carry {n c : Nat}
    (hBelow : ∀ i < c, n.testBit i = true) (hAt : n.testBit c = false) :
    (n + 1).testBit c = true := by
  have hModC : n % 2 ^ c = 2 ^ c - 1 := mod_pow_eq_all_ones_of_bits_true n c hBelow
  have hBitC : (n / 2 ^ c) % 2 = 0 := (testBit_false_iff_div_mod n c).mp hAt
  have hPosC : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hDivEq : (n + 1) / 2 ^ c = n / 2 ^ c + 1 := by
    have hDiv := Nat.div_add_mod n (2 ^ c)
    have hEq : n + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
      have : 2 ^ c * (n / 2 ^ c) + (2 ^ c - 1) + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    rw [hEq, Nat.mul_div_right _ hPosC]
  rw [testBit_iff_div_mod, hDivEq]
  omega

theorem succ_testBit_gt_carry {n c j : Nat}
    (hBelow : ∀ i < c, n.testBit i = true) (hAt : n.testBit c = false) (hj : c < j) :
    (n + 1).testBit j = n.testBit j := by
  have hDiv := succ_div_pow_eq_of_gt_carry hBelow hAt hj
  cases h : n.testBit j
  · rw [testBit_false_iff_div_mod] at h ⊢; rw [hDiv]; exact h
  · rw [testBit_iff_div_mod] at h ⊢; rw [hDiv]; exact h

/-! ## 2. Abstract `subtreeAt` Lemmas and 20-Level Frontier Invariant -/

theorem subtreeAt_empty_of_le {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    ∀ (d start : Nat) (leaves : List D), leaves.length ≤ start →
      subtreeAt compress emptyLeaf d start leaves = emptyNode compress emptyLeaf d
  | 0, start, leaves, hLe => by
    unfold subtreeAt emptyNode
    simp [List.getD, List.getElem?_eq_none hLe]
  | d + 1, start, leaves, hLe => by
    simp [subtreeAt, hLe]

theorem subtreeAt_append_left {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    ∀ (d start : Nat) (leaves : List D) (leaf : D),
      start + 2 ^ d ≤ leaves.length →
      subtreeAt compress emptyLeaf d start (leaves ++ [leaf]) =
        subtreeAt compress emptyLeaf d start leaves
  | 0, start, leaves, leaf, hLe => by
    unfold subtreeAt
    have hLt : start < leaves.length := by omega
    simp [List.getD, List.getElem?_append_left hLt]
  | d + 1, start, leaves, leaf, hLe => by
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hPowPos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have hNot1 : ¬ ((leaves ++ [leaf]).length ≤ start) := by simp; omega
    have hNot2 : ¬ (leaves.length ≤ start) := by omega
    simp only [subtreeAt, hNot1, hNot2, ↓reduceIte]
    rw [subtreeAt_append_left compress emptyLeaf d start leaves leaf (by omega),
        subtreeAt_append_left compress emptyLeaf d (start + 2 ^ d) leaves leaf (by omega)]

/-- Abstract 20-level binary incremental Merkle tree frontier invariant. -/
def FrontierInv {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) : Prop :=
  leaves.length ≤ 2 ^ 20 ∧
  root = subtreeAt compress emptyLeaf 20 0 leaves ∧
  ∀ j < 20,
    frontier j =
      if leaves.length.testBit j then
        subtreeAt compress emptyLeaf j ((leaves.length / 2 ^ (j + 1)) * 2 ^ (j + 1)) leaves
      else
        emptyNode compress emptyLeaf j

/-- Empty tree satisfies `FrontierInv` for `leaves = []`. -/
theorem frontierInv_empty {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    FrontierInv compress emptyLeaf []
      (emptyNode compress emptyLeaf 20)
      (fun j => emptyNode compress emptyLeaf j) := by
  refine ⟨by simp, ?_, ?_⟩
  · exact (subtreeAt_empty_of_le compress emptyLeaf 20 0 [] (le_refl 0)).symm
  · intro j _
    simp [Nat.zero_testBit]

/-- Abstract `k`-level append fold starting from `leaf` at index `n` with pre-state `frontier`. -/
def appendChain {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (n : Nat) (frontier : Nat → D) (leaf : D) : Nat → D
  | 0 => leaf
  | k + 1 =>
    let cur := appendChain compress emptyLeaf n frontier leaf k
    if n.testBit k then
      compress (frontier k) cur
    else
      compress cur (emptyNode compress emptyLeaf k)

/-- Master induction: at every height `k ≤ 20`, `appendChain ... k` equals the exact
post-append subtree root `subtreeAt k ((n / 2^k) * 2^k) (leaves ++ [leaf])`. -/
theorem appendChain_eq_subtreeAt {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) (leaf : D)
    (hInv : FrontierInv compress emptyLeaf leaves root frontier) :
    ∀ k ≤ 20,
      appendChain compress emptyLeaf leaves.length frontier leaf k =
        subtreeAt compress emptyLeaf k ((leaves.length / 2 ^ k) * 2 ^ k) (leaves ++ [leaf]) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [appendChain, Nat.pow_zero, Nat.div_one, Nat.mul_one, subtreeAt]
    simp [List.getD]
  | succ k ih =>
    intro hk
    have hIH := ih (by omega)
    set n := leaves.length
    set B := (n / 2 ^ (k + 1)) * 2 ^ (k + 1)
    have hBLe : B ≤ n := Nat.div_mul_le_self n (2 ^ (k + 1))
    have hNotEmpty : ¬ ((leaves ++ [leaf]).length ≤ B) := by simp; omega
    simp only [appendChain, subtreeAt, hNotEmpty, ↓reduceIte]
    cases hBit : n.testBit k with
    | true =>
      simp only [↓reduceIte]
      have hRightStart : B + 2 ^ k = (n / 2 ^ k) * 2 ^ k :=
        blockStart_succ_add_eq_of_testBit_true n k hBit
      have hLeftBound : B + 2 ^ k ≤ leaves.length := by
        rw [hRightStart]; exact Nat.div_mul_le_self n (2 ^ k)
      have hFront : frontier k = subtreeAt compress emptyLeaf k B leaves := by
        have hf := hInv.2.2 k (by omega)
        simp only [n] at hBit
        rw [hBit] at hf
        exact hf
      rw [hFront, ← subtreeAt_append_left compress emptyLeaf k B leaves leaf hLeftBound,
          hRightStart, hIH]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLeftStart : B = (n / 2 ^ k) * 2 ^ k :=
        blockStart_succ_eq_of_testBit_false n k hBit
      have hRightEmpty : (leaves ++ [leaf]).length ≤ B + 2 ^ k := by
        have hRem : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.pow_pos (by decide))
        have hDiv := Nat.div_add_mod n (2 ^ k)
        have hBound : n < (n / 2 ^ k) * 2 ^ k + 2 ^ k := by
          have : 2 ^ k * (n / 2 ^ k) = (n / 2 ^ k) * 2 ^ k := Nat.mul_comm _ _
          omega
        simp; omega
      rw [subtreeAt_empty_of_le compress emptyLeaf k (B + 2 ^ k) (leaves ++ [leaf]) hRightEmpty,
          hLeftStart, hIH]

/-- At `k = 20`, `appendChain` equals the exact new global lane root
`subtreeAt 20 0 (leaves ++ [leaf])`. -/
theorem appendChain_20_eq_root {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) (leaf : D)
    (hInv : FrontierInv compress emptyLeaf leaves root frontier)
    (hLtCap : leaves.length < 2 ^ 20) :
    appendChain compress emptyLeaf leaves.length frontier leaf 20 =
      subtreeAt compress emptyLeaf 20 0 (leaves ++ [leaf]) := by
  have h20 := appendChain_eq_subtreeAt compress emptyLeaf leaves root frontier leaf hInv 20 (le_refl 20)
  rw [Nat.div_eq_of_lt hLtCap, Nat.zero_mul] at h20
  exact h20

/-- Canonical frontier update rule shared by BOTH `append_one_24_pool` and the `f5w24` AIR. -/
def updatedFrontier {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (n : Nat) (frontier : Nat → D) (leaf : D) (j : Nat) : D :=
  let c := carryOf n
  if j < c then emptyNode compress emptyLeaf j
  else if j = c then appendChain compress emptyLeaf n frontier leaf c
  else frontier j

/-- Master frontier-preservation theorem: updating `root` to `appendChain 20` and `frontier`
via `updatedFrontier` preserves `FrontierInv` for `leaves ++ [leaf]`. -/
theorem frontierInv_append_step {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) (leaf : D)
    (hInv : FrontierInv compress emptyLeaf leaves root frontier)
    (hLtCap : leaves.length < 2 ^ 20) :
    FrontierInv compress emptyLeaf (leaves ++ [leaf])
      (appendChain compress emptyLeaf leaves.length frontier leaf 20)
      (updatedFrontier compress emptyLeaf leaves.length frontier leaf) := by
  set n := leaves.length with hnEq
  set c := carryOf n with hcDef
  obtain ⟨hcLe, hBelow, hAt⟩ := carryOf_spec n
  refine ⟨by simp; omega,
    appendChain_20_eq_root compress emptyLeaf leaves root frontier leaf hInv hLtCap, ?_⟩
  intro j hj
  simp only [List.length_append, List.length_singleton, updatedFrontier, ← hnEq, ← hcDef]
  by_cases hLt : j < c
  · have hBitF : (n + 1).testBit j = false := succ_testBit_lt_carry hBelow hLt
    simp only [hLt, ↓reduceIte, hBitF, Bool.false_eq_true]
  · by_cases hEq : j = c
    · subst hEq
      have hAtC : n.testBit c = false := hAt hj
      have hBitT : (n + 1).testBit c = true := succ_testBit_eq_carry hBelow hAtC
      simp only [Nat.lt_irrefl, ↓reduceIte, hBitT]
      have hChain := appendChain_eq_subtreeAt compress emptyLeaf leaves root frontier leaf hInv c hcLe
      rw [← hnEq] at hChain
      have hDivEq : (n + 1) / 2 ^ (c + 1) = n / 2 ^ (c + 1) :=
        succ_div_pow_eq_of_gt_carry hBelow hAtC (Nat.lt_succ_self c)
      have hBlock : (n / 2 ^ (c + 1)) * 2 ^ (c + 1) = (n / 2 ^ c) * 2 ^ c :=
        blockStart_succ_eq_of_testBit_false n c hAtC
      rw [hDivEq, hBlock]
      exact hChain
    · have hGt : c < j := by omega
      have hAtC : n.testBit c = false := hAt (by omega)
      have hBitEq : (n + 1).testBit j = n.testBit j := succ_testBit_gt_carry hBelow hAtC hGt
      have hDivEq : (n + 1) / 2 ^ (j + 1) = n / 2 ^ (j + 1) :=
        succ_div_pow_eq_of_gt_carry hBelow hAtC (by omega)
      simp only [hLt, hEq, ↓reduceIte, hBitEq, hDivEq]
      have hf := hInv.2.2 j hj
      rw [← hnEq] at hf
      cases hBit : n.testBit j with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [hBit] using hf
      | true =>
        simp only [↓reduceIte]
        have hfT : frontier j = subtreeAt compress emptyLeaf j ((n / 2 ^ (j + 1)) * 2 ^ (j + 1)) leaves := by
          simpa [hBit] using hf
        have hBound : (n / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j ≤ leaves.length := by
          rw [blockStart_succ_add_eq_of_testBit_true n j hBit]
          exact Nat.div_mul_le_self n (2 ^ j)
        rw [hfT, subtreeAt_append_left compress emptyLeaf j _ leaves leaf hBound]

/-! ## 3. Pinned `AspisV2Pool.pair_forest_w24.append_one_24_pool` Frontier Invariant Proof -/

/-- Frontier extraction from a pinned `IncrementalMerkleTree24`. -/
def treeFrontier24 (tree : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24) (j : Nat) : Digest24 :=
  if h : j < 20 then
    digest24OfArray (tree.frontier.val[j]'(by
      have hp := tree.frontier.property
      change tree.frontier.val.length = 20 at hp; omega))
  else zeroDigest24

/-- Full frontier invariant on a pinned `IncrementalMerkleTree24` for leaf list `leaves`. -/
def TreeFrontierInv24 (leaves : List Digest24)
    (tree : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24) : Prop :=
  tree.next_leaf_index.val = leaves.length ∧
  FrontierInv modelPoseidon24Ops.nodeCompress zeroDigest24 leaves
    (digest24OfArray tree.root) (treeFrontier24 tree)

private theorem tree_depth_24_val :
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val = 20 := by
  unfold aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; rfl

private theorem pair_capacity_24_spec :
    aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
  unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
  have hLt : (20#usize).val < (UScalarTy.U64).numBits := by
    rw [UScalarTy.U64_numBits_eq]; decide
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change ((1#u64).bv <<< (20#usize).val).toNat = 1048576
  decide

private theorem u64_shr_and_one_eq (x : U64) (k : Usize) (hk : k.val < 20) :
    ((U64.wrapping_shr x (UScalar.cast .U32 k)) &&& 1#u64 = 0#u64) ↔
      x.val.testBit k.val = false := by
  have hkCast : (UScalar.cast .U32 k).val = k.val := by
    change (BitVec.setWidth 32 k.bv).toNat = k.bv.toNat
    have hkv : k.bv.toNat = k.val := rfl
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hShrVal : (U64.wrapping_shr x (UScalar.cast .U32 k)).val = x.val / 2 ^ k.val := by
    simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
    change (x.bv >>> ((UScalar.cast .U32 k).val % 64)).toNat = x.bv.toNat / 2 ^ k.val
    rw [hkCast, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hAndVal : ((U64.wrapping_shr x (UScalar.cast .U32 k)) &&& 1#u64).val = (x.val / 2 ^ k.val) % 2 := by
    have h1 : ((U64.wrapping_shr x (UScalar.cast .U32 k)) &&& 1#u64).val =
        (U64.wrapping_shr x (UScalar.cast .U32 k)).val &&& (1#u64).val :=
      BitVec.toNat_and _ _
    rw [h1, hShrVal]
    change (x.val / 2 ^ k.val) &&& 1 = (x.val / 2 ^ k.val) % 2
    exact Nat.and_one_is_mod _
  rw [testBit_false_iff_div_mod]
  constructor
  · intro hEq
    have hv := congrArg UScalar.val hEq
    rw [hAndVal] at hv
    exact hv
  · intro hMod
    apply UScalar.eq_of_val_eq
    rw [hAndVal]
    exact hMod

private theorem array_index_usize_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

private theorem array_update_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n,
      Array.update a i x = .ok a' ∧
      a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

private theorem usize_wadd_1_exact {a : Usize} (h : a.val < 20) :
    (Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hB : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq with
    | inl h32 => rw [h32]
    | inr h64 => rw [h64]; decide
  exact Nat.mod_eq_of_lt (by change a.val + 1 < _; omega)

/-- Shorthand for a pinned 10-limb `M31` digest array. -/
abbrev Digest24Arr := Array aspis_core.field.M31 10#usize

/-- Shorthand for a pinned 20-level frontier array. -/
abbrev Frontier24Arr := Array Digest24Arr 20#usize

/-- Frontier digest projection of a raw 20-element `M31[10]` array. -/
def frontierOfArr24 (fr : Frontier24Arr) (j : Nat) : Digest24 :=
  if h : j < 20 then
    digest24OfArray (fr.val[j]'(by
      have hp := fr.property; change fr.val.length = 20 at hp; omega))
  else zeroDigest24

/-- Exact loop specification of `AspisV2Pool.pair_forest_w24.append_one_24_pool_loop`. -/
theorem append_one_24_pool_loop_spec
    (frontier0 : Frontier24Arr)
    (index : U64)
    (leaf : Digest24Arr) :
    ∃ (frontierOut : Frontier24Arr) (rootOut : Digest24Arr),
      pair_forest_w24.append_one_24_pool_loop frontier0 index frontier0 leaf false 0#usize =
        .ok (frontierOut, rootOut) ∧
      digest24OfArray rootOut =
        appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 index.val
          (frontierOfArr24 frontier0) (digest24OfArray leaf) 20 ∧
      ∀ j (hj : j < 20),
        digest24OfArray (frontierOut.val[j]'(by
          have hp := frontierOut.property; change frontierOut.val.length = 20 at hp; omega)) =
        updatedFrontier modelPoseidon24Ops.nodeCompress zeroDigest24 index.val
          (frontierOfArr24 frontier0) (digest24OfArray leaf) j := by
  let f0 := frontierOfArr24 frontier0
  set c := carryOf index.val with hcDef
  obtain ⟨hcLe, hBelow, hAt⟩ := carryOf_spec index.val
  rw [← hcDef] at hcLe hBelow hAt
  let P : Nat → (Array (Array aspis_core.field.M31 10#usize) 20#usize ×
      Array aspis_core.field.M31 10#usize × Bool × Usize) → Prop := fun rem st =>
    let fr := st.1
    let cur := st.2.1
    let cset := st.2.2.1
    let lvl := st.2.2.2
    lvl.val + rem = 20 ∧
    (cset = true ↔ c < lvl.val) ∧
    digest24OfArray cur =
      appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) lvl.val ∧
    (∀ j (hj : j < 20),
      digest24OfArray (fr.val[j]'(by
        have hp := fr.property; change fr.val.length = 20 at hp; omega)) =
      if j < lvl.val then
        updatedFrontier modelPoseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) j
      else f0 j)
  have hLoop := aeneas_loop_spec
    (fun (fr, cur, cset, lvl) =>
      pair_forest_w24.append_one_24_pool_loop.body frontier0 index fr cur cset lvl)
    P
    (fun res =>
      digest24OfArray res.2 =
        appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) 20 ∧
      ∀ j (hj : j < 20),
        digest24OfArray (res.1.val[j]'(by
          have hp := res.1.property; change res.1.val.length = 20 at hp; omega)) =
        updatedFrontier modelPoseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) j)
    ?_ ?_ 20 (frontier0, leaf, false, 0#usize)
    ⟨rfl, by simp, rfl, fun j hj => by simp [f0, frontierOfArr24, hj]⟩
  · obtain ⟨⟨frOut, rootOut⟩, hRes, hRoot, hFr⟩ := hLoop
    exact ⟨frOut, rootOut, hRes, hRoot, hFr⟩
  · intro rem ⟨fr, cur, cset, lvl⟩ ⟨hlvl, hcset, hCur, hFr⟩
    dsimp only at hlvl hcset hCur hFr
    have hLt20 : lvl.val < 20 := by omega
    have hCond : lvl < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
      show lvl.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val
      rw [tree_depth_24_val]; exact hLt20
    unfold pair_forest_w24.append_one_24_pool_loop.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    have hLvl1 : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := usize_wadd_1_exact hLt20
    by_cases hZero : ((U64.wrapping_shr index (UScalar.cast .U32 lvl)) &&& 1#u64) = 0#u64
    · have hBitF : index.val.testBit lvl.val = false := (u64_shr_and_one_eq index lvl hLt20).mp hZero
      simp only [hZero, ↓reduceIte]
      have hcLeLvl : c ≤ lvl.val := by
        by_contra hGt
        have := hBelow lvl.val (by omega)
        rw [hBitF] at this; exact Bool.false_ne_true this
      have hEmpIdx := array_index_usize_ok' aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl
        (by change lvl.val < 21; omega)
      set empLvl := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]'(by
        have hp := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
        change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at hp; omega)
      have hEmpEq : digest24OfArray empLvl = emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 lvl.val :=
        (pair_empty_roots_24_eq_emptyNode ⟨lvl.val, by omega⟩).2
      obtain ⟨cur2, hComp, _, hCompEq⟩ := merkle_node_compress_24_pool_spec cur empLvl
      have hCur2Eq : digest24OfArray cur2 =
          appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) (lvl.val + 1) := by
        simp only [appendChain, hBitF, Bool.false_eq_true, ↓reduceIte]
        rw [hCompEq, hCur, hEmpEq]
      cases hcs : cset with
      | true =>
        have hcLt : c < lvl.val := hcset.mp hcs
        simp only [↓reduceIte, hEmpIdx, bind_ok, hComp]
        refine ⟨(fr, cur2, true, Usize.wrapping_add lvl 1#usize), by exact bind_ok _ _,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show c < lvl.val + 1 by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1, hFr j hj]
        by_cases hjLvl : j < lvl.val
        · simp only [hjLvl, show j < lvl.val + 1 by omega, ↓reduceIte]
        · by_cases hjEq : j = lvl.val
          · subst hjEq
            simp only [Nat.lt_irrefl, show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
            unfold updatedFrontier
            have hNotLt : ¬ (lvl.val < c) := by omega
            have hNotEq : lvl.val ≠ c := by omega
            simp only [← hcDef, hNotLt, hNotEq, ↓reduceIte]
          · simp only [hjLvl, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
      | false =>
        have hcEq : c = lvl.val := by
          have hNotLt : ¬ (c < lvl.val) := fun h => by have := hcset.mpr h; rw [hcs] at this; exact Bool.false_ne_true this
          omega
        obtain ⟨fr', hUpd, hUpdVal⟩ := array_update_ok' fr lvl cur (by change lvl.val < 20; omega)
        simp only [Bool.false_eq_true, ↓reduceIte, hUpd, hEmpIdx, hComp, bind_ok]
        refine ⟨(fr', cur2, true, Usize.wrapping_add lvl 1#usize), by exact bind_ok _ _,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show c < lvl.val + 1 by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1]
        by_cases hjEq : j = lvl.val
        · subst hjEq
          have hGet : fr'.val[lvl.val]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) = cur := by
            simp [hUpdVal, List.getElem_set_self]
          rw [hGet, hCur]
          simp only [show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
          unfold updatedFrontier
          simp only [← hcDef, ← hcEq, Nat.lt_irrefl, ↓reduceIte]
        · have hGet : fr'.val[j]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) =
              fr.val[j]'(by have hp := fr.property; change fr.val.length = 20 at hp; omega) := by
            simp only [hUpdVal]; rw [List.getElem_set_ne (by omega)]
          rw [hGet, hFr j hj]
          by_cases hjLt : j < lvl.val
          · simp only [hjLt, show j < lvl.val + 1 by omega, ↓reduceIte]
          · simp only [hjLt, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
    · have hBitT : index.val.testBit lvl.val = true := by
        cases hb : index.val.testBit lvl.val
        · exact absurd ((u64_shr_and_one_eq index lvl hLt20).mpr hb) hZero
        · rfl
      simp only [hZero, ↓reduceIte]
      have hcNe : c ≠ lvl.val := by
        intro hEq
        have := hAt (by omega)
        rw [hEq, hBitT] at this; exact Bool.false_ne_true this.symm
      have hLeftIdx := array_index_usize_ok' frontier0 lvl (by change lvl.val < 20; omega)
      set leftLvl := frontier0.val[lvl.val]'(by
        have hp := frontier0.property; change frontier0.val.length = 20 at hp; omega)
      have hLeftEq : digest24OfArray leftLvl = f0 lvl.val := by
        simp [f0, frontierOfArr24, hLt20, leftLvl]
      obtain ⟨cur2, hComp, _, hCompEq⟩ := merkle_node_compress_24_pool_spec leftLvl cur
      have hCur2Eq : digest24OfArray cur2 =
          appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) (lvl.val + 1) := by
        simp only [appendChain, hBitT, ↓reduceIte]
        rw [hCompEq, hLeftEq, hCur]
      cases hcs : cset with
      | true =>
        have hcLt : c < lvl.val := hcset.mp hcs
        simp only [↓reduceIte, hLeftIdx, hComp, bind_ok]
        refine ⟨(fr, cur2, true, Usize.wrapping_add lvl 1#usize), rfl,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show c < lvl.val + 1 by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1, hFr j hj]
        by_cases hjLvl : j < lvl.val
        · simp only [hjLvl, show j < lvl.val + 1 by omega, ↓reduceIte]
        · by_cases hjEq : j = lvl.val
          · subst hjEq
            simp only [Nat.lt_irrefl, show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
            unfold updatedFrontier
            have hNotLt : ¬ (lvl.val < c) := by omega
            have hNotEq : lvl.val ≠ c := by omega
            simp only [← hcDef, hNotLt, hNotEq, ↓reduceIte]
          · simp only [hjLvl, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
      | false =>
        have hcGt : lvl.val < c := by
          have hNotLt : ¬ (c < lvl.val) := fun h => by have := hcset.mpr h; rw [hcs] at this; exact Bool.false_ne_true this
          omega
        have hEmpIdx := array_index_usize_ok' aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl
          (by change lvl.val < 21; omega)
        set empLvl := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]'(by
          have hp := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
          change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at hp; omega)
        have hEmpEq : digest24OfArray empLvl = emptyNode modelPoseidon24Ops.nodeCompress zeroDigest24 lvl.val :=
          (pair_empty_roots_24_eq_emptyNode ⟨lvl.val, by omega⟩).2
        obtain ⟨fr', hUpd, hUpdVal⟩ := array_update_ok' fr lvl empLvl (by change lvl.val < 20; omega)
        simp only [Bool.false_eq_true, ↓reduceIte, hEmpIdx, hUpd, hLeftIdx, hComp, bind_ok]
        refine ⟨(fr', cur2, false, Usize.wrapping_add lvl 1#usize), rfl,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show ¬ (c < lvl.val + 1) by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1]
        by_cases hjEq : j = lvl.val
        · subst hjEq
          have hGet : fr'.val[lvl.val]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) = empLvl := by
            simp [hUpdVal, List.getElem_set_self]
          rw [hGet, hEmpEq]
          simp only [show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
          unfold updatedFrontier
          simp only [← hcDef, hcGt, ↓reduceIte]
        · have hGet : fr'.val[j]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) =
              fr.val[j]'(by have hp := fr.property; change fr.val.length = 20 at hp; omega) := by
            simp only [hUpdVal]; rw [List.getElem_set_ne (by omega)]
          rw [hGet, hFr j hj]
          by_cases hjLt : j < lvl.val
          · simp only [hjLt, show j < lvl.val + 1 by omega, ↓reduceIte]
          · simp only [hjLt, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
  · intro ⟨fr, cur, cset, lvl⟩ ⟨hlvl, _, hCur, hFr⟩
    dsimp only at hlvl hCur hFr
    have hEq20 : lvl.val = 20 := by omega
    have hCond : ¬ (lvl < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) := by
      show ¬ (lvl.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val)
      rw [tree_depth_24_val]; omega
    unfold pair_forest_w24.append_one_24_pool_loop.body
    simp only [hCond, ↓reduceIte]
    refine ⟨(fr, cur), rfl, ?_, ?_⟩
    · dsimp only; rw [← hEq20]; exact hCur
    · intro j hj
      dsimp only
      simpa [hEq20, hj] using hFr j hj

private theorem std_bind_eq_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {b : β} :
    (Std.bind x f = .ok b) ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  constructor
  · intro h
    cases hx : x.match with
    | ok a =>
      have hx' : x = .ok a := Result.match.isOk.mp hx
      exact ⟨a, hx', by rw [hx', Aeneas.Std.bind_ok] at h; exact h⟩
    | vis e k =>
      have hx' : x = .vis e k := Result.match.isVis.mp hx
      rw [hx', Aeneas.Std.bind_vis] at h; simp at h
    | div =>
      have hx' : x = .div := Result.match.isDiv.mp hx
      rw [hx', Aeneas.Std.bind_div] at h; simp at h
  · rintro ⟨a, rfl, hfa⟩
    rw [Aeneas.Std.bind_ok]; exact hfa

/-- **Headline Item (3a)**: Pinned `AspisV2Pool.pair_forest_w24.append_one_24_pool` preserves
`TreeFrontierInv24` on every accepted append, yielding the exact new subtree root
`subtreeAt modelPoseidon24Ops.nodeCompress zeroDigest24 20 0 (leaves ++ [digest24OfArray leaf])`. -/
theorem append_one_24_pool_preserves_invariant
    (leaves : List Digest24)
    (tree tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24)
    (leaf : Array aspis_core.field.M31 10#usize)
    (hInv : TreeFrontierInv24 leaves tree)
    (hOk : pair_forest_w24.append_one_24_pool tree leaf = .ok (.Ok tree')) :
    TreeFrontierInv24 (leaves ++ [digest24OfArray leaf]) tree' := by
  unfold pair_forest_w24.append_one_24_pool at hOk
  rw [pair_capacity_24_spec, bind_ok] at hOk
  by_cases hGe : tree.next_leaf_index ≥ 1048576#u64
  · simp only [hGe, ↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk
    obtain ⟨_, _, hErr⟩ := hOk
    have := Result.ok_injective hErr; cases this
  · simp only [hGe, ↓reduceIte] at hOk
    have hLtCap : tree.next_leaf_index.val < 2 ^ 20 := by
      have hNot : ¬ (1048576 ≤ tree.next_leaf_index.val) := fun h =>
        hGe ((UScalar.le_equiv 1048576#u64 tree.next_leaf_index).mpr h)
      omega
    rw [std_bind_eq_ok_iff] at hOk
    obtain ⟨b, _, hOk⟩ := hOk
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk
      obtain ⟨_, _, hErr⟩ := hOk
      have := Result.ok_injective hErr; cases this
    | true =>
      simp only [↓reduceIte] at hOk
      obtain ⟨frOut, rootOut, hLoop, hRootOut, hFrOut⟩ :=
        append_one_24_pool_loop_spec tree.frontier tree.next_leaf_index leaf
      rw [hLoop, bind_ok] at hOk
      simp only [lift, bind_ok] at hOk
      have hTreeEq := core.result.Result.Ok.inj (Result.ok_injective hOk)
      subst hTreeEq
      have hIdxEq : tree.next_leaf_index.val = leaves.length := hInv.1
      have hAdd1 : (U64.wrapping_add tree.next_leaf_index 1#u64).val = leaves.length + 1 := by
        rw [U64.wrapping_add_val_eq, show UScalar.size .U64 = 2 ^ 64 by simp [UScalar.size_def, UScalarTy.U64_numBits_eq]]
        change (tree.next_leaf_index.val + 1) % 2 ^ 64 = leaves.length + 1
        rw [Nat.mod_eq_of_lt (by omega), hIdxEq]
      have hStep := frontierInv_append_step modelPoseidon24Ops.nodeCompress zeroDigest24
        leaves (digest24OfArray tree.root) (treeFrontier24 tree) (digest24OfArray leaf)
        hInv.2 (by omega)
      refine ⟨by simp [hAdd1], hStep.1, ?_, ?_⟩
      · dsimp only
        rw [hRootOut]
        have hF0 : frontierOfArr24 tree.frontier = treeFrontier24 tree := rfl
        rw [hF0, hIdxEq]
        exact hStep.2.1
      · intro j hj
        have hStepJ := hStep.2.2 j hj
        dsimp only [treeFrontier24]
        simp only [hj, ↓reduceDIte]
        rw [hFrOut j hj]
        have hF0 : frontierOfArr24 tree.frontier = treeFrontier24 tree := rfl
        rw [hF0, hIdxEq]
        exact hStepJ

/-! ## 4. Verifier Afterstate Append Correspondence (`P7/Validation.lean` + `f5w24` AIR) -/

/-- **Headline Item (3b)**: Verifier afterstate append correspondence.
For any validated `V2.Sound.IOP.Payment.Public` `u` (`validate u = some s`), if the pre-state
`(u.current, u.frontier)` satisfies `FrontierInv` for `leaves` (`leaves.length = s.appendIndex`),
and the AIR append chain (blocks `34..53` from `pairLeaf`) produces `s.nextRoot` at level `20`
and `s.after (carry s)` at level `carry s` (when `carry s < 20`), then the validated afterstate
`(s.nextRoot, s.after)` satisfies `FrontierInv` for `leaves ++ [pairLeaf]`. -/
theorem verifier_afterstate_preserves_invariant
    (u : V2.Sound.IOP.Payment.Public) (s : V2.Sound.IOP.Payment.Statement)
    (hVal : V2.Sound.IOP.Payment.validate u = some s)
    (leaves : List Digest24) (pairLeaf : Digest24)
    (hIdx : leaves.length = s.appendIndex)
    (hPre : FrontierInv modelPoseidon24Ops.nodeCompress zeroDigest24 leaves u.current u.frontier)
    (hNextRoot : s.nextRoot =
      appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf 20)
    (hAtCarry : V2.Sound.IOP.Payment.carry s < 20 →
      s.after (V2.Sound.IOP.Payment.carry s) =
        appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf
          (V2.Sound.IOP.Payment.carry s)) :
    FrontierInv modelPoseidon24Ops.nodeCompress zeroDigest24 (leaves ++ [pairLeaf]) s.nextRoot s.after := by
  obtain ⟨⟨_, hTrans, _, _⟩, rfl⟩ := (V2.Sound.IOP.Payment.validated u s).mp hVal
  have hLtCap : leaves.length < 2 ^ 20 := by rw [hIdx]; exact hTrans.2.2.2.1
  have hStep := frontierInv_append_step modelPoseidon24Ops.nodeCompress zeroDigest24
    leaves u.current u.frontier pairLeaf hPre hLtCap
  have hCarryEq : V2.Sound.IOP.Payment.carry u.toStatement = carryOf u.appendIndex := rfl
  refine ⟨hStep.1, ?_, ?_⟩
  · rw [hNextRoot, ← hIdx]
    exact hStep.2.1
  · intro j hj
    have hAfterJ := V2.Sound.IOP.Payment.frontier u hVal
      (appendChain modelPoseidon24Ops.nodeCompress zeroDigest24 u.appendIndex u.frontier pairLeaf
        (V2.Sound.IOP.Payment.carry u.toStatement))
      hAtCarry j hj
    have hStepJ := hStep.2.2 j hj
    rw [← hStepJ]
    rw [hAfterJ]
    unfold updatedFrontier
    dsimp only
    rw [hIdx, ← hCarryEq]
    by_cases hEq : j = V2.Sound.IOP.Payment.carry u.toStatement
    · subst hEq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rfl
    · by_cases hLt : j < V2.Sound.IOP.Payment.carry u.toStatement
      · simp only [hEq, hLt, true_or, ↓reduceIte]
        exact emptyAt_eq_emptyNode j (by omega)
      · simp only [hEq, hLt, false_or, ↓reduceIte]
        cases hBit : u.appendIndex.testBit j with
        | false =>
          simp only [↓reduceIte]
          have hPreJ := hPre.2.2 j hj
          rw [hIdx, hBit] at hPreJ
          simp only [Bool.false_eq_true, ↓reduceIte] at hPreJ
          rw [hPreJ]
          exact emptyAt_eq_emptyNode j (by omega)
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]
          rfl


/-- On every accepted `append_one_24_pool`, the output `tree'.root` is canonical (`DigestCanonical`),
since iteration `level = 19` sets `current` to the output of `merkle_node_compress_24_pool`. -/
theorem append_one_24_pool_root_canonical
    (tree tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24)
    (leaf : Array aspis_core.field.M31 10#usize)
    (hOk : pair_forest_w24.append_one_24_pool tree leaf = .ok (.Ok tree')) :
    DigestCanonical tree'.root := by
  have hLoopCan : ∀ (fr0 : Frontier24Arr) (idx : U64) (lf : Digest24Arr),
      ∃ frOut rootOut,
        pair_forest_w24.append_one_24_pool_loop fr0 idx fr0 lf false 0#usize = .ok (frOut, rootOut) ∧
        DigestCanonical rootOut := by
    intro fr0 idx lf
    let P : Nat → (Frontier24Arr × Digest24Arr × Bool × Usize) → Prop := fun rem st =>
      st.2.2.2.val + rem = 20 ∧ (0 < st.2.2.2.val → DigestCanonical st.2.1)
    have hL := aeneas_loop_spec
      (fun (fr, cur, cset, lvl) =>
        pair_forest_w24.append_one_24_pool_loop.body fr0 idx fr cur cset lvl)
      P (fun res => DigestCanonical res.2) ?_ ?_ 20 (fr0, lf, false, 0#usize)
      ⟨rfl, fun h => by simp at h⟩
    · obtain ⟨⟨frOut, rootOut⟩, hRes, hCan⟩ := hL
      exact ⟨frOut, rootOut, hRes, hCan⟩
    · intro rem ⟨fr, cur, cset, lvl⟩ ⟨hlvl, _⟩
      dsimp only at hlvl
      have hLt20 : lvl.val < 20 := by omega
      have hCond : lvl < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
        show lvl.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val
        rw [tree_depth_24_val]; exact hLt20
      unfold pair_forest_w24.append_one_24_pool_loop.body
      simp only [hCond, ↓reduceIte, lift, bind_ok]
      have hLvl1 : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := usize_wadd_1_exact hLt20
      by_cases hZero : ((U64.wrapping_shr idx (UScalar.cast .U32 lvl)) &&& 1#u64) = 0#u64
      · simp only [hZero, ↓reduceIte]
        have hEmpIdx := array_index_usize_ok' aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl
          (by change lvl.val < 21; omega)
        set empLvl := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]'(by
          have hp := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
          change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at hp; omega)
        obtain ⟨cur2, hComp, hCan2, _⟩ := merkle_node_compress_24_pool_spec cur empLvl
        cases cset with
        | true =>
          simp only [↓reduceIte, hEmpIdx, hComp, bind_ok]
          exact ⟨(fr, cur2, true, Usize.wrapping_add lvl 1#usize), by exact bind_ok _ _,
            by dsimp only; omega, fun _ => hCan2⟩
        | false =>
          obtain ⟨fr', hUpd, _⟩ := array_update_ok' fr lvl cur (by change lvl.val < 20; omega)
          simp only [Bool.false_eq_true, ↓reduceIte, hUpd, hEmpIdx, hComp, bind_ok]
          exact ⟨(fr', cur2, true, Usize.wrapping_add lvl 1#usize), by exact bind_ok _ _,
            by dsimp only; omega, fun _ => hCan2⟩
      · simp only [hZero, ↓reduceIte]
        have hLeftIdx := array_index_usize_ok' fr0 lvl (by change lvl.val < 20; omega)
        set leftLvl := fr0.val[lvl.val]'(by
          have hp := fr0.property; change fr0.val.length = 20 at hp; omega)
        obtain ⟨cur2, hComp, hCan2, _⟩ := merkle_node_compress_24_pool_spec leftLvl cur
        cases cset with
        | true =>
          simp only [↓reduceIte, hLeftIdx, bind_ok]
          rw [hComp, bind_ok, bind_ok]
          exact ⟨(fr, cur2, true, Usize.wrapping_add lvl 1#usize), rfl,
            by dsimp only; omega, fun _ => hCan2⟩
        | false =>
          have hEmpIdx := array_index_usize_ok' aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl
            (by change lvl.val < 21; omega)
          set empLvl := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]'(by
            have hp := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
            change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at hp; omega)
          obtain ⟨fr', hUpd, _⟩ := array_update_ok' fr lvl empLvl (by change lvl.val < 20; omega)
          simp only [Bool.false_eq_true, ↓reduceIte, hEmpIdx, hLeftIdx, bind_ok]
          rw [hUpd, bind_ok, hComp, bind_ok, bind_ok]
          exact ⟨(fr', cur2, false, Usize.wrapping_add lvl 1#usize), rfl,
            by dsimp only; omega, fun _ => hCan2⟩
    · intro ⟨fr, cur, cset, lvl⟩ ⟨hlvl, hCan⟩
      dsimp only at hlvl hCan
      have hCond : ¬ (lvl < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) := by
        show ¬ (lvl.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val)
        rw [tree_depth_24_val]; omega
      unfold pair_forest_w24.append_one_24_pool_loop.body
      simp only [hCond, ↓reduceIte]
      exact ⟨(fr, cur), rfl, hCan (by omega)⟩
  unfold pair_forest_w24.append_one_24_pool at hOk
  rw [pair_capacity_24_spec, bind_ok] at hOk
  by_cases hGe : tree.next_leaf_index ≥ 1048576#u64
  · simp only [hGe, ↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; cases Result.ok_injective hErr
  · simp only [hGe, ↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨b, _, hOk⟩ := hOk
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; cases Result.ok_injective hErr
    | true =>
      simp only [↓reduceIte] at hOk
      obtain ⟨frOut, rootOut, hLoop, hCanOut⟩ := hLoopCan tree.frontier tree.next_leaf_index leaf
      rw [hLoop, bind_ok] at hOk
      simp only [lift, bind_ok] at hOk
      cases core.result.Result.Ok.inj (Result.ok_injective hOk)
      exact hCanOut

#print axioms blockState_eq_permute24
#print axioms permute24_pool_spec
#print axioms merkle_node_compress_24_pool_match
#print axioms pair_leaf_compress_24_pool_match
#print axioms derive_deposit_salt_24_pool_match
#print axioms note_commitment_24_pool_match
#print axioms pair_forest_global_root_24_pool_match
#print axioms append_one_24_pool_preserves_invariant
#print axioms append_one_24_pool_root_canonical
#print axioms verifier_afterstate_preserves_invariant

end V2.Funds11.Poseidon24Ref
