import complete9.Types9
import model.SpendRelation
import nkwallet.join.ClientOpeningNK
import BlockEquations

/-!
# V2-PIN-8 Poseidon2 & Empty-Root Bridges (`complete9/EmptyRootsNK9`)

Connects the symbolic width-24 Poseidon2 primitives in `complete9/Types9` (`blockState9`,
`authDigest9`, `splitOwner9`, `nullifierNK9`, `d1NK9`, `noteCommit9`, `nodeCompress9`,
`pairHash9`, `emptyNode9`) to:
1. `V2.ZK.P15.blockState` and `V2Model.modelPoseidon24Ops.nodeCompress`;
2. `V2.Sound.IOP.Payment.emptyAt j` and `V2.ClientProof.Path.empty j` for all `j ≤ 20`;
3. `V2.ClientProof.Perm.permute24`, `sponge`, `nf`, `squeeze`, `note`, `Path.parent`,
   `Path.pairModel`, and `Path.leaf` used by the translated R16 client witness builder.

Zero `sorry`, zero `AspisV2Pool` PIN-6 dependency, standard Lean axioms only.
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2Model
open V2.ClientProof V2.ClientProof.Perm V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.Coupling.R3
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local instance : NeZero P24 := ⟨by unfold P24; decide⟩

private theorem row_len10 (d : Digest24) : (Builder.row d).val.length = 10 := by
  simpa using (Builder.row d).property

/-! ## 1. Equivalence of `blockState9`, `V2.ZK.P15.blockState`, and `Perm.permute24` -/

private theorem externalM9_eq_extLinear24 (z : StateM9) (i : Fin 24) :
    externalM9 z i.val = extLinear24 (fun j : Fin 24 => z j.val) i := by
  unfold externalM9 extLinear24; rfl

private theorem fullM9_eq_fullRound24 (r : ℕ) (z : StateM9) (i : Fin 24) :
    fullM9 r z i.val = fullRound24 (extRc24 r) (fun j : Fin 24 => z j.val) i := by
  unfold fullM9 fullRound24 extRc24
  exact externalM9_eq_extLinear24 _ i

private theorem partialRoundM9_eq_internalRound24 (r : ℕ) (z : StateM9) (i : Fin 24) :
    partialRoundM9 r z (z 0) i.val = internalRound24 (intRc24 r) (fun j : Fin 24 => z j.val) i := by
  unfold partialRoundM9 internalRound24 intLinear24 intRc24
  dsimp only
  have hY : ∀ j : Fin 24,
      (if j.val = 0 then (z 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val) =
      (if j.val = 0 then (z j.val + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val) := by
    intro j; by_cases hj : j.val = 0 <;> simp [hj]
  have hSum : (∑ j : Fin 24, if j.val = 0 then (z 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val) =
      ∑ j : Fin 24, if j.val = 0 then (z j.val + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val :=
    Finset.sum_congr rfl fun j _ => hY j
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact congrArg (· - 2 * (z 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5) hSum
  · simp only [hi, ↓reduceIte]
    exact congrArg (· + (2 : M) ^ (i.val - 1) * z i.val) hSum

private theorem externalM_eq_extLinear24' (z : V2.ZK.P15.StateM) (i : Fin 24) :
    V2.ZK.P15.externalM z i.val = extLinear24 (fun j : Fin 24 => z j.val) i := by
  unfold V2.ZK.P15.externalM extLinear24; rfl

private theorem fullM_eq_fullRound24' (r : ℕ) (z : V2.ZK.P15.StateM) (i : Fin 24) :
    V2.ZK.P15.fullM r z i.val = fullRound24 (extRc24 r) (fun j : Fin 24 => z j.val) i := by
  unfold V2.ZK.P15.fullM fullRound24 extRc24
  exact externalM_eq_extLinear24' _ i

private theorem partialRoundM_eq_internalRound24' (r : ℕ) (z : V2.ZK.P15.StateM) (i : Fin 24) :
    V2.ZK.P15.partialRoundM r z (z 0) i.val =
      internalRound24 (intRc24 r) (fun j : Fin 24 => z j.val) i := by
  unfold V2.ZK.P15.partialRoundM internalRound24 intLinear24 intRc24
  dsimp only
  have hY : ∀ j : Fin 24,
      (if j.val = 0 then (z 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val) =
      (if j.val = 0 then (z j.val + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val) := by
    intro j; by_cases hj : j.val = 0 <;> simp [hj]
  have hSum : (∑ j : Fin 24, if j.val = 0 then (z 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val) =
      ∑ j : Fin 24, if j.val = 0 then (z j.val + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5 else z j.val :=
    Finset.sum_congr rfl fun j _ => hY j
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    exact congrArg (· - 2 * (z 0 + ((Payment.partialConstants[r]?.getD 0 : ℕ) : M)) ^ 5) hSum
  · simp only [hi, ↓reduceIte]
    exact congrArg (· + (2 : M) ^ (i.val - 1) * z i.val) hSum

private theorem applyFullRounds24_4' (r : ℕ) (z : State24) :
    applyFullRounds24 r 4 z =
      fullRound24 (extRc24 (r + 3)) (fullRound24 (extRc24 (r + 2))
        (fullRound24 (extRc24 (r + 1)) (fullRound24 (extRc24 r) z))) := rfl

private theorem applyInternalRounds24_2' (r : ℕ) (z : State24) :
    applyInternalRounds24 r 2 z =
      internalRound24 (intRc24 (r + 1)) (internalRound24 (intRc24 r) z) := rfl

private theorem applyInternalRounds24_4' (r : ℕ) (z : State24) :
    applyInternalRounds24 r 4 z =
      internalRound24 (intRc24 (r + 3)) (internalRound24 (intRc24 (r + 2))
        (internalRound24 (intRc24 (r + 1)) (internalRound24 (intRc24 r) z))) := rfl

private theorem applyInternalRounds24_add' (start a b : ℕ) (z : State24) :
    applyInternalRounds24 start (a + b) z =
      applyInternalRounds24 (start + a) b (applyInternalRounds24 start a z) := by
  induction a generalizing start z with
  | zero => simp [applyInternalRounds24]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [applyInternalRounds24]
    rw [ih (start + 1) (internalRound24 (intRc24 start) z)]
    rw [show start + 1 + a = start + (a + 1) by omega]

/-- Symbolic equivalence between `blockState9 init abs 11` and `Perm.permute24`. -/
theorem blockState9_eq_permute24 (init abs : StateM9) :
    (fun i : Fin 24 => blockState9 init abs 11 i.val) =
      permute24 (fun i : Fin 24 => if i.val < 14 then init i.val + abs i.val else init i.val) := by
  let toS : StateM9 → State24 := fun s i => s i.val
  let s0 : State24 := fun i => if i.val < 14 then init i.val + abs i.val else init i.val
  have hExt : ∀ s, toS (externalM9 s) = extLinear24 (toS s) := fun s => funext (externalM9_eq_extLinear24 s)
  have hFull : ∀ r s, toS (fullM9 r s) = fullRound24 (extRc24 r) (toS s) := fun r s => funext (fullM9_eq_fullRound24 r s)
  have hStep : ∀ r s, toS (partialRoundM9 r s (s 0)) = internalRound24 (intRc24 r) (toS s) :=
    fun r s => funext (partialRoundM9_eq_internalRound24 r s)
  have hQuad : ∀ r0 s, toS (quadNext9 r0 s) = applyInternalRounds24 r0 4 (toS s) := fun r0 s => by
    rw [applyInternalRounds24_4']; unfold quadNext9; dsimp only
    rw [hStep (r0 + 3), hStep (r0 + 2), hStep (r0 + 1), hStep r0]
  have hPair : ∀ r0 s, toS (pairNext9 r0 s) = applyInternalRounds24 r0 2 (toS s) := fun r0 s => by
    rw [applyInternalRounds24_2']; unfold pairNext9; dsimp only
    rw [hStep (r0 + 1), hStep r0]
  have hb1 : toS (blockState9 init abs 1) =
      fullRound24 (extRc24 1) (fullRound24 (extRc24 0) (extLinear24 s0)) := by
    conv_lhs => rw [blockState9]
    rw [hFull, hFull, hExt]; rfl
  have hb2 : toS (blockState9 init abs 2) = applyFullRounds24 0 4 (extLinear24 s0) := by
    conv_lhs => rw [blockState9]
    rw [hFull, hFull, hb1, applyFullRounds24_4']
  have hb3 : toS (blockState9 init abs 3) = applyInternalRounds24 0 4 (toS (blockState9 init abs 2)) := by
    conv_lhs => rw [blockState9]
    exact hQuad 0 _
  have hb4 : toS (blockState9 init abs 4) = applyInternalRounds24 0 8 (toS (blockState9 init abs 2)) := by
    conv_lhs => rw [blockState9]
    rw [hQuad 4, hb3, ← applyInternalRounds24_add' 0 4 4]
  have hb5 : toS (blockState9 init abs 5) = applyInternalRounds24 0 12 (toS (blockState9 init abs 2)) := by
    conv_lhs => rw [blockState9]
    rw [hQuad 8, hb4, ← applyInternalRounds24_add' 0 8 4]
  have hb6 : toS (blockState9 init abs 6) = applyInternalRounds24 0 16 (toS (blockState9 init abs 2)) := by
    conv_lhs => rw [blockState9]
    rw [hQuad 12, hb5, ← applyInternalRounds24_add' 0 12 4]
  have hb7 : toS (blockState9 init abs 7) = applyInternalRounds24 0 18 (toS (blockState9 init abs 2)) := by
    conv_lhs => rw [blockState9]
    rw [hPair 16, hb6, ← applyInternalRounds24_add' 0 16 2]
  have hb8 : toS (blockState9 init abs 8) = applyInternalRounds24 0 20 (toS (blockState9 init abs 2)) := by
    conv_lhs => rw [blockState9]
    rw [hPair 18, hb7, ← applyInternalRounds24_add' 0 18 2]
  have hb9 : toS (blockState9 init abs 9) = applyInternalRounds24 0 22 (toS (blockState9 init abs 2)) := by
    conv_lhs => rw [blockState9]
    rw [hPair 20, hb8, ← applyInternalRounds24_add' 0 20 2]
  have hb10 : toS (blockState9 init abs 10) =
      fullRound24 (extRc24 5) (fullRound24 (extRc24 4) (toS (blockState9 init abs 9))) := by
    conv_lhs => rw [blockState9]
    rw [hFull, hFull]
  change toS (blockState9 init abs 11) = permute24 s0
  conv_lhs => rw [blockState9]
  rw [hFull, hFull, hb10, hb9, hb2]
  unfold permute24
  dsimp only
  rw [applyFullRounds24_4' 4]

/-- Symbolic equivalence between `V2.ZK.P15.blockState init abs 11` and `Perm.permute24`. -/
theorem blockState_p15_eq_permute24 (init abs : V2.ZK.P15.StateM) :
    (fun i : Fin 24 => V2.ZK.P15.blockState init abs 11 i.val) =
      permute24 (fun i : Fin 24 => if i.val < 14 then init i.val + abs i.val else init i.val) := by
  let toS : V2.ZK.P15.StateM → State24 := fun s i => s i.val
  let s0 : State24 := fun i => if i.val < 14 then init i.val + abs i.val else init i.val
  have hExt : ∀ s, toS (V2.ZK.P15.externalM s) = extLinear24 (toS s) := fun s => funext (externalM_eq_extLinear24' s)
  have hFull : ∀ r s, toS (V2.ZK.P15.fullM r s) = fullRound24 (extRc24 r) (toS s) := fun r s => funext (fullM_eq_fullRound24' r s)
  have hStep : ∀ r s, toS (V2.ZK.P15.partialRoundM r s (s 0)) = internalRound24 (intRc24 r) (toS s) :=
    fun r s => funext (partialRoundM_eq_internalRound24' r s)
  have hQuad : ∀ r0 s, toS (V2.ZK.P15.quadNext r0 s) = applyInternalRounds24 r0 4 (toS s) := fun r0 s => by
    rw [applyInternalRounds24_4']; unfold V2.ZK.P15.quadNext; dsimp only
    rw [hStep (r0 + 3), hStep (r0 + 2), hStep (r0 + 1), hStep r0]
  have hPair : ∀ r0 s, toS (V2.ZK.P15.pairNext r0 s) = applyInternalRounds24 r0 2 (toS s) := fun r0 s => by
    rw [applyInternalRounds24_2']; unfold V2.ZK.P15.pairNext; dsimp only
    rw [hStep (r0 + 1), hStep r0]
  have hb1 : toS (V2.ZK.P15.blockState init abs 1) =
      fullRound24 (extRc24 1) (fullRound24 (extRc24 0) (extLinear24 s0)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hFull, hFull, hExt]; rfl
  have hb2 : toS (V2.ZK.P15.blockState init abs 2) = applyFullRounds24 0 4 (extLinear24 s0) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hFull, hFull, hb1, applyFullRounds24_4']
  have hb3 : toS (V2.ZK.P15.blockState init abs 3) = applyInternalRounds24 0 4 (toS (V2.ZK.P15.blockState init abs 2)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    exact hQuad 0 _
  have hb4 : toS (V2.ZK.P15.blockState init abs 4) = applyInternalRounds24 0 8 (toS (V2.ZK.P15.blockState init abs 2)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hQuad 4, hb3, ← applyInternalRounds24_add' 0 4 4]
  have hb5 : toS (V2.ZK.P15.blockState init abs 5) = applyInternalRounds24 0 12 (toS (V2.ZK.P15.blockState init abs 2)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hQuad 8, hb4, ← applyInternalRounds24_add' 0 8 4]
  have hb6 : toS (V2.ZK.P15.blockState init abs 6) = applyInternalRounds24 0 16 (toS (V2.ZK.P15.blockState init abs 2)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hQuad 12, hb5, ← applyInternalRounds24_add' 0 12 4]
  have hb7 : toS (V2.ZK.P15.blockState init abs 7) = applyInternalRounds24 0 18 (toS (V2.ZK.P15.blockState init abs 2)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hPair 16, hb6, ← applyInternalRounds24_add' 0 16 2]
  have hb8 : toS (V2.ZK.P15.blockState init abs 8) = applyInternalRounds24 0 20 (toS (V2.ZK.P15.blockState init abs 2)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hPair 18, hb7, ← applyInternalRounds24_add' 0 18 2]
  have hb9 : toS (V2.ZK.P15.blockState init abs 9) = applyInternalRounds24 0 22 (toS (V2.ZK.P15.blockState init abs 2)) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hPair 20, hb8, ← applyInternalRounds24_add' 0 20 2]
  have hb10 : toS (V2.ZK.P15.blockState init abs 10) =
      fullRound24 (extRc24 5) (fullRound24 (extRc24 4) (toS (V2.ZK.P15.blockState init abs 9))) := by
    conv_lhs => rw [V2.ZK.P15.blockState]
    rw [hFull, hFull]
  change toS (V2.ZK.P15.blockState init abs 11) = permute24 s0
  conv_lhs => rw [V2.ZK.P15.blockState]
  rw [hFull, hFull, hb10, hb9, hb2]
  unfold permute24
  dsimp only
  rw [applyFullRounds24_4' 4]

theorem nodeCompress9_eq_perm (l r : Digest24) :
    nodeCompress9 l r = Perm.nodeCompress l r := by
  funext k
  unfold nodeCompress9 blockOut9 Perm.nodeCompress digestOfState24
  have h := congrFun (blockState9_eq_permute24
    (fun i => if hi : 10 ≤ i ∧ i < 20 then r ⟨i - 10, by omega⟩ else if i = 23 then nodeTweak9 else 0)
    (absorb10_9 l)) ⟨k.val, by omega⟩
  dsimp only at h
  rw [h]
  apply congrFun (congrArg permute24 _) ⟨k.val, by omega⟩
  funext i
  fin_cases i <;>
    simp only [Fin.mk_val, Fin.isValue, absorb10_9, nodeTweak9,
      Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceEqDiff, and_true, and_false, false_and,
      ↓reduceIte, ↓reduceDIte, not_false_eq_true] <;>
    (first | rfl | exact zero_add _ | exact add_zero _)

theorem modelNodeCompress_eq_perm (l r : Digest24) :
    modelPoseidon24Ops.nodeCompress l r = Perm.nodeCompress l r := by
  funext k
  unfold modelPoseidon24Ops Perm.nodeCompress digestOfState24
  dsimp only
  have h := congrFun (blockState_p15_eq_permute24
    (fun i => if hi : i < 10 then l ⟨i, hi⟩ else if hi2 : i < 20 then r ⟨i - 10, by omega⟩
      else if i = 23 then (0x41531005 : M) else 0)
    (fun _ => 0)) ⟨k.val, by omega⟩
  dsimp only at h
  rw [h]
  apply congrFun (congrArg permute24 _) ⟨k.val, by omega⟩
  funext i
  by_cases h14 : i.val < 14
  · simp only [h14, ↓reduceIte, add_zero]; rfl
  · simp only [h14, ↓reduceIte]; rfl

theorem nodeCompress9_eq_model : nodeCompress9 = modelPoseidon24Ops.nodeCompress := by
  funext l r
  exact (nodeCompress9_eq_perm l r).trans (modelNodeCompress_eq_perm l r).symm

/-! ## 2. Exact Empty Subtree Root Identity (`emptyNode9 j = Payment.emptyAt j`, `j ≤ 20`) -/

private theorem poseidonBlockNat_steps2
    {init abs s0 s1 s2 s3a s3b s4a s4b s5a s5b s6a s6b s7 s8 s9 s10 s11 : List ℕ}
    (h0 : externalNat (List.ofFn fun i : Fin 24 =>
      if i.val < 14 then (init.getD i.val 0 + abs.getD i.val 0) % pNat
      else init.getD i.val 0 % pNat) = s0)
    (h1 : fullNat 1 (fullNat 0 s0) = s1)
    (h2 : fullNat 3 (fullNat 2 s1) = s2)
    (h3a : partialNat 1 (partialNat 0 s2) = s3a)
    (h3b : partialNat 3 (partialNat 2 s3a) = s3b)
    (h4a : partialNat 5 (partialNat 4 s3b) = s4a)
    (h4b : partialNat 7 (partialNat 6 s4a) = s4b)
    (h5a : partialNat 9 (partialNat 8 s4b) = s5a)
    (h5b : partialNat 11 (partialNat 10 s5a) = s5b)
    (h6a : partialNat 13 (partialNat 12 s5b) = s6a)
    (h6b : partialNat 15 (partialNat 14 s6a) = s6b)
    (h7 : partialNat 17 (partialNat 16 s6b) = s7)
    (h8 : partialNat 19 (partialNat 18 s7) = s8)
    (h9 : partialNat 21 (partialNat 20 s8) = s9)
    (h10 : fullNat 5 (fullNat 4 s9) = s10)
    (h11 : fullNat 7 (fullNat 6 s10) = s11) :
    poseidonBlockNat init abs = s11 := by
  unfold poseidonBlockNat
  dsimp only
  rw [h0, h1, h2, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b, h7, h8, h9, h10, h11]

private def zeroAbs : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def nodeInitList (d : List ℕ) : List ℕ :=
  d ++ d ++ [0, 0, 0, 1095962629]

private theorem stateMatches_nodeInit (d : List ℕ) (hd : d.length = 10) :
    StateMatches
      (fun i =>
        if _hi : i < 10 then ((d[i]?.getD 0 : ℕ) : M)
        else if _hi2 : i < 20 then ((d[i - 10]?.getD 0 : ℕ) : M)
        else if i = 23 then (0x41531005 : M)
        else 0)
      (nodeInitList d) := by
  intro i hi
  unfold nodeInitList
  by_cases h10 : i < 10
  · simp only [h10, ↓reduceDIte]
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left (by omega)]
  · by_cases h20 : i < 20
    · simp only [h10, h20, ↓reduceDIte]
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
          hd, List.getElem?_append_left (by omega)]
    · simp only [h10, h20, ↓reduceDIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_append, hd]; omega),
          List.length_append, hd, show 10 + 10 = 20 from rfl]
      have hrem : i - 20 = 0 ∨ i - 20 = 1 ∨ i - 20 = 2 ∨ i - 20 = 3 := by omega
      rcases hrem with h | h | h | h
      · have hne : i ≠ 23 := by omega
        simp [hne, h]
      · have hne : i ≠ 23 := by omega
        simp [hne, h]
      · have hne : i ≠ 23 := by omega
        simp [hne, h]
      · have heq : i = 23 := by omega
        simp [heq]

private theorem nodeCompress_of_blockNat {d out : List ℕ} (hd : d.length = 10)
    (hblk : poseidonBlockNat (nodeInitList d) zeroAbs = out) :
    ∀ k : Fin 10,
      modelPoseidon24Ops.nodeCompress
        (fun i : Fin 10 => ((d[i.val]?.getD 0 : ℕ) : M24))
        (fun i : Fin 10 => ((d[i.val]?.getD 0 : ℕ) : M24)) k =
      ((out.getD k.val 0 : ℕ) : M24) := by
  intro k
  have hm := blockState_eq_poseidonBlockNat
    (stateMatches_nodeInit d hd)
    (fun i hi => by
      have hz : zeroAbs.getD i 0 = 0 := by unfold zeroAbs; interval_cases i <;> rfl
      rw [hz])
  have hk := hm k.val (by omega)
  rw [hblk] at hk
  exact hk

private def emptyOut_0 : List ℕ := [2140456624, 1390796924, 1064867263, 276216548, 1808941444, 1858958425, 988092504, 562871015, 1095298031, 1586273709, 284611662, 550649137, 845232463, 428713013, 1644420063, 1575847482, 1776612350, 902290330, 153831136, 365428451, 892770044, 1396342989, 719778181, 496115634]
private theorem emptyBlock_0 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[0]?.getD [])) zeroAbs = emptyOut_0 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[0]?.getD [])) zeroAbs
    [1095962629, 1095962629, 1140404240, 44441611, 1095962629, 1095962629, 1140404240, 44441611, 1095962629, 1095962629, 1140404240, 44441611, 1095962629, 1095962629, 1140404240, 44441611, 1095962629, 1095962629, 1140404240, 44441611, 44441611, 44441611, 133324833, 88883222]
    [1880259085, 593488587, 903649131, 1652603157, 965554539, 720418365, 786715812, 1977641367, 1561367988, 1743718889, 795460616, 1054258679, 1227412656, 1097991978, 424306046, 2018591267, 1085381263, 540698073, 866272361, 1800590903, 131339440, 78348820, 1195822394, 284182278]
    [301012172, 1202024816, 963906185, 2103931703, 871102394, 1695246333, 1829473417, 1438576992, 1178719740, 1545187659, 76079855, 423487403, 1867834050, 1960411501, 884397745, 2057438092, 1328801810, 861722389, 1819057632, 588129106, 477143867, 1582576536, 1780531512, 1121904261]
    [1181977674, 385101527, 396109841, 1295889012, 2075750305, 537756408, 1789637858, 2067245258, 552657509, 459127258, 1930341042, 1552332722, 126700923, 784563252, 1518849078, 205975186, 883807080, 336588807, 1363146205, 1353251604, 692666962, 495255043, 57926356, 1792240697]
    [1736740178, 16192435, 1255768080, 1158675701, 1764272617, 461345068, 1664078657, 2074629459, 1395896934, 124915884, 1583243882, 2058631893, 1983393976, 2074702128, 30353639, 132237553, 2137773573, 179097286, 1736221296, 1752981423, 1673410932, 546913569, 1689527201, 287659934]
    [249233851, 1629348741, 281475186, 1087707202, 1323853010, 773871997, 1098824240, 785120813, 1687846804, 633410404, 1491620989, 1894609446, 1516940257, 778685183, 1007075851, 1979720496, 1859196850, 413355894, 1737215972, 200066881, 2096215419, 322408765, 128648267, 488835283]
    [940480520, 1559384489, 891689275, 1808223800, 1902519283, 156546848, 1195413694, 1391709801, 1080589976, 1322008387, 1126697456, 2133982772, 743854478, 1636853553, 1822996594, 112354390, 565094116, 3420205, 1419443410, 678641318, 1223738926, 162522587, 127830722, 980690690]
    [2023627801, 2008881399, 1169317529, 1512915444, 1350444246, 2116410077, 279239392, 355387066, 196797435, 1391562805, 178416010, 1687482850, 564440446, 1768198280, 1982632007, 1911114914, 1853996721, 2000789992, 1309594818, 475667508, 1338773804, 1243747581, 75970871, 1623657254]
    [1040331303, 787591034, 605631922, 1549411370, 830197166, 1755749455, 938052467, 1414416073, 665492588, 208920904, 1032542756, 1809394439, 433099121, 473486749, 1701055425, 1485375066, 1790912300, 1952866752, 455307322, 2139334936, 1836018106, 1910386757, 874033354, 1961449340]
    [881086778, 1711151154, 336005157, 1651508558, 773345482, 1517255199, 593330759, 1951753092, 1551238582, 1636261013, 2124010401, 1914087838, 1963500838, 1681476434, 716583832, 129017643, 69730369, 468122818, 1423529021, 2105157602, 1732789982, 823180949, 1148197064, 1045202995]
    [891249587, 1671564855, 1672021282, 1717507724, 488025692, 902041539, 451016124, 942602321, 1570765388, 759124918, 136318626, 627273472, 2028590380, 1231817935, 1726078610, 1414752085, 554933637, 236072146, 1805123852, 1361359650, 2610546, 1909124957, 967230974, 453798790]
    [356419692, 1936274009, 20468032, 505403047, 151938868, 500914215, 242486975, 1338328902, 303662018, 1305016531, 28537371, 1365312275, 1627068070, 1310068738, 457405239, 1302931936, 164445471, 1639000781, 987733802, 870024780, 91943265, 1275404537, 1971499631, 1595685086]
    [1471666068, 1584193708, 295637761, 841971665, 448026907, 1078177988, 1355317472, 205906990, 122285779, 2084362361, 99940551, 1661105106, 1140293195, 1843437307, 1780052652, 1525302461, 503795438, 744105908, 1604521696, 1131636226, 70539980, 1315944728, 1420131460, 1005994875]
    [140348708, 1907487840, 597525372, 332463125, 1163941082, 719057066, 653322985, 515162718, 858756447, 2114366461, 1691133631, 1998872205, 1030293581, 125889130, 20065789, 766975350, 1783521603, 1172362001, 235441767, 1189347106, 28505015, 1695833262, 1841269827, 45960448]
    [1426296862, 1927197298, 1845095822, 30894014, 2130806374, 79632799, 1034468339, 2039389445, 123096336, 1546613213, 1767070740, 1708019100, 98721858, 1502406959, 1023287853, 2131846496, 1518659537, 1841707466, 552282641, 943816599, 763379699, 485547127, 835669296, 844990023]
    [2140456624, 1390796924, 1064867263, 276216548, 1808941444, 1858958425, 988092504, 562871015, 1095298031, 1586273709, 284611662, 550649137, 845232463, 428713013, 1644420063, 1575847482, 1776612350, 902290330, 153831136, 365428451, 892770044, 1396342989, 719778181, 496115634]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_0 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 0) (V2.Sound.IOP.Payment.emptyAt 0) = V2.Sound.IOP.Payment.emptyAt 1 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[0]?.getD []) (by rfl) emptyBlock_0 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[0]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[0]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_0.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[1]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_1 : List ℕ := [1096155146, 198139368, 230850831, 960138457, 730561717, 1753915815, 1361362705, 186826950, 2125747052, 1104305786, 1947639031, 1708671817, 1213642597, 1901062483, 1790928760, 860089065, 1180294549, 931372337, 1265964284, 8207044, 191613646, 2138328476, 1830798054, 814100442]
private theorem emptyBlock_1 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[1]?.getD [])) zeroAbs = emptyOut_1 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[1]?.getD [])) zeroAbs
    [1196693367, 1217713590, 83868512, 1202790918, 543571, 1878851602, 926928716, 1172941054, 1882976273, 609889732, 434139260, 1567542037, 176073222, 1727927897, 1982589121, 771000394, 2043642623, 1958330764, 2094611502, 1715801386, 1088202753, 363258351, 1177085975, 407699962]
    [1560507268, 560359508, 666339918, 2090893839, 1419837670, 638558074, 916750044, 630785692, 794042162, 1693110908, 1092075492, 1597674938, 1181465562, 1196441436, 2138045534, 1641220389, 33786220, 725819188, 1232796679, 1624643175, 1026005994, 2035199179, 165495310, 1984784013]
    [1815313286, 24274038, 981484828, 1581594048, 120705113, 577661668, 1557630790, 1949790653, 905102930, 937938234, 1730209446, 1659177628, 1534314679, 337180326, 1787545051, 211346574, 872735779, 947174081, 167966122, 736348599, 2078140341, 1043293542, 806048388, 893083858]
    [1831868809, 1400706501, 1915404371, 1488649490, 425173396, 1816544296, 1040720881, 449198559, 1560124140, 136362233, 1954288796, 1101159695, 1101923331, 834473838, 1787978355, 1008954974, 1933008621, 124229758, 1630026889, 44998304, 1601369000, 601704341, 1221419388, 748753801]
    [1831047235, 1586994124, 938189873, 1128050114, 504214799, 798646193, 1279773301, 337220407, 549324047, 101340214, 1168229021, 274729113, 1488721520, 1998950351, 971265353, 363825419, 788364489, 1386111604, 1777065490, 1882414685, 1195671533, 791681151, 760829760, 1550179]
    [1618978285, 895915912, 152141894, 39170866, 474474987, 1205466528, 1977833197, 1114336163, 1333312168, 1818548400, 915979855, 1570514572, 1074105131, 325426537, 679657286, 870457954, 1436293359, 490500616, 992166621, 1505323090, 1151346685, 548821298, 1200205769, 1783673334]
    [1960338435, 1584120718, 1511971905, 1960537231, 348745930, 1130500004, 1141053685, 131562999, 884160044, 1217493190, 1020098524, 1404681422, 76191862, 1078622648, 727315986, 779519897, 1586566702, 97352347, 1402062621, 267054551, 1700677858, 2065005531, 1309867591, 2067185998]
    [1347312663, 1579052451, 280321106, 1191130806, 1304536347, 1101996234, 1953981896, 1893410669, 1750539872, 1462972498, 1159707628, 1092270426, 783769779, 62874339, 145556145, 1028115989, 655301757, 603762467, 1982219240, 1499621372, 268591800, 361247155, 367511440, 2095680332]
    [60777563, 1690007817, 901938782, 998276062, 1832279579, 242085687, 31744853, 1623479239, 166073806, 446785525, 704811621, 1878781039, 1194452011, 2104460805, 1590193375, 1919023520, 1856799812, 1677082780, 1323227709, 1297705932, 687680198, 1169029644, 243572501, 934072561]
    [1048313330, 1003482506, 1040116955, 1052618507, 332362655, 858462926, 1422992850, 76556800, 1021766434, 262671362, 1371998195, 271415708, 1443796879, 1427957415, 1443257598, 1966636227, 1039845282, 234985114, 1005389582, 1843785270, 1020417744, 289016518, 1213240999, 429528010]
    [279609096, 1134624092, 876833796, 286259927, 1793889530, 1172292026, 650562113, 1940166841, 1232562101, 1443187398, 1618640407, 1203732064, 1821086112, 1703995241, 589506323, 1009946849, 1186594645, 404880687, 72053084, 858378654, 44635829, 1404469799, 1889321276, 1189996744]
    [1030824093, 1967621457, 1518735092, 1243331120, 1401464618, 917756526, 1865978867, 399903464, 481135771, 1987201729, 1977716794, 121200566, 1354916941, 1628351952, 1640726580, 1729523468, 682133636, 1627806473, 705403695, 449160035, 1707968679, 900987537, 496274567, 1381608366]
    [1768968781, 704379094, 1806526741, 1024607177, 822301284, 1773782044, 1715126546, 11578471, 995583849, 323970372, 1781720581, 1713085272, 17436614, 1144111293, 1377429759, 1663446551, 1493650152, 1671367066, 732808899, 662867250, 478993335, 1806858419, 1141582797, 217054905]
    [327169375, 1613950252, 654605837, 1302520076, 1169347339, 1331790274, 572524057, 81712878, 1508645988, 1900582169, 1006706582, 155275387, 617254944, 805137083, 1868287684, 1776006597, 324171395, 549234268, 474762609, 2045691391, 1703480337, 789100962, 2037252400, 1272397349]
    [1134816688, 454704593, 1396849399, 130321182, 319581145, 1070507462, 983958367, 769074056, 998712283, 43738962, 727880181, 2022814088, 1771412992, 447639787, 812030909, 1459155301, 368466616, 806270190, 1993422981, 1630035200, 1112767570, 665824842, 758084766, 816518552]
    [1096155146, 198139368, 230850831, 960138457, 730561717, 1753915815, 1361362705, 186826950, 2125747052, 1104305786, 1947639031, 1708671817, 1213642597, 1901062483, 1790928760, 860089065, 1180294549, 931372337, 1265964284, 8207044, 191613646, 2138328476, 1830798054, 814100442]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_1 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 1) (V2.Sound.IOP.Payment.emptyAt 1) = V2.Sound.IOP.Payment.emptyAt 2 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[1]?.getD []) (by rfl) emptyBlock_1 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[1]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[1]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_1.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[2]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_2 : List ℕ := [864994584, 2019509119, 217643215, 35264065, 1917727334, 1834654775, 323606843, 1280975850, 967211905, 1142962308, 1239539972, 1381292262, 1332093141, 400601157, 181171903, 664126369, 985149007, 573780637, 1859105394, 1387063981, 1165523678, 331183831, 801022629, 190047432]
private theorem emptyBlock_2 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[2]?.getD [])) zeroAbs = emptyOut_2 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[2]?.getD [])) zeroAbs
    [2013796171, 375070747, 569447998, 1816157448, 2012171727, 1444287033, 1700720243, 1859042468, 452333522, 755942051, 1949817685, 857438427, 1715189405, 1179190979, 1699412971, 2069509194, 254370291, 4058521, 750670274, 488731292, 1279524763, 473392191, 1368407985, 517833802]
    [2037574326, 1749063759, 1507468800, 1666572290, 1188237027, 811032453, 930154514, 447038316, 870822987, 778490309, 1721720939, 621429913, 1324916265, 442769843, 275284294, 1936071314, 681072595, 1075487767, 1311624084, 78794058, 1217025655, 504966916, 1024354141, 1945154482]
    [630398133, 615407926, 270115307, 989299007, 1135222325, 1895085360, 1132583576, 717576995, 1478270171, 2145726921, 1135487899, 459345914, 99488740, 1355910554, 2004324034, 1958099371, 1901324086, 325413256, 1075879412, 1650669729, 598678398, 1291419366, 1599580089, 400040586]
    [1363134094, 1003910838, 1919983252, 390475184, 1037937851, 521886589, 1609605946, 175678334, 343782465, 269581336, 1857487348, 66003217, 89410768, 922630799, 1211029318, 993454270, 899949205, 611917036, 1797956, 1313734496, 1595244891, 96943500, 1720359565, 1520749326]
    [1484948830, 631858179, 1651584056, 1791563288, 692091990, 1141829496, 1492952767, 2082484250, 367640354, 315875637, 2052312871, 991561743, 1293850056, 112110341, 1305193253, 327425338, 2014669018, 1216462916, 1157848643, 387484582, 1786430543, 318250052, 584535566, 2054188351]
    [1370812154, 498712023, 453172735, 1881879865, 2020619873, 11482007, 2000154201, 760809500, 1704244633, 1844114533, 1999169934, 388434582, 1067669353, 1092904711, 800713264, 1982142153, 76633127, 1127102832, 764271967, 253019328, 914768211, 60699794, 39404590, 1050090513]
    [1221230225, 433553591, 1961540042, 622170952, 1903547358, 1789381076, 1732610414, 809354531, 2105683400, 625020385, 412473708, 515563833, 1437828713, 248344152, 1622660723, 1843162411, 1897659078, 1957089365, 1504141810, 1303200257, 703445440, 447152176, 390128759, 241488983]
    [209858623, 625486066, 1883892926, 274003144, 1630154076, 888272186, 909357345, 573298419, 484652469, 914419079, 1018019798, 1196131016, 127395257, 943024101, 351473122, 1330897183, 1635539316, 1088949739, 36544306, 625677449, 1541422578, 499437849, 745164782, 1792394666]
    [1055766883, 1199998824, 1826785679, 1141052242, 791740025, 578724515, 387280844, 894378530, 611009491, 46231917, 286001132, 925583380, 1791402722, 1169437271, 812466470, 817096506, 93265039, 313529640, 443221466, 580698981, 1238464379, 608520286, 1862514748, 1492909897]
    [1366307415, 1399950493, 2017350223, 1987555055, 1705685900, 1582755669, 1107683968, 2005777375, 145366600, 230014798, 85990813, 2030317960, 1426988343, 1025179095, 293648021, 1122973605, 693577066, 526219836, 1949364303, 1109922123, 1924737205, 1265218575, 1280440211, 166164780]
    [176223410, 1367823796, 560600011, 748797043, 960476793, 945435815, 516225091, 775496629, 1892517433, 1443518354, 1748097452, 1078966843, 1638986454, 1129072105, 1886739949, 1417007044, 1361091762, 2078949584, 1613452173, 110035947, 603146309, 644559408, 2047343399, 134313885]
    [1413600076, 676340248, 1985950599, 1856953214, 1547244162, 904977232, 243187785, 1251739648, 359999597, 42293173, 2143151202, 418552627, 1665877636, 132169782, 928859607, 224869212, 1902550195, 1285974506, 1847834770, 1855455550, 1983411697, 313676489, 2073718674, 1771785592]
    [156645467, 78504111, 1849000594, 1885100057, 1964972107, 445478637, 711108796, 2067810601, 463012269, 1454221877, 1803190154, 1124948176, 484659683, 158355782, 1618559231, 589745235, 396644207, 858524997, 14249661, 1316270957, 1864451935, 1718576739, 856520497, 80613532]
    [1758689919, 747028706, 1583229345, 648814394, 1600761122, 311722101, 1790211778, 445385015, 1110736986, 60715367, 114508507, 1949208232, 485567124, 1680781672, 286378628, 777468274, 361580151, 1336194809, 792399285, 1967914045, 870657011, 2066095761, 2051184656, 888928739]
    [800443654, 1822068799, 1778644485, 481947595, 131432331, 1290227601, 1868293734, 149334817, 41903178, 1937355126, 1925841833, 128903562, 828111000, 597979908, 964984023, 1752215361, 173767901, 984505146, 293406310, 636036291, 990995211, 765842578, 1488211635, 1105251034]
    [864994584, 2019509119, 217643215, 35264065, 1917727334, 1834654775, 323606843, 1280975850, 967211905, 1142962308, 1239539972, 1381292262, 1332093141, 400601157, 181171903, 664126369, 985149007, 573780637, 1859105394, 1387063981, 1165523678, 331183831, 801022629, 190047432]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_2 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 2) (V2.Sound.IOP.Payment.emptyAt 2) = V2.Sound.IOP.Payment.emptyAt 3 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[2]?.getD []) (by rfl) emptyBlock_2 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[2]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[2]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_2.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[3]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_3 : List ℕ := [1790562023, 680375348, 904679172, 675649059, 623904648, 555817679, 701200975, 1238442664, 64499383, 1148673204, 1898891875, 856391920, 1979665907, 1195838123, 1751420062, 26628990, 1514363403, 572281568, 1328914628, 764678171, 1478268814, 1287188362, 799480993, 7200735]
private theorem emptyBlock_3 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[3]?.getD [])) zeroAbs = emptyOut_3 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[3]?.getD [])) zeroAbs
    [19762311, 1990813743, 1890813386, 249750409, 774856545, 2089956827, 265303462, 1525514219, 226152943, 2118752956, 1921470855, 729744, 566766534, 2127131686, 1615106390, 1622316787, 726137602, 1181280130, 1138157191, 852019093, 1664235723, 1789537134, 1753118945, 1833978745]
    [1697645389, 1156602964, 70371573, 735794046, 146541970, 1651796943, 20345310, 1428336429, 1629353763, 654119439, 667562287, 1987461568, 401690748, 1571057816, 1060877043, 1573460673, 1565774006, 444018766, 442705232, 1688914933, 1022679534, 2077156324, 1155623142, 459171857]
    [1596178609, 254911773, 668752692, 377331923, 1231485800, 1051914663, 297835517, 326542996, 653558837, 1796961940, 1932766146, 715250515, 1327025534, 485221626, 2076651146, 29622523, 1577901933, 863443266, 2073640231, 625458871, 122312215, 180429071, 1651893808, 1211254525]
    [1163587647, 1803131221, 1544024732, 1695397411, 1479330144, 869540687, 138119564, 2047281604, 1146060672, 1092602781, 1210589636, 1802830307, 1345160465, 1598842489, 2047472685, 1352045292, 868823723, 1954174407, 2078854431, 1799109635, 767193878, 392661667, 1568865393, 696859643]
    [1315122086, 6176983, 1025846287, 237123600, 687609453, 854777476, 1325490453, 1435419522, 1291918661, 1226541845, 625632647, 2112473542, 654106538, 1646542134, 735554319, 1432198099, 330710748, 2144602422, 809580264, 750333670, 181992095, 1301297114, 940933996, 186607653]
    [955086129, 1075868357, 1942932809, 1615688776, 990853905, 1789361422, 1959526648, 1249720546, 59849745, 55244423, 104705058, 2087090693, 708227384, 901801786, 990688263, 901601799, 2142512566, 1796200494, 1485765619, 1139154779, 1169395162, 1385294596, 269846605, 883860878]
    [3217462, 1462745693, 1150981619, 920049599, 1863236703, 1161678965, 851851394, 542352547, 802163211, 2136959158, 158975947, 428050982, 127788962, 1958603516, 1505627032, 902023373, 87236496, 672308066, 798918466, 441584726, 1545863339, 1875968433, 192490348, 1516250012]
    [1803925546, 1038414722, 73408524, 1977901670, 2032679627, 1296961831, 1550358212, 1709352027, 2118061694, 79348193, 2076125190, 1326807, 1215381939, 1632614217, 1344650552, 1442015429, 630899988, 984807249, 1989873952, 1645907670, 1715319792, 1862890972, 133356263, 640540907]
    [1937113810, 110266566, 1203514405, 1872625607, 295626525, 34738506, 792553392, 1760225220, 1707775646, 722942434, 392740929, 15353990, 951666187, 105724850, 7792607, 998924913, 2034618025, 1731676240, 1029422545, 2033763802, 797462489, 1495853584, 1211243158, 1135849256]
    [1341220122, 1399848690, 368852886, 1162329380, 1541008188, 1470248082, 1578187069, 1555160907, 1600354792, 178947804, 2145763143, 1668466675, 374494367, 910765334, 1640857379, 1079344830, 733736668, 166806103, 1060369565, 756378152, 762440938, 28886145, 1307483490, 1298761042]
    [67330795, 1389417029, 1466177643, 1410562523, 1985712576, 581405506, 1182555011, 567605289, 1726749764, 410083816, 553388993, 1202060012, 961525182, 975642351, 1463089296, 2030648435, 948732947, 1508970853, 107885000, 1023136304, 1850016484, 1557631202, 1278846467, 1610148112]
    [789696624, 906995722, 1697137141, 293704454, 2022870927, 738309548, 997534143, 615186447, 1920745436, 2044231277, 536860596, 1373161764, 1993770338, 1057111563, 586136605, 1084720381, 544027045, 2102015679, 123464423, 141112346, 897155905, 371989463, 1549729352, 2090471365]
    [2125029342, 1265663060, 1015622793, 1695544804, 1001909023, 755250876, 678072002, 1420726912, 1450766642, 144170936, 1883984938, 845504399, 370683981, 56494767, 1644037732, 789085637, 2068066107, 1305876080, 1586046263, 1369480030, 1121733900, 1637057316, 131099516, 1591445168]
    [2076054445, 1966542781, 1921779725, 2124953905, 1982246077, 1097381167, 1366895107, 1686010667, 1607711613, 1403019463, 1700155551, 1327896651, 1820643948, 240416724, 2122684101, 1504087027, 839335721, 827370253, 1282168107, 288616901, 1430372665, 571928201, 643258776, 1671903490]
    [1063726184, 775021427, 2093019712, 1475180441, 1272337457, 500503627, 369363435, 187300268, 348272491, 634869113, 370499393, 760133061, 902908661, 639681481, 1231618851, 2015425891, 1504026228, 46202194, 1809722048, 156187876, 1004177027, 73890042, 1731692248, 1957356731]
    [1790562023, 680375348, 904679172, 675649059, 623904648, 555817679, 701200975, 1238442664, 64499383, 1148673204, 1898891875, 856391920, 1979665907, 1195838123, 1751420062, 26628990, 1514363403, 572281568, 1328914628, 764678171, 1478268814, 1287188362, 799480993, 7200735]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_3 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 3) (V2.Sound.IOP.Payment.emptyAt 3) = V2.Sound.IOP.Payment.emptyAt 4 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[3]?.getD []) (by rfl) emptyBlock_3 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[3]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[3]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_3.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[4]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_4 : List ℕ := [1743723332, 609992561, 2076476356, 495490394, 221639164, 398591796, 489992488, 759249974, 1123601531, 512152680, 659624566, 279768650, 867654972, 1156467797, 1696544309, 961345304, 1072590163, 1528620047, 1723904783, 447961045, 1532916977, 1501651557, 801957245, 627878620]
private theorem emptyBlock_4 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[4]?.getD [])) zeroAbs = emptyOut_4 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[4]?.getD [])) zeroAbs
    [1241689370, 365998590, 390795552, 1081516985, 1041500668, 1050068538, 381004929, 526579851, 85066798, 91422857, 918975337, 1561929644, 1202622544, 655991856, 726626871, 46188506, 370013578, 492740599, 1745698324, 624853305, 1577524619, 1363412866, 1666407841, 1407854477]
    [1259055238, 1672388578, 1527546504, 1719438277, 1401960500, 1963190621, 663251087, 2142089465, 1849974090, 2099783772, 1182432929, 1828078038, 1811159797, 1424198867, 1241192629, 1629054926, 846605365, 597166848, 956529103, 73225969, 1137528948, 659391878, 419175795, 371132666]
    [45351762, 755868211, 145213567, 2071219842, 2082826823, 741291153, 959547698, 1166771954, 1954324034, 1988907409, 151245563, 354434060, 1912653413, 1994908978, 468488781, 549809725, 1149632602, 1855843636, 1904381656, 502067817, 1488482758, 1684244082, 69153396, 1750565397]
    [235695890, 1682771183, 1351853187, 1386453580, 2139988806, 1527800056, 1565660696, 641691230, 1118237350, 1194593015, 1990602986, 1437344430, 46246592, 1156895122, 409146673, 1519762451, 1857210835, 898702021, 2083824780, 1565808065, 1528471963, 71700262, 863740025, 596141971]
    [304825983, 1455636496, 2032688026, 1775934253, 882385361, 78445604, 48090385, 1037966431, 478639053, 480286374, 954935544, 1733754972, 2059885008, 2047033060, 1705191031, 1325413993, 1889650178, 799038215, 1015993003, 843806729, 1858056393, 552170809, 1485275346, 1441216354]
    [481558066, 1477060422, 1221027059, 1200474120, 1533593292, 2035609865, 1904084531, 938583057, 1793249034, 337470187, 6832841, 544344539, 186632639, 1951464125, 1602169295, 2082230304, 1583455684, 217732017, 562165948, 622718985, 2026793667, 1718527561, 1151804720, 1506122981]
    [563061775, 273158366, 466991704, 1921589495, 1439123302, 1415087551, 2133072512, 815005763, 1755634518, 1424738144, 2002883816, 2120975593, 963694737, 1501263529, 2120087057, 377738982, 1164819457, 1319818491, 2109240431, 256618912, 1183651393, 607670150, 1329418110, 1744871476]
    [218695211, 1483415796, 1421577335, 1215944853, 113241795, 1468034242, 1669194006, 994734903, 41988486, 869607208, 27998360, 2144160624, 1540765522, 1841592235, 624194583, 1920075411, 1461221464, 1530356112, 1051039132, 1616419622, 158233078, 1266954713, 1969537646, 2130098143]
    [844523571, 2102695616, 1739517948, 2081216538, 1674059980, 854816071, 662672082, 1377286491, 1293408170, 864216836, 1174593171, 1229156002, 1141024659, 1433588836, 2068188432, 1165289016, 80173438, 869453898, 987929019, 1634537740, 786048504, 1116986257, 1700895394, 545659100]
    [1814543761, 1193202910, 1263692981, 855444411, 1869182928, 121241899, 1054272845, 363803373, 1126156391, 443603780, 2049526042, 48335613, 794097401, 311624059, 950835348, 190160294, 548658948, 1028142502, 459024518, 1328744308, 1228339310, 2030128144, 1215011050, 1397407185]
    [1497876147, 1838903145, 42277849, 1653195175, 1209152518, 497802904, 726454518, 446708897, 1228859730, 298874963, 432442393, 583534011, 747188603, 1607100398, 592583816, 214325032, 1867737684, 1086690526, 1871563584, 402403486, 116715338, 1640744401, 594595918, 1833918541]
    [527828689, 709106155, 414399958, 1529295055, 2129700793, 905141718, 1555750399, 1812305421, 538518402, 1495898837, 123680269, 519479841, 2057850952, 1001465247, 1347103730, 1967618672, 877956529, 271471674, 788670576, 2046503431, 78596858, 1095264476, 1867085392, 1390755062]
    [143236077, 2099556509, 680968699, 1578057597, 862646465, 32012333, 680910757, 1940208700, 494004930, 1677788411, 177438088, 651886894, 1003763225, 313377643, 1358411996, 1000098693, 1410964612, 876867849, 1072198122, 1864121098, 1461456474, 801601774, 698786820, 59747350]
    [633006037, 671101935, 792727190, 837551412, 869944081, 1373790841, 1635844150, 519480415, 1212430996, 1464934335, 1375274013, 29637226, 457877557, 1278007233, 1808053826, 18578031, 881504325, 884057631, 1321539443, 968389025, 1905741288, 222305769, 1760208116, 340116895]
    [1164761308, 1414878318, 1547656245, 602015029, 34565093, 495896666, 1101377585, 744923290, 1197964565, 213645485, 378136040, 1126426776, 421046067, 1836064592, 323183248, 1790304356, 137335449, 480521580, 188530066, 716580067, 1921811216, 1383039900, 429649351, 1320452735]
    [1743723332, 609992561, 2076476356, 495490394, 221639164, 398591796, 489992488, 759249974, 1123601531, 512152680, 659624566, 279768650, 867654972, 1156467797, 1696544309, 961345304, 1072590163, 1528620047, 1723904783, 447961045, 1532916977, 1501651557, 801957245, 627878620]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_4 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 4) (V2.Sound.IOP.Payment.emptyAt 4) = V2.Sound.IOP.Payment.emptyAt 5 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[4]?.getD []) (by rfl) emptyBlock_4 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[4]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[4]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_4.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[5]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_5 : List ℕ := [1748707230, 1735094754, 1870658641, 632580645, 1554805493, 1489452226, 1336433866, 760404564, 818668520, 336208955, 1767160362, 2023532593, 743771365, 305664093, 927184367, 658377662, 1320937905, 52410346, 1489470496, 553258853, 1470559351, 1032037402, 560999316, 1533761279]
private theorem emptyBlock_5 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[5]?.getD [])) zeroAbs = emptyOut_5 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[5]?.getD [])) zeroAbs
    [546339960, 930564951, 694530261, 1246519365, 1987695982, 932438170, 874323626, 1852352329, 941809505, 1378490130, 1802052679, 1332049038, 1064087364, 1815354408, 1207378234, 81641882, 1845405266, 1428354038, 2029261332, 1010001287, 195362433, 927834252, 284245655, 972275863]
    [238823190, 846315701, 1499983974, 1186907244, 1877256647, 126170027, 1926430200, 506205507, 362318923, 841993602, 739502847, 560547838, 142080331, 1497074211, 1485114983, 1660423427, 474380743, 898691262, 782980555, 1732639702, 564476544, 732034447, 232569463, 553116233]
    [814996383, 35883043, 1610565208, 706009954, 349753895, 561184645, 1233713678, 1763900336, 1962316866, 436623031, 929708955, 532221584, 1537457538, 292985354, 1486417463, 1690103792, 1731787741, 1355888446, 1234474839, 995397663, 1023825719, 1664078274, 1521348440, 998799015]
    [725229898, 903416456, 160793316, 1454108125, 1126063601, 788566599, 1041742091, 105344857, 1951851418, 393276162, 302943731, 1383268634, 1438206598, 375866170, 427481140, 607200313, 1157426971, 1720759692, 2024713617, 1691569743, 433820981, 791731507, 818076078, 865237919]
    [2069583369, 1581422016, 233344525, 1352879840, 706726521, 1549946777, 759409268, 712242652, 916648030, 2100954963, 1929096548, 516420685, 1386583179, 853650015, 1492449919, 999806991, 1197558442, 765885791, 490667303, 1622955828, 288301341, 1061347279, 1755173181, 164894036]
    [1219903605, 971110129, 1371965672, 560143813, 422874142, 1740178333, 2086810502, 2108954586, 464113341, 694022046, 1552748676, 1974229151, 1736433759, 1266183378, 970098978, 1349405681, 948753799, 1743448437, 1712936186, 1924353132, 818342029, 454156616, 2081685874, 10761882]
    [136566104, 436781545, 1992659251, 1692831512, 1508525239, 1106243527, 168073077, 860388988, 1185071874, 81990841, 1543127044, 757810277, 1303033158, 761443112, 784593032, 1398167966, 1043686054, 51485267, 111152711, 1903309343, 149120857, 1576970590, 65118536, 1037904600]
    [206030474, 105197712, 1987749700, 1209875358, 820332344, 528711490, 879806708, 251213017, 30344537, 2042712828, 219084647, 590961082, 1314505509, 1689003555, 1560569382, 611507616, 1444305747, 923143630, 1504815536, 982792212, 1295718880, 2001542478, 1139442963, 1443307081]
    [1925223123, 573315989, 1130701999, 108362418, 1950482747, 722229783, 1139454693, 1183319540, 1501026979, 887937164, 1395188764, 946475014, 882847785, 736497773, 1557021956, 973557996, 128567724, 1492518194, 1426969154, 322223514, 1351948277, 838311615, 894390164, 1472417214]
    [1481971176, 778607862, 1175819417, 2019667440, 1385976755, 815407074, 324249169, 1903650893, 2028022478, 2097472792, 2037092062, 1918957450, 240526147, 358052496, 49135136, 1196917030, 604639745, 308175829, 156976142, 1215895119, 777437183, 1457195070, 1774171483, 1749416215]
    [753794226, 1562102862, 1345006048, 1345521357, 364098864, 1372318648, 408932371, 1686138345, 18437296, 743613266, 610113207, 618683294, 60408538, 1346262847, 1521301359, 2021981163, 1269274968, 1919967523, 1085262893, 1430034997, 302127359, 1573071046, 662613564, 1832456731]
    [113876166, 2007735765, 357512009, 1274572063, 503330126, 1301574626, 571780089, 1812612020, 1057372046, 378122081, 1624160540, 1699393827, 751886282, 1270975288, 1989832583, 1310561230, 1668324870, 2141015476, 1517969662, 1896754834, 864368645, 180741910, 501055086, 312318963]
    [421124859, 1586330555, 1947217872, 1312636466, 1854526177, 1115457569, 2144392957, 1334630460, 899046362, 1339444386, 1986849908, 121642037, 766309646, 2144617267, 2134768279, 2045093777, 587980820, 854680684, 206586075, 1674570503, 398449387, 119899003, 867288926, 336246409]
    [1967892898, 163692805, 1322316707, 152827319, 355239775, 169830690, 112341254, 2086135245, 482770001, 6950022, 1099577063, 182819025, 2062016994, 1254713636, 901061342, 1926935762, 1625921944, 751945155, 411544187, 238047755, 813367689, 340375501, 1223172201, 1951607084]
    [1460890586, 334407098, 1569206460, 1477961511, 80861061, 1512461338, 1662430787, 1744593263, 1989216377, 211812616, 1411121373, 538452611, 782392996, 984421255, 2067607491, 1412538115, 1212855906, 1774737150, 1806340657, 1629497989, 356345705, 362745765, 2004741511, 1192321281]
    [1748707230, 1735094754, 1870658641, 632580645, 1554805493, 1489452226, 1336433866, 760404564, 818668520, 336208955, 1767160362, 2023532593, 743771365, 305664093, 927184367, 658377662, 1320937905, 52410346, 1489470496, 553258853, 1470559351, 1032037402, 560999316, 1533761279]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_5 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 5) (V2.Sound.IOP.Payment.emptyAt 5) = V2.Sound.IOP.Payment.emptyAt 6 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[5]?.getD []) (by rfl) emptyBlock_5 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[5]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[5]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_5.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[6]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_6 : List ℕ := [114208618, 443290832, 146938586, 593316034, 1252909589, 62921798, 1479620854, 1754271392, 116888757, 593958244, 1650332673, 1043901051, 2063963041, 1756487362, 859777708, 629633581, 197515288, 186241392, 498052253, 943489788, 536501141, 1518908160, 1240082729, 663912728]
private theorem emptyBlock_6 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[6]?.getD [])) zeroAbs = emptyOut_6 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[6]?.getD [])) zeroAbs
    [417595288, 903159545, 526443739, 652705243, 1033947021, 890605993, 1549405328, 1694264214, 1783874110, 59492760, 1261158735, 694263768, 42457863, 876878522, 1484789488, 1313935381, 1763067120, 1531614689, 441352167, 1091428754, 1045038144, 1273087103, 1133921366, 1317528714]
    [1921084180, 252771928, 1940254356, 440687207, 910444323, 1929024908, 858260125, 527489693, 2012212444, 66023537, 888330901, 2001267169, 616222160, 920712491, 1691197118, 765572424, 979785139, 1712612376, 714279986, 248890622, 1115412646, 1176922443, 108052832, 749283153]
    [1376534889, 380751130, 563172854, 1093170831, 1716399669, 1467823708, 1271860030, 1262168673, 1657634370, 1058187583, 1395778739, 1673414332, 125401985, 2106115008, 1686176175, 1005175929, 1914837427, 1488060070, 565862825, 281482848, 1784455832, 1763085507, 1074206513, 2110728840]
    [1396486545, 1868696640, 1309769343, 948657822, 1979654424, 1485384787, 155075073, 1664372997, 1461242108, 784029098, 875688178, 1157549800, 689181526, 1762092817, 631790459, 2062649283, 1449481116, 41431852, 1181163872, 544644234, 1407489487, 246137544, 306817697, 786236686]
    [677984589, 1071437230, 136464546, 1465205494, 1273869346, 1348332360, 911339329, 1854598685, 874187459, 138991533, 1475170756, 1169603596, 852983351, 2067706609, 1861043947, 1908733152, 1055321447, 1530898770, 247352514, 1959055499, 1830036003, 2080293026, 1160652221, 1060815025]
    [1684267619, 1990452690, 912007320, 1228867922, 1267178044, 644172181, 16115043, 1234729721, 543355429, 995499656, 917092639, 1211861000, 1157884904, 143678336, 82838579, 1634644058, 774141944, 2082878197, 696583289, 671362069, 1361716452, 871909798, 107008391, 717281278]
    [1229968361, 1159361857, 1451210441, 1848710019, 1988731237, 1857146711, 1250432424, 1303822847, 683259733, 1460361854, 900043389, 49993563, 1596471124, 708747519, 10786365, 1967790028, 158127370, 1025748370, 905496738, 877191652, 1555777104, 1611074137, 1167444228, 2033516919]
    [1945273668, 736968466, 1174254755, 1500000530, 762286336, 1714883778, 662655482, 415932126, 1703142534, 1748309061, 62635878, 127257001, 391360147, 569767948, 1470193697, 876281780, 1848846805, 1805262753, 818222056, 695410706, 1017787714, 1786516262, 91236738, 1826115193]
    [892375588, 146520050, 1047775240, 1348272090, 1014505776, 1695844538, 1178040531, 682427907, 1669332048, 1440900930, 1840336713, 1738758475, 735083191, 120426859, 1768970673, 2026766610, 1216797406, 1726926565, 310231618, 871255043, 1292843113, 1424981950, 666794043, 1133776569]
    [2064139596, 1230045362, 1629872554, 984199363, 1843913304, 443815751, 1340487475, 445789985, 2040817118, 1116685322, 1508691485, 880010649, 1399847585, 477016051, 272129142, 656384891, 2054906920, 1618590534, 525499663, 2059306608, 1739747548, 89662843, 647977682, 1304322457]
    [1585818629, 1723457124, 437253567, 808623631, 1607363990, 443132324, 1076381453, 1286584350, 1184479770, 2029335390, 2096291734, 1026908813, 1246630862, 296241330, 1879526711, 1050000583, 726136436, 2007937788, 1118901512, 1118952171, 161561521, 1807959127, 1282269854, 1242072968]
    [1442334677, 1638422012, 623416652, 1141320884, 1013042252, 1111638157, 425278930, 856148055, 614346735, 1721358926, 735938431, 1256633756, 2127500297, 260241841, 1632328648, 1114950006, 1911811604, 1862867662, 1542185229, 705535523, 1062086926, 720707544, 2130289720, 2009481349]
    [1953228202, 426565625, 1400112298, 224314812, 26452870, 1674201556, 2001951979, 1887844899, 1128658261, 405515969, 1761590663, 1058452878, 476230778, 875445076, 2020696352, 1650802996, 2087707286, 877045815, 1527810337, 140468563, 62151825, 1925707471, 763031480, 1477159171]
    [986208004, 1868404008, 716906193, 1087116758, 1806825329, 149267057, 2075454676, 1898863116, 1232550754, 2014217629, 969118802, 289021255, 1077692418, 1221471118, 496552704, 822135260, 950654590, 242924700, 1432929071, 918470765, 1625101921, 1314184526, 89513894, 31084903]
    [1439019442, 967234801, 1915380292, 579629088, 486559771, 1660977782, 1776135026, 1288810701, 133056502, 1699217287, 498500218, 9790530, 1048100993, 1534410038, 348598588, 914353446, 237463036, 216796207, 43254825, 1620148699, 18976464, 1906661890, 590353384, 246820551]
    [114208618, 443290832, 146938586, 593316034, 1252909589, 62921798, 1479620854, 1754271392, 116888757, 593958244, 1650332673, 1043901051, 2063963041, 1756487362, 859777708, 629633581, 197515288, 186241392, 498052253, 943489788, 536501141, 1518908160, 1240082729, 663912728]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_6 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 6) (V2.Sound.IOP.Payment.emptyAt 6) = V2.Sound.IOP.Payment.emptyAt 7 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[6]?.getD []) (by rfl) emptyBlock_6 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[6]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[6]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_6.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[7]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_7 : List ℕ := [2057770858, 1250847056, 1335641250, 1033338213, 1542427968, 1602336148, 1385863828, 1588908624, 2000450434, 1985859227, 2124131083, 1380859820, 150681199, 1222362306, 1817671575, 864444348, 1504948808, 2069944830, 2044848691, 803868857, 350256309, 1781956909, 190297420, 916694851]
private theorem emptyBlock_7 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[7]?.getD [])) zeroAbs = emptyOut_7 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[7]?.getD [])) zeroAbs
    [747435629, 146621455, 1124657612, 1327149350, 82400801, 1388619226, 1588769218, 1575025272, 1022042973, 202421312, 762469621, 1153076807, 1838547938, 1119436953, 1928172080, 1620546987, 939343221, 1897003887, 1595393733, 263150268, 1692337553, 1355145657, 1781220775, 1399587268]
    [831673155, 2002546726, 541152693, 1096749300, 1622019430, 1847976970, 1304745045, 284014593, 547151465, 1567728709, 2106308832, 1685806473, 895114756, 1503798360, 428317484, 1310904608, 408787612, 67496448, 1229390267, 1281800244, 511269756, 1876934995, 1420298543, 811887757]
    [978905951, 1681846546, 2002292511, 298091530, 1988705711, 878293645, 1135521884, 1690903082, 1377070068, 1589767418, 987425705, 658726148, 530553422, 783709789, 1828223191, 6493372, 892292242, 402063912, 1312373816, 675753130, 942253173, 1119860987, 1153784762, 1144933049]
    [1264989669, 1481188186, 1034171801, 1425655647, 199233024, 620848636, 1233958862, 669437061, 1051917676, 747895506, 637920766, 926063427, 1503185414, 1637676521, 1611950666, 965952553, 97713655, 2123515957, 121634330, 738157182, 1395878314, 1952573817, 216747444, 94353513]
    [783604380, 294106869, 1070073110, 952425175, 554586427, 708159024, 1530434964, 339022601, 1693360877, 481519564, 846550259, 1072248663, 1875604968, 481989743, 1739153364, 1732110597, 968525688, 1098950881, 426912055, 361416724, 464244065, 511372137, 1719113593, 1708856889]
    [29969114, 611087730, 1457384303, 1841149373, 946387321, 1363369921, 1267010511, 1434607245, 1666409632, 250640341, 1409968802, 669386034, 285757421, 1322165160, 1146880537, 1897497969, 1999974009, 1772454233, 1255015170, 1640419122, 1756800017, 1298862977, 500738706, 1458916327]
    [1628379527, 347186233, 1659863341, 297302173, 752225724, 261920324, 1402363264, 1269075674, 1267535839, 59527214, 1759935182, 1992959896, 1770016697, 737847884, 332034044, 543147622, 654391438, 1359330103, 2027093757, 613231116, 1504052785, 2042393512, 862775461, 748362030]
    [1665213036, 259946512, 1630397705, 641565468, 717593167, 1727058741, 1308711278, 299536317, 900197116, 325339689, 1367213561, 636129141, 654468397, 491354116, 1918341507, 1196731769, 971521605, 1320219408, 2142841302, 1673387516, 1460308581, 1624010147, 384146261, 574415880]
    [833188384, 2045162726, 179831491, 554238955, 1559768336, 2032557362, 1195114024, 1574456986, 363333761, 824899345, 387588464, 652991808, 1538373117, 1445392756, 1687907971, 1949036172, 1151780300, 502736995, 807651370, 228632428, 1648293739, 67028379, 877763212, 1553915833]
    [1414402832, 410653334, 1637062949, 2005151137, 92271813, 785606362, 2054282436, 325645196, 413904177, 498399691, 1284815478, 1530508161, 124016546, 2116427307, 463818433, 1628649254, 1090234443, 1925951051, 1751502616, 2083576777, 692086058, 178349915, 546150550, 2096526468]
    [729380605, 26895796, 1930036672, 1815418720, 1650239156, 1923137583, 543283814, 1536248448, 511203179, 2057194626, 100368838, 181967973, 679024503, 1180832193, 1411625070, 623537604, 1829297362, 422078688, 1154190405, 600873771, 1981273071, 152317606, 332045806, 924283382]
    [1077044374, 624979957, 387168316, 1556628788, 1303828533, 293212836, 1820126006, 1651391631, 889634349, 242900949, 245797315, 1494068119, 116157002, 391949398, 1776319134, 650351781, 2120255736, 1168675733, 1353413260, 1381044959, 1074061209, 338864161, 809088492, 678618075]
    [822792791, 1380550303, 859211512, 1999181837, 1070927774, 455483717, 849956443, 1586977519, 570265722, 1099891093, 123057961, 920854097, 170453024, 1112479201, 1348810137, 2077904592, 168392104, 500761141, 658555692, 180498998, 8712694, 1582302575, 1015308788, 922411185]
    [1887002661, 1805978873, 558936099, 1027485935, 744279886, 907189280, 1725670134, 447933987, 1340472620, 2061755142, 1895858700, 797897391, 1052035224, 1889766913, 645959910, 825597914, 1782115937, 668594963, 873823809, 1847891981, 267724068, 1556265805, 1044308734, 875836344]
    [1224360194, 1601062789, 868048700, 1500839997, 1464837412, 69797948, 378656674, 2032264183, 1206164622, 105856295, 471602844, 363953156, 1897398448, 2069783834, 1356972585, 758000143, 2130370236, 697484015, 1105013387, 1884548925, 596948252, 1687079370, 1500085624, 546759310]
    [2057770858, 1250847056, 1335641250, 1033338213, 1542427968, 1602336148, 1385863828, 1588908624, 2000450434, 1985859227, 2124131083, 1380859820, 150681199, 1222362306, 1817671575, 864444348, 1504948808, 2069944830, 2044848691, 803868857, 350256309, 1781956909, 190297420, 916694851]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_7 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 7) (V2.Sound.IOP.Payment.emptyAt 7) = V2.Sound.IOP.Payment.emptyAt 8 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[7]?.getD []) (by rfl) emptyBlock_7 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[7]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[7]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_7.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[8]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_8 : List ℕ := [1628448688, 838302947, 1331195960, 463717178, 1775648302, 674416145, 198375732, 557619997, 1607819863, 816973027, 1027736185, 1713902553, 1861243571, 323201446, 1108420026, 903840256, 1778153075, 1121923739, 418229073, 717937969, 1642561560, 1323290998, 1216946249, 2030219762]
private theorem emptyBlock_8 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[8]?.getD [])) zeroAbs = emptyOut_8 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[8]?.getD [])) zeroAbs
    [1720135652, 1943665308, 607429969, 2118894663, 202226490, 690055100, 63248913, 2085718485, 455202474, 1445299599, 1234423814, 1691609209, 399134560, 1975876103, 1788358759, 1079779584, 860352847, 599862686, 165798623, 863602706, 1168970522, 2029835592, 1257853744, 2074277203]
    [1472486064, 195646566, 158174854, 2071354535, 72548493, 1125622630, 1238702853, 1483440665, 627732259, 1528485853, 641274487, 636244123, 1358472672, 1176836900, 1807162961, 317719072, 1888532422, 216574434, 1174888629, 331606049, 1106735046, 627383247, 636126235, 496222233]
    [1500754174, 517098792, 1777036647, 438163760, 756355266, 848067181, 425618547, 2128434540, 38753423, 2005187059, 266845043, 1878913889, 695602517, 2070184353, 130834228, 1155159097, 677373949, 1679504604, 1972796511, 1145997295, 389176325, 495329588, 1946324736, 796672291]
    [1246381101, 1651068223, 1671424669, 1317417423, 1398383358, 1567196932, 1347695833, 929027272, 1308229584, 1617207594, 1869748303, 1848469169, 2050473404, 545325887, 35064897, 823185893, 970930058, 1213801888, 1639813020, 682134523, 195122043, 636305165, 2089937213, 219964586]
    [419206712, 560408131, 1646531974, 1700047905, 636786434, 1581739124, 268234495, 1363693805, 2106881032, 1913918441, 1488640730, 800931145, 1311032352, 1387858834, 11109507, 620522375, 273479523, 1293269893, 1549538935, 127495062, 190992108, 630716001, 2066112612, 972479879]
    [1344916728, 169865756, 1639267608, 256368484, 2027113069, 1182455742, 2039222735, 409097237, 1264353774, 2018621884, 1005437004, 2102344670, 1632430620, 1285845208, 129407219, 1941272154, 1308990673, 765266071, 293021218, 1477289686, 43724161, 1518829773, 267121517, 490067263]
    [761894337, 1245633853, 601600174, 1263817952, 2135441089, 747367200, 813203195, 1114421106, 2006668418, 80032853, 873155801, 1080781510, 686886459, 954400374, 697959929, 100153143, 852411720, 261809398, 289652392, 697490444, 974891255, 81023580, 1745468650, 1749906733]
    [646299998, 1080243968, 636375053, 209404544, 716337979, 1734836126, 1126925789, 940389071, 1485023903, 1699856636, 1066789133, 1862236321, 1043998910, 2138308665, 562568824, 325877062, 150546737, 680538324, 1191812319, 1449765525, 2598815, 931260843, 366515071, 1757351390]
    [1584983317, 1007467621, 347803577, 1197902787, 833641235, 2002091012, 1399977279, 596687368, 287192841, 328738028, 1327199738, 1704433471, 1816219759, 955388785, 1688296591, 1866894234, 1675448630, 361799583, 1188833187, 1879218365, 1595744330, 538230061, 47024822, 1674428826]
    [841225792, 665275947, 948114288, 1341658704, 764881416, 1725857869, 2029758041, 2085586158, 2105670280, 315440164, 1108235203, 1453726146, 1873452871, 658281062, 958142563, 809016689, 1156575639, 1602585142, 772502541, 2097755805, 375264291, 1199040776, 917667389, 1531880980]
    [1385000835, 683905638, 1751715624, 274669769, 195703430, 778299293, 310695000, 1145700763, 448568277, 2021464243, 1273245590, 435899388, 1371339954, 1778188507, 424290594, 825089373, 485082395, 940758525, 1720679547, 296928466, 340143277, 1047429180, 894370457, 463535649]
    [2085133739, 1076004491, 1614197589, 317425759, 341059464, 1196111817, 1777148885, 1562758516, 820118941, 1013051360, 361425750, 2113463866, 954776201, 69746816, 1766288557, 653557981, 2145844056, 1658743801, 700576324, 817448312, 665598820, 1979764993, 971639245, 860041793]
    [1367704933, 1324668278, 2096437988, 90362054, 550774633, 1094845444, 2132376562, 1348551843, 1190197798, 1500081126, 1591755348, 624204495, 64740218, 561827442, 1487464191, 1980864263, 1624193852, 1709834955, 1826592650, 859728276, 1824446191, 224001312, 1177816550, 814293272]
    [1523317371, 2103974714, 833903566, 853954951, 1333119311, 1473595186, 1921758730, 242971362, 333806038, 2006434879, 28212878, 2124749404, 1658599986, 1542518488, 857384545, 1214666213, 615073881, 357613503, 1525650775, 816597312, 1378028037, 2053294360, 238660316, 1622236613]
    [781586269, 114191253, 1368207, 532408501, 1087105612, 1438973528, 1372953979, 1307066737, 154529972, 1241909004, 1044425338, 1984802779, 1583263501, 132288365, 1851147600, 1483752610, 10836282, 126168533, 2071576828, 2128754415, 42728008, 55338275, 1525550902, 1961016890]
    [1628448688, 838302947, 1331195960, 463717178, 1775648302, 674416145, 198375732, 557619997, 1607819863, 816973027, 1027736185, 1713902553, 1861243571, 323201446, 1108420026, 903840256, 1778153075, 1121923739, 418229073, 717937969, 1642561560, 1323290998, 1216946249, 2030219762]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_8 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 8) (V2.Sound.IOP.Payment.emptyAt 8) = V2.Sound.IOP.Payment.emptyAt 9 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[8]?.getD []) (by rfl) emptyBlock_8 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[8]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[8]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_8.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[9]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_9 : List ℕ := [1512872759, 1895307617, 524449987, 783946311, 290308768, 1941520207, 877182558, 2034106590, 338059592, 1366876649, 1017288093, 1271650546, 1344210485, 1336258826, 2062866661, 782742015, 1942003463, 1936691099, 1914724596, 443100295, 519307043, 1643674194, 2107737972, 1150949197]
private theorem emptyBlock_9 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[9]?.getD [])) zeroAbs = emptyOut_9 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[9]?.getD [])) zeroAbs
    [889075502, 2127691391, 2034576494, 1296090060, 1800380562, 790043183, 33957307, 628787510, 1455666589, 1183263032, 1563396865, 111814284, 1973447695, 477839471, 736255935, 895596383, 2111727786, 1319380093, 1936835941, 2003291137, 860769717, 1903745321, 949652939, 1948186932]
    [2060202119, 1484000663, 1597710701, 1308495400, 1382630310, 301397396, 2130089801, 569626546, 53141985, 86140078, 2099923907, 1133544624, 1751149255, 1565148376, 1404201052, 1829316843, 560372540, 821453587, 63005393, 1795773670, 653201849, 2115468348, 487403042, 1642360724]
    [386727169, 1916889003, 706180423, 1170588305, 1367442440, 1008589885, 1902755583, 105520095, 1897133736, 1356014477, 710678227, 1165946059, 1152428102, 1106740240, 1512108348, 1919666702, 281967460, 327824735, 1336996172, 1896919226, 1650650348, 2098220150, 422654680, 797668552]
    [1376680720, 131881904, 643432373, 723173592, 1352954935, 1361667109, 1616678773, 1732596525, 1535066082, 838726375, 1257519090, 2127346832, 1217442890, 1361504644, 1188904722, 1764502242, 1357570947, 182581489, 401140058, 698292182, 323926502, 923776907, 155883345, 1086781934]
    [1884308792, 1049913488, 672971670, 1884957191, 1203628525, 132808877, 1351561240, 857354772, 755759895, 1314038187, 937784833, 445299031, 1457433305, 777762258, 1055808759, 936971866, 522266302, 610270939, 2109999043, 1377900463, 85839838, 2083877745, 797697216, 908405641]
    [841813728, 227550039, 564476002, 1799489803, 502538491, 716098746, 542602837, 1300906624, 919774012, 1962936973, 1642688376, 209028717, 128626173, 1477839158, 1285876473, 1737549418, 1945563417, 1959234983, 694825598, 502379309, 633355762, 2077382214, 1681374240, 315585621]
    [1885822329, 649075670, 390742157, 872463563, 1530791152, 1236120734, 1913698202, 722222311, 353169371, 1098842345, 171617060, 1576416359, 1275236042, 782437631, 885020471, 673049234, 1321763356, 1906220148, 971375682, 2043982924, 902890614, 780538518, 805928343, 827392353]
    [745159505, 96180811, 1415910015, 1739129005, 1474344829, 2006493332, 264999669, 382588812, 454730301, 2018919884, 1418652372, 1335755814, 2114953064, 1331008958, 918271332, 273954313, 925517277, 1005475305, 968322932, 1221212097, 1041148637, 1885544298, 1301132227, 1553150267]
    [207986674, 1853471665, 1783901837, 1934849468, 821581549, 1367418291, 1732286408, 379972400, 1647132667, 5011275, 1737839477, 36893567, 555002126, 328044394, 47663082, 999357696, 1977987374, 1942055444, 214473193, 1587861118, 1498729752, 830551096, 191265672, 1761334852]
    [893514578, 2084901033, 1084991653, 1605467432, 248398475, 509281926, 948833662, 1188371419, 470247330, 186659374, 1900405842, 2056378924, 1150809711, 1744451538, 528562213, 1913348073, 199859625, 87335627, 493662473, 1051645910, 2052251860, 503668283, 1725587486, 1552489869]
    [1967032207, 1872901270, 1105775150, 1376518523, 972611685, 1079435575, 1532399480, 1887355905, 1877640208, 917627417, 1926431135, 1046356187, 729794810, 1250610732, 1559338233, 111964717, 1867168498, 898956689, 440195071, 201947641, 1850558603, 1828065881, 1878265327, 907527653]
    [129336454, 1058341531, 954860612, 363794000, 2054637065, 1640026203, 39736338, 1323450367, 2024389461, 600159142, 473522846, 1267508049, 1285598848, 1527525973, 1446446555, 1104527278, 738656204, 1716420425, 1519454152, 618991170, 7414702, 840937140, 1053209729, 1204574219]
    [1839676081, 1024997444, 2047931697, 572859921, 1184660840, 751356520, 1805884970, 587800282, 122306335, 2129806829, 997414750, 829478281, 859279631, 372970147, 169747834, 964037466, 1390190461, 1622259344, 387196686, 1008472744, 300475533, 208534704, 1780984969, 241904636]
    [1235376526, 1605326460, 1175024479, 1987379306, 1744567031, 1662716969, 1538348324, 1156995607, 242258233, 1540815667, 568539232, 2046839244, 524629332, 1922763619, 533036496, 783236315, 285649094, 690717015, 550028036, 1818807387, 1591121746, 1230595034, 817608731, 1690679475]
    [1196205073, 141002224, 358685215, 888268080, 2024211683, 275060778, 2111921160, 963790481, 526613137, 471191116, 1815855520, 119035609, 1480058917, 357600162, 1323489422, 91549614, 1756788211, 211132129, 580807918, 1410566937, 2006749827, 1122896301, 376269315, 1068785440]
    [1512872759, 1895307617, 524449987, 783946311, 290308768, 1941520207, 877182558, 2034106590, 338059592, 1366876649, 1017288093, 1271650546, 1344210485, 1336258826, 2062866661, 782742015, 1942003463, 1936691099, 1914724596, 443100295, 519307043, 1643674194, 2107737972, 1150949197]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_9 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 9) (V2.Sound.IOP.Payment.emptyAt 9) = V2.Sound.IOP.Payment.emptyAt 10 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[9]?.getD []) (by rfl) emptyBlock_9 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[9]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[9]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_9.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[10]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_10 : List ℕ := [1136773453, 1717640940, 1457167422, 475397175, 1160877009, 1468413388, 1255415906, 9261778, 1897124224, 1522555211, 371053319, 1806148160, 1720622808, 1234729317, 1931516958, 225104548, 757045717, 1005469061, 434989580, 213463972, 1158898961, 311034573, 1191541540, 114931071]
private theorem emptyBlock_10 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[10]?.getD [])) zeroAbs = emptyOut_10 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[10]?.getD [])) zeroAbs
    [144586609, 1896357085, 1272850130, 1710320305, 1588472894, 927092619, 257477414, 941894051, 456935096, 1593827957, 585568163, 868595220, 52057118, 1287845587, 30021655, 1862180903, 1833626716, 1562023983, 4485479, 921518956, 1957902806, 1773986390, 2046786028, 1818428001]
    [454418215, 1625945701, 489376153, 1866019440, 1411612993, 1032976683, 2129131460, 567597302, 972383920, 1038849804, 19760805, 2017101118, 922166797, 2124840189, 1377324654, 40984066, 459678060, 1200516201, 1391072835, 111119521, 736070220, 424097425, 162256249, 284380960]
    [2094891244, 2128170463, 1756942764, 738375003, 2041137172, 394924098, 1279120021, 46140019, 565784938, 1938484130, 1925979573, 354652815, 1299703572, 1080273253, 1733590355, 141960790, 386296297, 828065141, 1480124848, 1007244860, 1100713152, 1100284430, 71676508, 1740361081]
    [424370217, 1356950923, 1778073171, 1902312767, 1875446938, 939919668, 1983749301, 563443017, 826200840, 1483940790, 1937754091, 1162526673, 551463675, 1073241515, 657557733, 872695561, 343273915, 396606657, 1319725435, 1039579076, 1785067765, 105580216, 153644017, 1407322513]
    [594099494, 428189031, 1733885841, 1126921998, 2052981603, 1147307091, 558435844, 1529124706, 1787147658, 1029800264, 19452750, 1848553090, 1327501366, 2051197192, 1625477997, 1542892985, 55236890, 1334497414, 1677037680, 1246697538, 2014335195, 1314435719, 1645847546, 751436372]
    [2068347964, 1438829108, 536394584, 1106992768, 1076045731, 1038312523, 1695589893, 1430374609, 252994451, 1321618137, 1917721833, 1014259858, 1078933751, 2019445478, 536155323, 2004174188, 1135394670, 759085638, 1176054126, 550946713, 1076518907, 730031798, 1266088081, 1192444808]
    [1950492222, 419702157, 658698377, 257112784, 149019367, 74546177, 630178986, 56214051, 123429623, 1218715869, 270132618, 1659470133, 306272615, 814771362, 555504950, 1476742725, 1424029534, 1634725970, 1602981751, 423282598, 852554547, 1659675659, 283133930, 998626465]
    [975429247, 964022967, 1018022553, 322333706, 1396368884, 96667529, 1180656716, 159012043, 304921229, 1920609574, 404776620, 1980421897, 2112143999, 1230443167, 95646806, 320109377, 2035731647, 1063989478, 1412549215, 901922857, 1678433944, 791236471, 213937925, 777328879]
    [917762144, 463783748, 708697633, 362607291, 105819133, 626700628, 895503718, 135508536, 1733957065, 297617661, 1460032438, 1551020387, 1791991060, 677170734, 1558881878, 252014450, 1763307797, 1255948762, 750968250, 1104799049, 196859710, 1382076178, 1982116889, 2074070226]
    [365481684, 164784035, 1182206951, 1441965339, 1293305017, 246165980, 709863282, 1316745013, 1833411255, 1506530356, 832334923, 484657452, 329855007, 207396066, 1478717026, 1568486130, 753554744, 1201115060, 184113270, 1176883483, 887243142, 816823523, 1156075834, 2035135804]
    [1666458638, 1146355958, 798502908, 727392302, 2125175044, 1059028753, 87153906, 1825853125, 1697164871, 1843589270, 88265881, 1537669515, 977886356, 1741723369, 921281674, 616138308, 692172831, 1434519590, 86467299, 1076637581, 146647332, 795631704, 52942129, 1486646735]
    [317106412, 766744216, 2099303090, 523440102, 1776894654, 159775739, 125994145, 822787591, 1875876587, 1695749106, 660439534, 783223820, 1023752838, 94418012, 1297767166, 2011051002, 657443314, 1008784272, 930710812, 235124022, 1540423826, 1052407119, 1990064339, 1772338919]
    [1511425152, 1329651976, 1279182515, 927522106, 388060265, 1413360514, 993512482, 583789813, 1764936854, 763583115, 1333478077, 1693109387, 2122929912, 713150759, 737728860, 649640591, 397587488, 353905782, 169482901, 1907585325, 1603978551, 2009103801, 169034735, 1092037242]
    [76890977, 567697655, 1565807014, 1416525906, 256154270, 1396226632, 276377621, 680449995, 231928440, 387190207, 188094534, 1349127468, 1422416716, 1536518111, 1628358208, 1533234488, 1612709080, 1508627832, 930481340, 182893791, 2105671967, 1751676250, 1881649811, 411958054]
    [1872614603, 1642314546, 2143512263, 1063124, 819279366, 1134642896, 1571497057, 895727320, 1714474414, 1773701556, 1823266828, 489803150, 235617063, 1162672066, 803912703, 1066349904, 1664953432, 1953499005, 1071964071, 757198170, 840952179, 1553948012, 65437311, 1339014330]
    [1136773453, 1717640940, 1457167422, 475397175, 1160877009, 1468413388, 1255415906, 9261778, 1897124224, 1522555211, 371053319, 1806148160, 1720622808, 1234729317, 1931516958, 225104548, 757045717, 1005469061, 434989580, 213463972, 1158898961, 311034573, 1191541540, 114931071]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_10 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 10) (V2.Sound.IOP.Payment.emptyAt 10) = V2.Sound.IOP.Payment.emptyAt 11 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[10]?.getD []) (by rfl) emptyBlock_10 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[10]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[10]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_10.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[11]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_11 : List ℕ := [1028191208, 408074940, 2011144644, 888246158, 151291966, 1813528405, 1626873359, 852059728, 343123885, 694762850, 855864718, 606929155, 370897691, 609401212, 401346162, 1094752638, 730094699, 2065190079, 96012002, 240755325, 980664418, 1220903422, 388570969, 1536990543]
private theorem emptyBlock_11 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[11]?.getD [])) zeroAbs = emptyOut_11 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[11]?.getD [])) zeroAbs
    [410537434, 37063760, 438369131, 1397478333, 1190658624, 638805914, 558819559, 86539139, 120347938, 688304931, 1942093883, 1352571184, 168803524, 124598820, 1902987148, 658674841, 1304766986, 1253459978, 722536487, 431815757, 737400328, 304006203, 826283550, 348447814]
    [457836491, 1904122953, 826464708, 1308136726, 1255372646, 1389755771, 1024359695, 1912758590, 1836199647, 515621669, 424513688, 1326554660, 1713167201, 323845784, 1321943642, 1800361049, 477805534, 1468089517, 751443124, 609911519, 723689009, 563324694, 1369136681, 1321090132]
    [1620349010, 292172090, 1780392190, 95272170, 335241246, 1036045495, 916005159, 1624063747, 623737045, 1732673211, 445766579, 1359866101, 532928807, 1836119566, 1192205420, 1054909105, 2008143534, 2031314521, 777016152, 1462395443, 2003041035, 542472148, 1995558583, 71838863]
    [345820259, 1624999101, 2079584220, 912616254, 1786906015, 1287092353, 821093531, 559910593, 766164160, 1379755962, 1248250820, 2066011394, 1442581842, 1539964306, 11368715, 1767690623, 326183557, 1441665001, 1856497160, 304980444, 1079443870, 2084136105, 1704983706, 1753030723]
    [1171783568, 758265479, 2143710964, 2106416854, 1178077635, 2049904931, 1078515850, 1772238367, 132490923, 275714068, 2009364054, 1490876105, 1565486674, 457818241, 879956162, 89141266, 1363873012, 843733797, 2036658904, 1162415254, 569621842, 1459125250, 1066168939, 446758448]
    [387251245, 459382491, 821999349, 304483884, 1445518549, 350496339, 1150179641, 994084380, 1861091388, 1881195499, 1861955256, 1835018050, 1807673720, 81609086, 1719082745, 802635107, 478551990, 568070972, 456948516, 517047812, 985971201, 1212830100, 1740512995, 2107750135]
    [1867782877, 1582974061, 2023603957, 978862334, 1758955998, 1343788044, 1073414117, 1145017061, 645686893, 1064818217, 1621949348, 1852984214, 24163988, 1932591292, 3399015, 380422278, 2119723401, 1385460177, 642648015, 565622238, 538608483, 1053804141, 1946284303, 1806056587]
    [469529573, 511427734, 109399010, 292290485, 830318345, 865450755, 1171145343, 1352073536, 1815606376, 523112702, 610761022, 1222772143, 1739880160, 1712926405, 305301549, 1929558861, 1129433336, 1363106755, 778600052, 1385335669, 1753522355, 2044594395, 1744186042, 473440664]
    [1933386561, 882452914, 553971679, 2136240670, 189244945, 1210826998, 2023780203, 1240851116, 194174318, 144999199, 788177632, 1236341160, 1884863273, 281733721, 625211991, 444209588, 1955684143, 587506445, 1325711565, 1686634280, 1098019055, 353033236, 1039996151, 2016836124]
    [251088161, 510963617, 422577867, 1625615356, 1787450319, 510120213, 678469695, 1828054435, 374798852, 41628975, 1268710161, 1546221579, 253619105, 600985548, 871419698, 843177318, 429072232, 1174626603, 964655103, 1427637166, 47050845, 1783125243, 1395478687, 1706296061]
    [1755268399, 480852955, 851223949, 2077967993, 1329689405, 314410426, 1777160234, 2126927193, 1357687950, 731494825, 716126282, 1327541696, 1453675013, 2056690859, 2010179710, 339636644, 977890703, 949612538, 1991609646, 1242006056, 110737686, 562069180, 1573223749, 947137407]
    [524680864, 1341568012, 1453287677, 2048913300, 1850065335, 510230827, 471473088, 1478124319, 901714281, 1945242494, 2060230773, 878861427, 1462642121, 2089596383, 1107262198, 1947965438, 1700670657, 649637454, 1170729103, 104408488, 2088775318, 89563660, 1504600909, 101333861]
    [792783383, 387279664, 226761235, 752151901, 1273322984, 53744373, 1084086310, 2069410147, 326160246, 1316280550, 747421759, 1097426901, 194663932, 924819219, 757468924, 964206878, 761428595, 1738615958, 124251206, 507448426, 320143907, 2013826359, 762077109, 1624870284]
    [774970067, 1182182910, 233680003, 1982078172, 1142736590, 1119374577, 231082101, 821811941, 2026078022, 1540179616, 2145744493, 1950552022, 1710641432, 1516897715, 2021358588, 1852729799, 1581950747, 1469049739, 1156924806, 1416106637, 480828089, 780452038, 384633661, 313202589]
    [1925515584, 1127271322, 1760395933, 1135880543, 1142450370, 858245368, 261429391, 1642654144, 1192206295, 222923716, 132862227, 1133445783, 1322592864, 872843115, 1122669781, 1127296842, 760444506, 1080257360, 1486681361, 383004467, 1817646156, 1369053342, 1089705621, 1163044590]
    [1028191208, 408074940, 2011144644, 888246158, 151291966, 1813528405, 1626873359, 852059728, 343123885, 694762850, 855864718, 606929155, 370897691, 609401212, 401346162, 1094752638, 730094699, 2065190079, 96012002, 240755325, 980664418, 1220903422, 388570969, 1536990543]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_11 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 11) (V2.Sound.IOP.Payment.emptyAt 11) = V2.Sound.IOP.Payment.emptyAt 12 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[11]?.getD []) (by rfl) emptyBlock_11 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[11]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[11]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_11.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[12]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_12 : List ℕ := [1010797251, 1210203744, 365301984, 2146631335, 1258669022, 859291987, 479074026, 389004844, 1831214465, 118127985, 1360507189, 1667748511, 1555466823, 560744046, 162136439, 1949368798, 1106294458, 830629584, 1345147863, 1710495101, 824845651, 1022719781, 50930072, 1109953186]
private theorem emptyBlock_12 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[12]?.getD [])) zeroAbs = emptyOut_12 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[12]?.getD [])) zeroAbs
    [582334884, 1524827358, 422588720, 1135054333, 476955433, 122351114, 74041083, 1600649574, 756622961, 131587976, 912756075, 1718211696, 906701332, 961331090, 941854759, 259830381, 1250149483, 2108900794, 1843731511, 1320098199, 1940750416, 297219750, 2029633638, 341661361]
    [989416753, 2040847596, 1653666827, 2132198227, 1172640580, 1241944503, 127071661, 113115931, 143579114, 217718432, 812527848, 1996577618, 1246176597, 1708325912, 241517484, 1275514388, 2084518803, 1909253247, 1488439510, 1915035240, 124864208, 1442322204, 1598229890, 289796655]
    [1862489047, 1092261703, 927776346, 1341000914, 833552479, 232674248, 1679077182, 1043401086, 1565516470, 79353503, 787053450, 1853481851, 1392600180, 449008773, 220696316, 1264085756, 555522742, 1506387497, 894752420, 1911199185, 1161423599, 1403231274, 2146304700, 345456607]
    [1311580042, 40261770, 1575448797, 2120659200, 1760089205, 1455568452, 1102498913, 1822981942, 787206776, 1094206981, 1098442074, 1551474760, 1690179513, 310094247, 152205155, 2027583524, 1837766612, 1806161461, 418168279, 402374803, 1348761953, 741559670, 942198077, 1983816849]
    [2050588196, 892890261, 1280842837, 2130047636, 1516311366, 1906598169, 690220974, 317616542, 2041204815, 1060381932, 1994228102, 914926459, 1099090018, 1012660936, 634178413, 1899622192, 1779989770, 755810164, 1643529618, 598667488, 1774231180, 1152973041, 1908159691, 441254122]
    [2113700635, 63339857, 1067450388, 2097263634, 615339130, 777358532, 348851282, 1649800630, 2075103437, 1699156896, 2012499619, 210464204, 862808088, 1865773732, 1942702336, 2089054327, 48894192, 1727566084, 445890069, 2093263949, 1598018618, 1626762235, 819125812, 798601739]
    [1080203656, 1145546356, 1857403443, 532290702, 969293034, 1638033575, 865073367, 1565275207, 1330148716, 1493049682, 880661702, 1070670672, 996950548, 2125916480, 646102682, 881638990, 1520488593, 1870404055, 115820513, 1817944008, 917090573, 160073339, 1066018966, 1990581907]
    [617074354, 390549865, 319507966, 1581228678, 1761606951, 1132411934, 876975512, 1581120230, 92484964, 601349313, 173607102, 1438372616, 2025486126, 1517027123, 1313228796, 1659570974, 406347320, 1727868627, 2037990549, 1109857147, 1953745596, 108563832, 1716580833, 404752577]
    [2117851988, 2050365548, 1927519820, 306171233, 2103667755, 1524448066, 779187046, 1891461020, 1347408568, 1132969962, 1365121930, 1848582475, 668862763, 1288767530, 92498661, 1935190778, 2062260886, 208801002, 697457537, 1632351584, 1401995937, 88772801, 281487360, 1952526730]
    [302353526, 1938194352, 1631160851, 1918712362, 413537672, 2145098272, 773360290, 1243214541, 2130228203, 2005524719, 7569674, 1549399150, 2098630257, 841556803, 1180000277, 902291764, 1866049357, 527831089, 2093026076, 752700565, 1916326949, 198888210, 1237112158, 1781876756]
    [180556205, 1700997551, 806392257, 1134136071, 746735667, 688194242, 1148281450, 724279467, 208249793, 1732136209, 1479922956, 913851284, 1124667751, 1474982907, 1185940447, 1864680280, 266696576, 921599369, 494807210, 1376143268, 1351914073, 1700542578, 229126807, 1047407608]
    [625529649, 1125326751, 578786828, 619753901, 505377383, 653979803, 811035101, 914593792, 146763410, 864911966, 1208454297, 1204668421, 499964330, 711189074, 41614875, 1028454282, 228646182, 538353926, 2000811103, 2118628823, 1814303358, 587469849, 1033402633, 1684271904]
    [781207852, 301262529, 1183886204, 1727956595, 1452422677, 925538531, 1961506229, 114576447, 354145349, 337365998, 1957678826, 599448606, 1344368703, 1011392626, 1590316628, 736448705, 773232443, 763910245, 865375417, 1523540859, 1418286444, 737616789, 708113140, 1779182678]
    [1574902710, 1594887624, 960443574, 849849722, 785533595, 1139320451, 1614583430, 945137486, 1627058218, 679980070, 2040849936, 1117598005, 371178785, 61743816, 2049420853, 1755683411, 35873994, 906435544, 1465365659, 1410909644, 1036622773, 1699425830, 442884678, 1877840509]
    [1763296226, 1442230428, 37529424, 1126655981, 1874380023, 658175506, 377054092, 1420679027, 70661547, 866367222, 1735401396, 1326957522, 1230422145, 859595147, 1725933410, 719977500, 403852667, 384500913, 1153871832, 456558840, 15096059, 952059338, 1326994928, 929958842]
    [1010797251, 1210203744, 365301984, 2146631335, 1258669022, 859291987, 479074026, 389004844, 1831214465, 118127985, 1360507189, 1667748511, 1555466823, 560744046, 162136439, 1949368798, 1106294458, 830629584, 1345147863, 1710495101, 824845651, 1022719781, 50930072, 1109953186]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_12 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 12) (V2.Sound.IOP.Payment.emptyAt 12) = V2.Sound.IOP.Payment.emptyAt 13 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[12]?.getD []) (by rfl) emptyBlock_12 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[12]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[12]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_12.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[13]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_13 : List ℕ := [1303842662, 1658991711, 416478424, 919652476, 1296940328, 173763355, 1605784801, 671824397, 1175070571, 1784695339, 1618603678, 1528218189, 1893855199, 632464463, 2047620691, 5309333, 333566331, 874068263, 428819911, 1022021228, 152765293, 1147472575, 810268291, 530364967]
private theorem emptyBlock_13 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[13]?.getD [])) zeroAbs = emptyOut_13 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[13]?.getD [])) zeroAbs
    [38638566, 917522039, 1310440092, 2093419146, 2132759682, 1194743578, 457032011, 1232125409, 259797040, 553845945, 1667972955, 87751467, 1162958495, 1390160073, 1673572095, 1559532925, 243971841, 1112635107, 1098800173, 1380923646, 1560396730, 1782193583, 1649279952, 1826635194]
    [1164367933, 162608515, 1310454921, 1533322999, 371014728, 420959247, 198831686, 1253994950, 404746102, 1181278395, 702679200, 1497513022, 2085527890, 1247870772, 1512054578, 1140111613, 829504605, 1230566964, 1121130248, 1467210382, 938806946, 535323173, 847299534, 387450013]
    [1152176146, 833668789, 1767441343, 2095328762, 635186318, 1121017298, 437445722, 1574143486, 1688200994, 2066267317, 1728898093, 2017219055, 536346506, 698809553, 1382037380, 1173681091, 1608014736, 321366659, 2005967632, 1618695478, 1213466858, 295804578, 1812350354, 1332876746]
    [94347691, 1274199350, 1390256616, 573287273, 399663341, 199357217, 965693422, 223436765, 480329852, 2069674128, 117072589, 75170365, 645764940, 1378101881, 220881059, 652411437, 86678297, 1237439886, 2086649726, 135633582, 340787931, 281675091, 1178320576, 1674398147]
    [1469813454, 219952202, 351050839, 2093614730, 1876558278, 530175131, 2142259040, 1644303200, 793425995, 1040937276, 1565283174, 254012693, 1893540034, 2086351568, 1492799114, 891387358, 1245884235, 1778488616, 1461515932, 840200601, 1306971088, 653822281, 1257566461, 1247377588]
    [1011455181, 1700313210, 2006545399, 131885088, 1617324754, 1628342190, 1124030230, 409447596, 266605239, 676129908, 791266647, 131962017, 289261841, 91317665, 120007461, 315677527, 820554006, 1593821036, 1112467797, 1221236294, 1934403771, 1682836913, 23911701, 1447980443]
    [1352539401, 724802904, 1554417541, 1825759031, 1782471944, 576318814, 395035963, 565479230, 1158430271, 1606167327, 1853365316, 1859202954, 5502080, 195853293, 1543985543, 1954630066, 256745222, 507318714, 1165835864, 1911135765, 1242363493, 1444381280, 1298912160, 222608018]
    [1863024040, 1157761573, 975009892, 1880828107, 1767386500, 559265175, 1372331028, 566805402, 1444946432, 1277607712, 1191703492, 947739360, 864398370, 671669755, 682214790, 1443479389, 1786805380, 370409003, 1929652452, 1598992304, 1586990437, 1931736898, 2059530590, 1669504276]
    [1171315735, 1321048724, 23208397, 956312721, 1243332664, 1129018535, 286338229, 1391491043, 459469250, 1784366350, 721203487, 1800478919, 144901228, 14136389, 701084315, 20914215, 129052182, 1451162458, 1917084812, 596725824, 1152550540, 1060850821, 60400763, 1093997019]
    [1180446882, 1121352685, 995415826, 1228273152, 1190196516, 420545202, 763762700, 650071698, 1217217350, 719506701, 1572853183, 211612421, 1759375472, 776960626, 226783445, 2116990897, 1837157265, 1307110639, 563322376, 1587906679, 2144654414, 290894910, 1345959912, 1979825367]
    [1137940447, 1300278851, 1206056750, 230280203, 1982682975, 1243481315, 1339165959, 688394823, 2118825309, 1832562220, 1553257733, 12097509, 37596606, 61493945, 1011007815, 883837104, 1707900789, 1059406705, 410974623, 833640426, 1772351389, 1897349817, 441976869, 369605116]
    [789535267, 834308990, 2115514508, 785252788, 1204876125, 756265910, 2087344159, 2141815232, 1081749954, 1787484428, 1659599666, 840031624, 1830634782, 1247296146, 1453095745, 237186274, 404332720, 1590288938, 453975270, 2052208258, 1889458867, 32253110, 2099717349, 119805280]
    [1016835236, 883648209, 2003461861, 1679512245, 1541092431, 1545100861, 860994998, 623278503, 531456429, 2024687105, 624289600, 1115934736, 349804632, 637710828, 649647316, 1525953948, 2006212196, 231394939, 1913579912, 1989853976, 557657457, 1964048660, 1809729528, 1631723553]
    [244507983, 1537013455, 2145646866, 1518412753, 2092712534, 2022955016, 1538870202, 1702270563, 679137491, 980955348, 1514464797, 1340540629, 136255234, 617387854, 378415098, 711362265, 1311862012, 347821577, 1461320683, 888471525, 908537775, 628774255, 1300716402, 1323999032]
    [1969098033, 962024869, 817944902, 927049272, 409480494, 296957472, 1742495252, 1504632936, 1684516006, 325172106, 914813273, 351348067, 1955690969, 1235314189, 418041269, 1710169377, 1136332288, 1975298968, 1664668398, 474667673, 1456990639, 1172413444, 833200225, 1417521970]
    [1303842662, 1658991711, 416478424, 919652476, 1296940328, 173763355, 1605784801, 671824397, 1175070571, 1784695339, 1618603678, 1528218189, 1893855199, 632464463, 2047620691, 5309333, 333566331, 874068263, 428819911, 1022021228, 152765293, 1147472575, 810268291, 530364967]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_13 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 13) (V2.Sound.IOP.Payment.emptyAt 13) = V2.Sound.IOP.Payment.emptyAt 14 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[13]?.getD []) (by rfl) emptyBlock_13 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[13]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[13]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_13.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[14]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_14 : List ℕ := [1047943163, 427379836, 2106605532, 331753327, 1512252198, 1425235915, 661480702, 2095218511, 438011382, 807326545, 858376450, 1426989806, 147509332, 111198886, 1064317697, 1562332624, 1250334567, 1289020329, 837600897, 1721738310, 1797103721, 1181914519, 1854293747, 998144994]
private theorem emptyBlock_14 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[14]?.getD [])) zeroAbs = emptyOut_14 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[14]?.getD [])) zeroAbs
    [1002173222, 1608968852, 828055772, 1592837075, 1769129078, 1951700858, 971053599, 780551936, 600959750, 838068672, 522766196, 1550783491, 1438967118, 1138422735, 872092391, 1875056082, 268190568, 929912020, 2107659833, 1852690404, 1767279082, 208984943, 1856162304, 253426554]
    [1085960264, 16198969, 1201815587, 1414249279, 1389313287, 1443648414, 1999926093, 533738890, 243024901, 1079452392, 881403535, 2005704820, 1687344123, 233737711, 1547229245, 660799758, 1608897716, 1979235413, 878094744, 1276499704, 1685803487, 1819098074, 966393190, 1984285569]
    [1508885042, 500658788, 510445118, 800284502, 1585423738, 1080008845, 1611763785, 486876323, 377346818, 605696742, 153529069, 1979522109, 1494112484, 112870859, 1810839848, 1507391765, 640168756, 498889327, 1623823783, 940433450, 584783869, 505904157, 1908218593, 37367775]
    [247834670, 504281460, 591390347, 2003685372, 1098339151, 1272624691, 1205057496, 2123207874, 2019921141, 1598982932, 765660776, 1893370235, 1010981455, 2052545091, 722568364, 331183195, 758580093, 417134615, 1781732129, 1923551367, 2021676168, 234825143, 268641547, 1030900703]
    [1063783739, 1914080185, 1968606510, 131216457, 1074170699, 1600188643, 410790733, 751636581, 1250331600, 435039311, 396072691, 335134077, 1285338107, 1975067335, 1428734658, 979331644, 649217943, 305056342, 1388944340, 395011327, 96746228, 1237756325, 1885740625, 943638646]
    [578615434, 1728006512, 1480575986, 469929672, 1484096279, 665477111, 389302526, 925407703, 139250056, 269785135, 1013686603, 841245662, 1285436272, 2087671867, 214248908, 1687672956, 654644735, 1690932444, 809040591, 1046017027, 352992778, 205582073, 1205990003, 536981683]
    [1360984382, 783253308, 1492462969, 413825529, 922317551, 1176953709, 1900503821, 846847397, 1823499198, 1969320305, 673716230, 1819295734, 567269382, 803308193, 13435752, 1442201882, 1323215149, 685832237, 687408506, 35025030, 1537505113, 394160338, 594156504, 1180235980]
    [1676792160, 1424738266, 1812224781, 1455291851, 306220087, 174203438, 541111480, 1593468053, 1457972943, 689397660, 186334942, 287874349, 1623071264, 460405593, 1340107949, 1177150770, 1509728927, 1922277462, 1159897013, 2033847408, 2060105766, 161926879, 641739555, 93550426]
    [671816710, 983851637, 1053800831, 1286180701, 352553761, 791691479, 1614552729, 610856737, 2034248201, 570550126, 1133550443, 642761289, 1920512394, 1897176964, 696751508, 1378056470, 50848323, 1418164902, 1260554672, 782876217, 930712515, 891668170, 330711998, 1458744363]
    [149730503, 1993278538, 851507732, 2026499697, 1550944742, 646654722, 473685685, 631362655, 1997458607, 2142483598, 1566952966, 1127284071, 1595831202, 1020880958, 6785815, 128441443, 997694477, 1545804688, 2120837750, 1594806651, 262194883, 812658519, 990901932, 647385354]
    [710311763, 1977985319, 1577100731, 1197987235, 650365543, 884807535, 1466856150, 33334350, 292081259, 98048223, 1870434765, 1510680334, 77890760, 187896221, 172322210, 575197647, 1429401148, 1006889789, 261500832, 792681208, 2147298368, 1415690196, 2089478534, 1486604545]
    [481087205, 108152531, 2142890418, 1820989230, 61483821, 1227139466, 948168299, 777260813, 1649884605, 1559629104, 906204755, 891391408, 554500679, 1640619418, 2018980297, 988888673, 512218843, 1182969186, 4538942, 1437663475, 1086290877, 778073914, 332131080, 1488827411]
    [1724840572, 349618447, 618617429, 499095825, 502650522, 346972244, 2027034712, 479226373, 266164402, 389761034, 1989249897, 515709405, 577515753, 1160357788, 96313442, 1552069764, 1656472559, 1025755866, 1804972331, 304487422, 553162979, 1284679695, 2144298745, 10453179]
    [274983236, 818114382, 489773239, 1094451899, 433396930, 955896691, 795800894, 647367013, 1743947384, 1030798958, 1783588703, 1761464365, 578796049, 1052896804, 511161745, 1241414288, 1075100891, 1771036255, 219721112, 2004114202, 864598833, 1705198902, 1303949033, 1727246564]
    [754050794, 20979551, 417498095, 726387186, 157822879, 1751813216, 361611011, 1842319696, 1223646861, 1389125382, 1249537168, 1226822611, 819010548, 2033279820, 268640279, 1821175505, 1620170914, 1189638650, 241568460, 347494746, 1964335119, 1113289850, 1632059169, 167947288]
    [1047943163, 427379836, 2106605532, 331753327, 1512252198, 1425235915, 661480702, 2095218511, 438011382, 807326545, 858376450, 1426989806, 147509332, 111198886, 1064317697, 1562332624, 1250334567, 1289020329, 837600897, 1721738310, 1797103721, 1181914519, 1854293747, 998144994]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_14 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 14) (V2.Sound.IOP.Payment.emptyAt 14) = V2.Sound.IOP.Payment.emptyAt 15 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[14]?.getD []) (by rfl) emptyBlock_14 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[14]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[14]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_14.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[15]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_15 : List ℕ := [253752778, 505368224, 1527672968, 1229075356, 1047508474, 229725267, 1182419171, 764489251, 1642662831, 164809156, 1498008877, 1699376719, 554781190, 1143802901, 2146804274, 2004511683, 1285639880, 46323622, 343457346, 906497532, 18042649, 53423968, 259474687, 1088335781]
private theorem emptyBlock_15 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[15]?.getD [])) zeroAbs = emptyOut_15 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[15]?.getD [])) zeroAbs
    [1609209849, 731509463, 373577164, 1762004492, 1554769216, 619621350, 2088404523, 1939625920, 566150554, 2096077796, 460630528, 1592230154, 1791300667, 909341400, 1280870473, 2140009638, 351812726, 1297998767, 1891968379, 1553008070, 1183755079, 1863133922, 1272638301, 1907575533]
    [1384068045, 2075861392, 1960295674, 1022765498, 898229959, 902114241, 488884095, 299913796, 1284310098, 1489051229, 1490410918, 980055194, 839489749, 167650101, 1562915621, 204075647, 1456621017, 112491462, 748364474, 1512177684, 1176249291, 307278987, 1087975334, 28079497]
    [2142679063, 1871308586, 1241994952, 921901996, 1993140514, 685552850, 1726800201, 738275263, 455249500, 681422314, 869879621, 1165372473, 444730411, 1281357114, 2049229742, 2031006562, 1902109952, 954453309, 1199047487, 1450967870, 1098281344, 1084117465, 1815219805, 1357993959]
    [688825414, 1733364793, 2040856330, 1949981794, 524608958, 381904418, 161196195, 555897378, 568139936, 208654628, 1545205862, 1671085000, 751482071, 1619853655, 1773339330, 1826548097, 371421814, 245888049, 1467623219, 1760418830, 1343029886, 1212518727, 162530584, 2138077872]
    [1601916361, 1485180691, 142724743, 1191524236, 394010355, 258952604, 1178120145, 332543957, 1695286519, 1248841113, 330700523, 1615244341, 1020175294, 624255858, 1706686364, 301492453, 860790092, 760053036, 458239961, 473774841, 1124630069, 1135925651, 819012135, 808103836]
    [1236246143, 404813251, 336557847, 1194746458, 2141192074, 592482617, 1033347074, 1275098551, 1159112860, 1209888936, 1132905694, 98748109, 1736331996, 1423749496, 723831996, 889157303, 1375375735, 1041493911, 340121827, 1845658357, 1137168892, 1536623901, 1605068486, 1979339545]
    [215639987, 1844217870, 2055820623, 1186032619, 223003553, 433803109, 1875413637, 681627406, 1801855491, 1910170503, 345184044, 1840711328, 934586389, 2019549078, 1870251817, 1905624250, 1570556127, 1679504338, 1892271292, 1547349598, 443675110, 433092367, 829882776, 1972971797]
    [2003986547, 1041876936, 632449371, 2103671703, 310179501, 1981421224, 1928466192, 1236494561, 490246646, 673820900, 19321758, 1311549843, 1758221409, 2030323842, 114652265, 135827871, 1036827431, 23439805, 333397694, 1034588717, 1087706223, 1272509881, 689243748, 577099944]
    [595852217, 290060200, 2046451838, 1500089077, 1651616135, 1565458619, 192761481, 2044758635, 1743965273, 1956587296, 314446372, 1586901698, 1610456023, 1322569534, 2026673232, 1459568353, 1739526721, 1361909800, 2022562464, 625633889, 122346615, 675092462, 1369884513, 1254927756]
    [585685949, 156125467, 529026474, 1298952064, 1369967364, 17970858, 552813315, 665789779, 951937264, 2047146996, 904848422, 1316919290, 36418047, 514537673, 1266133952, 1910021856, 1767841778, 1426032317, 1901046440, 1252335668, 800328806, 1448191783, 907332336, 1559967527]
    [24507503, 89312884, 1823282484, 711035131, 129677030, 1143564630, 661938058, 497593813, 660988407, 214651669, 684278119, 646694797, 1141365031, 1213051112, 1996441125, 1845819717, 1791372966, 212803248, 1180715914, 1122813683, 756713419, 1073335402, 1446072669, 1025206033]
    [1302511329, 1367024051, 995208695, 664794274, 1644770818, 7143979, 1876046629, 936516142, 1119097674, 1473137514, 2136759446, 1553969335, 29652239, 1218588747, 1210570409, 787286718, 1208525091, 787874725, 1316920195, 81661812, 1276836440, 1637069051, 1456297983, 1974712100]
    [1444371941, 511741064, 438537289, 1720381885, 1849085604, 1470547370, 820497300, 78335464, 1572171255, 268584858, 240986528, 1448079410, 1815845237, 794341785, 10622953, 762401409, 100512167, 884000823, 877681848, 793439866, 1197550336, 771486641, 180745349, 1237486175]
    [720528650, 1256719492, 925765510, 2076165896, 698740216, 1417355930, 1886007238, 1294412669, 31470356, 170890976, 561794825, 1861447846, 718821767, 703862593, 989907684, 964070659, 6327459, 1509287542, 2038202427, 220328614, 1844360548, 1751825243, 108775517, 1959534650]
    [154284611, 223089604, 613317199, 1285583878, 1221723309, 1272211739, 1485648190, 363607836, 737576229, 1161375541, 1215918050, 1871973920, 971481941, 1494874912, 1500950007, 1775485262, 1254378010, 615202366, 1001979508, 951442794, 53013921, 128533803, 623295504, 881390033]
    [253752778, 505368224, 1527672968, 1229075356, 1047508474, 229725267, 1182419171, 764489251, 1642662831, 164809156, 1498008877, 1699376719, 554781190, 1143802901, 2146804274, 2004511683, 1285639880, 46323622, 343457346, 906497532, 18042649, 53423968, 259474687, 1088335781]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_15 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 15) (V2.Sound.IOP.Payment.emptyAt 15) = V2.Sound.IOP.Payment.emptyAt 16 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[15]?.getD []) (by rfl) emptyBlock_15 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[15]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[15]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_15.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[16]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_16 : List ℕ := [717151823, 805081789, 2117763121, 793855561, 2133656776, 329502087, 564788102, 1233242762, 1526536013, 1063023419, 92336245, 145704293, 1891119115, 1843224868, 1696197024, 1363665475, 1685979573, 519260709, 1776680899, 369268625, 472251569, 2041389894, 1308942210, 1980158396]
private theorem emptyBlock_16 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[16]?.getD [])) zeroAbs = emptyOut_16 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[16]?.getD [])) zeroAbs
    [52500511, 814307119, 670792929, 86136500, 3243130, 1703913052, 1252123406, 917334624, 1958499738, 1271598628, 1295149432, 1190973137, 1144464057, 1095798002, 857524643, 5255883, 1737920041, 1541918955, 1043245122, 1117714169, 663071882, 1276137203, 751955104, 1320578814]
    [177911996, 3922864, 1309445310, 1367137656, 1727939373, 700154065, 621287785, 1249216964, 878303433, 54622505, 1065974101, 1750034341, 913765510, 360365189, 1267551293, 58967626, 1881563150, 1835130319, 1327337917, 1743588556, 454596735, 1553889417, 1645190133, 1404111110]
    [1567957137, 1751389994, 2031113171, 1797536879, 1845801607, 974433806, 90081776, 2055205517, 808523871, 1035397251, 713483350, 413839811, 166044282, 2050231228, 453388669, 1611026646, 1367688474, 1526951783, 1216146588, 1495401790, 1297499366, 2038357768, 1702638217, 1451600538]
    [657519052, 1161895993, 771710343, 1438900102, 1479593763, 1387947239, 105146668, 661007724, 647393387, 964995117, 1130342864, 272874659, 380255621, 1027799449, 91836522, 491193457, 458429268, 724286583, 1043668046, 685773508, 1147487555, 1078440428, 1990953598, 1871038985]
    [604873594, 1283856531, 31988540, 729020178, 1711307429, 694091651, 720999512, 1356939683, 865108259, 309953316, 926609309, 629433890, 1397802206, 954603997, 576956098, 1132023158, 682301413, 1203456463, 265369760, 330545485, 1566971828, 541817164, 964947051, 788650573]
    [891461588, 38277485, 1898861506, 140850155, 544482334, 498363849, 1640311652, 151765846, 137748828, 1359489338, 1481095046, 332570891, 420445823, 507997581, 147346697, 1709411956, 1296583326, 2137392662, 1551015696, 810734308, 617423356, 2021596382, 1619417459, 999922839]
    [219336809, 568776037, 712758207, 2019378395, 664932521, 1881462832, 849391036, 513839937, 1672635677, 645292249, 2132229266, 2033216449, 390948702, 583224028, 1977137005, 375805981, 1618800303, 419601330, 1049039953, 1724092646, 1172857757, 1668122006, 599271989, 1005650947]
    [1864402213, 1239301889, 218852581, 1597625405, 779911680, 1140206312, 1411395668, 1060363266, 410275045, 1918913971, 679953655, 1002637623, 1778431926, 341635915, 990570965, 1823628774, 926345165, 1394828030, 1235371119, 376613712, 56637026, 211109749, 932391097, 540063399]
    [1546886040, 796844786, 1578520208, 638962927, 1656284504, 1543702053, 723050743, 1897306029, 1485668067, 922983726, 1159989296, 1420579688, 1321601413, 1811029844, 1980921157, 212982470, 2021254419, 1051392882, 1552015745, 1272723754, 164635240, 1017126934, 470780508, 2064627948]
    [1678047501, 161482430, 618361438, 849424303, 1224869930, 819427886, 929461961, 159383944, 402858901, 100846888, 1789581285, 1117512601, 1909059494, 1843195398, 1106941886, 778712069, 237294695, 426093347, 342779150, 1418053591, 307128727, 217745553, 235374978, 315023050]
    [1135215925, 1730791411, 216862843, 1534938512, 1640133743, 1483130510, 1512053419, 1057894311, 87846279, 71439271, 204941616, 1363394501, 1467712032, 550287556, 1818072868, 2027196388, 1267515794, 2049690010, 1889522608, 1769870858, 388679252, 325639246, 929515947, 276527838]
    [1595203864, 1234788740, 1453198579, 1538459391, 375656383, 274665011, 832980411, 595344796, 2054153720, 802023199, 991475413, 118844054, 2074925538, 156133787, 2072454385, 2104334931, 1618413917, 1203993668, 165742474, 395455814, 1124899284, 185996206, 185786909, 1861314897]
    [1299197775, 604958713, 628913636, 1733433682, 123758502, 1373652994, 349453437, 1366132603, 717154428, 1606015824, 1654912347, 1310081285, 1480702025, 1882424760, 137834527, 1451017829, 871550993, 755938426, 540072287, 716179471, 221957634, 1344030934, 1964238641, 2135514601]
    [572439993, 1034778318, 1458317407, 80968174, 87750186, 1212636948, 783151276, 564983133, 1514589922, 693990814, 2135278744, 1908696286, 1660856365, 1740814546, 1740873779, 1066445142, 825805888, 374961288, 129770821, 1881733540, 1601450917, 1248417173, 1353065247, 475245203]
    [370962493, 2075799723, 1636881264, 129130529, 1307266599, 1077913813, 1999193550, 1356843103, 961183212, 148043197, 1582291833, 1868238063, 1266348573, 1026179637, 1510507656, 732882588, 897482437, 1815086297, 1916811121, 1132510982, 1270344851, 742788946, 729532328, 1291557973]
    [717151823, 805081789, 2117763121, 793855561, 2133656776, 329502087, 564788102, 1233242762, 1526536013, 1063023419, 92336245, 145704293, 1891119115, 1843224868, 1696197024, 1363665475, 1685979573, 519260709, 1776680899, 369268625, 472251569, 2041389894, 1308942210, 1980158396]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_16 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 16) (V2.Sound.IOP.Payment.emptyAt 16) = V2.Sound.IOP.Payment.emptyAt 17 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[16]?.getD []) (by rfl) emptyBlock_16 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[16]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[16]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_16.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[17]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_17 : List ℕ := [1410028516, 815094038, 615223247, 986053391, 1421143348, 1276935327, 1464024472, 1163104879, 546654446, 255379676, 1997551950, 2113354580, 814658370, 189671709, 2107966731, 910084995, 1498001995, 1456924550, 1522090633, 2133971589, 1869562425, 527451152, 893975593, 900833694]
private theorem emptyBlock_17 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[17]?.getD [])) zeroAbs = emptyOut_17 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[17]?.getD [])) zeroAbs
    [838483714, 2091999267, 113600520, 375513072, 1131166696, 485290607, 1414220983, 1327763965, 1841691914, 1374142698, 560866075, 1683448430, 1010084160, 906001953, 141712478, 1505823798, 1496179941, 1291444026, 14447130, 293691490, 1615729589, 155952512, 1704612811, 200394123]
    [1385500003, 1767959983, 930540375, 1682818632, 439853821, 676543764, 1785560094, 1625287923, 274991898, 1745786557, 388321333, 1779810223, 1235499941, 2139100798, 455264947, 272654680, 380869394, 1966754277, 717293382, 880801739, 1330064611, 721730176, 1774834972, 608679842]
    [675824959, 1822292868, 913659291, 594654198, 247629368, 1527557256, 159521078, 1389802949, 899291334, 1153139030, 409050123, 895192488, 1718671003, 1090558138, 533569177, 365999765, 359860395, 8603185, 1825635806, 266737157, 1708043026, 357165795, 203351445, 1952622425]
    [1561356098, 1288403040, 1533369092, 2070958961, 2055258369, 1637874058, 1937818836, 46743116, 1983933838, 581515738, 1946627762, 594578845, 2046560161, 566798974, 1958791789, 863231140, 1298275032, 1200407623, 885615009, 1517994200, 1677366446, 1314187206, 761263748, 42394493]
    [2047475638, 1970412587, 967144159, 1239942126, 1085839697, 1540160417, 1971123342, 1937424756, 1431469197, 679118691, 315548561, 77444087, 953305348, 431023756, 1766027255, 611061267, 1567551903, 2002260011, 1904941946, 1620735787, 445763268, 1596013359, 1696218616, 570332701]
    [439530078, 1073495730, 271878104, 105393899, 306228145, 700106662, 1104871126, 1555254289, 350608699, 124956006, 586008230, 2102225761, 1365282760, 1095116386, 1576672247, 1182267903, 655810711, 1945724723, 729145564, 1712547535, 49994775, 1260899010, 2010977322, 858307455]
    [100240994, 1984026158, 1638521105, 1518267595, 812610359, 798834408, 166925809, 620568083, 202594853, 188463362, 177272416, 1247539785, 1324207160, 1348030182, 1860821195, 1292872144, 811159589, 1440422099, 1808541298, 385065938, 1523067372, 1050037432, 2062512461, 1884859170]
    [879203985, 476717847, 320090985, 14983249, 233089621, 1097520810, 1422644791, 585469377, 950939038, 1030232818, 577278671, 1988492638, 1914507256, 1856510484, 2141344581, 1779708682, 1496144133, 1842596062, 582522711, 658470680, 902243665, 270140473, 44551038, 1673218309]
    [1345788948, 565165193, 2010309944, 105191657, 169320873, 765962231, 1441906239, 1191491647, 145737933, 913946732, 591557421, 653292865, 1093876795, 1002999883, 113932153, 735327439, 179367439, 953350534, 1897033467, 1065431101, 867051469, 1966495007, 1638832793, 1354560125]
    [562529638, 1368636122, 1655334254, 245760911, 2116560937, 1002325773, 314339836, 111260514, 201690435, 262656690, 516077945, 466022594, 1104909037, 1426347943, 451327154, 108141679, 182351514, 541640218, 158331362, 360042398, 1162496632, 1823333190, 410179815, 153263536]
    [1664028049, 666739463, 2102599053, 369688593, 665931831, 1072386145, 996552163, 1959285480, 1556799909, 201068047, 516852494, 1145854536, 1913153559, 1531884741, 1987462475, 308419156, 250388563, 434245050, 1148602773, 1727864904, 1543589061, 264529453, 1161339381, 1995344542]
    [1565264105, 1938326957, 1902713538, 1028663654, 173751737, 199598216, 1047063337, 890775667, 2093187415, 2068454682, 1798692855, 118045648, 797001723, 2102264885, 57237249, 1312717877, 1138860349, 287415514, 1123298997, 45001834, 725780666, 1116439865, 487907718, 1709516638]
    [1087289021, 822641532, 1194108131, 1587234898, 814288982, 530319989, 506194153, 2114845385, 1575732458, 516866529, 164572804, 1466485004, 976211625, 858977870, 85212607, 1648489295, 2037208683, 1472496521, 153896850, 1064529735, 2064146291, 1360704982, 565507493, 549822300]
    [718277924, 213481623, 39443274, 1665692201, 1135693082, 220873162, 1076403085, 788261504, 1042194937, 166625579, 2020619034, 1003492322, 783074048, 88807845, 406284005, 1655383518, 2009192357, 1407499641, 1079969507, 179100444, 1794309081, 825724552, 1300908585, 770385364]
    [1845917844, 479307325, 995636890, 1135502569, 594066776, 439849631, 266330108, 637105100, 1576459770, 971415559, 1149429298, 2122967380, 823711273, 986081240, 2109590365, 1883951599, 459051782, 1506225925, 2053848690, 684782301, 1036641894, 137004487, 556026539, 40763154]
    [1410028516, 815094038, 615223247, 986053391, 1421143348, 1276935327, 1464024472, 1163104879, 546654446, 255379676, 1997551950, 2113354580, 814658370, 189671709, 2107966731, 910084995, 1498001995, 1456924550, 1522090633, 2133971589, 1869562425, 527451152, 893975593, 900833694]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_17 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 17) (V2.Sound.IOP.Payment.emptyAt 17) = V2.Sound.IOP.Payment.emptyAt 18 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[17]?.getD []) (by rfl) emptyBlock_17 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[17]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[17]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_17.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[18]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_18 : List ℕ := [710056504, 1233460882, 981998175, 355644760, 451055928, 1227352776, 1858038790, 1579515092, 314168576, 1150830150, 83529804, 1916447672, 1052373533, 41271151, 1149022203, 1153113863, 1965535227, 688424405, 999796601, 960347500, 1464087377, 1805360169, 1679209719, 1697766165]
private theorem emptyBlock_18 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[18]?.getD [])) zeroAbs = emptyOut_18 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[18]?.getD [])) zeroAbs
    [1517880451, 1483711109, 1109435499, 45276335, 1804003048, 846996388, 1663664887, 1743366321, 883318788, 1714364769, 763079546, 1643293620, 1537950009, 1591983138, 822591946, 1366987501, 1870662370, 1297348629, 1329767196, 1172842460, 42194590, 1002701308, 131077812, 1047142919]
    [1744933796, 874850276, 90083223, 1862776595, 776436146, 1492832283, 1703085081, 674817054, 188943062, 1997363042, 2085673114, 773223171, 1243232167, 1192562882, 269745759, 1072069009, 1210179441, 219148841, 929288413, 802143047, 635266769, 1889476562, 896797264, 1294182163]
    [1442511216, 727019962, 1301685153, 1936210047, 812990415, 1503520337, 1788259106, 1068726481, 937762412, 377881483, 615505859, 1269683840, 2049553810, 974162849, 1712427704, 2133393988, 804204110, 335333594, 1717872059, 1228168963, 1641279343, 1739681823, 1936310475, 1399458421]
    [1646158929, 740502187, 1207398557, 1774500961, 332778708, 452293600, 1691238371, 1540616521, 539770574, 1152443128, 291242381, 480943628, 1577244082, 604181244, 2018631828, 170604668, 478623683, 1092371233, 1970143469, 992016070, 589649087, 1698621838, 1657217867, 2060692793]
    [891008007, 1277502915, 1800001682, 1049367106, 1163652416, 548237455, 450547653, 238238884, 962130517, 1101753804, 1325560737, 2110228162, 840893493, 311438247, 196803059, 1017011416, 1348314975, 299154731, 1443927339, 1153963059, 1600452184, 581987052, 238885063, 726979542]
    [1340041635, 1078350992, 1197348424, 1327686277, 1437803329, 1557433314, 2080072828, 121059190, 358850159, 1365073215, 1201439304, 273687486, 126761856, 1300483766, 1259309809, 921405506, 2027070305, 1994747933, 150006608, 2077188281, 705247060, 31868120, 1557882849, 882474804]
    [174889717, 1859145603, 236504601, 1727756631, 1777330550, 1650887649, 483638592, 1703373495, 1598575971, 1613049646, 578407644, 35496197, 486447, 170838224, 17593805, 802282243, 568237239, 1279389016, 402779082, 778940642, 19616897, 1496677317, 136518746, 490414415]
    [2117577572, 1113159276, 354640521, 1592141337, 268794690, 1146100018, 1076587541, 247877474, 2067566937, 816054281, 1812565919, 925841322, 254535670, 211427941, 1656875432, 1226523560, 752835391, 101839052, 1356433114, 620259761, 2044516255, 1762309621, 1253515767, 2105575052]
    [1220416875, 1369272610, 1186600185, 643828910, 1157544981, 721264396, 924697713, 1265996833, 1157232536, 351595173, 1006307439, 1229114261, 1852044985, 443976505, 1635078814, 1501987968, 1255832351, 1218318848, 1399139598, 199473157, 465398042, 1135850317, 1766056294, 1155431999]
    [755232290, 649219456, 1082395586, 749353406, 1215554102, 177915167, 209401452, 2139552245, 1172431532, 1980672361, 872603129, 1498751932, 1776363490, 729470982, 1527349141, 1184790962, 1471844085, 1900594669, 1454680943, 1862239672, 1060607592, 601795785, 325933354, 872297860]
    [1002630351, 1145388524, 2098158793, 8078413, 1216424794, 833595241, 1518865907, 181757944, 1861255142, 1439560432, 277281445, 753347752, 449200515, 173204598, 514422384, 2018472196, 1252907007, 1611397580, 1886618694, 359028118, 1183825435, 1388049199, 1432837982, 1539700278]
    [78872148, 1673792669, 1049396155, 665049384, 1803252357, 1364857943, 1861130221, 2134804158, 2093561201, 937499328, 2143737265, 3912459, 1468727964, 1860261873, 1038099254, 1412501591, 2062984094, 1990776328, 2081380934, 688035350, 1268795289, 179979810, 1811166773, 738905057]
    [1645771608, 913463869, 1553235019, 2080915294, 527945032, 407929190, 1943919900, 409865553, 1785105237, 299523011, 33663063, 1143549397, 186901598, 1993593479, 551613160, 1164957638, 273977189, 1342830939, 1659977449, 1648717388, 286193135, 862480528, 1550829992, 201208564]
    [335173636, 939131844, 1813735200, 718341303, 692556419, 1575225851, 150199833, 2056129253, 1291945927, 651520961, 775602954, 1842351619, 791594642, 771371977, 1675248323, 1695454261, 933600528, 1975828566, 967161201, 60778691, 1947752649, 549848611, 351351638, 1784709377]
    [452805519, 1950042377, 1880071963, 1622429715, 1713262511, 1491954900, 1812458702, 1642171657, 1307630140, 1657240196, 334520720, 1033667889, 1024618369, 1715142332, 146697949, 823060129, 341685119, 772173631, 2098997158, 1627874062, 57083706, 2043139374, 872222684, 490094806]
    [710056504, 1233460882, 981998175, 355644760, 451055928, 1227352776, 1858038790, 1579515092, 314168576, 1150830150, 83529804, 1916447672, 1052373533, 41271151, 1149022203, 1153113863, 1965535227, 688424405, 999796601, 960347500, 1464087377, 1805360169, 1679209719, 1697766165]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_18 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 18) (V2.Sound.IOP.Payment.emptyAt 18) = V2.Sound.IOP.Payment.emptyAt 19 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[18]?.getD []) (by rfl) emptyBlock_18 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[18]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[18]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_18.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[19]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake

private def emptyOut_19 : List ℕ := [678879819, 1864044442, 1272916149, 82329594, 1937208602, 659792025, 847224557, 781225763, 2138396702, 1826871295, 68269376, 1985430608, 1974853508, 166357037, 1540902264, 1817267205, 895982320, 1920257293, 2031218906, 1087801574, 608369587, 2053952534, 1329172787, 1483141495]
private theorem emptyBlock_19 : poseidonBlockNat (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[19]?.getD [])) zeroAbs = emptyOut_19 :=
  @poseidonBlockNat_steps2 (nodeInitList (V2.Sound.IOP.Payment.emptyRoots[19]?.getD [])) zeroAbs
    [1885080484, 674073761, 445831522, 348336926, 1301182314, 2107365503, 1309447772, 741524724, 1451286883, 174915478, 2056877886, 561732983, 136281229, 616748110, 1393196625, 1498819602, 1051596183, 1305861060, 842281343, 765911881, 817871818, 1733869778, 906755040, 1778311389]
    [2116899953, 98133127, 370899798, 2046670325, 1588796076, 1651905425, 1332455787, 1623393181, 1074373334, 398091933, 1425315193, 1224115547, 1161598041, 1374859679, 676913363, 921624604, 1593846740, 862750895, 990182134, 1292769845, 747613844, 259690457, 1634098061, 1814315433]
    [1761246219, 1700566386, 1200638590, 1800423763, 1872257452, 41829319, 743007745, 845043, 69943029, 378523635, 993853157, 410582919, 368322894, 271549040, 1547500845, 561697920, 4106283, 1591485421, 1658188091, 2076809567, 1573591379, 317975996, 1289880090, 1910751517]
    [981190419, 693752161, 238722986, 2096529007, 1576745839, 1443390791, 1025523642, 1700700804, 1708860654, 1680732324, 202006213, 22746797, 1297745665, 1270707889, 1444615445, 715174587, 1963000382, 259695105, 573783036, 2017037837, 1268280270, 468843008, 1614599689, 8043715]
    [666377996, 1148933009, 42466316, 1979538121, 1599356038, 1556775390, 1025759057, 1976344703, 1943983000, 1497727669, 1605389833, 1197637587, 216387304, 1576023993, 1119669060, 549876882, 616543896, 114173943, 1957044430, 1621408922, 309745160, 63919852, 968979455, 286598425]
    [1073582935, 248833651, 343645165, 1781893650, 1601659537, 1425729143, 435673951, 1424338847, 1078600117, 254150673, 1185951368, 267637846, 1428474093, 1705054837, 1602801760, 883370137, 690296148, 818891256, 1631551621, 39652719, 207519290, 918377048, 828864040, 1708826455]
    [18797047, 876723585, 1473210627, 1780604669, 645032771, 1193365635, 854227381, 1023098778, 125252947, 1093407706, 1734306768, 1524872779, 561335609, 2095579904, 1279071085, 1679673882, 1789632491, 1222117798, 326515404, 429745743, 104716572, 1672049708, 1220678892, 689170517]
    [1087952002, 672673441, 331654814, 1476793675, 1430600703, 1602189878, 1931404087, 323216176, 1489197868, 2006045065, 1133246894, 1512503852, 100800098, 1026992076, 2075506807, 67467596, 1899196502, 1447392350, 1907800275, 747679515, 1569618111, 486952785, 1908240480, 202433086]
    [812512286, 174707792, 1440796119, 1344840570, 856196459, 85469634, 1223929248, 455837305, 1390877828, 200062827, 497718512, 1389829633, 986028881, 1395296733, 795397857, 566352230, 1028060326, 2014333364, 1726705807, 111943502, 1922285476, 628640260, 1600208445, 1177491785]
    [11856754, 914314715, 285217142, 1456849625, 1275742265, 223179723, 441433290, 820764523, 427530368, 1030868211, 1092628105, 472560718, 768601251, 1910325183, 255521488, 1493789407, 1771548857, 1734006583, 119661339, 1449295355, 753848807, 402906752, 975401163, 618532407]
    [381940236, 1426479341, 1830987614, 733301769, 1800971940, 185947898, 642423795, 2025453504, 1203432294, 2084410262, 80647626, 1179187785, 397815102, 162963569, 1077149403, 1722406727, 938575766, 1091921988, 165865444, 1510717678, 2130002432, 48887914, 2113185559, 1924651908]
    [1238223175, 43036753, 1132895354, 221515468, 768579035, 2022319001, 616394866, 1207870927, 1069949318, 1364673541, 110104002, 927983602, 685861109, 1470486838, 1863174170, 852810601, 1004492036, 1977566003, 1785164974, 738122027, 60278625, 432386568, 1690946576, 779748681]
    [534623993, 2022546189, 776503457, 1204896621, 289037676, 2030149720, 129109811, 1114750551, 1824482255, 1089823685, 1696329707, 260217361, 306186778, 347781051, 1539538831, 723842888, 2075695989, 1535418764, 1727796477, 1536179638, 931273304, 383065422, 427219288, 185207539]
    [993348988, 21849424, 271793201, 1892175703, 2073112877, 556116580, 1289294921, 1789898125, 1008338438, 1872971359, 486299377, 557707678, 1282590658, 210659858, 658090601, 464347370, 1879013092, 1625373332, 1361198092, 1780253754, 1992846374, 1531101537, 1584181451, 1446241874]
    [842437442, 588431229, 1325720811, 2022926887, 1372650803, 1094488602, 1565135740, 412351487, 961397557, 1981942999, 615282597, 195140024, 1484832321, 1078568638, 1937124686, 1754874383, 1890386894, 2091819025, 442088442, 1211849876, 988180231, 1009598103, 1705900595, 901305480]
    [678879819, 1864044442, 1272916149, 82329594, 1937208602, 659792025, 847224557, 781225763, 2138396702, 1826871295, 68269376, 1985430608, 1974853508, 166357037, 1540902264, 1817267205, 895982320, 1920257293, 2031218906, 1087801574, 608369587, 2053952534, 1329172787, 1483141495]
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem emptyStep_19 : modelPoseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt 19) (V2.Sound.IOP.Payment.emptyAt 19) = V2.Sound.IOP.Payment.emptyAt 20 := by
  funext k
  have h := nodeCompress_of_blockNat (d := V2.Sound.IOP.Payment.emptyRoots[19]?.getD []) (by rfl) emptyBlock_19 k
  change modelPoseidon24Ops.nodeCompress (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[19]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) (fun i : Fin 10 => (((V2.Sound.IOP.Payment.emptyRoots[19]?.getD [])[i.val]?.getD 0 : ℕ) : M24)) k = _
  rw [h]
  have htake : emptyOut_19.getD k.val 0 = (V2.Sound.IOP.Payment.emptyRoots[20]?.getD [])[k.val]?.getD 0 := by
    fin_cases k <;> rfl
  exact congrArg Nat.cast htake


theorem emptyNode9_eq_emptyAt :
    ∀ (j : ℕ), j ≤ 20 → emptyNode9 j = Payment.emptyAt j := by
  intro j hj
  unfold emptyNode9
  rw [nodeCompress9_eq_model]
  induction j with
  | zero =>
    funext k
    unfold Payment.emptyAt Payment.emptyRoots emptyNode zeroDigest24
    fin_cases k <;> rfl
  | succ j ih =>
    have hPrev := ih (by omega)
    have hStep : modelPoseidon24Ops.nodeCompress (Payment.emptyAt j) (Payment.emptyAt j) =
        Payment.emptyAt (j + 1) := by
      have hj20 : j < 20 := by omega
      interval_cases j
      · exact emptyStep_0
      · exact emptyStep_1
      · exact emptyStep_2
      · exact emptyStep_3
      · exact emptyStep_4
      · exact emptyStep_5
      · exact emptyStep_6
      · exact emptyStep_7
      · exact emptyStep_8
      · exact emptyStep_9
      · exact emptyStep_10
      · exact emptyStep_11
      · exact emptyStep_12
      · exact emptyStep_13
      · exact emptyStep_14
      · exact emptyStep_15
      · exact emptyStep_16
      · exact emptyStep_17
      · exact emptyStep_18
      · exact emptyStep_19
    change modelPoseidon24Ops.nodeCompress _ _ = _
    rw [hPrev, hStep]

theorem emptyRoots_eq_21 :
    ∀ l : Fin 21, ∀ k : Fin 10,
      ((Path.empty l.val).val[k.val]?.getD 0#u32).val =
        (Payment.emptyRoots[l.val]?.getD [])[k.val]?.getD 0 := by
  with_unfolding_all decide

theorem digest24_row9 (d : Digest24) : digest24OfArray (Builder.row d) = d :=
  funext fun k => V2.ClientProof.Round.digest24_row d k

theorem digestCanonical_row (d : Digest24) : DigestCanonical (Builder.row d) := by
  intro i
  simp only [Builder.row, Builder.valArr, List.getElem_ofFn, Builder.word, UScalar.ofNatCore_val_eq]
  change (d i).val < V2.Sound.p
  exact ZMod.val_lt (d i : M)

theorem digestCanonical_empty (j : ℕ) (hj : j ≤ 20) : DigestCanonical (Path.empty j) := by
  intro k
  have hlt : k.val < (Path.empty j).val.length := by rw [(Path.empty j).property]; exact k.isLt
  have heq := emptyRoots_eq_21 ⟨j, by omega⟩ k
  rw [List.getElem?_eq_getElem hlt, Option.getD_some] at heq
  rw [heq]
  have hfin : ∀ (a : Fin 21) (b : Fin 10), (Payment.emptyRoots[a.val]?.getD [])[b.val]?.getD 0 < P24 := by
    unfold Payment.emptyRoots P24; decide
  exact hfin ⟨j, by omega⟩ k

theorem row_emptyAt_eq_pathEmpty (j : ℕ) (hj : j ≤ 20) :
    Builder.row (Payment.emptyAt j) = Path.empty j := by
  apply sameWords (digestCanonical_row _) (digestCanonical_empty j hj)
  funext k
  rw [V2.ClientProof.Round.digest24_row]
  have hlt : k.val < (Path.empty j).val.length := by rw [(Path.empty j).property]; exact k.isLt
  unfold digest24OfArray Payment.emptyAt
  have heq := emptyRoots_eq_21 ⟨j, by omega⟩ k
  rw [List.getElem?_eq_getElem hlt, Option.getD_some] at heq
  rw [heq]
  rfl

theorem row_emptyNode9_eq_pathEmpty (j : ℕ) (hj : j ≤ 20) :
    Builder.row (emptyNode9 j) = Path.empty j := by
  rw [emptyNode9_eq_emptyAt j hj]
  exact row_emptyAt_eq_pathEmpty j hj

/-! ## 3. Exact Poseidon2 Primitive Bridges (`Types9` ↔ `ClientProof` / `Perm`) -/

private theorem row_getElem_val (d : Digest24) (k : ℕ) (hk : k < 10) :
    ((Builder.row d).val[k]'(by rw [row_len10 d]; exact hk)).val = (d ⟨k, hk⟩).val := by
  simp only [Builder.row, Builder.valArr, List.getElem_ofFn, Builder.word, UScalar.ofNatCore_val_eq]
  rfl

private theorem wordAt_row_cast (d : Digest24) (i : ℕ) (hi : i < 10) :
    wordAt (Builder.row d).val i = d ⟨i, hi⟩ :=
  V2.ClientProof.Round.wordAt_row d ⟨i, hi⟩

private theorem wordAt_append_left_row (a : Digest24) (ys : List U32) (i : ℕ) (hi : i < 10) :
    wordAt ((Builder.row a).val ++ ys) i = a ⟨i, hi⟩ := by
  unfold wordAt
  rw [List.getElem?_append_left (by rw [row_len10 a]; exact hi)]
  exact wordAt_row_cast a i hi

private theorem wordAt_append_right_row (a : Digest24) (ys : List U32) (i : ℕ) (hi : 10 ≤ i) :
    wordAt ((Builder.row a).val ++ ys) i = wordAt ys (i - 10) := by
  unfold wordAt
  rw [List.getElem?_append_right (by rw [row_len10 a]; exact hi), row_len10 a]

private theorem wordAt_row_none (a : Digest24) (i : ℕ) (hi : 10 ≤ i) :
    wordAt (Builder.row a).val i = 0 := by
  unfold wordAt
  rw [List.getElem?_eq_none (by rw [row_len10 a]; exact hi)]
  rfl

theorem authDigest9_eq_sponge (sk : Digest24) :
    digestOfState24 (sponge 0x41530009 (Builder.row sk).val) = authDigest9 sk := by
  funext k
  have hlen : (Builder.row sk).val.length = 10 := row_len10 sk
  unfold authDigest9 blockOut9 digestOfState24 sponge
  rw [hlen, ite_eq_left (by decide), show min 14 10 = 10 from rfl]
  have h := congrFun (blockState9_eq_permute24
    (fun i => if i = 14 then authDomain9 else if i = 15 then (10 : M) else 0)
    (absorb10_9 sk)) ⟨k.val, by omega⟩
  dsimp only at h
  rw [h]
  apply congrFun (congrArg permute24 _) ⟨k.val, by omega⟩
  funext i
  unfold absorb V2.ClientProof.initial absorb10_9
  fin_cases i <;>
    simp only [Fin.mk_val, Fin.isValue, Nat.zero_add,
      Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte,
      wordAt_row_cast, wordAt_row_none, authDomain9] <;>
    (first | rfl | exact zero_add _ | exact add_zero _ | exact (zero_add _).symm | exact (add_zero _).symm)

theorem splitOwner9_eq_ownerInitNK (ak nk : Digest24) :
    digestOfState24 (permute24 (ownerInitNK (Builder.row ak) (Builder.row nk))) = splitOwner9 ak nk := by
  funext k
  unfold splitOwner9 blockOut9 digestOfState24
  have h := congrFun (blockState9_eq_permute24
    (fun i => if hi : 10 ≤ i ∧ i < 20 then ak ⟨i - 10, by omega⟩ else if i = 23 then ownerTweak9 else 0)
    (absorb10_9 nk)) ⟨k.val, by omega⟩
  dsimp only at h
  rw [h]
  apply congrFun (congrArg permute24 _) ⟨k.val, by omega⟩
  funext i
  unfold ownerInitNK absorb10_9
  fin_cases i <;>
    simp only [Fin.mk_val, Fin.isValue, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceEqDiff,
      and_true, and_false, false_and, ↓reduceIte, ↓reduceDIte,
      row_getElem_val, ZMod.natCast_zmod_val, ownerTweak9] <;>
    (first | rfl | exact zero_add _ | exact add_zero _ | exact (zero_add _).symm | exact (add_zero _).symm)

theorem nullifierFinalState9_eq_nf (nk salt : Digest24) :
    (fun i : Fin 24 => nullifierFinalState9 nk salt i.val) = nf (Builder.row nk) (Builder.row salt) := by
  have hlen : ((Builder.row nk).val ++ (Builder.row salt).val).length = 20 := by
    rw [List.length_append, row_len10 nk, row_len10 salt]
  unfold nullifierFinalState9 nf sponge
  rw [hlen, ite_eq_right (by decide), show min 14 20 = 14 from rfl, show 20 - 14 = 6 from rfl]
  rw [blockState9_eq_permute24]
  apply congrArg permute24
  have hmid : (fun i : Fin 24 => blockState9
      (fun i => if i = 14 then domainNullifier9 else if i = 15 then (20 : M) else 0)
      (fun i => if hi : i < 10 then (nk ⟨i, hi⟩ : M) else if hi2 : i < 14 then (salt ⟨i - 10, by omega⟩ : M) else 0)
      11 i.val) =
      permute24 (absorb (V2.ClientProof.initial 0x41530002 20) ((Builder.row nk).val ++ (Builder.row salt).val) 0 14) := by
    rw [blockState9_eq_permute24]
    apply congrArg permute24
    funext i
    unfold absorb V2.ClientProof.initial
    fin_cases i <;>
      simp only [Fin.mk_val, Fin.isValue, Nat.zero_add, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub,
        Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte,
        wordAt_append_left_row, wordAt_append_right_row, wordAt_row_cast, domainNullifier9] <;>
      (first | rfl | exact zero_add _ | exact add_zero _ | exact (zero_add _).symm | exact (add_zero _).symm)
  let sA : State24 := fun i => blockState9
      (fun i => if i = 14 then domainNullifier9 else if i = 15 then (20 : M) else 0)
      (fun i => if hi : i < 10 then (nk ⟨i, hi⟩ : M) else if hi2 : i < 14 then (salt ⟨i - 10, by omega⟩ : M) else 0)
      11 i.val
  let sB : State24 := permute24 (absorb (V2.ClientProof.initial 0x41530002 20) ((Builder.row nk).val ++ (Builder.row salt).val) 0 14)
  change (fun i : Fin 24 => if i.val < 14 then sA i + (if hi : i.val < 6 then salt ⟨i.val + 4, by omega⟩ else 0) else sA i) =
    absorb sB ((Builder.row nk).val ++ (Builder.row salt).val) 14 6
  rw [show sA = sB from hmid]
  generalize sB = s
  funext i
  unfold absorb
  fin_cases i <;>
    simp only [Fin.mk_val, Fin.isValue, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub,
      ↓reduceIte, ↓reduceDIte,
      wordAt_append_right_row, wordAt_row_cast] <;>
    (first | rfl | exact add_zero _ | exact (add_zero _).symm)

theorem nullifierNK9_eq_nf (nk salt : Digest24) :
    digestOfState24 (nf (Builder.row nk) (Builder.row salt)) = nullifierNK9 nk salt := by
  funext k
  unfold digestOfState24 nullifierNK9
  exact (congrFun (nullifierFinalState9_eq_nf nk salt) ⟨k.val, by omega⟩).symm

theorem d1NK9_eq_squeeze (isRec : Bool) (nk salt : Digest24) :
    squeeze (nf (Builder.row nk) (Builder.row salt))
      (if isRec then AspisV2Client.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT.val
       else AspisV2Client.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT.val) =
      d1NK9 isRec nk salt := by
  funext k
  unfold squeeze V2.ClientProof.packed d1NK9
  let idx : Fin 24 := ⟨if k.val < 4 then k.val + 10 else k.val - 4, by split <;> omega⟩
  have h := congrFun (blockState9_eq_permute24 (nullifierFinalState9 nk salt)
    (fun i => if i = 0 then (if isRec then domainRecipientSalt9 else domainChangeSalt9) else 0)) idx
  change permute24 _ idx = blockState9 (nullifierFinalState9 nk salt) _ 11 idx.val
  rw [h]
  apply congrFun (congrArg permute24 _) idx
  let sA : State24 := fun i => nullifierFinalState9 nk salt i.val
  let sB : State24 := nf (Builder.row nk) (Builder.row salt)
  let dM : M24 := if isRec then domainRecipientSalt9 else domainChangeSalt9
  have hdom : (if isRec then (AspisV2Client.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT.val : M24)
      else (AspisV2Client.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT.val : M24)) = dM := by
    cases isRec
    · simp only [Bool.false_eq_true, ↓reduceIte, dM, domainChangeSalt9,
        AspisV2Client.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT, UScalar.ofNatCore_val_eq]; rfl
    · simp only [↓reduceIte, dM, domainRecipientSalt9,
        AspisV2Client.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT, UScalar.ofNatCore_val_eq]; rfl
  change bump sB 0 _ = fun i : Fin 24 =>
    if i.val < 14 then sA i + (if i.val = 0 then dM else (0 : M24)) else sA i
  rw [show sA = sB from nullifierFinalState9_eq_nf nk salt]
  generalize sB = s
  funext i
  unfold bump
  fin_cases i <;>
    simp only [Fin.mk_val, Fin.isValue, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte] <;>
    (first | rfl | exact (add_zero _).symm | exact congrArg (s ⟨0, by decide⟩ + ·) hdom)

theorem noteCommit9_eq_note (owner salt : Digest24) (val : ℕ) (hval : val < 2 ^ 30) (asset : M) :
    V2.ClientProof.Construction.note (Builder.row owner) (Builder.row salt)
      (U32.ofNat val (by scalar_tac)) (Builder.word asset) =
      noteCommit9 owner val asset salt := by
  let v32 : U32 := U32.ofNat val (by scalar_tac)
  let a32 : U32 := Builder.word asset
  let xs : List U32 := (Builder.row owner).val ++ ((Builder.row salt).val ++ [v32, a32])
  have hxsEq : (Builder.row owner).val ++ (Builder.row salt).val ++ [v32, a32] = xs :=
    List.append_assoc _ _ _
  have hlen : xs.length = 22 := by
    simp [xs, row_len10 owner, row_len10 salt]
  funext k
  unfold V2.ClientProof.Construction.note noteCommit9 blockOut9 digestOfState24
  rw [hxsEq]
  unfold sponge
  rw [hlen, ite_eq_right (by decide), show min 14 22 = 14 from rfl, show 22 - 14 = 8 from rfl]
  have h := congrFun (blockState9_eq_permute24
    (fun i => blockState9 (fun i => if i = 14 then domainNoteCommit9 else if i = 15 then (22 : M) else 0)
      (fun i => if hi : i < 10 then (owner ⟨i, hi⟩ : M) else if hi2 : i < 14 then (salt ⟨i - 10, by omega⟩ : M) else 0) 11 i)
    (fun i => if hi : i < 6 then (salt ⟨i + 4, by omega⟩ : M) else if i = 6 then (val : M) else if i = 7 then asset else 0))
    ⟨k.val, by omega⟩
  change permute24 _ ⟨k.val, by omega⟩ = blockState9 _ _ 11 k.val
  rw [h]
  apply congrFun (congrArg permute24 _) ⟨k.val, by omega⟩
  have hmid : (fun i : Fin 24 => blockState9
      (fun i => if i = 14 then domainNoteCommit9 else if i = 15 then (22 : M) else 0)
      (fun i => if hi : i < 10 then (owner ⟨i, hi⟩ : M) else if hi2 : i < 14 then (salt ⟨i - 10, by omega⟩ : M) else 0)
      11 i.val) =
      permute24 (absorb (V2.ClientProof.initial 0x41530003 22) xs 0 14) := by
    rw [blockState9_eq_permute24]
    apply congrArg permute24
    funext i
    unfold absorb V2.ClientProof.initial
    fin_cases i <;>
      simp only [Fin.mk_val, Fin.isValue, Nat.zero_add, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub,
        Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, xs,
        wordAt_append_left_row, wordAt_append_right_row, domainNoteCommit9] <;>
      (first | rfl | exact zero_add _ | exact add_zero _ | exact (zero_add _).symm | exact (add_zero _).symm)
  let sA : State24 := fun i => blockState9
      (fun i => if i = 14 then domainNoteCommit9 else if i = 15 then (22 : M) else 0)
      (fun i => if hi : i < 10 then (owner ⟨i, hi⟩ : M) else if hi2 : i < 14 then (salt ⟨i - 10, by omega⟩ : M) else 0)
      11 i.val
  let sB : State24 := permute24 (absorb (V2.ClientProof.initial 0x41530003 22) xs 0 14)
  change absorb sB xs 14 8 = fun i : Fin 24 =>
    if i.val < 14 then sA i + (if hi : i.val < 6 then salt ⟨i.val + 4, by omega⟩ else if i.val = 6 then (val : M) else if i.val = 7 then asset else 0) else sA i
  rw [show sA = sB from hmid]
  generalize sB = s
  have hv32 : wordAt [v32, a32] 0 = (val : M24) := by
    change (v32.val : M24) = (val : M24); simp [v32]
  have ha32 : wordAt [v32, a32] 1 = (asset : M24) := by
    change (a32.val : M24) = (asset : M24)
    have hvalA : a32.val = asset.val := by simp [a32, Builder.word]
    rw [hvalA]
    exact ZMod.natCast_zmod_val (asset : M24)
  funext i
  unfold absorb
  fin_cases i <;>
    simp only [Fin.mk_val, Fin.isValue, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub,
      Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte, xs,
      wordAt_append_left_row, wordAt_append_right_row, hv32, ha32] <;>
    (first | rfl | exact add_zero _ | exact (add_zero _).symm)

theorem parent_row_eq (l r : Digest24) :
    Path.parent (Builder.row l) (Builder.row r) = Builder.row (nodeCompress9 l r) := by
  obtain ⟨_, hcan, heq⟩ := (V2.ClientProof.node (Builder.row l) (Builder.row r)).choose_spec
  apply sameWords hcan (digestCanonical_row _)
  rw [heq, digest24_row9, digest24_row9, digest24_row9, nodeCompress9_eq_perm]

theorem pairModel_row_eq (l r : Digest24) (b : Bool) :
    Path.pairModel (Builder.row l) (Builder.row r) b = pairHash9 b l r := by
  funext k
  unfold Path.pairModel pairHash9 blockOut9 digestOfState24
  have h := congrFun (blockState9_eq_permute24
    (fun i => if hi : 10 ≤ i ∧ i < 20 then (r ⟨i - 10, by omega⟩ : M)
      else if i = 22 then (if b then 1 else 0) else if i = 23 then pairTweak9 else 0)
    (absorb10_9 l)) ⟨k.val, by omega⟩
  change permute24 _ ⟨k.val, by omega⟩ = blockState9 _ _ 11 k.val
  rw [h]
  apply congrFun (congrArg permute24 _) ⟨k.val, by omega⟩
  let tail : List U32 := [0#u32, 0#u32, if b then 1#u32 else 0#u32, 1095962630#u32]
  have ht0 : wordAt tail 0 = 0 := rfl
  have ht1 : wordAt tail 1 = 0 := rfl
  have ht2 : wordAt tail 2 = (if b then 1 else 0) := by cases b <;> rfl
  have ht3 : wordAt tail 3 = pairTweak9 := rfl
  funext i
  unfold Path.pairInput absorb10_9
  rw [List.append_assoc]
  change wordAt ((Builder.row l).val ++ ((Builder.row r).val ++ tail)) i.val = _
  fin_cases i <;>
    simp only [Fin.mk_val, Fin.isValue, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceEqDiff,
      and_true, and_false, false_and, ↓reduceIte, ↓reduceDIte,
      wordAt_append_left_row, wordAt_append_right_row, ht0, ht1, ht2, ht3] <;>
    (first | rfl | exact zero_add _ | exact add_zero _ | exact (zero_add _).symm | exact (add_zero _).symm)

theorem pair_leaf_compress_row_eq (l r : Digest24) (b : Bool) :
    AspisV2Client.aspis_statement.poseidon24.pair_leaf_compress_24 (Builder.row l) (Builder.row r) b =
      .ok (Builder.row (pairHash9 b l r)) := by
  obtain ⟨d, hok, hcan, heq⟩ := Path.pairHash (Builder.row l) (Builder.row r) b
  have hd : d = Builder.row (pairHash9 b l r) := by
    apply sameWords hcan (digestCanonical_row _)
    rw [heq, pairModel_row_eq, digest24_row9]
  rw [hd] at hok
  exact hok

theorem leaf_row_eq (l r : Digest24) (b : Bool) :
    Path.leaf ⟨Builder.row l, if b then 1#u32 else 0#u32, Builder.row r, 0#u32⟩ =
      Builder.row (pairHash9 b l r) := by
  obtain ⟨_, hcan, heq⟩ := (Path.leafHash ⟨Builder.row l, if b then 1#u32 else 0#u32, Builder.row r, 0#u32⟩).choose_spec
  apply sameWords hcan (digestCanonical_row _)
  rw [heq, digest24_row9]
  have hb : decide ((if b then (1#u32) else 0#u32) ≠ 0#u32) = b := by cases b <;> decide
  dsimp only
  rw [hb]
  exact pairModel_row_eq l r b

#print axioms blockState9_eq_permute24
#print axioms emptyNode9_eq_emptyAt
#print axioms authDigest9_eq_sponge
#print axioms splitOwner9_eq_ownerInitNK
#print axioms nullifierNK9_eq_nf
#print axioms d1NK9_eq_squeeze
#print axioms noteCommit9_eq_note
#print axioms parent_row_eq
#print axioms leaf_row_eq

end V2.Complete9
