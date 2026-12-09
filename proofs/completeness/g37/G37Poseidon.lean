import PlatformWord
import CompilerRowPoseidonAlg2_25
import CompilerRowPoseidonStmtEmpty29
import R0P.Semantics
import R1AppendNode

/-! G37 Part 1: Poseidon2 permutation, Merkle compression, and empty-root table refinement
from the emitted `ProverAspis` statement layer (`permModel29` / `permute_untraced_val29` /
`compress_ok29` / `tree_parent_ok29` / `I3.publicEmptyTable`) to `R0P` (`poseidonPermutation`,
`nodeCompress`, `AppendNode.frozenEmpty`) over `M31Exact`.
32-bit unconditional (discharges `I1.PlatformWord64` with `platformWord_holds`). -/

set_option autoImplicit false
noncomputable section

namespace AspisRefine.G37
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R15.ExactTowerBase
open R0P

/-- Canonical M31 abstraction for `ProverAspis.aspis_core.field.M31` (`U32`). -/
def absM31PA (x : aspis_core.field.M31) : M31Exact := (x.val : M31Exact)

/-- 8-limb digest abstraction for `ProverAspis`. -/
def absDigestPA (d : Array aspis_core.field.M31 8#usize) : R0P.Digest M31Exact :=
  fun i => absM31PA (d[i.val]!)

theorem charP25_M31Exact : I3.CharP25 M31Exact := by
  unfold I3.CharP25
  exact ZMod.natCast_self 2147483647

theorem poseidonMat4_eq_externalMatrixRow (v : Fin 4 → M31Exact) (k : Fin 4) :
    poseidonMat4 v k = I3.externalMatrixRow k.val (v 0) (v 1) (v 2) (v 3) := by
  fin_cases k <;>
    simp [poseidonMat4, I3.externalMatrixRow] <;> ring

theorem poseidonExternal_eq_r0p (p : Nat → M31Exact) (j : Fin 16) :
    I3.poseidonExternal p j.val = R0P.poseidonExternalLinear (fun i => p i.val) j := by
  unfold I3.poseidonExternal I3.poseidonMix R0P.poseidonExternalLinear
  have hj := j.isLt
  have hmg : ∀ m < 16, I3.matrixGroups p 4 m =
      poseidonMat4 (fun lane : Fin 4 => p (4 * (m / 4) + lane.val)) ⟨m % 4, Nat.mod_lt _ (by omega)⟩ := by
    intro m hm
    rw [I3.mg_touched25 p 4 m (by omega)]
    exact (poseidonMat4_eq_externalMatrixRow (fun lane : Fin 4 => p (4 * (m / 4) + lane.val))
      ⟨m % 4, Nat.mod_lt _ (by omega)⟩).symm
  rw [hmg j.val hj, hmg (j.val % 4) (by omega), hmg (4 + j.val % 4) (by omega),
    hmg (8 + j.val % 4) (by omega), hmg (12 + j.val % 4) (by omega)]
  have h0 : (j.val % 4) / 4 = 0 := by omega
  have h1 : (4 + j.val % 4) / 4 = 1 := by omega
  have h2 : (8 + j.val % 4) / 4 = 2 := by omega
  have h3 : (12 + j.val % 4) / 4 = 3 := by omega
  have hm0 : (j.val % 4) % 4 = j.val % 4 := by omega
  have hm1 : (4 + j.val % 4) % 4 = j.val % 4 := by omega
  have hm2 : (8 + j.val % 4) % 4 = j.val % 4 := by omega
  have hm3 : (12 + j.val % 4) % 4 = j.val % 4 := by omega
  have hf3 : (3 : Fin 4).val = 3 := rfl
  simp only [h0, h1, h2, h3, hm0, hm1, hm2, hm3, Fin.val_zero, Fin.val_one, Fin.val_two, hf3]
  ring_nf

theorem internalShifts_eq_r0p (k : Fin 15) :
    (aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[k.val]!).val =
      R0P.poseidonInternalShifts k := by
  fin_cases k <;>
    simp [aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS,
      R0P.poseidonInternalShifts, Array.getElem!_Nat_eq]

theorem copyInternalShifts_eq_stmt (k : Nat) (hk : k < 15) :
    (aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[k]!).val =
      (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val := by
  have hfin : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS,
      aspis_r0_poseidon_copy.INTERNAL_SHIFTS, Array.getElem!_Nat_eq]

theorem internalLinear_eq_r0p (p : Nat → M31Exact) (j : Fin 16) :
    I3.internalLinear p j.val = R0P.poseidonInternalLinear (fun i => p i.val) j := by
  unfold I3.internalLinear I3.internalTail R0P.poseidonInternalLinear
  have hsum : (List.ofFn (fun i : Fin 15 => p (i.succ.val))).foldl (· + ·) 0 =
      ∑ k ∈ Finset.range 15, p (k + 1) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.val_succ, Fin.val_zero]
  rw [hsum]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [hj0, ↓reduceDIte, ↓reduceIte]
    have hsh := internalShifts_eq_r0p ⟨j.val - 1, by omega⟩
    rw [hsh]
    have h1 : (1 <<< R0P.poseidonInternalShifts ⟨j.val - 1, by omega⟩ : Nat) =
        2 ^ R0P.poseidonInternalShifts ⟨j.val - 1, by omega⟩ := by
      simp [Nat.shiftLeft_eq]
    rw [h1]
    simp only [Fin.val_zero]
    ring

theorem extInit_const_eq (r : Fin 4) (j : Fin 16) :
    ((I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[r.val]!) j.val : Nat) : M31Exact) =
      R0P.poseidonExternalInitial r j := by
  fin_cases r <;> fin_cases j <;>
    simp [I2.st25, aspis_r0_poseidon_copy.EXTERNAL_INITIAL, R0P.poseidonExternalInitial,
      Array.getElem!_Nat_eq]

theorem int_const_eq (r : Fin 14) :
    (((aspis_r0_poseidon_copy.INTERNAL[r.val]!).val : Nat) : M31Exact) =
      R0P.poseidonInternalConstants r := by
  fin_cases r <;>
    simp [aspis_r0_poseidon_copy.INTERNAL, R0P.poseidonInternalConstants, Array.getElem!_Nat_eq]

theorem extFinal_const_eq (r : Fin 4) (j : Fin 16) :
    ((I2.st25 (aspis_r0_poseidon_copy.EXTERNAL_FINAL[r.val]!) j.val : Nat) : M31Exact) =
      R0P.poseidonExternalFinal r j := by
  fin_cases r <;> fin_cases j <;>
    simp [I2.st25, aspis_r0_poseidon_copy.EXTERNAL_FINAL, R0P.poseidonExternalFinal,
      Array.getElem!_Nat_eq]

theorem fullRound25_cast_eq (s c : Nat → Nat) (j : Fin 16) :
    ((I2.fullRound25 s c j.val : Nat) : M31Exact) =
      R0P.poseidonFullRound (fun i => (s i.val : M31Exact)) (fun i => (c i.val : M31Exact)) j := by
  unfold I2.fullRound25
  rw [I3.extLin_cast25 charP25_M31Exact _ j.val j.isLt, poseidonExternal_eq_r0p]
  unfold R0P.poseidonFullRound
  congr 1
  funext i
  unfold I2.sboxIn25 I2.pM25
  rw [I3.pow5_cast25 charP25_M31Exact, I3.natcast_mod25 charP25_M31Exact, Nat.cast_add,
    R0P.poseidon_pow5_eq]

theorem intRound25_cast_eq (s : Nat → Nat) (c0 : Nat) (j : Fin 16) :
    ((I2.intRound25 s c0 (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) j.val : Nat) : M31Exact) =
      R0P.poseidonInternalRound (fun i => (s i.val : M31Exact)) (c0 : M31Exact) j := by
  unfold I2.intRound25
  have ht0 : (if (0 : Nat) = 0 then I2.pow5Nat25 ((s 0 + c0) % I2.pM25) else s 0) < 2147483647 := by
    simp only [↓reduceIte]
    exact I2.pow5Nat_lt25 _
  rw [I3.intLin_cast25 charP25_M31Exact _ _ j.val j.isLt ht0 copyInternalShifts_eq_stmt,
    internalLinear_eq_r0p]
  unfold R0P.poseidonInternalRound
  congr 1
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [Fin.val_zero, ↓reduceIte]
    unfold I2.pM25
    rw [I3.pow5_cast25 charP25_M31Exact, I3.natcast_mod25 charP25_M31Exact, Nat.cast_add,
      R0P.poseidon_pow5_eq]
  · have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [hi, hiv, ↓reduceIte]

private theorem iterR29_extInit_step (s : Nat → Nat) (k : Nat) (hk : k < 4) :
    (fun j : Fin 16 => ((I2.iterR29 s 0 (k + 1) j.val : Nat) : M31Exact)) =
      R0P.poseidonFullRound
        (fun j : Fin 16 => ((I2.iterR29 s 0 k j.val : Nat) : M31Exact))
        (R0P.poseidonExternalInitial ⟨k, hk⟩) := by
  funext j
  rw [I2.iterR_succ29 _ 0 k j.val j.isLt]
  unfold I2.applyRound25
  simp only [Nat.zero_add, hk, ↓reduceIte]
  rw [fullRound25_cast_eq]
  congr 1
  funext i
  exact extInit_const_eq ⟨k, hk⟩ i

private theorem iterR29_int_step (s : Nat → Nat) (k : Nat) (hk : k < 14) :
    (fun j : Fin 16 => ((I2.iterR29 s 4 (k + 1) j.val : Nat) : M31Exact)) =
      R0P.poseidonInternalRound
        (fun j : Fin 16 => ((I2.iterR29 s 4 k j.val : Nat) : M31Exact))
        (R0P.poseidonInternalConstants ⟨k, hk⟩) := by
  funext j
  rw [I2.iterR_succ29 _ 4 k j.val j.isLt]
  unfold I2.applyRound25
  have h1 : ¬ (4 + k < 4) := by omega
  have h2 : 4 + k < 18 := by omega
  have h3 : 4 + k - 4 = k := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  rw [intRound25_cast_eq, int_const_eq ⟨k, hk⟩]

private theorem iterR29_extFinal_step (s : Nat → Nat) (k : Nat) (hk : k < 4) :
    (fun j : Fin 16 => ((I2.iterR29 s 18 (k + 1) j.val : Nat) : M31Exact)) =
      R0P.poseidonFullRound
        (fun j : Fin 16 => ((I2.iterR29 s 18 k j.val : Nat) : M31Exact))
        (R0P.poseidonExternalFinal ⟨k, hk⟩) := by
  funext j
  rw [I2.iterR_succ29 _ 18 k j.val j.isLt]
  unfold I2.applyRound25
  have h1 : ¬ (18 + k < 4) := by omega
  have h2 : ¬ (18 + k < 18) := by omega
  have h3 : 18 + k - 18 = k := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  rw [fullRound25_cast_eq]
  congr 1
  funext i
  exact extFinal_const_eq ⟨k, hk⟩ i

/-- Core Poseidon2 permutation bridge: `I2.permModel29` cast to `M31Exact` equals
`R0P.poseidonPermutation`. -/
theorem permModel29_cast_eq (s : Nat → Nat) (j : Fin 16) :
    ((I2.permModel29 s j.val : Nat) : M31Exact) =
      R0P.poseidonPermutation (fun i => (s i.val : M31Exact)) j := by
  unfold I2.permModel29 R0P.poseidonPermutation
  have h0 : (fun i : Fin 16 => ((I2.extLin25 s i.val : Nat) : M31Exact)) =
      R0P.poseidonExternalLinear (fun i => (s i.val : M31Exact)) := by
    funext i
    rw [I3.extLin_cast25 charP25_M31Exact s i.val i.isLt, poseidonExternal_eq_r0p]
  have hInit : ∀ (t : Nat → Nat),
      (fun i : Fin 16 => ((I2.iterR29 t 0 4 i.val : Nat) : M31Exact)) =
        (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalInitial (K := M31Exact) r)).foldl
          R0P.poseidonFullRound (fun i => (t i.val : M31Exact)) := by
    intro t
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
    rw [iterR29_extInit_step t 3 (by omega), iterR29_extInit_step t 2 (by omega),
      iterR29_extInit_step t 1 (by omega), iterR29_extInit_step t 0 (by omega)]
    rfl
  have hInt : ∀ (t : Nat → Nat),
      (fun i : Fin 16 => ((I2.iterR29 t 4 14 i.val : Nat) : M31Exact)) =
        (List.ofFn (fun r : Fin 14 => R0P.poseidonInternalConstants (K := M31Exact) r)).foldl
          R0P.poseidonInternalRound (fun i => (t i.val : M31Exact)) := by
    intro t
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
    rw [iterR29_int_step t 13 (by omega), iterR29_int_step t 12 (by omega),
      iterR29_int_step t 11 (by omega), iterR29_int_step t 10 (by omega),
      iterR29_int_step t 9 (by omega), iterR29_int_step t 8 (by omega),
      iterR29_int_step t 7 (by omega), iterR29_int_step t 6 (by omega),
      iterR29_int_step t 5 (by omega), iterR29_int_step t 4 (by omega),
      iterR29_int_step t 3 (by omega), iterR29_int_step t 2 (by omega),
      iterR29_int_step t 1 (by omega), iterR29_int_step t 0 (by omega)]
    rfl
  have hFin : ∀ (t : Nat → Nat),
      (fun i : Fin 16 => ((I2.iterR29 t 18 4 i.val : Nat) : M31Exact)) =
        (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalFinal (K := M31Exact) r)).foldl
          R0P.poseidonFullRound (fun i => (t i.val : M31Exact)) := by
    intro t
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
    rw [iterR29_extFinal_step t 3 (by omega), iterR29_extFinal_step t 2 (by omega),
      iterR29_extFinal_step t 1 (by omega), iterR29_extFinal_step t 0 (by omega)]
    rfl
  have hAll :
      (fun i : Fin 16 =>
        ((I2.iterR29 (I2.iterR29 (I2.iterR29 (I2.extLin25 s) 0 4) 4 14) 18 4 i.val : Nat) : M31Exact)) =
      (List.ofFn (fun round : Fin 4 => R0P.poseidonExternalFinal (K := M31Exact) round)).foldl
        R0P.poseidonFullRound
        ((List.ofFn (fun round : Fin 14 => R0P.poseidonInternalConstants (K := M31Exact) round)).foldl
          R0P.poseidonInternalRound
          ((List.ofFn (fun round : Fin 4 => R0P.poseidonExternalInitial (K := M31Exact) round)).foldl
            R0P.poseidonFullRound (R0P.poseidonExternalLinear (fun i => (s i.val : M31Exact))))) := by
    rw [hFin, hInt, hInit, h0]
  exact congrFun hAll j

/-- 32-bit unconditional emitted `permute_optimized_untraced` refinement to `R0P.poseidonPermutation`. -/
theorem permute_untraced_eq_r0p (state out : Array U32 16#usize)
    (h : aspis_statement.poseidon2.permute_optimized_untraced state = ok out) (j : Fin 16) :
    absM31PA (out[j.val]!) = R0P.poseidonPermutation (fun i => absM31PA (state[i.val]!)) j := by
  have hv := (I2.permute_untraced_val29 platformWord_holds state out h j.val j.isLt).1
  unfold absM31PA
  rw [hv, permModel29_cast_eq]
  rfl

private theorem htweak_m31 : ((1095962629 : Nat) : M31Exact) = -(1051521018 : M31Exact) := by
  apply eq_neg_of_add_eq_zero_left
  rw [show (1051521018 : M31Exact) = ((1051521018 : Nat) : M31Exact) from Nat.cast_ofNat.symm,
    ← Nat.cast_add, show (1095962629 + 1051521018 : Nat) = 2147483647 from rfl]
  exact ZMod.natCast_self 2147483647

private theorem parentIn29_getD_generic (vl vr : List Nat) (x : Nat)
    (hL : vl.length = 8) (hR : vr.length = 8) (l : Fin 16) :
    (vl ++ vr.take 7 ++ [x]).getD l.val 0 =
      if l.val < 8 then vl.getD l.val 0
      else if l.val = 15 then x
      else vr.getD (l.val - 8) 0 := by
  have hlen15 : (vl ++ vr.take 7).length = 15 := by simp [hL, hR]
  by_cases hl8 : l.val < 8
  · rw [if_pos hl8, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [if_neg hl8]
    by_cases hl15 : l.val = 15
    · rw [if_pos hl15, hl15, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen15]
      rfl
    · rw [if_neg hl15, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega),
        List.getElem?_append_right (by omega),
        hL, List.getElem?_take_of_lt (by omega)]

private theorem parentIn29_cast_eq (L R : Array U32 8#usize) (l : Fin 16) :
    ((I2.lane29 (I2.parentIn29 (I2.valsOf29 L) (I2.valsOf29 R)) l.val : Nat) : M31Exact) =
      if h : l.val < 8 then absDigestPA L ⟨l.val, h⟩
      else if l.val = 15 then absDigestPA R 7 - (1051521018 : M31Exact)
      else absDigestPA R ⟨l.val - 8, by omega⟩ := by
  have hLlen : (I2.valsOf29 L).length = 8 := by
    unfold I2.valsOf29; simp [L.property]
  have hRlen : (I2.valsOf29 R).length = 8 := by
    unfold I2.valsOf29; simp [R.property]
  have hgetL : ∀ k < 8, (I2.valsOf29 L).getD k 0 = (L[k]!).val := fun k hk =>
    I2.lane_valsOf29 L k (by simpa using hk)
  have hgetR : ∀ k < 8, (I2.valsOf29 R).getD k 0 = (R[k]!).val := fun k hk =>
    I2.lane_valsOf29 R k (by simpa using hk)
  unfold I2.lane29 I2.parentIn29
  rw [parentIn29_getD_generic (I2.valsOf29 L) (I2.valsOf29 R) _ hLlen hRlen l]
  by_cases hl8 : l.val < 8
  · simp only [hl8, ↓reduceIte, ↓reduceDIte]
    rw [hgetL l.val hl8]
    rfl
  · by_cases hl15 : l.val = 15
    · rw [if_neg hl8, dif_neg hl8, if_pos hl15, if_pos hl15, hgetR 7 (by omega)]
      unfold I2.pM25 I2.tweak29
      rw [I3.natcast_mod25 charP25_M31Exact, Nat.cast_add, htweak_m31, sub_eq_add_neg]
      rfl
    · rw [if_neg hl8, dif_neg hl8, if_neg hl15, if_neg hl15, hgetR (l.val - 8) (by omega)]
      rfl

/-- `I2.parentL29` cast to `M31Exact` equals `R0P.nodeCompress`. -/
theorem parentL29_cast_eq (L R : Array U32 8#usize) (j : Fin 8) :
    (((I2.parentL29 (I2.valsOf29 L) (I2.valsOf29 R)).getD j.val 0 : Nat) : M31Exact) =
      R0P.nodeCompress (absDigestPA L) (absDigestPA R) j := by
  have hget : (I2.parentL29 (I2.valsOf29 L) (I2.valsOf29 R)).getD j.val 0 =
      I2.lane29 (I2.permL29 (I2.parentIn29 (I2.valsOf29 L) (I2.valsOf29 R))) j.val := by
    unfold I2.parentL29 I2.lane29
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]
  rw [hget, I2.lane_perm29 _ j.val (by omega),
    permModel29_cast_eq _ ⟨j.val, by omega⟩]
  unfold R0P.nodeCompress R0P.digestOf
  exact congrFun (congrArg R0P.poseidonPermutation (funext (parentIn29_cast_eq L R))) ⟨j.val, by omega⟩

/-- 32-bit unconditional emitted `merkle_node_compress_v3` refinement to `R0P.nodeCompress`. -/
theorem compress_eq_nodeCompress (L R D : Array U32 8#usize)
    (hR7 : (R[7]!).val < I2.pM25)
    (h : aspis_statement.poseidon2.merkle_node_compress_v3 L R = ok D) :
    absDigestPA D = R0P.nodeCompress (absDigestPA L) (absDigestPA R) := by
  obtain ⟨D', hD', hvals⟩ := I2.compress_ok29 platformWord_holds L R hR7
  have hEq : D = D' := Result.ok_injective (h.symm.trans hD')
  subst hEq
  funext j
  unfold absDigestPA absM31PA
  rw [(hvals j.val j.isLt).1, parentL29_cast_eq]
  rfl

/-- 32-bit unconditional emitted `pool_v1_tree_parent` refinement to `R0P.nodeCompress`. -/
theorem tree_parent_eq_nodeCompress (L R D : Array U32 8#usize)
    (hR7 : (R[7]!).val < I2.pM25)
    (h : aspis_statement.pool_v1.format.pool_v1_tree_parent L R = ok D) :
    absDigestPA D = R0P.nodeCompress (absDigestPA L) (absDigestPA R) := by
  unfold aspis_statement.pool_v1.format.pool_v1_tree_parent at h
  exact compress_eq_nodeCompress L R D hR7 h

/-- `I3.publicEmptyTable` agrees limb-for-limb with `AspisR1.AppendNode.frozenEmpty` on `Fin 20`. -/
theorem empty_table_eq_frozenEmpty (k : Fin 20) :
    absDigestPA (I3.publicEmptyTable[k.val]!) = AspisR1.AppendNode.frozenEmpty k.castSucc := by
  funext j
  unfold absDigestPA absM31PA AspisR1.AppendNode.frozenEmpty
  congr 1
  fin_cases k <;> fin_cases j <;>
    simp [I3.publicEmptyTable,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1,
      R0P.emptyRootsNat, Array.getElem!_Nat_eq]

#print axioms permModel29_cast_eq
#print axioms permute_untraced_eq_r0p
#print axioms compress_eq_nodeCompress
#print axioms tree_parent_eq_nodeCompress
#print axioms empty_table_eq_frozenEmpty

end AspisRefine.G37
