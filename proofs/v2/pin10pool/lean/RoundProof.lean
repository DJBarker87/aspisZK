import AspisV2Pool.Funs
import AspisV2Client.Funs
import P6.Poseidon
import P7.Validation
import funds.MerkleForest24
import funds.UtxoConservation24
import funds11.Poseidon24Ref

namespace V2.ClientProof.Perm
set_option autoImplicit false
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Client V2.Funds.BoundedCollision
def digest24OfArray (a : Array aspis_core.field.M31 10#usize) : Digest24 :=
  fun i => ((a.val[i.val]'(by have h := a.property; change a.val.length = 10 at h; omega)).val : M24)

/-! ## 1. Mathematical Width-24 Plonky3 Poseidon2 Over `M24 := ZMod (2^31 - 1)` -/

/-- Exact 24-lane state over `M24 := ZMod (2^31 - 1)`. -/
abbrev State24 := Fin 24 → M24

/-- External linear layer in six groups of four lanes, matching `P6/Poseidon.lean` (`external`)
and `AspisV2Client.aspis_statement.poseidon24.external_linear_24`. -/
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
`AspisV2Client.aspis_statement.poseidon24.internal_linear_24`. -/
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


def nodeCompress : Digest24 → Digest24 → Digest24 := fun left right =>
    let init : State24 := fun i =>
      if h : i.val < 10 then left ⟨i.val, h⟩
      else if h2 : i.val < 20 then right ⟨i.val - 10, by omega⟩
      else if i.val = 23 then (0x41531005 : M24)
      else 0
    digestOfState24 (permute24 init)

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

/-- Project a 24-element `M31` array to `State24`. -/
def state24OfArray (st : Array aspis_core.field.M31 24#usize) : State24 :=
  fun i => ((st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega)).val : M24)

/-! ## 1b. Symbolic Equivalence With `V2.Funds11.Poseidon24Ref` and Canonical Injectivity -/

theorem perm_eq_ref_extLinear24 : extLinear24 = V2.Funds11.Poseidon24Ref.extLinear24 := rfl
theorem perm_eq_ref_intLinear24 : intLinear24 = V2.Funds11.Poseidon24Ref.intLinear24 := rfl
theorem perm_eq_ref_extRc24 : extRc24 = V2.Funds11.Poseidon24Ref.extRc24 := rfl
theorem perm_eq_ref_intRc24 : intRc24 = V2.Funds11.Poseidon24Ref.intRc24 := rfl

theorem perm_eq_ref_fullRound24 : fullRound24 = V2.Funds11.Poseidon24Ref.fullRound24 := by
  unfold fullRound24 V2.Funds11.Poseidon24Ref.fullRound24
  rw [perm_eq_ref_extLinear24]

theorem perm_eq_ref_internalRound24 : internalRound24 = V2.Funds11.Poseidon24Ref.internalRound24 := by
  unfold internalRound24 V2.Funds11.Poseidon24Ref.internalRound24
  rw [perm_eq_ref_intLinear24]

theorem perm_eq_ref_applyFullRounds24 : ∀ (s n : Nat) (z : State24),
    applyFullRounds24 s n z = V2.Funds11.Poseidon24Ref.applyFullRounds24 s n z
  | s, 0, z => by rw [applyFullRounds24, V2.Funds11.Poseidon24Ref.applyFullRounds24]
  | s, n + 1, z => by
    rw [applyFullRounds24, V2.Funds11.Poseidon24Ref.applyFullRounds24,
      perm_eq_ref_fullRound24, perm_eq_ref_extRc24]
    exact perm_eq_ref_applyFullRounds24 (s + 1) n _

theorem perm_eq_ref_applyInternalRounds24 : ∀ (s n : Nat) (z : State24),
    applyInternalRounds24 s n z = V2.Funds11.Poseidon24Ref.applyInternalRounds24 s n z
  | s, 0, z => by rw [applyInternalRounds24, V2.Funds11.Poseidon24Ref.applyInternalRounds24]
  | s, n + 1, z => by
    rw [applyInternalRounds24, V2.Funds11.Poseidon24Ref.applyInternalRounds24,
      perm_eq_ref_internalRound24, perm_eq_ref_intRc24]
    exact perm_eq_ref_applyInternalRounds24 (s + 1) n _

theorem perm_eq_ref_permute24 : permute24 = V2.Funds11.Poseidon24Ref.permute24 := by
  funext z
  unfold permute24 V2.Funds11.Poseidon24Ref.permute24
  simp only [perm_eq_ref_extLinear24, perm_eq_ref_applyFullRounds24, perm_eq_ref_applyInternalRounds24]

private theorem u32_eq_of_lt_P24_zmod {x y : U32} (hx : x.val < P24) (hy : y.val < P24)
    (h : (x.val : M24) = (y.val : M24)) : x = y := by
  apply UScalar.eq_of_val_eq
  have hMod : x.val % P24 = y.val % P24 := (ZMod.natCast_eq_natCast_iff' x.val y.val P24).mp h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hMod

theorem stateCanonical_eq_of_state24OfArray_eq {a b : Array U32 24#usize}
    (ha : StateCanonical a) (hb : StateCanonical b)
    (heq : state24OfArray a = state24OfArray b) : a = b := by
  have hList : a.val = b.val := by
    apply List.ext_getElem
    · rw [a.property, b.property]
    · intro i hi1 hi2
      have hi : i < 24 := by have h := a.property; change a.val.length = 24 at h; omega
      exact u32_eq_of_lt_P24_zmod (ha ⟨i, hi⟩) (hb ⟨i, hi⟩) (congrFun heq ⟨i, hi⟩)
  exact Aeneas.Std.Array.ext a b hList

theorem digestCanonical_eq_of_digest24OfArray_eq {a b : Array U32 10#usize}
    (ha : DigestCanonical a) (hb : DigestCanonical b)
    (heq : digest24OfArray a = digest24OfArray b) : a = b := by
  have hList : a.val = b.val := by
    apply List.ext_getElem
    · rw [a.property, b.property]
    · intro i hi1 hi2
      have hi : i < 10 := by have h := a.property; change a.val.length = 10 at h; omega
      exact u32_eq_of_lt_P24_zmod (ha ⟨i, hi⟩) (hb ⟨i, hi⟩) (congrFun heq ⟨i, hi⟩)
  exact Aeneas.Std.Array.ext a b hList

/-! ## 1c. Pool-Side Interface Delegated Exclusively to `V2.Funds11.Poseidon24Ref` -/

theorem m31_P_val : AspisV2Pool.aspis_core.field.P.val = P24 :=
  V2.Funds11.Poseidon24Ref.m31_P_val

theorem m31_add_spec {a b : AspisV2Pool.aspis_core.field.M31} (ha : a.val < P24) (hb : b.val < P24) :
    ∃ c : AspisV2Pool.aspis_core.field.M31,
      AspisV2Pool.aspis_core.field.M31.add a b = .ok c ∧
      c.val < P24 ∧
      (c.val : M24) = (a.val : M24) + (b.val : M24) :=
  V2.Funds11.Poseidon24Ref.m31_add_spec ha hb

theorem m31_add_noncanonical_counterexample :
    ∃ a b c : AspisV2Pool.aspis_core.field.M31,
      AspisV2Pool.aspis_core.field.M31.add a b = .ok c ∧
      (c.val : M24) ≠ (a.val : M24) + (b.val : M24) :=
  V2.Funds11.Poseidon24Ref.m31_add_noncanonical_counterexample

theorem permute24_pool_spec (st : Array AspisV2Pool.aspis_core.field.M31 24#usize) :
    ∃ stOut : Array AspisV2Pool.aspis_core.field.M31 24#usize,
      AspisV2Pool.pair_forest_w24.permute24_pool st = .ok stOut ∧
      StateCanonical stOut ∧
      state24OfArray stOut = permute24 (state24OfArray st) := by
  obtain ⟨stOut, hOk, hCan, hEq⟩ := V2.Funds11.Poseidon24Ref.permute24_pool_spec st
  refine ⟨stOut, hOk, hCan, ?_⟩
  rw [perm_eq_ref_permute24]
  exact hEq

theorem merkle_node_compress_24_pool_spec
    (l r : Array AspisV2Pool.aspis_core.field.M31 10#usize) :
    ∃ out : Array AspisV2Pool.aspis_core.field.M31 10#usize,
      AspisV2Pool.pair_forest_w24.merkle_node_compress_24_pool l r = .ok out ∧
      DigestCanonical out ∧
      digest24OfArray out = nodeCompress (digest24OfArray l) (digest24OfArray r) := by
  obtain ⟨out, hOk, hCan, hEq⟩ := V2.Funds11.Poseidon24Ref.merkle_node_compress_24_pool_spec l r
  refine ⟨out, hOk, hCan, ?_⟩
  change V2.Funds11.Poseidon24Ref.digest24OfArray out = _
  rw [hEq, V2.Funds11.Poseidon24Ref.modelNodeCompress_eq_permute24]
  unfold nodeCompress digestOfState24 V2.Funds11.Poseidon24Ref.digestOfState24
  rw [perm_eq_ref_permute24]
  rfl

/-! ## 2. Exact `M31` and Round Refinement Lemmas Against `AspisV2Client` -/

theorem m31_client_P_val : aspis_core.field.P.val = P24 := by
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
theorem reduce_u64_client_spec (x : U64) (hx : x.val < 2 ^ 62) :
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
      rwa [m31_client_P_val] at h1
    have hSub : (U32.wrapping_sub x3 aspis_core.field.P).val = x3.val - P24 := by
      rw [U32.wrapping_sub_val_eq, m31_client_P_val, u32_size_eq]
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
      rw [m31_client_P_val] at hNot
      omega
    exact ⟨x3, rfl, hLt, by rw [hx3, hx2Cast]⟩

theorem reduce_u62_client_spec (x : U64) (hx : x.val < 2 ^ 62) :
    ∃ y : aspis_core.field.M31,
      aspis_core.field.M31.reduce_u62 x = .ok y ∧
      y.val < P24 ∧
      (y.val : M24) = (x.val : M24) := by
  obtain ⟨y, hy, hCan, hCast⟩ := reduce_u64_client_spec x hx
  refine ⟨y, ?_, hCan, hCast⟩
  unfold aspis_core.field.M31.reduce_u62
  rw [hy, bind_ok]

theorem m31_add_client_spec {a b : aspis_core.field.M31} (ha : a.val < P24) (hb : b.val < P24) :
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
      rwa [m31_client_P_val] at h1
    have hSub : (U32.wrapping_sub s aspis_core.field.P).val = s.val - P24 := by
      rw [U32.wrapping_sub_val_eq, m31_client_P_val, u32_size_eq]
      rw [show s.val + (2 ^ 32 - P24) = (s.val - P24) + 2 ^ 32 by unfold P24 at ha hb hGeNat ⊢; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold P24 at ha hb hGeNat ⊢; omega)]
    refine ⟨U32.wrapping_sub s aspis_core.field.P, rfl, by omega, ?_⟩
    rw [hSub, ← Nat.cast_add]
    have hEq : a.val + b.val = (s.val - P24) + P24 := by omega
    rw [hEq, Nat.cast_add, p24_cast_zero, add_zero]
  · simp only [hGe, ↓reduceIte]
    have hLt : s.val < P24 := by
      have hNot : ¬ (aspis_core.field.P.val ≤ s.val) := fun h => hGe ((UScalar.le_equiv _ _).mpr h)
      rw [m31_client_P_val] at hNot
      omega
    exact ⟨s, rfl, hLt, by rw [hs, Nat.cast_add]⟩

theorem m31_mul_client_spec {a b : aspis_core.field.M31} (ha : a.val < P24) (hb : b.val < P24) :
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
  obtain ⟨c, hc, hCan, hCast⟩ := reduce_u64_client_spec _ hLt62
  rw [hc, bind_ok]
  refine ⟨c, rfl, hCan, ?_⟩
  rw [hCast, hProd, Nat.cast_mul]

theorem sbox5_client_spec {x : aspis_core.field.M31} (hx : x.val < P24) :
    ∃ y : aspis_core.field.M31,
      aspis_statement.poseidon24.sbox5 x = .ok y ∧
      y.val < P24 ∧
      (y.val : M24) = (x.val : M24) ^ 5 := by
  unfold aspis_statement.poseidon24.sbox5
  obtain ⟨x2, hx2, hx2Can, hx2Cast⟩ := m31_mul_client_spec hx hx
  rw [hx2, bind_ok]
  obtain ⟨x4, hx4, hx4Can, hx4Cast⟩ := m31_mul_client_spec hx2Can hx2Can
  rw [hx4, bind_ok]
  obtain ⟨x5, hx5, hx5Can, hx5Cast⟩ := m31_mul_client_spec hx4Can hx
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
theorem external_linear_24_client_loop0_spec (st0 : Array aspis_core.field.M31 24#usize) :
    ∃ st1 : Array aspis_core.field.M31 24#usize,
      aspis_statement.poseidon24.external_linear_24_loop0 st0 0#usize = .ok st1 ∧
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
    (fun (st, g) => aspis_statement.poseidon24.external_linear_24_loop0.body st g)
    P
    (fun st1 => StateCanonical st1 ∧ ∀ i : Fin 24, state24OfArray st1 i = extMixed24 (state24OfArray st0) i)
    ?_ ?_ 6 (st0, 0#usize)
    ⟨rfl, fun i hi => by change i.val < 4 * 0 at hi; omega, fun i _ => rfl⟩
  · exact hLoop
  · intro rem ⟨st, g⟩ ⟨hg, hDone, hRest⟩
    dsimp only at hg hDone hRest
    have hLt : g.val < 6 := by omega
    have hCond : g < 6#usize := hLt
    unfold aspis_statement.poseidon24.external_linear_24_loop0.body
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
    obtain ⟨r0, hr0, hr0Can, hr0Cast⟩ := reduce_u62_client_spec _ (by rw [hv0]; omega)
    rw [hr0, bind_ok]
    obtain ⟨st1, hst1, hst1Val⟩ := array_update_ok st s r0 (by change s.val < 24; omega)
    rw [hst1, bind_ok]
    obtain ⟨r1, hr1, hr1Can, hr1Cast⟩ := reduce_u62_client_spec _ (by rw [hv1]; omega)
    rw [hr1, bind_ok]
    obtain ⟨st2, hst2, hst2Val⟩ := array_update_ok st1 s1 r1 (by change s1.val < 24; omega)
    rw [hst2, bind_ok]
    obtain ⟨r2, hr2, hr2Can, hr2Cast⟩ := reduce_u62_client_spec _ (by rw [hv2]; omega)
    rw [hr2, bind_ok]
    obtain ⟨st3, hst3, hst3Val⟩ := array_update_ok st2 s2 r2 (by change s2.val < 24; omega)
    rw [hst3, bind_ok]
    obtain ⟨r3, hr3, hr3Can, hr3Cast⟩ := reduce_u62_client_spec _ (by rw [hv3]; omega)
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
    unfold aspis_statement.poseidon24.external_linear_24_loop0.body
    simp only [hCond, ↓reduceIte]
    exact ⟨st, rfl, fun i => (hDone i (by omega)).1, fun i => (hDone i (by omega)).2⟩

set_option maxHeartbeats 800000 in
/-- `external_linear_24_pool_loop1` adds the column sum across the 6 groups of 4 lanes. -/
theorem external_linear_24_client_loop1_spec (st0 : Array aspis_core.field.M31 24#usize)
    (hCan0 : StateCanonical st0) :
    ∃ st1 : Array aspis_core.field.M31 24#usize,
      aspis_statement.poseidon24.external_linear_24_loop1 st0 0#usize = .ok st1 ∧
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
    (fun (st, col) => aspis_statement.poseidon24.external_linear_24_loop1.body st col)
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
    unfold aspis_statement.poseidon24.external_linear_24_loop1.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    have hi0 : Usize.wrapping_add 0#usize col = col := by
      apply UScalar.eq_of_val_eq
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.zero_add,
        Nat.mod_eq_of_lt (UScalar.hSize col)]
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
    rw [hi0, array_index_usize_ok st col (by change col.val < 24; omega), bind_ok]
    obtain ⟨r0, hr0, hr0Can, hr0Cast⟩ := reduce_u62_client_spec _ (by rw [hs0, hSumVal]; omega)
    rw [hr0, bind_ok]
    obtain ⟨st1, hst1, hst1Val⟩ := array_update_ok st col r0 (by change col.val < 24; omega)
    rw [hst1, bind_ok]
    rw [array_index_usize_ok st1 (Usize.wrapping_add 4#usize col) (by change _ < 24; omega), bind_ok]
    have hm7 : st1.val[(Usize.wrapping_add 4#usize col).val]'(by have h := st1.property; change st1.val.length = 24 at h; omega) = v1 := by
      simp only [hst1Val]; rw [List.getElem_set_ne (by omega)]
    rw [hm7]
    have hs1 : (U64.wrapping_add (UScalar.cast .U64 v1) sumU64).val = v1.val + sumU64.val :=
      u64_wadd_exact (by rw [hc1, hSumVal]; omega)
    obtain ⟨r1, hr1, hr1Can, hr1Cast⟩ := reduce_u62_client_spec _ (by rw [hs1, hSumVal]; omega)
    rw [hr1, bind_ok]
    obtain ⟨st2, hst2, hst2Val⟩ := array_update_ok st1 (Usize.wrapping_add 4#usize col) r1 (by change _ < 24; omega)
    rw [hst2, bind_ok]
    rw [array_index_usize_ok st2 (Usize.wrapping_add 8#usize col) (by change _ < 24; omega), bind_ok]
    have hm9 : st2.val[(Usize.wrapping_add 8#usize col).val]'(by have h := st2.property; change st2.val.length = 24 at h; omega) = v2 := by
      simp only [hst2Val, hst1Val]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    rw [hm9]
    have hs2 : (U64.wrapping_add (UScalar.cast .U64 v2) sumU64).val = v2.val + sumU64.val :=
      u64_wadd_exact (by rw [hc2, hSumVal]; omega)
    obtain ⟨r2, hr2, hr2Can, hr2Cast⟩ := reduce_u62_client_spec _ (by rw [hs2, hSumVal]; omega)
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
    obtain ⟨r3, hr3, hr3Can, hr3Cast⟩ := reduce_u62_client_spec _ (by rw [hs3, hSumVal]; omega)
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
    obtain ⟨r4, hr4, hr4Can, hr4Cast⟩ := reduce_u62_client_spec _ (by rw [hs4, hSumVal]; omega)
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
    obtain ⟨r5, hr5, hr5Can, hr5Cast⟩ := reduce_u62_client_spec _ (by rw [hs5, hSumVal]; omega)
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
    unfold aspis_statement.poseidon24.external_linear_24_loop1.body
    simp only [hCond, ↓reduceIte]
    exact ⟨st, rfl, hCan, fun i => hDone i (by omega)⟩

/-- Unconditional specification of `external_linear_24_pool`: works for ANY 24-limb `M31` array
(canonical or not), producing a canonical output matching `extLinear24`. -/
theorem external_linear_24_client_spec (st0 : Array aspis_core.field.M31 24#usize) :
    ∃ st2 : Array aspis_core.field.M31 24#usize,
      aspis_statement.poseidon24.external_linear_24 st0 = .ok st2 ∧
      StateCanonical st2 ∧
      state24OfArray st2 = extLinear24 (state24OfArray st0) := by
  unfold aspis_statement.poseidon24.external_linear_24
  obtain ⟨st1, h0, hCan1, hMix⟩ := external_linear_24_client_loop0_spec st0
  rw [h0, bind_ok]
  obtain ⟨st2, h1, hCan2, hAdd⟩ := external_linear_24_client_loop1_spec st1 hCan1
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
theorem internal_linear_24_client_spec (st0 : Array aspis_core.field.M31 24#usize)
    (hCan0 : StateCanonical st0) :
    ∃ st1 : Array aspis_core.field.M31 24#usize,
      aspis_statement.poseidon24.internal_linear_24 st0 = .ok st1 ∧
      StateCanonical st1 ∧
      state24OfArray st1 = intLinear24 (state24OfArray st0) := by
  unfold aspis_statement.poseidon24.internal_linear_24
  -- Loop 0: sum of all 24 lanes as U64
  let elemVal : Fin 24 → Nat := fun j =>
    (st0.val[j.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega)).val
  let P0 : Nat → (U64 × Usize) → Prop := fun rem p =>
    let sum := p.1
    let i := p.2
    i.val + rem = 24 ∧
    sum.val = ∑ j : Fin 24, if j.val < i.val then elemVal j else 0
  have hLoop0 := aeneas_loop_spec
    (fun (sum, i) => aspis_statement.poseidon24.internal_linear_24_loop0.body st0 sum i)
    P0
    (fun sum => sum.val = ∑ j : Fin 24, elemVal j)
    ?_ ?_ 24 (0#u64, 0#usize)
    ⟨rfl, by simp⟩
  · obtain ⟨sum, hSumLoop, hSumVal⟩ := hLoop0
    unfold aspis_statement.poseidon24.internal_linear_24_loop0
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
      rw [cast_u64_u32_val, m31_client_P_val]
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
    obtain ⟨r0, hr0, hr0Can, hr0Cast⟩ := reduce_u62_client_spec _ (by rw [hLane0Val]; omega)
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
      (fun (st, lane) => aspis_statement.poseidon24.internal_linear_24_loop1.body sum st lane)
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
    · unfold aspis_statement.poseidon24.internal_linear_24_loop1
      exact hLoop1
    · intro rem ⟨st, lane⟩ ⟨hl1, hlrem, hCan, hDone, hRest⟩
      dsimp only at hl1 hlrem hCan hDone hRest
      have hLt : lane.val < 24 := by omega
      have hCond : lane < 24#usize := hLt
      unfold aspis_statement.poseidon24.internal_linear_24_loop1.body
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
      obtain ⟨rl, hrl, hrlCan, hrlCast⟩ := reduce_u62_client_spec _ (by rw [hAddVal]; omega)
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
      unfold aspis_statement.poseidon24.internal_linear_24_loop1.body
      simp only [hCond, ↓reduceIte]
      exact ⟨st, rfl, hCan, funext fun i => hDone i (by omega)⟩
  · intro rem ⟨sum, i⟩ ⟨hi, hSum⟩
    dsimp only at hi hSum
    have hLt : i.val < 24 := by omega
    have hCond : i < 24#usize := hLt
    unfold aspis_statement.poseidon24.internal_linear_24_loop0.body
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
    unfold aspis_statement.poseidon24.internal_linear_24_loop0.body
    simp only [hCond, ↓reduceIte]
    refine ⟨sum, rfl, ?_⟩
    rw [hSum]
    apply Finset.sum_congr rfl
    intro j _
    simp [hi24, j.isLt]

/-- Exact specification of `full_round_24_pool` on canonical 24-limb states and canonical round constants. -/
theorem full_round_24_client_spec (st0 : Array aspis_core.field.M31 24#usize)
    (rc : Array U32 24#usize) (hCan0 : StateCanonical st0)
    (hRcCan : ∀ i : Fin 24, (rc.val[i.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)).val < P24) :
    ∃ st2 : Array aspis_core.field.M31 24#usize,
      aspis_statement.poseidon24.full_round_24 st0 rc = .ok st2 ∧
      StateCanonical st2 ∧
      state24OfArray st2 = fullRound24 (fun i =>
        ((rc.val[i.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)).val : M24))
        (state24OfArray st0) := by
  unfold aspis_statement.poseidon24.full_round_24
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
    (fun (st, i) => aspis_statement.poseidon24.full_round_24_loop.body rc st i)
    P
    (fun st1 => StateCanonical st1 ∧ state24OfArray st1 = fun j : Fin 24 =>
      (state24OfArray st0 j +
        ((rc.val[j.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)).val : M24)) ^ 5)
    ?_ ?_ 24 (st0, 0#usize)
    ⟨rfl, hCan0, fun j hj => by change j.val < 0 at hj; omega, fun j _ => rfl⟩
  · obtain ⟨st1, hL, _, hSt1⟩ := hLoop
    unfold aspis_statement.poseidon24.full_round_24_loop
    rw [hL, bind_ok]
    obtain ⟨st2, hExt, hCan2, hExtEq⟩ := external_linear_24_client_spec st1
    rw [hExt]
    exact ⟨st2, rfl, hCan2, by rw [hExtEq, hSt1]; rfl⟩
  · intro rem ⟨st, i⟩ ⟨hi, hCan, hDone, hRest⟩
    dsimp only at hi hCan hDone hRest
    have hLt : i.val < 24 := by omega
    have hCond : i < 24#usize := hLt
    unfold aspis_statement.poseidon24.full_round_24_loop.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    rw [array_index_usize_ok st i (by change i.val < 24; omega), bind_ok]
    rw [array_index_usize_ok rc i (by change i.val < 24; omega), bind_ok]
    set mi := st.val[i.val]'(by have h := st.property; change st.val.length = 24 at h; omega)
    set rci := rc.val[i.val]'(by have h := rc.property; change rc.val.length = 24 at h; omega)
    have hmiEq : mi = st0.val[i.val]'(by have h := st0.property; change st0.val.length = 24 at h; omega) :=
      hRest ⟨i.val, by omega⟩ (le_refl _)
    obtain ⟨m1, hm1, hm1Can, hm1Cast⟩ := m31_add_client_spec (hCan ⟨i.val, by omega⟩) (hRcCan ⟨i.val, by omega⟩)
    rw [hm1, bind_ok]
    obtain ⟨m2, hm2, hm2Can, hm2Cast⟩ := sbox5_client_spec hm1Can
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
    unfold aspis_statement.poseidon24.full_round_24_loop.body
    simp only [hCond, ↓reduceIte]
    exact ⟨st, rfl, hCan, funext fun j => hDone j (by omega)⟩

/-- Exact specification of `internal_round_24_pool` on canonical 24-limb states. -/
theorem internal_round_24_client_spec (st0 : Array aspis_core.field.M31 24#usize)
    (rc : U32) (hCan0 : StateCanonical st0) (hRcCan : rc.val < P24) :
    ∃ st2 : Array aspis_core.field.M31 24#usize,
      aspis_statement.poseidon24.internal_round_24 st0 rc = .ok st2 ∧
      StateCanonical st2 ∧
      state24OfArray st2 = internalRound24 (rc.val : M24) (state24OfArray st0) := by
  unfold aspis_statement.poseidon24.internal_round_24
  rw [array_index_usize_ok st0 0#usize (by decide), bind_ok]
  have hCan0_0 : (st0.val[(0#usize).val]'(by have h := st0.property; change 0 < st0.val.length; change st0.val.length = 24 at h; omega)).val < P24 :=
    hCan0 ⟨0, by decide⟩
  obtain ⟨m1, hm1, hm1Can, hm1Cast⟩ := m31_add_client_spec hCan0_0 hRcCan
  rw [hm1, bind_ok]
  obtain ⟨m2, hm2, hm2Can, hm2Cast⟩ := sbox5_client_spec hm1Can
  rw [hm2, bind_ok]
  obtain ⟨st1, hst1, hst1Val⟩ := array_update_ok st0 0#usize m2 (by decide)
  rw [hst1, bind_ok]
  have hCan1 : StateCanonical st1 := by
    intro j
    simp only [hst1Val]
    by_cases hj : j.val = 0
    · simp [hj, List.getElem_set_self, hm2Can]
    · rw [List.getElem_set_ne (by change 0 ≠ j.val; omega)]; exact hCan0 j
  obtain ⟨st2, hInt, hCan2, hIntEq⟩ := internal_linear_24_client_spec st1 hCan1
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

/-! ### Exact Constant Table Agreement Between `AspisV2Client` and `P6/Parameters.lean` -/

theorem ext_initial_rc_match (r : Fin 4) (i : Fin 24) :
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

theorem ext_final_rc_match (r : Fin 4) (i : Fin 24) :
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

theorem internal_rc_match (r : Fin 22) :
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

/-- Unconditional specification of pinned `AspisV2Client.aspis_statement.poseidon24.permute24`:
for ANY 24-limb `M31` array `st`, `permute24_pool st` succeeds with a canonical output `stOut`
whose `State24` equals `permute24 (state24OfArray st)`. -/
theorem permute24_client_spec (st : Array aspis_core.field.M31 24#usize) :
    ∃ stOut : Array aspis_core.field.M31 24#usize,
      aspis_statement.poseidon24.permute24 st = .ok stOut ∧
      StateCanonical stOut ∧
      state24OfArray stOut = permute24 (state24OfArray st) := by
  unfold aspis_statement.poseidon24.permute24
  obtain ⟨st1, hExt, hCan1, hEq1⟩ := external_linear_24_client_spec st
  rw [hExt, bind_ok]
  -- Loop 0: 4 initial full rounds
  let P0 : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
    p.2.val + rem = 4 ∧ StateCanonical p.1 ∧
    applyFullRounds24 p.2.val rem (state24OfArray p.1) = applyFullRounds24 0 4 (extLinear24 (state24OfArray st))
  have hL0 := aeneas_loop_spec
    (fun (s, r) => aspis_statement.poseidon24.permute24_loop0.body s r)
    P0 (fun s => StateCanonical s ∧ state24OfArray s = applyFullRounds24 0 4 (extLinear24 (state24OfArray st)))
    ?_ ?_ 4 (st1, 0#usize) ⟨rfl, hCan1, by dsimp only; rw [hEq1]; rfl⟩
  · obtain ⟨st2, h2, hCan2, hEq2⟩ := hL0
    unfold aspis_statement.poseidon24.permute24_loop0
    rw [h2, bind_ok]
    -- Loop 1: 22 internal rounds
    let P1 : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
      p.2.val + rem = 22 ∧ StateCanonical p.1 ∧
      applyInternalRounds24 p.2.val rem (state24OfArray p.1) =
        applyInternalRounds24 0 22 (applyFullRounds24 0 4 (extLinear24 (state24OfArray st)))
    have hL1 := aeneas_loop_spec
      (fun (s, r) => aspis_statement.poseidon24.permute24_loop1.body s r)
      P1 (fun s => StateCanonical s ∧ state24OfArray s =
        applyInternalRounds24 0 22 (applyFullRounds24 0 4 (extLinear24 (state24OfArray st))))
      ?_ ?_ 22 (st2, 0#usize) ⟨rfl, hCan2, by dsimp only; rw [hEq2]; rfl⟩
    · obtain ⟨st3, h3, hCan3, hEq3⟩ := hL1
      unfold aspis_statement.poseidon24.permute24_loop1
      rw [h3, bind_ok]
      -- Loop 2: 4 final full rounds
      let P2 : Nat → (Array aspis_core.field.M31 24#usize × Usize) → Prop := fun rem p =>
        p.2.val + rem = 4 ∧ StateCanonical p.1 ∧
        applyFullRounds24 (4 + p.2.val) rem (state24OfArray p.1) =
          permute24 (state24OfArray st)
      have hL2 := aeneas_loop_spec
        (fun (s, r) => aspis_statement.poseidon24.permute24_loop2.body s r)
        P2 (fun s => StateCanonical s ∧ state24OfArray s = permute24 (state24OfArray st))
        ?_ ?_ 4 (st3, 0#usize) ⟨rfl, hCan3, by dsimp only; unfold permute24; rw [hEq3]; rfl⟩
      · unfold aspis_statement.poseidon24.permute24_loop2
        exact hL2
      · intro rem ⟨s, r⟩ ⟨hr, hCan, hInv⟩
        dsimp only at hr hCan hInv
        have hLt : r.val < 4 := by omega
        have hCond : r < 4#usize := hLt
        unfold aspis_statement.poseidon24.permute24_loop2.body
        simp only [hCond, ↓reduceIte, lift, bind_ok]
        rw [array_index_usize_ok aspis_statement.poseidon24.EXTERNAL_FINAL_24 r (by change r.val < 4; omega), bind_ok]
        have hRcCan : ∀ i : Fin 24, _ < P24 := fun i => (ext_final_rc_match ⟨r.val, hLt⟩ i).1
        obtain ⟨s', hs', hCan', hEq'⟩ := full_round_24_client_spec s _ hCan hRcCan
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
        unfold aspis_statement.poseidon24.permute24_loop2.body
        simp only [hCond, ↓reduceIte]
        exact ⟨s, rfl, hCan, by simpa [applyFullRounds24] using hInv⟩
    · intro rem ⟨s, r⟩ ⟨hr, hCan, hInv⟩
      dsimp only at hr hCan hInv
      have hLt : r.val < 22 := by omega
      have hCond : r < 22#usize := hLt
      unfold aspis_statement.poseidon24.permute24_loop1.body
      simp only [hCond, ↓reduceIte, lift, bind_ok]
      rw [array_index_usize_ok aspis_statement.poseidon24.INTERNAL_24 r (by change r.val < 22; omega), bind_ok]
      obtain ⟨hRcCan, hRcEq⟩ := internal_rc_match ⟨r.val, hLt⟩
      obtain ⟨s', hs', hCan', hEq'⟩ := internal_round_24_client_spec s _ hCan hRcCan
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
      unfold aspis_statement.poseidon24.permute24_loop1.body
      simp only [hCond, ↓reduceIte]
      exact ⟨s, rfl, hCan, by simpa [applyInternalRounds24] using hInv⟩
  · intro rem ⟨s, r⟩ ⟨hr, hCan, hInv⟩
    dsimp only at hr hCan hInv
    have hLt : r.val < 4 := by omega
    have hCond : r < 4#usize := hLt
    unfold aspis_statement.poseidon24.permute24_loop0.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    rw [array_index_usize_ok aspis_statement.poseidon24.EXTERNAL_INITIAL_24 r (by change r.val < 4; omega), bind_ok]
    have hRcCan : ∀ i : Fin 24, _ < P24 := fun i => (ext_initial_rc_match ⟨r.val, hLt⟩ i).1
    obtain ⟨s', hs', hCan', hEq'⟩ := full_round_24_client_spec s _ hCan hRcCan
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
    unfold aspis_statement.poseidon24.permute24_loop0.body
    simp only [hCond, ↓reduceIte]
    exact ⟨s, rfl, hCan, by simpa [applyFullRounds24] using hInv⟩

private theorem bind_step_ok {α β : Type} {x : Result α} {a : α} {f : α → Result β}
    (hx : x = .ok a) : (do let y ← x; f y) = f a := by
  rw [hx, bind_ok]

private theorem extract_digest_10_props (st : Array aspis_core.field.M31 24#usize)
    (d : Array aspis_core.field.M31 10#usize)
    (hd : d.val = [
      st.val[0]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[1]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[2]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[3]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[4]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[5]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[6]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[7]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[8]'(by have h := st.property; change st.val.length = 24 at h; omega),
      st.val[9]'(by have h := st.property; change st.val.length = 24 at h; omega)]) :
    digest24OfArray d = digestOfState24 (state24OfArray st) ∧
    (StateCanonical st → DigestCanonical d) := by
  refine ⟨?_, ?_⟩
  · funext i
    unfold digest24OfArray digestOfState24 state24OfArray
    simp only [hd]
    fin_cases i <;> rfl
  · intro hCan i
    simp only [hd]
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

private theorem client_copy_two_digests_spec
    (a b : Array aspis_core.field.M31 10#usize) :
    ∃ (s : Slice aspis_core.field.M31)
      (back1 : Slice aspis_core.field.M31 → Array aspis_core.field.M31 24#usize)
      (s2 : Slice aspis_core.field.M31)
      (s3 : Slice aspis_core.field.M31)
      (back2 : Slice aspis_core.field.M31 → Array aspis_core.field.M31 24#usize)
      (s5 : Slice aspis_core.field.M31),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.M31))
        (Array.repeat 24#usize aspis_core.field.M31.ZERO) { «end» := 10#usize } = .ok (s, back1) ∧
      core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
        s (Array.to_slice a) = .ok s2 ∧
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.M31))
        (back1 s2) { start := 10#usize, «end» := 20#usize } = .ok (s3, back2) ∧
      core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
        s3 (Array.to_slice b) = .ok s5 ∧
      (back2 s5).val = a.val ++ b.val ++ List.replicate 4 aspis_core.field.M31.ZERO := by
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
          s (Array.to_slice a) = .ok s2 ∧
        (back1 s2).val = a.val ++ List.replicate 14 aspis_core.field.M31.ZERO := by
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
    refine ⟨_, _, Slice.from a.val (by rw [a.property]; exact le_trans (by decide : 10 ≤ 2 ^ 32 - 1) usize_max_ge_32), rfl, ?_, ?_⟩
    · rw [ite_eq_left_iff]
      intro hNe
      exfalso
      apply hNe
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val]
      rw [hSlice1Val, List.length_replicate, a.property]; rfl
    · unfold Array.from_slice
      simp only [Slice.from_val]
      have hSetVal : (Array.repeat 24#usize aspis_core.field.M31.ZERO).val.setSlice! 0 a.val =
          a.val ++ List.replicate 14 aspis_core.field.M31.ZERO := by
        rw [hRepVal]
        simp only [List.setSlice!]
        have hl : a.val.length = 10 := a.property
        simp [hl]
      have hSetLen : ((Array.repeat 24#usize aspis_core.field.M31.ZERO).val.setSlice! 0 a.val).length = (24#usize).val := by
        rw [hSetVal, List.length_append, a.property, List.length_replicate]; rfl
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
          s3 (Array.to_slice b) = .ok s5 ∧
        (back2 s5).val = a.val ++ b.val ++ List.replicate 4 aspis_core.field.M31.ZERO := by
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
    refine ⟨_, _, Slice.from b.val (by rw [b.property]; exact le_trans (by decide : 10 ≤ 2 ^ 32 - 1) usize_max_ge_32), rfl, ?_, ?_⟩
    · rw [ite_eq_left_iff]
      intro hNe
      exfalso
      apply hNe
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val]
      rw [hSlice2Len, b.property]; rfl
    · unfold Array.from_slice
      simp only [Slice.from_val]
      have hSetVal2 : st1.val.setSlice! (10#usize).val b.val =
          a.val ++ b.val ++ List.replicate 4 aspis_core.field.M31.ZERO := by
        rw [hst1Val]
        simp only [List.setSlice!]
        have hl : a.val.length = 10 := a.property
        have hr : b.val.length = 10 := b.property
        have h10 : (10#usize).val = 10 := rfl
        rw [h10, List.length_append, hl, List.length_replicate, hr]
        rw [show min 10 (10 + 14 - 10) = 10 by decide]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        rw [List.take_of_length_le (by omega)]
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl]
        rw [show 10 + 10 - 10 = 10 by decide, List.drop_replicate]
      have hSetLen2 : (st1.val.setSlice! (10#usize).val b.val).length = (24#usize).val := by
        rw [hSetVal2, List.length_append, List.length_append, a.property, b.property, List.length_replicate]; rfl
      simp only [hSetLen2, ↓reduceDIte]
      rw [array_from_val, hSetVal2]
  obtain ⟨s3, back2, s5, hIdx2, hS5, hst2Val⟩ := hCopy2
  exact ⟨s, back1, s2, s3, back2, s5, hIdx1, hS2, hIdx2, hS5, hst2Val⟩

theorem merkle_node_compress_24_client_spec
    (l r : Array aspis_core.field.M31 10#usize) :
    ∃ out : Array aspis_core.field.M31 10#usize,
      aspis_statement.poseidon24.merkle_node_compress_24 l r = .ok out ∧
      DigestCanonical out ∧
      digest24OfArray out = nodeCompress (digest24OfArray l) (digest24OfArray r) := by
  obtain ⟨s, back1, s2, s3, back2, s5, hIdx1, hS2, hIdx2, hS5, hst2Val⟩ :=
    client_copy_two_digests_spec l r
  set st2 := back2 s5
  have hExec : aspis_statement.poseidon24.merkle_node_compress_24 l r =
      (do
        let st3 ← Array.update st2 23#usize aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
        let st4 ← aspis_statement.poseidon24.permute24 st3
        let m ← Array.index_usize st4 0#usize
        let m1 ← Array.index_usize st4 1#usize
        let m2 ← Array.index_usize st4 2#usize
        let m3 ← Array.index_usize st4 3#usize
        let m4 ← Array.index_usize st4 4#usize
        let m5 ← Array.index_usize st4 5#usize
        let m6 ← Array.index_usize st4 6#usize
        let m7 ← Array.index_usize st4 7#usize
        let m8 ← Array.index_usize st4 8#usize
        let m9 ← Array.index_usize st4 9#usize
        ok (Array.make 10#usize [ m, m1, m2, m3, m4, m5, m6, m7, m8, m9 ])) := by
    unfold aspis_statement.poseidon24.merkle_node_compress_24
    refine (bind_step_ok hIdx1).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice l) = .ok (Array.to_slice l) from rfl)).trans ?_
    refine (bind_step_ok hS2).trans ?_
    refine (bind_step_ok hIdx2).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice r) = .ok (Array.to_slice r) from rfl)).trans ?_
    refine (bind_step_ok hS5).trans ?_
    rfl
  obtain ⟨st3, hst3, hst3Val⟩ := array_update_ok st2 23#usize
    aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK (by decide)
  obtain ⟨st4, hPerm, hCan4, hPermEq⟩ := permute24_client_spec st3
  have hStep : aspis_statement.poseidon24.merkle_node_compress_24 l r =
      ok (Array.make 10#usize [
        st4.val[0]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[1]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[2]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[3]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[4]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[5]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[6]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[7]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[8]'(by have h := st4.property; change st4.val.length = 24 at h; omega),
        st4.val[9]'(by have h := st4.property; change st4.val.length = 24 at h; omega)]) := by
    refine hExec.trans ?_
    refine (bind_step_ok hst3).trans ?_
    refine (bind_step_ok hPerm).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 0#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 1#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 2#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 3#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 4#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 5#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 6#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 7#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 8#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st4 9#usize (by decide))).trans ?_
    rfl
  obtain ⟨hDigEq, hDigCan⟩ := extract_digest_10_props st4 _ (Array.make_val _ _ _)
  refine ⟨_, hStep, hDigCan hCan4, ?_⟩
  rw [hDigEq, hPermEq]
  unfold nodeCompress
  dsimp only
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

theorem pair_leaf_compress_24_client_spec
    (first second : Array aspis_core.field.M31 10#usize) (occ : Bool) :
    ∃ out : Array aspis_core.field.M31 10#usize,
      aspis_statement.poseidon24.pair_leaf_compress_24 first second occ = .ok out ∧
      DigestCanonical out ∧
      digest24OfArray out =
        V2.Funds.UtxoConservation24.pairLeafCompress24 V2Model.modelPoseidon24Ops
          (digest24OfArray first) (digest24OfArray second) occ := by
  obtain ⟨s, back1, s2, s3, back2, s5, hIdx1, hS2, hIdx2, hS5, hst2Val⟩ :=
    client_copy_two_digests_spec first second
  set st2 := back2 s5
  let occWord : aspis_core.field.M31 :=
    if occ then aspis_core.field.M31.ONE else aspis_core.field.M31.ZERO
  have hExec : aspis_statement.poseidon24.pair_leaf_compress_24 first second occ =
      (do
        let st3 ← Array.update st2 22#usize occWord
        let st4 ← Array.update st3 23#usize aspis_statement.poseidon24.PAIR_LEAF_COMPRESSION_TWEAK
        let st5 ← aspis_statement.poseidon24.permute24 st4
        let m1 ← Array.index_usize st5 0#usize
        let m2 ← Array.index_usize st5 1#usize
        let m3 ← Array.index_usize st5 2#usize
        let m4 ← Array.index_usize st5 3#usize
        let m5 ← Array.index_usize st5 4#usize
        let m6 ← Array.index_usize st5 5#usize
        let m7 ← Array.index_usize st5 6#usize
        let m8 ← Array.index_usize st5 7#usize
        let m9 ← Array.index_usize st5 8#usize
        let m10 ← Array.index_usize st5 9#usize
        ok (Array.make 10#usize [ m1, m2, m3, m4, m5, m6, m7, m8, m9, m10 ])) := by
    unfold aspis_statement.poseidon24.pair_leaf_compress_24
    refine (bind_step_ok hIdx1).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice first) = .ok (Array.to_slice first) from rfl)).trans ?_
    refine (bind_step_ok hS2).trans ?_
    refine (bind_step_ok hIdx2).trans ?_
    refine (bind_step_ok (show lift (Array.to_slice second) = .ok (Array.to_slice second) from rfl)).trans ?_
    refine (bind_step_ok hS5).trans ?_
    cases occ <;> simp [occWord, st2, bind_ok]
  obtain ⟨st3, hst3, hst3Val⟩ := array_update_ok st2 22#usize occWord (by decide)
  obtain ⟨st4, hst4, hst4Val⟩ := array_update_ok st3 23#usize
    aspis_statement.poseidon24.PAIR_LEAF_COMPRESSION_TWEAK (by decide)
  obtain ⟨st5, hPerm, hCan5, hPermEq⟩ := permute24_client_spec st4
  have hStep : aspis_statement.poseidon24.pair_leaf_compress_24 first second occ =
      ok (Array.make 10#usize [
        st5.val[0]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[1]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[2]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[3]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[4]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[5]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[6]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[7]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[8]'(by have h := st5.property; change st5.val.length = 24 at h; omega),
        st5.val[9]'(by have h := st5.property; change st5.val.length = 24 at h; omega)]) := by
    refine hExec.trans ?_
    refine (bind_step_ok hst3).trans ?_
    refine (bind_step_ok hst4).trans ?_
    refine (bind_step_ok hPerm).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 0#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 1#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 2#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 3#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 4#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 5#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 6#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 7#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 8#usize (by decide))).trans ?_
    refine (bind_step_ok (array_index_usize_ok st5 9#usize (by decide))).trans ?_
    rfl
  obtain ⟨hDigEq, hDigCan⟩ := extract_digest_10_props st5 _ (Array.make_val _ _ _)
  refine ⟨_, hStep, hDigCan hCan5, ?_⟩
  rw [hDigEq, hPermEq, V2.Funds11.Poseidon24Ref.modelPairLeafCompress_eq_permute24]
  unfold digestOfState24 V2.Funds11.Poseidon24Ref.digestOfState24
  rw [perm_eq_ref_permute24]
  funext k
  apply congrFun (congrArg V2.Funds11.Poseidon24Ref.permute24 ?_) ⟨k.val, by omega⟩
  funext i
  unfold state24OfArray digest24OfArray
  have hfLen : first.val.length = 10 := first.property
  have hsLen : second.val.length = 10 := second.property
  have hTweak : aspis_statement.poseidon24.PAIR_LEAF_COMPRESSION_TWEAK.val = 0x41531006 := by
    unfold aspis_statement.poseidon24.PAIR_LEAF_COMPRESSION_TWEAK; rfl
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

end V2.ClientProof.Perm
