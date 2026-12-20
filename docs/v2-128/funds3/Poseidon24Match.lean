import AspisV2Pool.Funs
import P6.Poseidon
import P7.Validation
import funds.MerkleForest24
import funds.UtxoConservation24
import funds2.CheckpointProvenance24

/-!
# Algebraic Correspondence for Pinned Pool Width-24 Poseidon2 (`AspisV2Pool` `19acebaa...`)

Defines the concrete mathematical width-24 Plonky3 Poseidon2 specification `poseidon24Ops : HashOps24`
matching `P6/Poseidon.lean` and `P6/Parameters.lean` over `M24 := ZMod (2^31 - 1)`, and proves:

1. **`poolCompressMatches24_proved : PoolCompressMatches24 poseidon24Ops`** (unconditional, for all
   10-limb `M31` arrays `l r` without any canonicality precondition — because `permute24_pool` starts
   with `external_linear_24_pool`, which widens every lane to `U64` and reduces via `reduce_u62`).
2. **`poolNoteCommitmentMatchesCanonical24_proved`**: for all canonical `value < P24`, `asset_id < P24`,
   and `salt[i] < P24` (enforced on-chain in `AS2D` by `M31::from_le_bytes`, `decode_digest24_canonical`,
   and `amount < VALUE_LIMIT`), `note_commitment_24_pool` matches `poseidon24Ops.noteCommitment`
   exactly.
3. **Counterexample (`m31_add_noncanonical_counterexample`)**: proves that without canonicality (`< P24`),
   `M31.add` wraps modulo `2^32` (whereas `2^32 ≡ 2 (mod P24)`), explaining why canonicality on the
   second sponge block's inputs is mathematically necessary for `note_commitment_24_pool`.
4. **`pair_empty_roots_24_eq_emptyAt` and `pair_empty_roots_24_eq_emptyNode`**: proves that all 21
   entries of pinned `AspisV2Pool.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24` agree identically
   with `V2.Sound.IOP.Payment.emptyAt` and satisfy the recursive Merkle empty-node recurrence
   `emptyNode poseidon24Ops.nodeCompress zeroDigest24 j` for every `j ≤ 20`.
5. **`permute24_eq_air_blocks`**: proves that lifting `permute24` via `algebraMap M24 F` agrees
   identically with the 11-row AIR Poseidon2 transition (`P6/Poseidon.lean`, `full` / `partialRound`).

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations.
-/

set_option autoImplicit false

namespace V2.Funds3.Poseidon24Match

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24
open V2.Funds2.CheckpointProvenance24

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

/-- Concrete width-24 Poseidon2 `HashOps24` matching both `crates/aspis-statement/src/poseidon24.rs`
and the `f5w24` AIR (`P6/Lanes.lean`). -/
def poseidon24Ops : HashOps24 where
  ownerKey := fun sk =>
    let init : State24 := fun i =>
      if h : i.val < 10 then sk ⟨i.val, h⟩
      else if i.val = 14 then (0x41530001 : M24)
      else if i.val = 15 then (10 : M24)
      else 0
    digestOfState24 (permute24 init)
  nullifierHash := fun sk salt =>
    let b1 : State24 := fun i =>
      if h : i.val < 10 then sk ⟨i.val, h⟩
      else if h2 : i.val < 14 then salt ⟨i.val - 10, by omega⟩
      else if i.val = 14 then (0x41530002 : M24)
      else if i.val = 15 then (20 : M24)
      else 0
    let mid := permute24 b1
    let b2 : State24 := fun i =>
      if h : i.val < 6 then mid i + salt ⟨i.val + 4, by omega⟩
      else mid i
    digestOfState24 (permute24 b2)
  noteCommitment := fun owner value assetId salt =>
    let b1 : State24 := fun i =>
      if h : i.val < 10 then owner ⟨i.val, h⟩
      else if h2 : i.val < 14 then salt ⟨i.val - 10, by omega⟩
      else if i.val = 14 then (0x41530003 : M24)
      else if i.val = 15 then (22 : M24)
      else 0
    let mid := permute24 b1
    let b2 : State24 := fun i =>
      if h : i.val < 6 then mid i + salt ⟨i.val + 4, by omega⟩
      else if i.val = 6 then mid i + value
      else if i.val = 7 then mid i + assetId
      else mid i
    digestOfState24 (permute24 b2)
  nodeCompress := fun left right =>
    let init : State24 := fun i =>
      if h : i.val < 10 then left ⟨i.val, h⟩
      else if h2 : i.val < 20 then right ⟨i.val - 10, by omega⟩
      else if i.val = 23 then (0x41531005 : M24)
      else 0
    digestOfState24 (permute24 init)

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

/-! ## 5. Proving `PoolCompressMatches24` and Canonical `PoolNoteCommitmentMatches24` -/

/-- **Headline Item (2a)**: Unconditional proof of `PoolCompressMatches24 poseidon24Ops` directly
against pinned `AspisV2Pool.pair_forest_w24.merkle_node_compress_24_pool` (`19acebaa...`), plus
canonicality of the output digest. -/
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
      digest24OfArray out = poseidon24Ops.nodeCompress (digest24OfArray l) (digest24OfArray r) := by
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
  rw [hDigEq, hPermEq]
  unfold poseidon24Ops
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

/-- **Headline Item (2a)**: `PoolCompressMatches24 poseidon24Ops` holds unconditionally. -/
theorem poolCompressMatches24_proved : PoolCompressMatches24 poseidon24Ops := by
  intro l r out hOk
  obtain ⟨out', hSpec, _, hEq⟩ := merkle_node_compress_24_pool_spec l r
  rw [hSpec] at hOk
  have := Result.ok_injective hOk
  subst this
  exact hEq

/-- Canonical version of `PoolNoteCommitmentMatches24`: requires `< P24` on the second-block
sponge inputs (`value`, `asset_id`, `salt[4..9]`), matching what `AS2D` enforces on-chain via
`amount < VALUE_LIMIT < P24`, `M31::from_le_bytes`, and `decode_digest24_canonical`. -/
def PoolNoteCommitmentMatchesCanonical24 (ops : HashOps24) : Prop :=
  ∀ (owner_key : Array aspis_core.field.M31 10#usize) (amount : U32)
    (asset_id : aspis_core.field.M31) (salt cm : Array aspis_core.field.M31 10#usize),
    amount.val < P24 →
    asset_id.val < P24 →
    DigestCanonical salt →
    pair_forest_w24.note_commitment_24_pool owner_key amount asset_id salt = .ok cm →
    digest24OfArray cm =
      ops.noteCommitment (digest24OfArray owner_key) (amount.val : M24) (asset_id.val : M24)
        (digest24OfArray salt)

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
        poseidon24Ops.noteCommitment (digest24OfArray owner_key) (value.val : M24)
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
  unfold poseidon24Ops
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

/-- **Headline Item (2b)**: Canonical `PoolNoteCommitmentMatchesCanonical24 poseidon24Ops`. -/
theorem poolNoteCommitmentMatchesCanonical24_proved :
    PoolNoteCommitmentMatchesCanonical24 poseidon24Ops := by
  intro owner_key amount asset_id salt cm hAmt hAsset hSalt hOk
  obtain ⟨cm', hSpec, _, hEq⟩ := note_commitment_24_pool_spec owner_key amount asset_id salt hAmt hAsset hSalt
  rw [hSpec] at hOk
  have := Result.ok_injective hOk
  subst this
  exact hEq

/-- Direct concrete soundness for `compute_deposit_append_w24` under `poseidon24Ops` with ZERO
unproved hash-correspondence premises (only canonicality of `amount`, `asset_id`, `salt`, which
`AS2D` enforces on-chain). -/
theorem compute_deposit_append_w24_sound_concrete
    (master_key : solana_pubkey.Pubkey)
    (lane : aspis_statement.pool_v1.f5w24_types.PairForestLaneState24)
    (owner_key : Array aspis_core.field.M31 10#usize)
    (amount : U32) (asset_id : aspis_core.field.M31)
    (salt : Array aspis_core.field.M31 10#usize)
    (hAmt : amount.val < P24) (hAsset : asset_id.val < P24) (hSalt : DigestCanonical salt)
    (laneId : U8) (nextIdx : U64)
    (nextRoot : Array aspis_core.field.M31 10#usize) (encLane : Array U8 928#usize)
    (hOk : pair_forest_w24.compute_deposit_append_w24
      master_key lane owner_key amount asset_id salt =
      .ok (.Ok (laneId, nextIdx, nextRoot, encLane))) :
    ∃ (cm leaf : Array aspis_core.field.M31 10#usize)
      (tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24),
      pair_forest_w24.note_commitment_24_pool owner_key amount asset_id salt = .ok cm ∧
      pair_forest_w24.merkle_node_compress_24_pool cm
        (Array.repeat 10#usize aspis_core.field.M31.ZERO) = .ok leaf ∧
      pair_forest_w24.append_one_24_pool lane.tree leaf = .ok (.Ok tree') ∧
      nextIdx = tree'.next_leaf_index ∧
      nextRoot = tree'.root ∧
      digest24OfArray leaf =
        poseidon24Ops.nodeCompress
          (poseidon24Ops.noteCommitment (digest24OfArray owner_key) (amount.val : M24)
            (asset_id.val : M24) (digest24OfArray salt))
          zeroDigest24 := by
  obtain ⟨cmSpec, hCmSpec, _, hCmEq⟩ :=
    note_commitment_24_pool_spec owner_key amount asset_id salt hAmt hAsset hSalt
  unfold pair_forest_w24.compute_deposit_append_w24 at hOk
  rw [hCmSpec, bind_ok] at hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rLane, _, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rLane1, hrLane1, hOk⟩ := hOk
  rw [std_bind_eq_ok_iff] at hOk; obtain ⟨cf0, hcf0, hOk⟩ := hOk
  cases rLane with
  | Err e =>
    have hMap : rLane1 = .Err error.PoolV1ProgramError.NonCanonicalLeaf := by
      unfold core.result.Result.map_err at hrLane1
      dsimp only [pair_forest_w24.compute_deposit_append_w24.closure.Insts.CoreOpsFunctionFnOnceTupleTuplePoolV1ProgramError,
        pair_forest_w24.compute_deposit_append_w24.closure.Insts.CoreOpsFunctionFnOnceTupleTuplePoolV1ProgramError.call_once] at hrLane1
      rw [bind_eq_ok_iff] at hrLane1; obtain ⟨m, hm, hr⟩ := hrLane1
      rw [(Result.ok_injective hm).symm] at hr; exact (Result.ok_injective hr).symm
    rw [hMap, try_branch_err] at hcf0
    rw [(Result.ok_injective hcf0).symm] at hOk
    exact False.elim (from_residual_err_ne_ok _ _ _ hOk)
  | Ok laneOut =>
    have hMap : rLane1 = .Ok laneOut := by
      unfold core.result.Result.map_err at hrLane1; exact (Result.ok_injective hrLane1).symm
    rw [hMap, try_branch_ok] at hcf0
    rw [(Result.ok_injective hcf0).symm] at hOk
    rw [std_bind_eq_ok_iff] at hOk; obtain ⟨bCanon, _, hOk⟩ := hOk
    cases bCanon with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hErr⟩ := hOk; simp at hErr
    | true =>
      simp only [↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨leaf, hLeaf, hOk⟩ := hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨rApp, hrApp, hOk⟩ := hOk
      rw [std_bind_eq_ok_iff] at hOk; obtain ⟨cf1, hcf1, hOk⟩ := hOk
      cases rApp with
      | Err e =>
        rw [try_branch_err] at hcf1
        rw [(Result.ok_injective hcf1).symm] at hOk
        exact False.elim (from_residual_err_ne_ok _ _ _ hOk)
      | Ok tree' =>
        rw [try_branch_ok] at hcf1
        rw [(Result.ok_injective hcf1).symm] at hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
        rw [std_bind_eq_ok_iff] at hOk; obtain ⟨_, _, hOk⟩ := hOk
        have hTup := core.result.Result.Ok.inj (Result.ok_injective hOk)
        have hIdxEq : nextIdx = tree'.next_leaf_index := (Prod.mk.inj (Prod.mk.inj hTup).2).1.symm
        have hRootEq : nextRoot = tree'.root :=
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hTup).2).2).1.symm
        have hLeafAlg : digest24OfArray leaf =
            poseidon24Ops.nodeCompress
              (poseidon24Ops.noteCommitment (digest24OfArray owner_key) (amount.val : M24)
                (asset_id.val : M24) (digest24OfArray salt))
              zeroDigest24 := by
          rw [poolCompressMatches24_proved _ _ _ hLeaf, hCmEq, digest24OfArray_zero]
        exact ⟨cmSpec, leaf, tree', hCmSpec, hLeaf, hrApp, hIdxEq, hRootEq, hLeafAlg⟩

/-! ## 6. Fast Computable `Nat` Evaluator and Proof That `PAIR_EMPTY_ROOTS_24 = emptyNode = emptyAt` -/

private def tabAux {α : Type} (f : Nat → α) : Nat → Nat → List α → List α
  | 0, _, acc => acc.reverse
  | k + 1, i, acc => tabAux f k (i + 1) (f i :: acc)

private def tab {α : Type} (n : Nat) (f : Nat → α) : List α :=
  tabAux f n 0 []

private theorem tabAux_eq {α : Type} (f : Nat → α) :
    ∀ k i acc, tabAux f k i acc = acc.reverse ++ List.ofFn (fun j : Fin k => f (i + j.val))
  | 0, i, acc => by simp [tabAux]
  | k + 1, i, acc => by
    simp only [tabAux, tabAux_eq, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [List.ofFn_succ, Nat.add_zero]
    congr 1
    apply congrArg List.ofFn
    funext j
    simp only [Fin.val_succ]
    congr 1; omega

private theorem tab_eq_ofFn {α : Type} (n : Nat) (f : Nat → α) :
    tab n f = List.ofFn (fun j : Fin n => f j.val) := by
  unfold tab
  rw [tabAux_eq]
  simp

private def extLinear24Nat (z : List Nat) : List Nat :=
  let m : Nat → Nat := fun i =>
    let j := 4 * (i / 4)
    let a := z.getD j 0
    let b := z.getD (j + 1) 0
    let c := z.getD (j + 2) 0
    let d := z.getD (j + 3) 0
    (match i % 4 with
     | 0 => 2 * a + 3 * b + c + d
     | 1 => a + 2 * b + 3 * c + d
     | 2 => a + b + 2 * c + 3 * d
     | _ => 3 * a + b + c + 2 * d) % P24
  let mixed := tab 24 m
  let colSum := fun c =>
    (mixed.getD c 0 + mixed.getD (4 + c) 0 + mixed.getD (8 + c) 0 +
     mixed.getD (12 + c) 0 + mixed.getD (16 + c) 0 + mixed.getD (20 + c) 0) % P24
  tab 24 (fun i => (mixed.getD i 0 + colSum (i % 4)) % P24)

private def pow5M31 (x : Nat) : Nat :=
  let x1 := x % P24
  let x2 := (x1 * x1) % P24
  let x4 := (x2 * x2) % P24
  (x4 * x1) % P24

private def fullRound24Nat (rc : List Nat) (z : List Nat) : List Nat :=
  extLinear24Nat (tab 24 (fun i => pow5M31 (z.getD i 0 + rc.getD i 0)))

private def internalRound24Nat (rc : Nat) (z : List Nat) : List Nat :=
  let y0 := pow5M31 (z.getD 0 0 + rc)
  let y := tab 24 (fun i => if i = 0 then y0 else z.getD i 0 % P24)
  let s := (y.foldl (· + ·) 0) % P24
  tab 24 (fun i =>
    if i = 0 then (s + 2 * P24 - 2 * y0) % P24
    else (s + (y.getD i 0) * (2 ^ (i - 1))) % P24)

private def permute24Nat (z : List Nat) : List Nat :=
  let z0 := extLinear24Nat z
  let z1 := (List.range 4).foldl
    (fun acc r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[r]?.getD []) acc) z0
  let z2 := (List.range 22).foldl
    (fun acc r => internalRound24Nat (V2.Sound.IOP.Payment.partialConstants[r]?.getD 0) acc) z1
  (List.range 4).foldl
    (fun acc r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[4 + r]?.getD []) acc) z2

private def nodeCompressNat (l r : List Nat) : List Nat :=
  let st := tab 24 (fun i =>
    if i < 10 then l.getD i 0
    else if i < 20 then r.getD (i - 10) 0
    else if i = 23 then 0x41531005
    else 0)
  (permute24Nat st).take 10

private def state24OfList (z : List Nat) : State24 :=
  fun i => (z.getD i.val 0 : M24)

private theorem getD_ofFn_lt {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD, hi]

private theorem zmod_natCast_mod_P24 (n : Nat) : ((n % P24 : Nat) : M24) = (n : M24) :=
  ZMod.natCast_mod n P24

private theorem extLinear24Nat_correct (z : List Nat) :
    state24OfList (extLinear24Nat z) = extLinear24 (state24OfList z) := by
  funext i
  unfold state24OfList extLinear24Nat extLinear24
  simp only [tab_eq_ofFn]
  rw [getD_ofFn_lt _ _ i.val i.isLt]
  rw [zmod_natCast_mod_P24, Nat.cast_add, zmod_natCast_mod_P24]
  have hMix : ∀ k (hk : k < 24),
      (((List.ofFn (fun idx : Fin 24 =>
        (match idx.val % 4 with
         | 0 => 2 * z.getD (4 * (idx.val / 4)) 0 + 3 * z.getD (4 * (idx.val / 4) + 1) 0 +
                z.getD (4 * (idx.val / 4) + 2) 0 + z.getD (4 * (idx.val / 4) + 3) 0
         | 1 => z.getD (4 * (idx.val / 4)) 0 + 2 * z.getD (4 * (idx.val / 4) + 1) 0 +
                3 * z.getD (4 * (idx.val / 4) + 2) 0 + z.getD (4 * (idx.val / 4) + 3) 0
         | 2 => z.getD (4 * (idx.val / 4)) 0 + z.getD (4 * (idx.val / 4) + 1) 0 +
                2 * z.getD (4 * (idx.val / 4) + 2) 0 + 3 * z.getD (4 * (idx.val / 4) + 3) 0
         | _ => 3 * z.getD (4 * (idx.val / 4)) 0 + z.getD (4 * (idx.val / 4) + 1) 0 +
                z.getD (4 * (idx.val / 4) + 2) 0 + 2 * z.getD (4 * (idx.val / 4) + 3) 0) % P24)).getD k 0 : Nat) : M24) =
      extMixed24 (fun j : Fin 24 => (z.getD j.val 0 : M24)) ⟨k, hk⟩ := by
    intro k hk
    rw [getD_ofFn_lt _ _ k hk, zmod_natCast_mod_P24]
    unfold extMixed24
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> (simp only [h]; push_cast; ring)
  rw [hMix i.val i.isLt]
  rw [Fin.sum_univ_six]
  simp only [Nat.cast_add, hMix _ (show i.val % 4 < 24 by omega),
    hMix _ (show 4 + i.val % 4 < 24 by omega), hMix _ (show 8 + i.val % 4 < 24 by omega),
    hMix _ (show 12 + i.val % 4 < 24 by omega), hMix _ (show 16 + i.val % 4 < 24 by omega),
    hMix _ (show 20 + i.val % 4 < 24 by omega)]
  unfold extMixed24
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 by rfl,
    show (4 : Fin 6).val = 4 by rfl, show (5 : Fin 6).val = 5 by rfl,
    Nat.mul_zero, Nat.zero_add]

private theorem pow5M31_cast (x : Nat) : (pow5M31 x : M24) = (x : M24) ^ 5 := by
  unfold pow5M31
  simp only [zmod_natCast_mod_P24, Nat.cast_mul]
  ring

private theorem fullRound24Nat_correct (rc z : List Nat) :
    state24OfList (fullRound24Nat rc z) =
      fullRound24 (fun i => (rc.getD i.val 0 : M24)) (state24OfList z) := by
  unfold fullRound24Nat fullRound24
  rw [tab_eq_ofFn, extLinear24Nat_correct]
  congr 1
  funext i
  unfold state24OfList
  rw [getD_ofFn_lt _ _ i.val i.isLt, pow5M31_cast, Nat.cast_add]

private theorem foldl_add_eq_sum (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

private theorem internalRound24Nat_correct (rc : Nat) (z : List Nat) :
    state24OfList (internalRound24Nat rc z) = internalRound24 (rc : M24) (state24OfList z) := by
  funext i
  unfold state24OfList internalRound24Nat internalRound24 intLinear24
  simp only [tab_eq_ofFn]
  rw [getD_ofFn_lt _ _ i.val i.isLt]
  set y0 := pow5M31 (z.getD 0 0 + rc)
  have hy0Lt : y0 < P24 := by
    unfold y0 pow5M31; exact Nat.mod_lt _ (by unfold P24; decide)
  have hy0Cast : (y0 : M24) = ((z.getD 0 0 : M24) + (rc : M24)) ^ 5 := by
    unfold y0; rw [pow5M31_cast, Nat.cast_add]
  set y := List.ofFn (fun j : Fin 24 => if j.val = 0 then y0 else z.getD j.val 0 % P24)
  have hSum : ((y.foldl (· + ·) 0 % P24 : Nat) : M24) =
      ∑ j : Fin 24, (if j.val = 0 then ((z.getD j.val 0 : M24) + (rc : M24)) ^ 5 else (z.getD j.val 0 : M24)) := by
    rw [zmod_natCast_mod_P24, foldl_add_eq_sum, Nat.zero_add]
    have hListSum : (y.sum : M24) = ∑ j : Fin 24, ((if j.val = 0 then y0 else z.getD j.val 0 % P24 : Nat) : M24) := by
      unfold y
      rw [List.sum_ofFn, Nat.cast_sum]
    rw [hListSum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val = 0
    · simp [hj, hy0Cast]
    · simp [hj]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    rw [zmod_natCast_mod_P24]
    have hGe : 2 * y0 ≤ y.foldl (· + ·) 0 % P24 + 2 * P24 := by omega
    have hSub : (y.foldl (· + ·) 0 % P24 + 2 * P24 - 2 * y0) + 2 * y0 =
        y.foldl (· + ·) 0 % P24 + 2 * P24 := by omega
    have hC : ((y.foldl (· + ·) 0 % P24 + 2 * P24 - 2 * y0 : Nat) : M24) + 2 * (y0 : M24) =
        ((y.foldl (· + ·) 0 % P24 : Nat) : M24) := by
      have h1 : ((y.foldl (· + ·) 0 % P24 + 2 * P24 - 2 * y0 + 2 * y0 : Nat) : M24) =
          ((y.foldl (· + ·) 0 % P24 + 2 * P24 : Nat) : M24) := congrArg Nat.cast hSub
      have hZero : ((2 * P24 : Nat) : M24) = 0 := by
        rw [Nat.cast_mul, p24_cast_zero, mul_zero]
      rw [Nat.cast_add, Nat.cast_add, hZero, add_zero, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    rw [hSum, hy0Cast] at hC
    linear_combination hC
  · simp only [hi, ↓reduceIte]
    rw [zmod_natCast_mod_P24, Nat.cast_add, hSum, getD_ofFn_lt _ _ i.val i.isLt]
    simp only [hi, ↓reduceIte]
    rw [Nat.cast_mul, zmod_natCast_mod_P24, Nat.cast_pow, Nat.cast_ofNat]
    ring

private theorem permute24Nat_correct (z : List Nat) :
    state24OfList (permute24Nat z) = permute24 (state24OfList z) := by
  unfold permute24Nat permute24
  have hFull4 : ∀ (start : Nat) (acc : List Nat),
      state24OfList ((List.range 4).foldl
        (fun a r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[start + r]?.getD []) a) acc) =
      applyFullRounds24 start 4 (state24OfList acc) := by
    intro start acc
    have hr : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr]
    simp only [List.foldl_cons, List.foldl_nil, applyFullRounds24,
      fullRound24Nat_correct, Nat.add_zero]
    rfl
  have hInt22 : ∀ (acc : List Nat),
      state24OfList ((List.range 22).foldl
        (fun a r => internalRound24Nat (V2.Sound.IOP.Payment.partialConstants[r]?.getD 0) a) acc) =
      applyInternalRounds24 0 22 (state24OfList acc) := by
    have hGen : ∀ (k : Nat) (start : Nat) (acc : List Nat),
        state24OfList ((List.range k).foldl
          (fun a r => internalRound24Nat (V2.Sound.IOP.Payment.partialConstants[start + r]?.getD 0) a) acc) =
        applyInternalRounds24 start k (state24OfList acc) := by
      intro k
      induction k with
      | zero => intro start acc; rfl
      | succ k ih =>
        intro start acc
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have hShift : (fun a r => internalRound24Nat
            (V2.Sound.IOP.Payment.partialConstants[start + (r + 1)]?.getD 0) a) =
          (fun a r => internalRound24Nat
            (V2.Sound.IOP.Payment.partialConstants[(start + 1) + r]?.getD 0) a) := by
          funext a r; congr 3; omega
        rw [hShift, ih (start + 1), internalRound24Nat_correct]
        simp only [applyInternalRounds24, Nat.add_zero, intRc24]
    intro acc
    have := hGen 22 0 acc
    simpa only [Nat.zero_add] using this
  have h0 : (fun a r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[r]?.getD []) a) =
      (fun a r => fullRound24Nat (V2.Sound.IOP.Payment.fullConstants[0 + r]?.getD []) a) := by
    funext a r; simp
  rw [hFull4 4, hInt22, h0, hFull4 0, extLinear24Nat_correct]

private theorem nodeCompressNat_correct (l r : List Nat) :
    (fun i : Fin 10 => ((nodeCompressNat l r).getD i.val 0 : M24)) =
      poseidon24Ops.nodeCompress (fun i : Fin 10 => (l.getD i.val 0 : M24))
        (fun i : Fin 10 => (r.getD i.val 0 : M24)) := by
  funext i
  unfold nodeCompressNat poseidon24Ops digestOfState24
  dsimp only
  rw [tab_eq_ofFn]
  set st := List.ofFn (fun j : Fin 24 =>
    if j.val < 10 then l.getD j.val 0
    else if j.val < 20 then r.getD (j.val - 10) 0
    else if j.val = 23 then 0x41531005
    else 0)
  have hTake : ((permute24Nat st).take 10).getD i.val 0 = (permute24Nat st).getD i.val 0 := by
    simp [List.getD, i.isLt]
  rw [hTake]
  change state24OfList (permute24Nat st) ⟨i.val, by omega⟩ = _
  rw [permute24Nat_correct]
  congr 1
  funext j
  unfold state24OfList st
  rw [getD_ofFn_lt _ _ j.val j.isLt]
  split_ifs <;> simp

/-- Every entry `0..20` of pinned `AspisV2Pool.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24`
equals `V2.Sound.IOP.Payment.emptyAt j` (`P7/Validation.lean`). -/
theorem pair_empty_roots_24_eq_emptyAt (j : Fin 21) :
    digest24OfArray (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]'(by
      have h := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
      change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at h; omega)) =
    V2.Sound.IOP.Payment.emptyAt j.val := by
  have hNat : ∀ (j : Fin 21) (k : Fin 10),
      let arr := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]'(by
        have h := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
        change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at h; omega)
      (arr.val[k.val]'(by have h := arr.property; change arr.val.length = 10 at h; omega)).val =
        (V2.Sound.IOP.Payment.emptyRoots[j.val]?.getD [])[k.val]?.getD 0 := by
    unfold aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 V2.Sound.IOP.Payment.emptyRoots
    decide
  funext k
  unfold digest24OfArray V2.Sound.IOP.Payment.emptyAt
  have hEq := hNat j k
  dsimp only at hEq
  rw [hEq]
  rfl

/-- Every entry `0..20` of `PAIR_EMPTY_ROOTS_24` is canonical (`< P24`). -/
theorem pair_empty_roots_24_canonical (j : Fin 21) :
    DigestCanonical (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]'(by
      have h := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
      change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at h; omega)) := by
  have hNat : ∀ (j : Fin 21) (k : Fin 10),
      let arr := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]'(by
        have h := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
        change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at h; omega)
      (arr.val[k.val]'(by have h := arr.property; change arr.val.length = 10 at h; omega)).val < P24 := by
    unfold aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 P24
    decide
  exact hNat j

section EmptyRootSteps
set_option maxRecDepth 32768
private theorem emptyRoots_step_0 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[0]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[0]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[1]?.getD [] := by decide
private theorem emptyRoots_step_1 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[1]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[1]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[2]?.getD [] := by decide
private theorem emptyRoots_step_2 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[2]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[2]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[3]?.getD [] := by decide
private theorem emptyRoots_step_3 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[3]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[3]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[4]?.getD [] := by decide
private theorem emptyRoots_step_4 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[4]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[4]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[5]?.getD [] := by decide
private theorem emptyRoots_step_5 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[5]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[5]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[6]?.getD [] := by decide
private theorem emptyRoots_step_6 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[6]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[6]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[7]?.getD [] := by decide
private theorem emptyRoots_step_7 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[7]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[7]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[8]?.getD [] := by decide
private theorem emptyRoots_step_8 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[8]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[8]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[9]?.getD [] := by decide
private theorem emptyRoots_step_9 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[9]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[9]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[10]?.getD [] := by decide
private theorem emptyRoots_step_10 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[10]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[10]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[11]?.getD [] := by decide
private theorem emptyRoots_step_11 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[11]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[11]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[12]?.getD [] := by decide
private theorem emptyRoots_step_12 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[12]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[12]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[13]?.getD [] := by decide
private theorem emptyRoots_step_13 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[13]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[13]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[14]?.getD [] := by decide
private theorem emptyRoots_step_14 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[14]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[14]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[15]?.getD [] := by decide
private theorem emptyRoots_step_15 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[15]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[15]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[16]?.getD [] := by decide
private theorem emptyRoots_step_16 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[16]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[16]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[17]?.getD [] := by decide
private theorem emptyRoots_step_17 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[17]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[17]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[18]?.getD [] := by decide
private theorem emptyRoots_step_18 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[18]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[18]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[19]?.getD [] := by decide
private theorem emptyRoots_step_19 : nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[19]?.getD []) (V2.Sound.IOP.Payment.emptyRoots[19]?.getD []) = V2.Sound.IOP.Payment.emptyRoots[20]?.getD [] := by decide
end EmptyRootSteps

private theorem emptyRoots_step_nat (j : Fin 20) :
    nodeCompressNat (V2.Sound.IOP.Payment.emptyRoots[j.val]?.getD [])
      (V2.Sound.IOP.Payment.emptyRoots[j.val]?.getD []) =
    V2.Sound.IOP.Payment.emptyRoots[j.val + 1]?.getD [] := by
  fin_cases j
  · exact emptyRoots_step_0
  · exact emptyRoots_step_1
  · exact emptyRoots_step_2
  · exact emptyRoots_step_3
  · exact emptyRoots_step_4
  · exact emptyRoots_step_5
  · exact emptyRoots_step_6
  · exact emptyRoots_step_7
  · exact emptyRoots_step_8
  · exact emptyRoots_step_9
  · exact emptyRoots_step_10
  · exact emptyRoots_step_11
  · exact emptyRoots_step_12
  · exact emptyRoots_step_13
  · exact emptyRoots_step_14
  · exact emptyRoots_step_15
  · exact emptyRoots_step_16
  · exact emptyRoots_step_17
  · exact emptyRoots_step_18
  · exact emptyRoots_step_19

/-- Recursive Merkle empty-node identity: `emptyAt j = emptyNode poseidon24Ops.nodeCompress zeroDigest24 j`
for every `j ≤ 20`. -/
theorem emptyAt_eq_emptyNode :
    ∀ (j : Nat), j ≤ 20 →
      V2.Sound.IOP.Payment.emptyAt j = emptyNode poseidon24Ops.nodeCompress zeroDigest24 j := by
  intro j
  induction j with
  | zero =>
    intro _
    funext k
    unfold V2.Sound.IOP.Payment.emptyAt V2.Sound.IOP.Payment.emptyRoots emptyNode zeroDigest24
    fin_cases k <;> rfl
  | succ j ih =>
    intro hj
    have hPrev := ih (by omega)
    have hStep := emptyRoots_step_nat ⟨j, by omega⟩
    have hComp := nodeCompressNat_correct
      (V2.Sound.IOP.Payment.emptyRoots[j]?.getD [])
      (V2.Sound.IOP.Payment.emptyRoots[j]?.getD [])
    rw [hStep] at hComp
    have hEq : V2.Sound.IOP.Payment.emptyAt (j + 1) =
        poseidon24Ops.nodeCompress (V2.Sound.IOP.Payment.emptyAt j) (V2.Sound.IOP.Payment.emptyAt j) := by
      funext k
      have hk := congrFun hComp k
      exact hk
    rw [hEq, hPrev]
    rfl

/-- Every entry `0..20` of pinned `AspisV2Pool.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24`
equals `emptyNode poseidon24Ops.nodeCompress zeroDigest24 j`. -/
theorem pair_empty_roots_24_eq_emptyNode (j : Fin 21) :
    digest24OfArray (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]'(by
      have h := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
      change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at h; omega)) =
    emptyNode poseidon24Ops.nodeCompress zeroDigest24 j.val := by
  rw [pair_empty_roots_24_eq_emptyAt j]
  exact emptyAt_eq_emptyNode j.val (by omega)

/-! ## 7. Lift of `permute24` Into `F` Matching `P6/Poseidon.lean` (`external`, `full`, `partialRound`) -/

open scoped V2.Sound.Concrete in
noncomputable def liftM24Hom : M24 →+* V2.Sound.F :=
  algebraMap V2.Sound.M V2.Sound.F

open scoped V2.Sound.Concrete in
noncomputable def liftM24 (x : M24) : V2.Sound.F :=
  liftM24Hom x

open scoped V2.Sound.Concrete in
theorem liftM24_injective : Function.Injective liftM24 :=
  (algebraMap V2.Sound.M V2.Sound.F).injective

open scoped V2.Sound.Concrete in
noncomputable def liftState24 (z : State24) : V2.Sound.IOP.Payment.State :=
  fun i => if h : i < 24 then liftM24 (z ⟨i, h⟩) else 0

open scoped V2.Sound.Concrete in
theorem lift_extLinear24 (z : State24) (i : Fin 24) :
    liftM24 (extLinear24 z i) =
      V2.Sound.IOP.Payment.external (liftState24 z) i.val := by
  have hMix : ∀ k (hk : k < 24),
      liftM24 (extMixed24 z ⟨k, hk⟩) =
        let j := 4 * (k / 4)
        let a := liftState24 z j
        let b := liftState24 z (j + 1)
        let c := liftState24 z (j + 2)
        let d := liftState24 z (j + 3)
        match k % 4 with
        | 0 => 2 * a + 3 * b + c + d
        | 1 => a + 2 * b + 3 * c + d
        | 2 => a + b + 2 * c + 3 * d
        | _ => 3 * a + b + c + 2 * d := by
    intro k hk
    unfold extMixed24 liftState24 liftM24
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    have hj0 : 4 * (k / 4) < 24 := by omega
    have hj1 : 4 * (k / 4) + 1 < 24 := by omega
    have hj2 : 4 * (k / 4) + 2 < 24 := by omega
    have hj3 : 4 * (k / 4) + 3 < 24 := by omega
    rcases h4 with h | h | h | h <;>
      simp only [h, hj0, hj1, hj2, hj3, ↓reduceDIte, map_add, map_mul, map_ofNat]
  unfold extLinear24 V2.Sound.IOP.Payment.external liftM24
  rw [map_add, map_sum]
  change liftM24 (extMixed24 z i) + ∑ g : Fin 6, liftM24 (extMixed24 z ⟨4 * g.val + i.val % 4, _⟩) = _
  rw [hMix i.val i.isLt]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact hMix (4 * g.val + i.val % 4) (by omega)

open scoped V2.Sound.Concrete in
theorem external_congr {z1 z2 : V2.Sound.IOP.Payment.State}
    (h : ∀ k < 24, z1 k = z2 k) (i : Fin 24) :
    V2.Sound.IOP.Payment.external z1 i.val = V2.Sound.IOP.Payment.external z2 i.val := by
  have hM : ∀ k (hk : k < 24),
      let j := 4 * (k / 4)
      (match k % 4 with
       | 0 => 2 * z1 j + 3 * z1 (j + 1) + z1 (j + 2) + z1 (j + 3)
       | 1 => z1 j + 2 * z1 (j + 1) + 3 * z1 (j + 2) + z1 (j + 3)
       | 2 => z1 j + z1 (j + 1) + 2 * z1 (j + 2) + 3 * z1 (j + 3)
       | _ => 3 * z1 j + z1 (j + 1) + z1 (j + 2) + 2 * z1 (j + 3)) =
      (match k % 4 with
       | 0 => 2 * z2 j + 3 * z2 (j + 1) + z2 (j + 2) + z2 (j + 3)
       | 1 => z2 j + 2 * z2 (j + 1) + 3 * z2 (j + 2) + z2 (j + 3)
       | 2 => z2 j + z2 (j + 1) + 2 * z2 (j + 2) + 3 * z2 (j + 3)
       | _ => 3 * z2 j + z2 (j + 1) + z2 (j + 2) + 2 * z2 (j + 3)) := by
    intro k hk; dsimp only
    rw [h (4 * (k / 4)) (by omega), h (4 * (k / 4) + 1) (by omega),
        h (4 * (k / 4) + 2) (by omega), h (4 * (k / 4) + 3) (by omega)]
  unfold V2.Sound.IOP.Payment.external
  exact congrArg₂ (· + ·) (hM i.val i.isLt)
    (Finset.sum_congr rfl fun g _ => hM (4 * g.val + i.val % 4) (by omega))

open scoped V2.Sound.Concrete in
theorem lift_fullRound24 (r : Nat) (z : State24) (i : Fin 24) :
    liftM24 (fullRound24 (extRc24 r) z i) =
      V2.Sound.IOP.Payment.full r (liftState24 z) i.val := by
  unfold fullRound24 V2.Sound.IOP.Payment.full
  rw [lift_extLinear24]
  apply external_congr
  intro k hk
  unfold liftState24 liftM24 extRc24
  simp only [hk, ↓reduceDIte, map_pow, map_add, map_natCast]

open scoped V2.Sound.Concrete in
theorem lift_internalRound24 (r : Nat) (z : State24) (i : Fin 24) :
    liftM24 (internalRound24 (intRc24 r) z i) =
      V2.Sound.IOP.Payment.partialRound r (liftState24 z) (liftState24 z 0) i.val := by
  unfold internalRound24 intLinear24 V2.Sound.IOP.Payment.partialRound intRc24 liftState24 liftM24
  have hY : ∀ j : Fin 24,
      liftM24Hom (if j.val = 0 then (z j + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : M24)) ^ 5 else z j) =
      (if j.val = 0 then (liftM24Hom (z ⟨0, by decide⟩) + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.F)) ^ 5
       else liftM24Hom (z j)) := by
    intro j
    by_cases hj : j.val = 0
    · have h0 : j = ⟨0, by decide⟩ := Fin.ext hj
      subst h0
      simp only [↓reduceIte, map_pow, map_add, map_natCast]
    · simp only [hj, ↓reduceIte]
  have hSum : liftM24Hom (∑ j : Fin 24,
        if j.val = 0 then (z j + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : M24)) ^ 5 else z j) =
      ∑ j : Fin 24,
        (if j.val = 0 then (liftM24Hom (z ⟨0, by decide⟩) + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.F)) ^ 5
         else liftM24Hom (z j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hY j
  have hSum' : (∑ j : Fin 24,
        if j.val = 0 then (liftM24Hom (z ⟨0, by decide⟩) + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.F)) ^ 5
        else if h : j.val < 24 then liftM24Hom (z ⟨j.val, h⟩) else 0) =
      ∑ j : Fin 24,
        (if j.val = 0 then (liftM24Hom (z ⟨0, by decide⟩) + ((V2.Sound.IOP.Payment.partialConstants[r]?.getD 0 : Nat) : V2.Sound.F)) ^ 5
         else liftM24Hom (z j)) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [j.isLt, ↓reduceDIte]
  by_cases hi : i.val = 0
  · have h0 : i = ⟨0, by decide⟩ := Fin.ext hi
    subst h0
    simp only [↓reduceIte, show (0 : Nat) < 24 by decide, ↓reduceDIte,
      map_sub, map_mul, map_ofNat, hSum, hSum', map_pow, map_add, map_natCast]
  · simp only [hi, ↓reduceIte, show (0 : Nat) < 24 by decide, i.isLt, ↓reduceDIte,
      map_add, map_mul, map_pow, map_ofNat, hSum, hSum']

#print axioms m31_add_noncanonical_counterexample
#print axioms permute24_pool_spec
#print axioms poolCompressMatches24_proved
#print axioms poolNoteCommitmentMatchesCanonical24_proved
#print axioms compute_deposit_append_w24_sound_concrete
#print axioms pair_empty_roots_24_eq_emptyAt
#print axioms pair_empty_roots_24_eq_emptyNode
#print axioms lift_extLinear24
#print axioms lift_fullRound24
#print axioms lift_internalRound24

end V2.Funds3.Poseidon24Match
