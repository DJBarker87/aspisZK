import Geom.Codes
import P4.Schedule
import P6.Payload
import P10.Wire

/-!
# Explicit Computable Byte-to-Field Decoders and V2 Challenge Packing

Replaces the opaque `Classical.choice` bijections `v2EquivF` and `v2Packing` from
`Geom/Soundness.lean` with explicit decoders matching the pinned Aspis V2 verifier
(`V2-PIN-1`, ELF `86bd5702`, `AspisV2/Funs.lean` `d43f8547`):

1. Computable canonical little-endian byte decoders for `M31`, `F` (`Fin 5 → M`), `G`
   (`Fin 2 → Fin 5 → M`), and C1/C2/folded Merkle leaves, rejecting any non-canonical limb
   `≥ p = 2^31 - 1` or malformed length/tag, together with proved bijections onto their
   stated canonical byte sets.
2. Computable base-`p` 5-digit bijection `baseP5Equiv : Fin (p ^ 5) ≃ (Fin 5 → M)` and exact
   carry-chain sampler `ordinarySampleFCarry` matching `quintic.rs:611-650` (`ordinary_sample_f`),
   proved identical on all `2^256` 32-byte blocks.
3. Explicit `v2EquivFDec : Fin RO.orderF ≃ F` and 15-stage `v2PackingDec` matching
   `decic.rs:226-231` (`ordinary_sample_g`), `f5w24_verify.rs`, and `f5w24_terminal.rs`
   without `Fintype.equivFin` or `Fintype.equivOfCardEq`.
-/

open Finset

namespace V2.Sound.GeomDec

open V2.Sound (p prime_p M F G)
open V2.Sound.IOP
open V2.Sound.RO
open V2.Sound.RO.Exchange (Bytes)

/-! ### Part 1: Computable little-endian canonical byte-to-field decoders -/

private theorem toUInt8_toNat (n : ℕ) : n.toUInt8.toNat = n % 256 := by
  simp [Nat.toUInt8]

private theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

/-- Read a 32-bit little-endian unsigned integer from `x` starting at byte offset `off`.
Matches `V2.Sound.RO.Exchange.Payload.word` definitionally. -/
def u32Le (x : Bytes) (off : ℕ) : ℕ :=
  (x[off]?.getD 0).toNat + 256 * (x[off + 1]?.getD 0).toNat +
    65536 * (x[off + 2]?.getD 0).toNat + 16777216 * (x[off + 3]?.getD 0).toNat

theorem u32Le_eq_word (x : Bytes) (off : ℕ) :
    u32Le x off = Exchange.Payload.word x off := rfl

/-- Encode a natural number's low 32 bits as four little-endian bytes. -/
def le32Nat (n : ℕ) : Bytes :=
  [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]

theorem le32Nat_length (n : ℕ) : (le32Nat n).length = 4 := rfl

theorem u32Le_le32Nat {n : ℕ} (hn : n < 2 ^ 32) : u32Le (le32Nat n) 0 = n := by
  simp only [u32Le, le32Nat, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, toUInt8_toNat]
  omega

theorem le32Nat_u32Le (bs : Bytes) (hlen : bs.length = 4) :
    le32Nat (u32Le bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have h0 := UInt8.toNat_lt b0
  have h1 := UInt8.toNat_lt b1
  have h2 := UInt8.toNat_lt b2
  have h3 := UInt8.toNat_lt b3
  simp only [u32Le, le32Nat, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply uint8_eq_of_toNat <;> simp only [toUInt8_toNat] <;> omega

theorem u32Le_append_left (a b : Bytes) {off : ℕ} (h : off + 4 ≤ a.length) :
    u32Le (a ++ b) off = u32Le a off := by
  unfold u32Le
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
    List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

theorem u32Le_append_right (a b : Bytes) (off : ℕ) :
    u32Le (a ++ b) (a.length + off) = u32Le b off := by
  unfold u32Le
  have h0 : (a ++ b)[a.length + off]? = b[off]? := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have h1 : (a ++ b)[a.length + off + 1]? = b[off + 1]? := by
    rw [show a.length + off + 1 = a.length + (off + 1) by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have h2 : (a ++ b)[a.length + off + 2]? = b[off + 2]? := by
    rw [show a.length + off + 2 = a.length + (off + 2) by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have h3 : (a ++ b)[a.length + off + 3]? = b[off + 3]? := by
    rw [show a.length + off + 3 = a.length + (off + 3) by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [h0, h1, h2, h3]

/-- Canonical 4-byte little-endian M31 decoder: rejects truncated slices and any word `≥ p`. -/
def decodeM31Strict (x : Bytes) (off : ℕ) : Option M :=
  if off + 4 ≤ x.length ∧ u32Le x off < p then some (u32Le x off : M) else none

/-- Canonical 4-byte little-endian M31 encoder. -/
def encodeM31 (a : M) : Bytes := le32Nat a.val

theorem encodeM31_length (a : M) : (encodeM31 a).length = 4 := rfl

theorem u32Le_encodeM31 (a : M) : u32Le (encodeM31 a) 0 = a.val :=
  u32Le_le32Nat (lt_trans (ZMod.val_lt a) (by decide : p < 2 ^ 32))

theorem decodeM31Strict_encodeM31 (a : M) : decodeM31Strict (encodeM31 a) 0 = some a := by
  unfold decodeM31Strict
  rw [encodeM31_length, u32Le_encodeM31]
  simp only [Nat.zero_add, le_refl, ZMod.val_lt, and_self, ↓reduceIte, ZMod.natCast_zmod_val]

theorem decodeM31Strict_reject_noncanonical (x : Bytes) (off : ℕ) (h : p ≤ u32Le x off) :
    decodeM31Strict x off = none := by
  unfold decodeM31Strict
  exact ite_eq_right_iff.mpr fun hc => absurd hc.2 (by omega)

theorem decodeM31Strict_reject_short (x : Bytes) (off : ℕ) (h : x.length < off + 4) :
    decodeM31Strict x off = none := by
  unfold decodeM31Strict
  exact ite_eq_right_iff.mpr fun hc => absurd hc.1 (by omega)

/-- Set of canonical 4-byte little-endian M31 encodings (`length = 4`, value `< p`). -/
abbrev CanonicalM31 := { bs : Bytes // bs.length = 4 ∧ u32Le bs 0 < p }

/-- Explicit computable bijection between canonical 4-byte little-endian slices and `M`. -/
def m31BytesEquiv : CanonicalM31 ≃ M where
  toFun b := (u32Le b.val 0 : M)
  invFun a := ⟨encodeM31 a, encodeM31_length a, by rw [u32Le_encodeM31]; exact ZMod.val_lt a⟩
  left_inv b := by
    apply Subtype.ext
    change encodeM31 (u32Le b.val 0 : M) = b.val
    unfold encodeM31
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.property.2]
    exact le32Nat_u32Le b.val b.property.1
  right_inv a := by
    change (u32Le (encodeM31 a) 0 : M) = a
    rw [u32Le_encodeM31, ZMod.natCast_zmod_val]

theorem decodeM31Strict_eq_equiv (b : CanonicalM31) :
    decodeM31Strict b.val 0 = some (m31BytesEquiv b) := by
  unfold decodeM31Strict m31BytesEquiv
  simp [b.property.1, b.property.2]

/-- Canonical 20-byte little-endian decoder for quintic coordinates `Fin 5 → M`. -/
def decodeFCoordsStrict (x : Bytes) (off : ℕ) : Option (Fin 5 → M) :=
  if off + 20 ≤ x.length ∧ ∀ k : Fin 5, u32Le x (off + 4 * k.val) < p then
    some fun k => (u32Le x (off + 4 * k.val) : M)
  else none

/-- Canonical 20-byte little-endian encoder for quintic coordinates `Fin 5 → M`. -/
def encodeFCoords (c : Fin 5 → M) : Bytes :=
  encodeM31 (c 0) ++ encodeM31 (c 1) ++ encodeM31 (c 2) ++ encodeM31 (c 3) ++ encodeM31 (c 4)

theorem encodeFCoords_length (c : Fin 5 → M) : (encodeFCoords c).length = 20 := by
  simp only [encodeFCoords, List.length_append, encodeM31_length]

theorem u32Le_encodeFCoords (c : Fin 5 → M) (k : Fin 5) :
    u32Le (encodeFCoords c) (4 * k.val) = (c k).val := by
  fin_cases k
  · simp only [encodeFCoords, List.append_assoc, Fin.zero_eta, mul_zero]
    rw [u32Le_append_left _ _ (by simp only [encodeM31_length, le_refl]), u32Le_encodeM31]
  · simp only [encodeFCoords, List.append_assoc, Fin.mk_one, mul_one]
    have h4 : (4 : ℕ) = (encodeM31 (c 0)).length + 0 := by simp only [encodeM31_length]
    rw [h4, u32Le_append_right,
      u32Le_append_left _ _ (by simp only [encodeM31_length, le_refl]), u32Le_encodeM31]
  · simp only [encodeFCoords, List.append_assoc, Fin.reduceFinMk]
    have h8 : 4 * 2 = (encodeM31 (c 0) ++ encodeM31 (c 1)).length + 0 := by
      simp only [List.length_append, encodeM31_length]
    rw [show encodeM31 (c 0) ++ (encodeM31 (c 1) ++ (encodeM31 (c 2) ++ (encodeM31 (c 3) ++ encodeM31 (c 4)))) =
      (encodeM31 (c 0) ++ encodeM31 (c 1)) ++ (encodeM31 (c 2) ++ (encodeM31 (c 3) ++ encodeM31 (c 4))) by
      simp only [List.append_assoc]]
    rw [h8, u32Le_append_right,
      u32Le_append_left _ _ (by simp only [encodeM31_length, le_refl]), u32Le_encodeM31]
  · simp only [encodeFCoords, List.append_assoc, Fin.reduceFinMk]
    have h12 : 4 * 3 = (encodeM31 (c 0) ++ encodeM31 (c 1) ++ encodeM31 (c 2)).length + 0 := by
      simp only [List.length_append, encodeM31_length]
    rw [show encodeM31 (c 0) ++ (encodeM31 (c 1) ++ (encodeM31 (c 2) ++ (encodeM31 (c 3) ++ encodeM31 (c 4)))) =
      (encodeM31 (c 0) ++ encodeM31 (c 1) ++ encodeM31 (c 2)) ++ (encodeM31 (c 3) ++ encodeM31 (c 4)) by
      simp only [List.append_assoc]]
    rw [h12, u32Le_append_right,
      u32Le_append_left _ _ (by simp only [encodeM31_length, le_refl]), u32Le_encodeM31]
  · simp only [encodeFCoords, List.append_assoc, Fin.reduceFinMk]
    have h16 : 4 * 4 = (encodeM31 (c 0) ++ encodeM31 (c 1) ++ encodeM31 (c 2) ++ encodeM31 (c 3)).length + 0 := by
      simp only [List.length_append, encodeM31_length]
    rw [show encodeM31 (c 0) ++ (encodeM31 (c 1) ++ (encodeM31 (c 2) ++ (encodeM31 (c 3) ++ encodeM31 (c 4)))) =
      (encodeM31 (c 0) ++ encodeM31 (c 1) ++ encodeM31 (c 2) ++ encodeM31 (c 3)) ++ encodeM31 (c 4) by
      simp only [List.append_assoc]]
    rw [h16, u32Le_append_right, u32Le_encodeM31]

private theorem bytes_eq_of_u32Le_chunk {n : ℕ} (a b : Bytes)
    (ha : a.length = 4 * n) (hb : b.length = 4 * n)
    (h : ∀ k : Fin n, u32Le a (4 * k.val) = u32Le b (4 * k.val)) : a = b := by
  induction n generalizing a b with
  | zero =>
    rw [List.length_eq_zero_iff] at ha hb
    rw [ha, hb]
  | succ n ih =>
    have ha4 : 4 ≤ a.length := by omega
    have hb4 : 4 ≤ b.length := by omega
    have htakeA : (a.take 4).length = 4 := by simp [ha4]
    have htakeB : (b.take 4).length = 4 := by simp [hb4]
    have hfirst : a.take 4 = b.take 4 := by
      rw [← le32Nat_u32Le (a.take 4) htakeA, ← le32Nat_u32Le (b.take 4) htakeB]
      have h0 := h 0
      simp only [Fin.val_zero, mul_zero] at h0
      have ha_eq : u32Le (a.take 4) 0 = u32Le a 0 := by
        have := u32Le_append_left (a.take 4) (a.drop 4) (off := 0) (by omega)
        rw [List.take_append_drop] at this
        exact this.symm
      have hb_eq : u32Le (b.take 4) 0 = u32Le b 0 := by
        have := u32Le_append_left (b.take 4) (b.drop 4) (off := 0) (by omega)
        rw [List.take_append_drop] at this
        exact this.symm
      rw [ha_eq, hb_eq, h0]
    have hrest : a.drop 4 = b.drop 4 := by
      apply ih (a.drop 4) (b.drop 4) (by simp; omega) (by simp; omega)
      intro k
      have hk := h k.succ
      have ha_eq : u32Le (a.drop 4) (4 * k.val) = u32Le a (4 * k.succ.val) := by
        have := u32Le_append_right (a.take 4) (a.drop 4) (4 * k.val)
        rw [List.take_append_drop, htakeA] at this
        simpa [Fin.val_succ, Nat.mul_add, Nat.add_comm] using this.symm
      have hb_eq : u32Le (b.drop 4) (4 * k.val) = u32Le b (4 * k.succ.val) := by
        have := u32Le_append_right (b.take 4) (b.drop 4) (4 * k.val)
        rw [List.take_append_drop, htakeB] at this
        simpa [Fin.val_succ, Nat.mul_add, Nat.add_comm] using this.symm
      rw [ha_eq, hb_eq, hk]
    rw [← List.take_append_drop 4 a, ← List.take_append_drop 4 b, hfirst, hrest]

/-- Set of canonical 20-byte little-endian `F` encodings. -/
abbrev CanonicalFBytes :=
  { bs : Bytes // bs.length = 20 ∧ ∀ k : Fin 5, u32Le bs (4 * k.val) < p }

/-- Explicit computable bijection between canonical 20-byte slices and `Fin 5 → M`. -/
def fBytesEquiv : CanonicalFBytes ≃ (Fin 5 → M) where
  toFun b k := (u32Le b.val (4 * k.val) : M)
  invFun c := ⟨encodeFCoords c, encodeFCoords_length c, fun k => by
    rw [u32Le_encodeFCoords]; exact ZMod.val_lt (c k)⟩
  left_inv b := by
    apply Subtype.ext
    change encodeFCoords (fun k : Fin 5 => (u32Le b.val (4 * k.val) : M)) = b.val
    apply bytes_eq_of_u32Le_chunk (n := 5) _ _ (encodeFCoords_length _) b.property.1
    intro k
    rw [u32Le_encodeFCoords, ZMod.val_natCast, Nat.mod_eq_of_lt (b.property.2 k)]
  right_inv c := by
    funext k
    change (u32Le (encodeFCoords c) (4 * k.val) : M) = c k
    rw [u32Le_encodeFCoords, ZMod.natCast_zmod_val]

theorem decodeFCoordsStrict_reject_noncanonical (x : Bytes) (off : ℕ) (k : Fin 5)
    (h : p ≤ u32Le x (off + 4 * k.val)) : decodeFCoordsStrict x off = none := by
  unfold decodeFCoordsStrict
  exact ite_eq_right_iff.mpr fun hc => absurd (hc.2 k) (by omega)

/-- Canonical 40-byte little-endian decoder for decic coordinates `Fin 2 → Fin 5 → M`. -/
def decodeGCoordsStrict (x : Bytes) (off : ℕ) : Option (Fin 2 → Fin 5 → M) :=
  if off + 40 ≤ x.length ∧ ∀ (j : Fin 2) (k : Fin 5), u32Le x (off + 20 * j.val + 4 * k.val) < p then
    some fun j k => (u32Le x (off + 20 * j.val + 4 * k.val) : M)
  else none

/-- Canonical 40-byte little-endian encoder for decic coordinates `Fin 2 → Fin 5 → M`. -/
def encodeGCoords (c : Fin 2 → Fin 5 → M) : Bytes :=
  encodeFCoords (c 0) ++ encodeFCoords (c 1)

theorem encodeGCoords_length (c : Fin 2 → Fin 5 → M) : (encodeGCoords c).length = 40 := by
  simp only [encodeGCoords, List.length_append, encodeFCoords_length]

theorem u32Le_encodeGCoords (c : Fin 2 → Fin 5 → M) (j : Fin 2) (k : Fin 5) :
    u32Le (encodeGCoords c) (20 * j.val + 4 * k.val) = (c j k).val := by
  fin_cases j
  · simp only [encodeGCoords, Fin.zero_eta, mul_zero, zero_add]
    rw [u32Le_append_left _ _ (by rw [encodeFCoords_length]; omega), u32Le_encodeFCoords]
  · simp only [encodeGCoords, Fin.mk_one, mul_one]
    rw [show (20 : ℕ) = (encodeFCoords (c 0)).length from (encodeFCoords_length _).symm,
      u32Le_append_right, u32Le_encodeFCoords]

/-- Set of canonical 40-byte little-endian `G` encodings. -/
abbrev CanonicalGBytes :=
  { bs : Bytes // bs.length = 40 ∧ ∀ (j : Fin 2) (k : Fin 5), u32Le bs (20 * j.val + 4 * k.val) < p }

/-- Explicit computable bijection between canonical 40-byte slices and `Fin 2 → Fin 5 → M`. -/
def gBytesEquiv : CanonicalGBytes ≃ (Fin 2 → Fin 5 → M) where
  toFun b j k := (u32Le b.val (20 * j.val + 4 * k.val) : M)
  invFun c := ⟨encodeGCoords c, encodeGCoords_length c, fun j k => by
    rw [u32Le_encodeGCoords]; exact ZMod.val_lt (c j k)⟩
  left_inv b := by
    apply Subtype.ext
    change encodeGCoords (fun j k => (u32Le b.val (20 * j.val + 4 * k.val) : M)) = b.val
    apply bytes_eq_of_u32Le_chunk (n := 10) _ _ (encodeGCoords_length _) b.property.1
    intro idx
    by_cases hlt : idx.val < 5
    · let k : Fin 5 := ⟨idx.val, hlt⟩
      have hidx : 4 * idx.val = 20 * (0 : Fin 2).val + 4 * k.val := by simp [k]
      rw [hidx, u32Le_encodeGCoords, ZMod.val_natCast, Nat.mod_eq_of_lt (b.property.2 0 k)]
    · let k : Fin 5 := ⟨idx.val - 5, by omega⟩
      have hidx : 4 * idx.val = 20 * (1 : Fin 2).val + 4 * k.val := by simp [k]; omega
      rw [hidx, u32Le_encodeGCoords, ZMod.val_natCast, Nat.mod_eq_of_lt (b.property.2 1 k)]
  right_inv c := by
    funext j k
    change (u32Le (encodeGCoords c) (20 * j.val + 4 * k.val) : M) = c j k
    rw [u32Le_encodeGCoords, ZMod.natCast_zmod_val]

theorem decodeGCoordsStrict_reject_noncanonical (x : Bytes) (off : ℕ) (j : Fin 2) (k : Fin 5)
    (h : p ≤ u32Le x (off + 20 * j.val + 4 * k.val)) : decodeGCoordsStrict x off = none := by
  unfold decodeGCoordsStrict
  exact ite_eq_right_iff.mpr fun hc => absurd (hc.2 j k) (by omega)

/-! ### Part 1b: Computable canonical leaf decoders for C1, C2, and folded Merkle leaves -/

/-- Canonical C1 leaf (`[0x10, 0x71] || 4 × (27 M31 + 1 F) || 32-byte salt`, 546 bytes). -/
def decodeC1LeafStrict (x : Bytes) :
    Option ((Lane → (Fin 27 → M) × (Fin 5 → M)) × Bytes) :=
  if x.length = 546 ∧ x.take 2 = [0x10, 0x71] ∧
      (∀ (s : Lane) (j : Fin 27), u32Le x (2 + 128 * s.val + 4 * j.val) < p) ∧
      (∀ (s : Lane) (k : Fin 5), u32Le x (2 + 128 * s.val + 108 + 4 * k.val) < p) then
    some (fun s =>
      (fun j => (u32Le x (2 + 128 * s.val + 4 * j.val) : M),
       fun k => (u32Le x (2 + 128 * s.val + 108 + 4 * k.val) : M)),
      x.drop 514)
  else none

/-- Canonical C2 leaf (`[0x10, 0xf1] || 4 × (2 F) || 32-byte salt`, 194 bytes). -/
def decodeC2LeafStrict (x : Bytes) :
    Option ((Lane → Fin 2 → Fin 5 → M) × Bytes) :=
  if x.length = 194 ∧ x.take 2 = [0x10, 0xf1] ∧
      ∀ (s : Lane) (h : Fin 2) (k : Fin 5), u32Le x (2 + 40 * s.val + 20 * h.val + 4 * k.val) < p then
    some (fun s h k => (u32Le x (2 + 40 * s.val + 20 * h.val + 4 * k.val) : M), x.drop 162)
  else none

/-- Canonical folded leaf (`[0x10, 0x72] || 4 × G || 32-byte salt`, 194 bytes). -/
def decodeFoldLeafStrict (x : Bytes) :
    Option ((Lane → Fin 2 → Fin 5 → M) × Bytes) :=
  if x.length = 194 ∧ x.take 2 = [0x10, 0x72] ∧
      ∀ (s : Lane) (j : Fin 2) (k : Fin 5), u32Le x (2 + 40 * s.val + 20 * j.val + 4 * k.val) < p then
    some (fun s j k => (u32Le x (2 + 40 * s.val + 20 * j.val + 4 * k.val) : M), x.drop 162)
  else none

/-- Helper: encode a `Fin n → M` vector into `4 * n` little-endian bytes. -/
def encodeM31Vec {n : ℕ} (f : Fin n → M) : Bytes :=
  (List.ofFn fun j : Fin n => encodeM31 (f j)).flatten

theorem encodeM31Vec_length {n : ℕ} (f : Fin n → M) : (encodeM31Vec f).length = 4 * n := by
  unfold encodeM31Vec
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, encodeM31_length, ih]
    omega

theorem u32Le_encodeM31Vec {n : ℕ} (f : Fin n → M) (j : Fin n) :
    u32Le (encodeM31Vec f) (4 * j.val) = (f j).val := by
  unfold encodeM31Vec
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, mul_zero]
      rw [u32Le_append_left _ _ (by simp only [encodeM31_length, le_refl]), u32Le_encodeM31]
    · intro j'
      have h4 : 4 * j'.succ.val = (encodeM31 (f 0)).length + 4 * j'.val := by
        rw [encodeM31_length, Fin.val_succ]; omega
      rw [h4, u32Le_append_right]
      exact ih (fun i => f i.succ) j'

/-- Single C1 lane payload (`128` bytes: `27` M31 words followed by `1` quintic mask). -/
def encodeC1Lane (v : (Fin 27 → M) × (Fin 5 → M)) : Bytes :=
  encodeM31Vec v.1 ++ encodeFCoords v.2

theorem encodeC1Lane_length (v : (Fin 27 → M) × (Fin 5 → M)) :
    (encodeC1Lane v).length = 128 := by
  simp only [encodeC1Lane, List.length_append, encodeM31Vec_length, encodeFCoords_length]

/-- Single C2 lane payload (`40` bytes: two quintic helpers `H1`, `H2`). -/
def encodeC2Lane (v : Fin 2 → Fin 5 → M) : Bytes :=
  encodeFCoords (v 0) ++ encodeFCoords (v 1)

theorem encodeC2Lane_length (v : Fin 2 → Fin 5 → M) : (encodeC2Lane v).length = 40 := by
  simp only [encodeC2Lane, List.length_append, encodeFCoords_length]

/-- Encode a canonical C1 leaf payload (`546` bytes when `salt.length = 32`). -/
def encodeC1Leaf (vals : Lane → (Fin 27 → M) × (Fin 5 → M)) (salt : Bytes) : Bytes :=
  [0x10, 0x71] ++ encodeC1Lane (vals 0) ++ encodeC1Lane (vals 1) ++
    encodeC1Lane (vals 2) ++ encodeC1Lane (vals 3) ++ salt

/-- Encode a canonical C2 leaf payload (`194` bytes when `salt.length = 32`). -/
def encodeC2Leaf (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes) : Bytes :=
  [0x10, 0xf1] ++ encodeC2Lane (vals 0) ++ encodeC2Lane (vals 1) ++
    encodeC2Lane (vals 2) ++ encodeC2Lane (vals 3) ++ salt

/-- Encode a canonical folded leaf payload (`194` bytes when `salt.length = 32`). -/
def encodeFoldLeaf (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes) : Bytes :=
  [0x10, 0x72] ++ encodeGCoords (vals 0) ++ encodeGCoords (vals 1) ++
    encodeGCoords (vals 2) ++ encodeGCoords (vals 3) ++ salt

theorem encodeC1Leaf_length (vals : Lane → (Fin 27 → M) × (Fin 5 → M)) (salt : Bytes)
    (hs : salt.length = 32) : (encodeC1Leaf vals salt).length = 546 := by
  simp only [encodeC1Leaf, List.length_append, List.length_cons, List.length_nil,
    encodeC1Lane_length, hs]

theorem encodeC2Leaf_length (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes)
    (hs : salt.length = 32) : (encodeC2Leaf vals salt).length = 194 := by
  simp only [encodeC2Leaf, List.length_append, List.length_cons, List.length_nil,
    encodeC2Lane_length, hs]

theorem encodeFoldLeaf_length (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes)
    (hs : salt.length = 32) : (encodeFoldLeaf vals salt).length = 194 := by
  simp only [encodeFoldLeaf, List.length_append, List.length_cons, List.length_nil,
    encodeGCoords_length, hs]

private theorem u32Le_four_blocks (tag b0 b1 b2 b3 salt : Bytes) {stride off : ℕ}
    (htag : tag.length = 2)
    (h0 : b0.length = stride) (h1 : b1.length = stride)
    (h2 : b2.length = stride) (h3 : b3.length = stride)
    (hoff : off + 4 ≤ stride) (s : Lane) :
    u32Le (tag ++ b0 ++ b1 ++ b2 ++ b3 ++ salt) (2 + stride * s.val + off) =
      u32Le (match s.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) off := by
  fin_cases s <;> dsimp only
  · have heq : tag ++ b0 ++ b1 ++ b2 ++ b3 ++ salt = tag ++ (b0 ++ (b1 ++ b2 ++ b3 ++ salt)) := by
      simp only [List.append_assoc]
    have hpos : 2 + stride * 0 + off = tag.length + off := by rw [htag]; simp
    rw [heq, hpos, u32Le_append_right, u32Le_append_left _ _ (by omega)]; rfl
  · have heq : tag ++ b0 ++ b1 ++ b2 ++ b3 ++ salt = (tag ++ b0) ++ (b1 ++ (b2 ++ b3 ++ salt)) := by
      simp only [List.append_assoc]
    have hpos : 2 + stride * 1 + off = (tag ++ b0).length + off := by
      simp only [List.length_append, htag, h0]; simp
    rw [heq, hpos, u32Le_append_right, u32Le_append_left _ _ (by omega)]; rfl
  · have heq : tag ++ b0 ++ b1 ++ b2 ++ b3 ++ salt = (tag ++ b0 ++ b1) ++ (b2 ++ (b3 ++ salt)) := by
      simp only [List.append_assoc]
    have hpos : 2 + stride * 2 + off = (tag ++ b0 ++ b1).length + off := by
      simp only [List.length_append, htag, h0, h1]; omega
    rw [heq, hpos, u32Le_append_right, u32Le_append_left _ _ (by omega)]; rfl
  · have heq : tag ++ b0 ++ b1 ++ b2 ++ b3 ++ salt = (tag ++ b0 ++ b1 ++ b2) ++ (b3 ++ salt) := by
      simp only [List.append_assoc]
    have hpos : 2 + stride * 3 + off = (tag ++ b0 ++ b1 ++ b2).length + off := by
      simp only [List.length_append, htag, h0, h1, h2]; omega
    rw [heq, hpos, u32Le_append_right, u32Le_append_left _ _ (by omega)]; rfl

theorem u32Le_encodeC1Leaf_base (vals : Lane → (Fin 27 → M) × (Fin 5 → M)) (salt : Bytes)
    (s : Lane) (j : Fin 27) :
    u32Le (encodeC1Leaf vals salt) (2 + 128 * s.val + 4 * j.val) = ((vals s).1 j).val := by
  unfold encodeC1Leaf
  rw [u32Le_four_blocks _ _ _ _ _ _ rfl (encodeC1Lane_length _) (encodeC1Lane_length _)
    (encodeC1Lane_length _) (encodeC1Lane_length _) (by omega) s]
  have hlane : (match s.val with
      | 0 => encodeC1Lane (vals 0) | 1 => encodeC1Lane (vals 1)
      | 2 => encodeC1Lane (vals 2) | _ => encodeC1Lane (vals 3)) = encodeC1Lane (vals s) := by
    fin_cases s <;> rfl
  rw [hlane, encodeC1Lane, u32Le_append_left _ _ (by rw [encodeM31Vec_length]; omega)]
  exact u32Le_encodeM31Vec _ j

theorem u32Le_encodeC1Leaf_mask (vals : Lane → (Fin 27 → M) × (Fin 5 → M)) (salt : Bytes)
    (s : Lane) (k : Fin 5) :
    u32Le (encodeC1Leaf vals salt) (2 + 128 * s.val + 108 + 4 * k.val) = ((vals s).2 k).val := by
  unfold encodeC1Leaf
  rw [show 2 + 128 * s.val + 108 + 4 * k.val = 2 + 128 * s.val + (108 + 4 * k.val) by omega]
  rw [u32Le_four_blocks _ _ _ _ _ _ rfl (encodeC1Lane_length _) (encodeC1Lane_length _)
    (encodeC1Lane_length _) (encodeC1Lane_length _) (by omega) s]
  have hlane : (match s.val with
      | 0 => encodeC1Lane (vals 0) | 1 => encodeC1Lane (vals 1)
      | 2 => encodeC1Lane (vals 2) | _ => encodeC1Lane (vals 3)) = encodeC1Lane (vals s) := by
    fin_cases s <;> rfl
  rw [hlane, encodeC1Lane, show (108 : ℕ) = (encodeM31Vec (vals s).1).length by
    rw [encodeM31Vec_length], u32Le_append_right]
  exact u32Le_encodeFCoords _ k

theorem u32Le_encodeC2Leaf (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes)
    (s : Lane) (h : Fin 2) (k : Fin 5) :
    u32Le (encodeC2Leaf vals salt) (2 + 40 * s.val + 20 * h.val + 4 * k.val) = (vals s h k).val := by
  unfold encodeC2Leaf
  rw [show 2 + 40 * s.val + 20 * h.val + 4 * k.val = 2 + 40 * s.val + (20 * h.val + 4 * k.val) by omega]
  rw [u32Le_four_blocks _ _ _ _ _ _ rfl (encodeC2Lane_length _) (encodeC2Lane_length _)
    (encodeC2Lane_length _) (encodeC2Lane_length _) (by omega) s]
  have hlane : (match s.val with
      | 0 => encodeC2Lane (vals 0) | 1 => encodeC2Lane (vals 1)
      | 2 => encodeC2Lane (vals 2) | _ => encodeC2Lane (vals 3)) = encodeC2Lane (vals s) := by
    fin_cases s <;> rfl
  rw [hlane]
  exact u32Le_encodeGCoords (vals s) h k

theorem u32Le_encodeFoldLeaf (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes)
    (s : Lane) (j : Fin 2) (k : Fin 5) :
    u32Le (encodeFoldLeaf vals salt) (2 + 40 * s.val + 20 * j.val + 4 * k.val) = (vals s j k).val := by
  unfold encodeFoldLeaf
  rw [show 2 + 40 * s.val + 20 * j.val + 4 * k.val = 2 + 40 * s.val + (20 * j.val + 4 * k.val) by omega]
  rw [u32Le_four_blocks _ _ _ _ _ _ rfl (encodeGCoords_length _) (encodeGCoords_length _)
    (encodeGCoords_length _) (encodeGCoords_length _) (by omega) s]
  have hlane : (match s.val with
      | 0 => encodeGCoords (vals 0) | 1 => encodeGCoords (vals 1)
      | 2 => encodeGCoords (vals 2) | _ => encodeGCoords (vals 3)) = encodeGCoords (vals s) := by
    fin_cases s <;> rfl
  rw [hlane]
  exact u32Le_encodeGCoords (vals s) j k

private theorem take_two_append (a b : UInt8) (rest : Bytes) :
    ([a, b] ++ rest).take 2 = [a, b] := rfl

theorem decodeC1LeafStrict_encodeC1Leaf (vals : Lane → (Fin 27 → M) × (Fin 5 → M)) (salt : Bytes)
    (hs : salt.length = 32) :
    decodeC1LeafStrict (encodeC1Leaf vals salt) = some (vals, salt) := by
  unfold decodeC1LeafStrict
  have hlen := encodeC1Leaf_length vals salt hs
  have htag : (encodeC1Leaf vals salt).take 2 = [0x10, 0x71] := by
    unfold encodeC1Leaf
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    exact take_two_append 0x10 0x71 _
  have hb : ∀ (s : Lane) (j : Fin 27), u32Le (encodeC1Leaf vals salt) (2 + 128 * s.val + 4 * j.val) < p := by
    intro s j; rw [u32Le_encodeC1Leaf_base]; exact ZMod.val_lt _
  have hm : ∀ (s : Lane) (k : Fin 5), u32Le (encodeC1Leaf vals salt) (2 + 128 * s.val + 108 + 4 * k.val) < p := by
    intro s k; rw [u32Le_encodeC1Leaf_mask]; exact ZMod.val_lt _
  have hcond : (encodeC1Leaf vals salt).length = 546 ∧ (encodeC1Leaf vals salt).take 2 = [0x10, 0x71] ∧
      (∀ (s : Lane) (j : Fin 27), u32Le (encodeC1Leaf vals salt) (2 + 128 * s.val + 4 * j.val) < p) ∧
      (∀ (s : Lane) (k : Fin 5), u32Le (encodeC1Leaf vals salt) (2 + 128 * s.val + 108 + 4 * k.val) < p) :=
    ⟨hlen, htag, hb, hm⟩
  rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn]
  congr 1
  apply Prod.ext
  · funext s
    apply Prod.ext
    · funext j; dsimp only; rw [u32Le_encodeC1Leaf_base, ZMod.natCast_zmod_val]
    · funext k; dsimp only; rw [u32Le_encodeC1Leaf_mask, ZMod.natCast_zmod_val]
  · unfold encodeC1Leaf
    have hpre : ([0x10, 0x71] ++ encodeC1Lane (vals 0) ++ encodeC1Lane (vals 1) ++
        encodeC1Lane (vals 2) ++ encodeC1Lane (vals 3)).length = 514 := by
      simp only [List.length_append, List.length_cons, List.length_nil, encodeC1Lane_length]
    rw [← hpre, List.drop_left]

theorem decodeC2LeafStrict_encodeC2Leaf (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes)
    (hs : salt.length = 32) :
    decodeC2LeafStrict (encodeC2Leaf vals salt) = some (vals, salt) := by
  unfold decodeC2LeafStrict
  have hlen := encodeC2Leaf_length vals salt hs
  have htag : (encodeC2Leaf vals salt).take 2 = [0x10, 0xf1] := by
    unfold encodeC2Leaf
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    exact take_two_append 0x10 0xf1 _
  have hb : ∀ (s : Lane) (h : Fin 2) (k : Fin 5),
      u32Le (encodeC2Leaf vals salt) (2 + 40 * s.val + 20 * h.val + 4 * k.val) < p := by
    intro s h k; rw [u32Le_encodeC2Leaf]; exact ZMod.val_lt _
  have hcond : (encodeC2Leaf vals salt).length = 194 ∧ (encodeC2Leaf vals salt).take 2 = [0x10, 0xf1] ∧
      ∀ (s : Lane) (h : Fin 2) (k : Fin 5),
        u32Le (encodeC2Leaf vals salt) (2 + 40 * s.val + 20 * h.val + 4 * k.val) < p :=
    ⟨hlen, htag, hb⟩
  rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn]
  congr 1
  apply Prod.ext
  · funext s h k; dsimp only; rw [u32Le_encodeC2Leaf, ZMod.natCast_zmod_val]
  · unfold encodeC2Leaf
    have hpre : ([0x10, 0xf1] ++ encodeC2Lane (vals 0) ++ encodeC2Lane (vals 1) ++
        encodeC2Lane (vals 2) ++ encodeC2Lane (vals 3)).length = 162 := by
      simp only [List.length_append, List.length_cons, List.length_nil, encodeC2Lane_length]
    rw [← hpre, List.drop_left]

theorem decodeFoldLeafStrict_encodeFoldLeaf (vals : Lane → Fin 2 → Fin 5 → M) (salt : Bytes)
    (hs : salt.length = 32) :
    decodeFoldLeafStrict (encodeFoldLeaf vals salt) = some (vals, salt) := by
  unfold decodeFoldLeafStrict
  have hlen := encodeFoldLeaf_length vals salt hs
  have htag : (encodeFoldLeaf vals salt).take 2 = [0x10, 0x72] := by
    unfold encodeFoldLeaf
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    exact take_two_append 0x10 0x72 _
  have hb : ∀ (s : Lane) (j : Fin 2) (k : Fin 5),
      u32Le (encodeFoldLeaf vals salt) (2 + 40 * s.val + 20 * j.val + 4 * k.val) < p := by
    intro s j k; rw [u32Le_encodeFoldLeaf]; exact ZMod.val_lt _
  have hcond : (encodeFoldLeaf vals salt).length = 194 ∧ (encodeFoldLeaf vals salt).take 2 = [0x10, 0x72] ∧
      ∀ (s : Lane) (j : Fin 2) (k : Fin 5),
        u32Le (encodeFoldLeaf vals salt) (2 + 40 * s.val + 20 * j.val + 4 * k.val) < p :=
    ⟨hlen, htag, hb⟩
  rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn]
  congr 1
  apply Prod.ext
  · funext s j k; dsimp only; rw [u32Le_encodeFoldLeaf, ZMod.natCast_zmod_val]
  · unfold encodeFoldLeaf
    have hpre : ([0x10, 0x72] ++ encodeGCoords (vals 0) ++ encodeGCoords (vals 1) ++
        encodeGCoords (vals 2) ++ encodeGCoords (vals 3)).length = 162 := by
      simp only [List.length_append, List.length_cons, List.length_nil, encodeGCoords_length]
    rw [← hpre, List.drop_left]

/-! ### Part 2: Computable base-`p` challenge decoder matching `ordinary_sample_f` -/

/-- Extract the five base-`p` digits of `n` (little-endian: `k ↦ (n / p^k) % p`). -/
def natToDigits5 (n : ℕ) : Fin 5 → M :=
  fun k => (((n / p ^ k.val) % p : ℕ) : M)

/-- Reconstruct a natural number `< p^5` from five base-`p` digits. -/
def digits5ToNat (d : Fin 5 → M) : ℕ :=
  (d 0).val + (d 1).val * p + (d 2).val * p ^ 2 + (d 3).val * p ^ 3 + (d 4).val * p ^ 4

private theorem digits5_sum_lt {d0 d1 d2 d3 d4 : ℕ}
    (h0 : d0 < p) (h1 : d1 < p) (h2 : d2 < p) (h3 : d3 < p) (h4 : d4 < p) :
    d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4 < p ^ 5 := by
  have h01 : d0 + d1 * p < p ^ 2 := by
    calc d0 + d1 * p < p + d1 * p := Nat.add_lt_add_right h0 _
      _ = (d1 + 1) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right p h1
      _ = p ^ 2 := (pow_two p).symm
  have h012 : d0 + d1 * p + d2 * p ^ 2 < p ^ 3 := by
    calc d0 + d1 * p + d2 * p ^ 2 < p ^ 2 + d2 * p ^ 2 := Nat.add_lt_add_right h01 _
      _ = (d2 + 1) * p ^ 2 := by ring
      _ ≤ p * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) h2
      _ = p ^ 3 := by ring
  have h0123 : d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 < p ^ 4 := by
    calc d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 < p ^ 3 + d3 * p ^ 3 := Nat.add_lt_add_right h012 _
      _ = (d3 + 1) * p ^ 3 := by ring
      _ ≤ p * p ^ 3 := Nat.mul_le_mul_right (p ^ 3) h3
      _ = p ^ 4 := by ring
  calc d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4
      < p ^ 4 + d4 * p ^ 4 := Nat.add_lt_add_right h0123 _
    _ = (d4 + 1) * p ^ 4 := by ring
    _ ≤ p * p ^ 4 := Nat.mul_le_mul_right (p ^ 4) h4
    _ = p ^ 5 := by ring

theorem digits5ToNat_lt (d : Fin 5 → M) : digits5ToNat d < p ^ 5 :=
  digits5_sum_lt (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)

private theorem digits5_div_mod (d0 d1 d2 d3 d4 : ℕ)
    (h0 : d0 < p) (h1 : d1 < p) (h2 : d2 < p) (h3 : d3 < p) (h4 : d4 < p) :
    let n := d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4
    n % p = d0 ∧ (n / p) % p = d1 ∧ (n / p ^ 2) % p = d2 ∧
      (n / p ^ 3) % p = d3 ∧ (n / p ^ 4) % p = d4 := by
  have hp : 0 < p := prime_p.pos
  intro n
  have hn0 : n = d0 + p * (d1 + d2 * p + d3 * p ^ 2 + d4 * p ^ 3) := by dsimp only [n]; ring
  have hn1 : n / p = d1 + p * (d2 + d3 * p + d4 * p ^ 2) := by
    rw [hn0, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h0, zero_add]; ring
  have hn2 : n / p ^ 2 = d2 + p * (d3 + d4 * p) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, hn1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1,
      zero_add]; ring
  have hn3 : n / p ^ 3 = d3 + p * d4 := by
    rw [show p ^ 3 = p ^ 2 * p by ring, ← Nat.div_div_eq_div_mul, hn2,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h2, zero_add]; ring
  have hn4 : n / p ^ 4 = d4 := by
    rw [show p ^ 4 = p ^ 3 * p by ring, ← Nat.div_div_eq_div_mul, hn3,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h3, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hn0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · rw [hn1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [hn2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · rw [hn3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  · rw [hn4, Nat.mod_eq_of_lt h4]

private theorem nat_base_p5_reconstruct {n : ℕ} (hn : n < p ^ 5) :
    n % p + (n / p) % p * p + (n / p ^ 2) % p * p ^ 2 +
      (n / p ^ 3) % p * p ^ 3 + (n / p ^ 4) % p * p ^ 4 = n := by
  have hp : 0 < p := prime_p.pos
  have h1 : n = n % p + (n / p) * p := by linarith [Nat.div_add_mod n p]
  have h2 : n / p = (n / p) % p + (n / p ^ 2) * p := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]; linarith [Nat.div_add_mod (n / p) p]
  have h3 : n / p ^ 2 = (n / p ^ 2) % p + (n / p ^ 3) * p := by
    rw [show p ^ 3 = p ^ 2 * p by ring, ← Nat.div_div_eq_div_mul]
    linarith [Nat.div_add_mod (n / p ^ 2) p]
  have h4 : n / p ^ 3 = (n / p ^ 3) % p + (n / p ^ 4) * p := by
    rw [show p ^ 4 = p ^ 3 * p by ring, ← Nat.div_div_eq_div_mul]
    linarith [Nat.div_add_mod (n / p ^ 3) p]
  have h5 : n / p ^ 4 < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp 4)]
    have hp5 : p * p ^ 4 = p ^ 5 := by ring
    rwa [hp5]
  have h5m : (n / p ^ 4) % p = n / p ^ 4 := Nat.mod_eq_of_lt h5
  rw [h5m]
  linear_combination -h1 - p * h2 - p ^ 2 * h3 - p ^ 3 * h4

/-- Explicit computable bijection `Fin (p ^ 5) ≃ (Fin 5 → M)` by little-endian base-`p` digits. -/
def baseP5Equiv : Fin (p ^ 5) ≃ (Fin 5 → M) where
  toFun n := natToDigits5 n.val
  invFun d := ⟨digits5ToNat d, digits5ToNat_lt d⟩
  left_inv n := by
    apply Fin.ext
    change digits5ToNat (natToDigits5 n.val) = n.val
    unfold digits5ToNat natToDigits5
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_one, pow_one,
      Fin.val_two, ZMod.val_natCast, Nat.mod_mod]
    exact nat_base_p5_reconstruct n.isLt
  right_inv d := by
    funext k
    have hdm := digits5_div_mod (d 0).val (d 1).val (d 2).val (d 3).val (d 4).val
      (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)
    change natToDigits5 (digits5ToNat d) k = d k
    unfold natToDigits5 digits5ToNat
    fin_cases k
    · dsimp only; rw [pow_zero, Nat.div_one, hdm.1, ZMod.natCast_zmod_val]; rfl
    · dsimp only; rw [pow_one, hdm.2.1, ZMod.natCast_zmod_val]; rfl
    · dsimp only; rw [hdm.2.2.1, ZMod.natCast_zmod_val]; rfl
    · dsimp only; rw [hdm.2.2.2.1, ZMod.natCast_zmod_val]; rfl
    · dsimp only; rw [hdm.2.2.2.2, ZMod.natCast_zmod_val]; rfl

theorem natToDigits5_mod (n : ℕ) : natToDigits5 (n % p ^ 5) = natToDigits5 n := by
  funext k
  unfold natToDigits5
  congr 1
  have hdvd : p ^ (k.val + 1) ∣ p ^ 5 := pow_dvd_pow p (by omega)
  have h1 : (n % p ^ 5 / p ^ k.val) % p = n % p ^ (k.val + 1) / p ^ k.val := by
    have hmod : n % p ^ 5 % p ^ (k.val + 1) = n % p ^ (k.val + 1) := Nat.mod_mod_of_dvd n hdvd
    rw [← hmod, show p ^ (k.val + 1) = p ^ k.val * p from pow_succ p k.val,
      Nat.mod_mul_right_div_self]
  have h2 : (n / p ^ k.val) % p = n % p ^ (k.val + 1) / p ^ k.val := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [h1, h2]

/-- Single Mersenne-31 quotient/remainder step from `quintic.rs:622-626`:
`h = a >> 31`, `t = (a & P) + h`, `e = (t + 1) >> 31`, `d = t - e * P`, `carry = h + e`. -/
def mersenneStep (a : ℕ) : ℕ × ℕ :=
  let h := a / 2 ^ 31
  let t := a % 2 ^ 31 + h
  let e := (t + 1) / 2 ^ 31
  (t - e * p, h + e)

theorem mersenneStep_spec {a : ℕ} (ha : a < 2 ^ 58) :
    (mersenneStep a).1 < p ∧ (mersenneStep a).2 < 2 ^ 28 ∧
      (mersenneStep a).2 * p + (mersenneStep a).1 = a := by
  have hp : p = 2 ^ 31 - 1 := rfl
  unfold mersenneStep
  dsimp only
  set h := a / 2 ^ 31
  set r := a % 2 ^ 31
  set t := r + h
  set e := (t + 1) / 2 ^ 31
  have hr : r < 2 ^ 31 := Nat.mod_lt a (by decide)
  have hh : h < 2 ^ 27 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 31)]
    simpa [show 2 ^ 27 * 2 ^ 31 = 2 ^ 58 by decide] using ha
  have hp2 : (2 ^ 31 : ℕ) = p + 1 := by decide
  have hdiv : h * p + t = a := by
    have hda : h * 2 ^ 31 + r = a := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod a (2 ^ 31)
    rw [hp2] at hda
    dsimp only [t]
    linarith
  by_cases ht : t < p
  · have he : e = 0 := Nat.div_eq_of_lt (by omega)
    rw [he]
    simp only [zero_mul, Nat.sub_zero, add_zero]
    exact ⟨ht, by omega, hdiv⟩
  · have ht_hi : t + 1 < 2 * 2 ^ 31 := by omega
    have he : e = 1 := by
      have hge : 1 ≤ e := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 31)).mpr (by omega)
      have hlt : e < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 31)).mpr (by omega)
      omega
    rw [he]
    simp only [one_mul]
    have hge_p : p ≤ t := by omega
    have hsub : (h + 1) * p + (t - p) = a := by
      zify [hge_p] at hdiv ⊢
      linarith
    exact ⟨by omega, by omega, hsub⟩

/-- Exact carry-chain implementation of `ordinary_sample_f` (`quintic.rs:611-650`) on a
256-bit digest `block`, computing five base-`p` digits from the eight 32-bit little-endian words. -/
def ordinarySampleFCarry (block : RO.Digest) : Fin 5 → M :=
  let w (i : ℕ) : ℕ := (block.val / 2 ^ (32 * i)) % 2 ^ 32
  let x0 := w 0; let x1 := w 1; let x2 := w 2; let x3 := w 3
  let x4 := w 4; let x5 := w 5; let x6 := w 6; let x7 := w 7
  let s0 := mersenneStep (x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7)
  let s1 := mersenneStep (s0.2 + 2 * x1 + 8 * x2 + 24 * x3 + 64 * x4 + 160 * x5 + 384 * x6 + 896 * x7)
  let s2 := mersenneStep (s1.2 + 4 * x2 + 24 * x3 + 96 * x4 + 320 * x5 + 960 * x6 + 2688 * x7)
  let s3 := mersenneStep (s2.2 + 8 * x3 + 64 * x4 + 320 * x5 + 1280 * x6 + 4480 * x7)
  let s4 := mersenneStep (s3.2 + 16 * x4 + 160 * x5 + 960 * x6 + 4480 * x7)
  ![(s0.1 : M), (s1.1 : M), (s2.1 : M), (s3.1 : M), (s4.1 : M)]

private theorem digest_word_decomp (block : RO.Digest) :
    let w (i : ℕ) : ℕ := (block.val / 2 ^ (32 * i)) % 2 ^ 32
    block.val = w 0 + w 1 * 2 ^ 32 + w 2 * 2 ^ 64 + w 3 * 2 ^ 96 +
      w 4 * 2 ^ 128 + w 5 * 2 ^ 160 + w 6 * 2 ^ 192 + w 7 * 2 ^ 224 := by
  intro w
  have hlt : block.val < 2 ^ 256 := block.isLt
  have hstep (k : ℕ) :
      block.val / 2 ^ (32 * k) = w k + (block.val / 2 ^ (32 * (k + 1))) * 2 ^ 32 := by
    dsimp only [w]
    rw [show 32 * (k + 1) = 32 * k + 32 by omega, pow_add, ← Nat.div_div_eq_div_mul]
    linarith [Nat.div_add_mod (block.val / 2 ^ (32 * k)) (2 ^ 32)]
  have h7 : block.val / 2 ^ (32 * 7) < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ (32 * 7))]
    simpa [show 2 ^ 32 * 2 ^ (32 * 7) = 2 ^ 256 by decide] using hlt
  have hw7 : block.val / 2 ^ (32 * 7) = w 7 := (Nat.mod_eq_of_lt h7).symm
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
  have h4 := hstep 4; have h5 := hstep 5; have h6 := hstep 6
  simp only [Nat.mul_zero, pow_zero, Nat.div_one] at h0
  rw [hw7] at h6
  linear_combination h0 + 2 ^ 32 * h1 + 2 ^ 64 * h2 + 2 ^ 96 * h3 +
    2 ^ 128 * h4 + 2 ^ 160 * h5 + 2 ^ 192 * h6

private theorem ordinarySampleFCarry_words_eq (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
    (hx0 : x0 < 2 ^ 32) (hx1 : x1 < 2 ^ 32) (hx2 : x2 < 2 ^ 32) (hx3 : x3 < 2 ^ 32)
    (hx4 : x4 < 2 ^ 32) (hx5 : x5 < 2 ^ 32) (hx6 : x6 < 2 ^ 32) (hx7 : x7 < 2 ^ 32) :
    let a0 := x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7
    let s0 := mersenneStep a0
    let a1 := s0.2 + 2 * x1 + 8 * x2 + 24 * x3 + 64 * x4 + 160 * x5 + 384 * x6 + 896 * x7
    let s1 := mersenneStep a1
    let a2 := s1.2 + 4 * x2 + 24 * x3 + 96 * x4 + 320 * x5 + 960 * x6 + 2688 * x7
    let s2 := mersenneStep a2
    let a3 := s2.2 + 8 * x3 + 64 * x4 + 320 * x5 + 1280 * x6 + 4480 * x7
    let s3 := mersenneStep a3
    let a4 := s3.2 + 16 * x4 + 160 * x5 + 960 * x6 + 4480 * x7
    let s4 := mersenneStep a4
    ![(s0.1 : M), (s1.1 : M), (s2.1 : M), (s3.1 : M), (s4.1 : M)] =
      natToDigits5 (x0 + x1 * 2 ^ 32 + x2 * 2 ^ 64 + x3 * 2 ^ 96 +
        x4 * 2 ^ 128 + x5 * 2 ^ 160 + x6 * 2 ^ 192 + x7 * 2 ^ 224) := by
  intro a0 s0 a1 s1 a2 s2 a3 s3 a4 s4
  have ha0 : a0 < 2 ^ 58 := by dsimp only [a0]; omega
  obtain ⟨hd0, hc0, hspec0⟩ := mersenneStep_spec ha0
  have ha1 : a1 < 2 ^ 58 := by dsimp only [a1, s0]; omega
  obtain ⟨hd1, hc1, hspec1⟩ := mersenneStep_spec ha1
  have ha2 : a2 < 2 ^ 58 := by dsimp only [a2, s1]; omega
  obtain ⟨hd2, hc2, hspec2⟩ := mersenneStep_spec ha2
  have ha3 : a3 < 2 ^ 58 := by dsimp only [a3, s2]; omega
  obtain ⟨hd3, hc3, hspec3⟩ := mersenneStep_spec ha3
  have ha4 : a4 < 2 ^ 58 := by dsimp only [a4, s3]; omega
  obtain ⟨hd4, _, hspec4⟩ := mersenneStep_spec ha4
  have h232 : (2 ^ 32 : ℕ) = 2 * (p + 1) := by decide
  have hdecomp : x0 + x1 * 2 ^ 32 + x2 * 2 ^ 64 + x3 * 2 ^ 96 +
      x4 * 2 ^ 128 + x5 * 2 ^ 160 + x6 * 2 ^ 192 + x7 * 2 ^ 224 =
      (s0.1 + s1.1 * p + s2.1 * p ^ 2 + s3.1 * p ^ 3 + s4.1 * p ^ 4) +
      p ^ 5 * (s4.2 + 32 * x5 + 384 * x6 + 2688 * x7 +
        p * (64 * x6 + 896 * x7) + p ^ 2 * (128 * x7)) := by
    have h64 : (2 ^ 64 : ℕ) = (2 ^ 32) ^ 2 := by decide
    have h96 : (2 ^ 96 : ℕ) = (2 ^ 32) ^ 3 := by decide
    have h128 : (2 ^ 128 : ℕ) = (2 ^ 32) ^ 4 := by decide
    have h160 : (2 ^ 160 : ℕ) = (2 ^ 32) ^ 5 := by decide
    have h192 : (2 ^ 192 : ℕ) = (2 ^ 32) ^ 6 := by decide
    have h224 : (2 ^ 224 : ℕ) = (2 ^ 32) ^ 7 := by decide
    rw [h64, h96, h128, h160, h192, h224, h232]
    change _ = _
    have hs0' : s0.2 * p + s0.1 = a0 := hspec0
    have hs1' : s1.2 * p + s1.1 = a1 := hspec1
    have hs2' : s2.2 * p + s2.1 = a2 := hspec2
    have hs3' : s3.2 * p + s3.1 = a3 := hspec3
    have hs4' : s4.2 * p + s4.1 = a4 := hspec4
    dsimp only [a0, a1, a2, a3, a4] at hs0' hs1' hs2' hs3' hs4'
    zify at hs0' hs1' hs2' hs3' hs4' ⊢
    linear_combination -hs0' - (p : ℤ) * hs1' - (p : ℤ) ^ 2 * hs2' -
      (p : ℤ) ^ 3 * hs3' - (p : ℤ) ^ 4 * hs4'
  have hrem_lt : s0.1 + s1.1 * p + s2.1 * p ^ 2 + s3.1 * p ^ 3 + s4.1 * p ^ 4 < p ^ 5 :=
    digits5_sum_lt hd0 hd1 hd2 hd3 hd4
  have hmod : (x0 + x1 * 2 ^ 32 + x2 * 2 ^ 64 + x3 * 2 ^ 96 +
      x4 * 2 ^ 128 + x5 * 2 ^ 160 + x6 * 2 ^ 192 + x7 * 2 ^ 224) % p ^ 5 =
      s0.1 + s1.1 * p + s2.1 * p ^ 2 + s3.1 * p ^ 3 + s4.1 * p ^ 4 := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hdm := digits5_div_mod s0.1 s1.1 s2.1 s3.1 s4.1 hd0 hd1 hd2 hd3 hd4
  rw [← natToDigits5_mod, hmod]
  funext k
  unfold natToDigits5
  fin_cases k
  · simp [hdm.1]
  · simp [hdm.2.1]
  · simp [hdm.2.2.1]
  · simp [hdm.2.2.2.1]
  · simp [hdm.2.2.2.2]

/-- `ordinary_sample_f` (`quintic.rs:611-650`) equals the exact little-endian base-`p`
decomposition of `block.val % p^5` on every 256-bit digest. -/
theorem ordinarySampleFCarry_eq_natToDigits5 (block : RO.Digest) :
    ordinarySampleFCarry block = natToDigits5 (block.val % p ^ 5) := by
  rw [natToDigits5_mod]
  have hblk := digest_word_decomp block
  dsimp only at hblk
  rw [hblk]
  exact ordinarySampleFCarry_words_eq _ _ _ _ _ _ _ _
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-! ### Part 3: Explicit `v2EquivFDec`, `pairToG`, and 15-stage `v2PackingDec` -/

section Algebraic
open scoped Classical V2.Sound.Concrete
noncomputable section

/-- Exact cardinality equality `RO.orderF = p ^ 5`. -/
theorem orderF_eq_p_pow_five : RO.orderF = p ^ 5 := by
  unfold RO.orderF
  rw [← Nat.card_eq_fintype_card, V2.Sound.card_f]

/-- Explicit byte-to-field bijection `Fin RO.orderF ≃ F` using little-endian base-`p` digits
and `Payload.quinticBasis.symm`, replacing `(Fintype.equivFin F).symm`. -/
def v2EquivFDec : Fin RO.orderF ≃ F :=
  (finCongr orderF_eq_p_pow_five).trans (baseP5Equiv.trans Exchange.Payload.quinticBasis.symm)

/-- On every 256-bit digest `block`, `RO.reduce v2EquivFDec block` agrees identically with the
pinned verifier's `ordinary_sample_f` (`quintic.rs:611-650`). -/
theorem reduce_v2EquivFDec_eq_ordinarySampleF (block : RO.Digest) :
    Exchange.Payload.quinticBasis (RO.reduce v2EquivFDec block) = ordinarySampleFCarry block := by
  rw [ordinarySampleFCarry_eq_natToDigits5]
  unfold RO.reduce v2EquivFDec
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  change natToDigits5 (block.val % RO.orderF) = natToDigits5 (block.val % p ^ 5)
  rw [orderF_eq_p_pow_five]

/-- Strict canonical 20-byte decoder into `F`, rejecting truncated inputs and non-canonical limbs. -/
def decodeFStrict (x : Bytes) (off : ℕ) : Option F :=
  (decodeFCoordsStrict x off).map Exchange.Payload.quinticBasis.symm

/-- Strict canonical 40-byte decoder into `G`, rejecting truncated inputs and non-canonical limbs. -/
def decodeGStrict (x : Bytes) (off : ℕ) : Option G :=
  (decodeGCoordsStrict x off).map Exchange.Payload.limbs.symm

/-- Explicit bijection between canonical 20-byte little-endian slices and `F`. -/
def fWireEquiv : CanonicalFBytes ≃ F :=
  fBytesEquiv.trans Exchange.Payload.quinticBasis.symm

/-- Explicit bijection between canonical 40-byte little-endian slices and `G`. -/
def gWireEquiv : CanonicalGBytes ≃ G :=
  gBytesEquiv.trans Exchange.Payload.limbs.symm

theorem decodeFStrict_reject_noncanonical (x : Bytes) (off : ℕ) (k : Fin 5)
    (h : p ≤ u32Le x (off + 4 * k.val)) : decodeFStrict x off = none := by
  unfold decodeFStrict
  rw [decodeFCoordsStrict_reject_noncanonical x off k h]
  rfl

theorem decodeGStrict_reject_noncanonical (x : Bytes) (off : ℕ) (j : Fin 2) (k : Fin 5)
    (h : p ≤ u32Le x (off + 20 * j.val + 4 * k.val)) : decodeGStrict x off = none := by
  unfold decodeGStrict
  rw [decodeGCoordsStrict_reject_noncanonical x off j k h]
  rfl

/-- Coordinate basis `G ≃ (Fin 2 → F)` for `G = F[Y]/(Y^2 + 1)`. -/
def decicBasis : G ≃ (Fin 2 → F) :=
  Exchange.Payload.basis V2.Sound.field_tower.1.ne_zero (n := 2)
    (by rw [V2.Sound.quadratic, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow])

/-- Explicit pairing `(F × F) ≃ G` matching `Decic { lo, hi }` (`decic.rs:226-231`). -/
def pairToG : (F × F) ≃ G where
  toFun a := decicBasis.symm ![a.1, a.2]
  invFun g := (decicBasis g 0, decicBasis g 1)
  left_inv a := by
    simp only [Equiv.apply_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  right_inv g := by
    apply decicBasis.injective
    rw [Equiv.apply_symm_apply]
    funext j
    fin_cases j <;> rfl

theorem limbs_pairToG (lo hi : F) :
    Exchange.Payload.limbs (pairToG (lo, hi)) 0 = Exchange.Payload.quinticBasis lo ∧
    Exchange.Payload.limbs (pairToG (lo, hi)) 1 = Exchange.Payload.quinticBasis hi := by
  unfold Exchange.Payload.limbs
  change Exchange.Payload.quinticBasis (decicBasis (pairToG (lo, hi)) 0) = _ ∧
    Exchange.Payload.quinticBasis (decicBasis (pairToG (lo, hi)) 1) = _
  simp only [pairToG, Equiv.coe_fn_mk, Equiv.apply_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, and_self]

/-- Pairing two SHA-256 blocks via `pairToG` and `v2EquivFDec` matches `ordinary_sample_g`
(`decic.rs:226-231`) identically on all pairs of 256-bit digests. -/
theorem ordinarySampleG_spec (b0 b1 : RO.Digest) :
    let g := pairToG (RO.reduce v2EquivFDec b0, RO.reduce v2EquivFDec b1)
    Exchange.Payload.limbs g 0 = ordinarySampleFCarry b0 ∧
    Exchange.Payload.limbs g 1 = ordinarySampleFCarry b1 := by
  dsimp only
  rw [(limbs_pairToG _ _).1, (limbs_pairToG _ _).2,
    reduce_v2EquivFDec_eq_ordinarySampleF, reduce_v2EquivFDec_eq_ordinarySampleF]
  exact ⟨rfl, rfl⟩

/-- Explicit bijection `(Fin 4 → F) ≃ (F × F) × (F × F)` for the dual copy challenges
`(λ₁, χ₁, λ₂, χ₂)` (`f5w24_verify.rs:575`, `f5w24_terminal.rs:553-556`). -/
def copyEquiv : (Fin 4 → F) ≃ (F × F) × (F × F) where
  toFun v := ((v 0, v 1), (v 2, v 3))
  invFun z := ![z.1.1, z.1.2, z.2.1, z.2.2]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv z := by
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl

/-- Explicit bijection `(Fin 3 → Outside Record.excluded) ≃ Triple (Outside Record.excluded)`
for simultaneous 3-point OOD sampling (`f5w24_verify.rs:189-236`). -/
def oodEquiv : (Fin 3 → Outside Record.excluded) ≃ Triple (Outside Record.excluded) where
  toFun v := (v 0, v 1, v 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    rfl

/-- Explicit bijection `(Fin 58 → F) ≃ Coeff G` (`Fin 29 → G`) pairing consecutive blocks
`(2*j, 2*j + 1)` into `g[j+1] = ordinary_sample_g(b_{2j}, b_{2j+1})` (`f5w24_verify.rs:105-127`). -/
def affineBatchEquiv : (Fin 58 → F) ≃ Coeff G where
  toFun v j := pairToG (v ⟨2 * j.val, by omega⟩, v ⟨2 * j.val + 1, by omega⟩)
  invFun g k :=
    if k.val % 2 = 0 then (pairToG.symm (g ⟨k.val / 2, by omega⟩)).1
    else (pairToG.symm (g ⟨k.val / 2, by omega⟩)).2
  left_inv v := by
    funext k
    by_cases he : k.val % 2 = 0
    · simp only [he, ↓reduceIte, Equiv.symm_apply_apply]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [he, ↓reduceIte, Equiv.symm_apply_apply]
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv g := by
    funext j
    have h0 : (2 * j.val) % 2 = 0 := by omega
    have h1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨2 * j.val / 2, by omega⟩ : Fin 29) = j := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin 29) = j := Fin.ext (by dsimp only; omega)
    simp only [h0, h1, ↓reduceIte, hd0, hd1, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Explicit bijection `(Fin 2 → F) ≃ G` for `fold₀` and `fold₁` (`f5w24_verify.rs:82-100`). -/
def foldEquiv : (Fin 2 → F) ≃ G where
  toFun v := pairToG (v 0, v 1)
  invFun g := ![(pairToG.symm g).1, (pairToG.symm g).2]
  left_inv v := by
    funext i
    fin_cases i <;> simp
  right_inv g := by
    simp

/-- Explicit 15-stage challenge packing replacing `(RO.encodable v2EquivF v2Geometry).some`
(`Fintype.equivOfCardEq`). Every stage matches the exact draw order of the pinned verifier
(`f5w24_verify.rs`, `f5w24_terminal.rs`, `decic.rs`). -/
def v2PackingDec : RO.Packing (RO.v2 v2EquivFDec) (IOP.Game Geom.v2Geometry Record.excluded)
  | .copy => copyEquiv
  | .theta => Equiv.funUnique (Fin 1) F
  | .equality => Equiv.refl (Fin 10 → F)
  | .mu => Equiv.funUnique (Fin 1) F
  | .eta => Equiv.funUnique (Fin 1) F
  | .masked => Equiv.refl (Fin 10 → F)
  | .ood => oodEquiv
  | .affineBatch => affineBatchEquiv
  | .kappa => Equiv.funUnique (Fin 1) F
  | .fold₀ => foldEquiv
  | .fold₁ => foldEquiv
  | .queries => Equiv.funUnique (Fin 1) Sample
  | .residual => Equiv.funUnique (Fin 1) F
  | .finalBatch => Equiv.funUnique (Fin 1) F
  | .finalRounds => Equiv.refl (Fin 6 → F)

/-- Because `v2PackingDec` already maps `.masked` and `.finalRounds` by `Equiv.refl`,
`Run.inRounds` leaves `v2PackingDec` unchanged across all 15 stages. -/
theorem inRounds_v2PackingDec :
    Exchange.Strict.Run.inRounds v2EquivFDec Geom.v2Geometry v2PackingDec = v2PackingDec := by
  funext i
  cases i <;> rfl

theorem v2PackingDec_roundOrder :
    Exchange.Strict.Run.RoundOrder v2EquivFDec Geom.v2Geometry v2PackingDec :=
  ⟨fun _ => rfl, fun _ => rfl⟩

#print axioms m31BytesEquiv
#print axioms fBytesEquiv
#print axioms gBytesEquiv
#print axioms decodeC1LeafStrict_encodeC1Leaf
#print axioms decodeC2LeafStrict_encodeC2Leaf
#print axioms decodeFoldLeafStrict_encodeFoldLeaf
#print axioms baseP5Equiv
#print axioms ordinarySampleFCarry_eq_natToDigits5
#print axioms v2EquivFDec
#print axioms reduce_v2EquivFDec_eq_ordinarySampleF
#print axioms fWireEquiv
#print axioms gWireEquiv
#print axioms pairToG
#print axioms ordinarySampleG_spec
#print axioms v2PackingDec
#print axioms inRounds_v2PackingDec

end
end Algebraic

end V2.Sound.GeomDec
