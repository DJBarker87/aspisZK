import AspisDeliveryCarrierCheck26
import AspisV2CarrierFixtures
import contracts.SdkTypeModels_poolPubkeyEq

/-! The v2 relayer transaction's instructions-sysvar images and concrete settlement witnesses.

`carrierW26` is the 344-byte ASC8 v2 withdrawal carrier exactly as `encode_tx_v1_ciphertext_carrier_v2`
writes it (`crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs`, called from
`TxV1CiphertextCarrierV2::from_terminal_pq_v2` with carrier ordinal 0 and terminal ordinal 1):
magic ASC8, version 2, kind 2 (withdrawal), presence mask 0b10, digest encoding 1, ordinals 0 and 1
(u16 LE), scheme id 2 (X-Wing v2) at offset 12, three reserved zero bytes, then pool, attempt id
(= proof account), proof account, terminal-request SHA-256, zero recipient commitment, change
commitment (208-byte header), and the 136-byte v2 symmetric change ciphertext (208..344).

`carrierT26` is the 1,576-byte ASC8 v2 private-transfer carrier: magic ASC8, version 2, kind 1
(private transfer), presence mask 0b11, digest encoding 1, ordinals 0 and 1, scheme id 2 (X-Wing v2),
three reserved zero bytes, 208-byte header, and 1,368-byte ciphertexts (1,232-byte X-Wing recipient +
136-byte symmetric change).

`image26` is the Solana instructions-sysvar serialisation of the two-instruction withdrawal transaction
[v2 carrier (344 B), Pool terminal (18 metas, 392 B wire)]: u16 count 2, u16 offsets 6 and 419,
total length 1,443 bytes. `imageT26` is the analogous two-instruction private-transfer transaction
[v2 carrier (1,576 B), Pool terminal (18 metas, 392 B wire)]: offsets 6 and 1,651, total length 2,675.

`imageV1_26` is the legacy 496-byte v1 withdrawal carrier image (offsets 6 and 571, total 1,595 B),
proved refused with `InvalidDeliveryCarrier` (`legacy_v1_image_refused26`).

Concrete witnesses `stage2_withdrawal0_model26`, `stage2_transfer0_model26`, and
`stage2_legacy_v1_withdrawal0_refused26` instantiate these theorems on the exact exported bytes from
the accepted LiteSVM `relayer_stage2` transactions (`AspisV2CarrierFixtures`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace AspisRefine.Carrier26
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest

@[simp] theorem alen26 {N : Usize} (a : Array U8 N) : a.val.length = N.val := a.property

/-- v2 withdrawal 16-byte carrier head: ASC8, ver=2, kind=2, mask=0b10, enc=1, ord=(0,1), scheme=2 (X-Wing v2). -/
def carrierHead26 : List U8 :=
  [65#u8, 83#u8, 67#u8, 56#u8, 2#u8, 2#u8, 2#u8, 1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8]

/-- The v2 withdrawal ASC8 carrier header, bytes 0..208 (no empty 144-byte recipient slot). -/
def carrierPre26 (pool proof requestHash change : Array U8 32#usize) : List U8 :=
  carrierHead26 ++ pool.val ++ proof.val ++ proof.val ++ requestHash.val ++ List.replicate 32 0#u8 ++
    change.val

/-- The 344-byte v2 withdrawal ASC8 carrier: 208-byte header ++ 136-byte change ciphertext. -/
def carrierW26 (pool proof requestHash change : Array U8 32#usize) (cipher : List U8) : List U8 :=
  carrierPre26 pool proof requestHash change ++ cipher

/-- Sysvar header for [344-byte carrier, Pool terminal]: count=2, offsets=(6, 419). -/
def header26 : List U8 := [2#u8, 0#u8, 6#u8, 0#u8, 163#u8, 1#u8]

/-- Carrier instruction up to its data: one readonly signer meta, Noop program id, length 344 (`88 + 256`). -/
def ix0Pre26 (authority : Array U8 32#usize) : List U8 :=
  [1#u8, 0#u8, 1#u8] ++ authority.val ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++ [88#u8, 1#u8]

/-- Pool instruction up to its data: 18 metas, Pool program id, length 392. -/
def ix1Pre26 (metas : List U8) (program : Array U8 32#usize) : List U8 :=
  [18#u8, 0#u8] ++ metas ++ program.val ++ [136#u8, 1#u8]

/-- Two-instruction instructions-sysvar image for a v2 withdrawal (18 metas, 1,443 bytes). -/
def image26 (authority pool proof requestHash change program : Array U8 32#usize)
    (cipher metas wire : List U8) : List U8 :=
  header26 ++ ix0Pre26 authority ++ carrierW26 pool proof requestHash change cipher ++
    ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]

/-- v2 private-transfer 16-byte carrier head: ASC8, ver=2, kind=1, mask=0b11, enc=1, ord=(0,1), scheme=2. -/
def carrierHeadT26 : List U8 :=
  [65#u8, 83#u8, 67#u8, 56#u8, 2#u8, 1#u8, 3#u8, 1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8]

/-- The v2 private-transfer ASC8 carrier header, bytes 0..208. -/
def carrierPreT26 (pool proof requestHash recipient change : Array U8 32#usize) : List U8 :=
  carrierHeadT26 ++ pool.val ++ proof.val ++ proof.val ++ requestHash.val ++ recipient.val ++ change.val

/-- The 1,576-byte v2 private-transfer ASC8 carrier: 208-byte header ++ 1,368-byte ciphertexts. -/
def carrierT26 (pool proof requestHash recipient change : Array U8 32#usize) (cipher : List U8) : List U8 :=
  carrierPreT26 pool proof requestHash recipient change ++ cipher

/-- Sysvar header for [1,576-byte transfer carrier, Pool terminal]: count=2, offsets=(6, 1651). -/
def headerT26 : List U8 := [2#u8, 0#u8, 6#u8, 0#u8, 115#u8, 6#u8]

/-- Transfer carrier instruction up to its data: length 1,576 (`40 + 6*256`). -/
def ix0PreT26 (authority : Array U8 32#usize) : List U8 :=
  [1#u8, 0#u8, 1#u8] ++ authority.val ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++ [40#u8, 6#u8]

/-- Two-instruction instructions-sysvar image for a v2 private transfer (18 metas, 2,675 bytes). -/
def imageT26 (authority pool proof requestHash recipient change program : Array U8 32#usize)
    (cipher metas wire : List U8) : List U8 :=
  headerT26 ++ ix0PreT26 authority ++ carrierT26 pool proof requestHash recipient change cipher ++
    ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]

/-- Legacy v1 withdrawal 16-byte head (ver=1, scheme=0) and 496-byte carrier, for refusal witness. -/
def carrierHeadV1_26 : List U8 :=
  [65#u8, 83#u8, 67#u8, 56#u8, 1#u8, 2#u8, 2#u8, 1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

def carrierPreV1_26 (pool proof requestHash change : Array U8 32#usize) : List U8 :=
  carrierHeadV1_26 ++ pool.val ++ proof.val ++ proof.val ++ requestHash.val ++ List.replicate 32 0#u8 ++
    change.val ++ List.replicate 144 0#u8

def carrierV1_26 (pool proof requestHash change : Array U8 32#usize) (cipher : List U8) : List U8 :=
  carrierPreV1_26 pool proof requestHash change ++ cipher

def headerV1_26 : List U8 := [2#u8, 0#u8, 6#u8, 0#u8, 59#u8, 2#u8]

def ix0PreV1_26 (authority : Array U8 32#usize) : List U8 :=
  [1#u8, 0#u8, 1#u8] ++ authority.val ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++ [240#u8, 1#u8]

def imageV1_26 (authority pool proof requestHash change program : Array U8 32#usize)
    (cipher metas wire : List U8) : List U8 :=
  headerV1_26 ++ ix0PreV1_26 authority ++ carrierV1_26 pool proof requestHash change cipher ++
    ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]

theorem u16_split26 (P R : List U8) (lo hi : U8) :
    u16At26 (P ++ lo :: hi :: R) P.length =
      some (core.convert.num.FromUsizeU16.from (core.num.U16.from_le_bytes (Array.make 2#usize [lo, hi]))) := by
  unfold u16At26
  have : P.length + 2 ≤ (P ++ lo :: hi :: R).length := by simp
  simp only [this, if_true, Option.some.injEq]
  congr 3 <;> simp

theorem v16_26 (lo hi : U8) (n : Nat) (h : (core.num.U16.from_le_bytes (Array.make 2#usize [lo, hi])).val = n) :
    (core.convert.num.FromUsizeU16.from (core.num.U16.from_le_bytes (Array.make 2#usize [lo, hi]))).val = n := by
  rw [core.convert.num.FromUsizeU16.from_val_eq, h]

abbrev F26 (lo hi : U8) : Usize :=
  core.convert.num.FromUsizeU16.from (core.num.U16.from_le_bytes (Array.make 2#usize [lo, hi]))

@[simp] theorem f2_0 : (F26 2#u8 0#u8).val = 2 := v16_26 _ _ _ (by decide)
@[simp] theorem f6_0 : (F26 6#u8 0#u8).val = 6 := v16_26 _ _ _ (by decide)
@[simp] theorem f163_1 : (F26 163#u8 1#u8).val = 419 := v16_26 _ _ _ (by decide)
@[simp] theorem f88_1 : (F26 88#u8 1#u8).val = 344 := v16_26 _ _ _ (by decide)
@[simp] theorem f115_6 : (F26 115#u8 6#u8).val = 1651 := v16_26 _ _ _ (by decide)
@[simp] theorem f40_6 : (F26 40#u8 6#u8).val = 1576 := v16_26 _ _ _ (by decide)
@[simp] theorem f59_2 : (F26 59#u8 2#u8).val = 571 := v16_26 _ _ _ (by decide)
@[simp] theorem f240_1 : (F26 240#u8 1#u8).val = 496 := v16_26 _ _ _ (by decide)
@[simp] theorem f1_0 : (F26 1#u8 0#u8).val = 1 := v16_26 _ _ _ (by decide)
@[simp] theorem f18_0 : (F26 18#u8 0#u8).val = 18 := v16_26 _ _ _ (by decide)
@[simp] theorem f136_1 : (F26 136#u8 1#u8).val = 392 := v16_26 _ _ _ (by decide)

theorem magic26 : POOL_V1_DELIVERY_CARRIER_MAGIC.val = [65#u8, 83#u8, 67#u8, 56#u8] := by
  unfold POOL_V1_DELIVERY_CARRIER_MAGIC; rfl

theorem slice_split26 (P X R : List U8) (k : Nat) (hx : X.length = k) :
    List.slice P.length (P.length + k) (P ++ X ++ R) = X := by
  simp [List.slice, List.append_assoc, ← hx]

theorem read26 (d P R : List U8) (lo hi : U8) (o : Nat) (hd : d = P ++ lo :: hi :: R) (ho : P.length = o) :
    u16At26 d o = some (F26 lo hi) := by
  subst hd ho; exact u16_split26 P R lo hi

theorem rd26 (d : List U8) (o : Nat) (h : o + 2 ≤ d.length) : u16At26 d o = some (F26 d[o]! d[o+1]!) := by
  unfold u16At26; simp only [h, if_true]

theorem gl26 (P R : List U8) (n : Nat) (h : n < P.length) : (P ++ R)[n]! = P[n]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem gr26 (P R : List U8) (n : Nat) (h : P.length ≤ n) : (P ++ R)[n]! = R[n - P.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

@[simp] theorem uv32' : (32#usize : Usize).val = 32 := rfl
@[simp] theorem header_len26 : header26.length = 6 := rfl
@[simp] theorem head_len26 : carrierHead26.length = 16 := rfl
@[simp] theorem headerT_len26 : headerT26.length = 6 := rfl
@[simp] theorem headT_len26 : carrierHeadT26.length = 16 := rfl
@[simp] theorem headerV1_len26 : headerV1_26.length = 6 := rfl
@[simp] theorem headV1_len26 : carrierHeadV1_26.length = 16 := rfl

@[simp] theorem ix0_len26 (a : Array U8 32#usize) : (ix0Pre26 a).length = 69 := by
  simp only [ix0Pre26, List.length_append, alen26, uv32', List.length_cons, List.length_nil]
@[simp] theorem ix0T_len26 (a : Array U8 32#usize) : (ix0PreT26 a).length = 69 := by
  simp only [ix0PreT26, List.length_append, alen26, uv32', List.length_cons, List.length_nil]
@[simp] theorem ix0V1_len26 (a : Array U8 32#usize) : (ix0PreV1_26 a).length = 69 := by
  simp only [ix0PreV1_26, List.length_append, alen26, uv32', List.length_cons, List.length_nil]

@[simp] theorem pre_len26 (pool proof requestHash change : Array U8 32#usize) :
    (carrierPre26 pool proof requestHash change).length = 208 := by
  simp only [carrierPre26, List.length_append, alen26, uv32', head_len26, List.length_replicate]
theorem carrier_len26 (pool proof requestHash change : Array U8 32#usize) (cipher : List U8) (hc : cipher.length = 136) :
    (carrierW26 pool proof requestHash change cipher).length = 344 := by
  simp only [carrierW26, List.length_append, pre_len26, hc]

@[simp] theorem preT_len26 (pool proof requestHash recipient change : Array U8 32#usize) :
    (carrierPreT26 pool proof requestHash recipient change).length = 208 := by
  simp only [carrierPreT26, List.length_append, alen26, uv32', headT_len26]
theorem carrierT_len26 (pool proof requestHash recipient change : Array U8 32#usize) (cipher : List U8) (hc : cipher.length = 1368) :
    (carrierT26 pool proof requestHash recipient change cipher).length = 1576 := by
  simp only [carrierT26, List.length_append, preT_len26, hc]

@[simp] theorem preV1_len26 (pool proof requestHash change : Array U8 32#usize) :
    (carrierPreV1_26 pool proof requestHash change).length = 352 := by
  simp only [carrierPreV1_26, List.length_append, alen26, uv32', headV1_len26, List.length_replicate]
theorem carrierV1_len26 (pool proof requestHash change : Array U8 32#usize) (cipher : List U8) (hc : cipher.length = 144) :
    (carrierV1_26 pool proof requestHash change cipher).length = 496 := by
  simp only [carrierV1_26, List.length_append, preV1_len26, hc]

theorem ix1_len26 (metas : List U8) (program : Array U8 32#usize) (hm : metas.length = 594) :
    (ix1Pre26 metas program).length = 630 := by
  simp only [ix1Pre26, List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]

section
variable (authority pool proof requestHash recipient change program : Array U8 32#usize) (cipher metas wire : List U8)

theorem image_model26 (hc : cipher.length = 136) (hm : metas.length = 594) (hw : wire.length = 392) :
    carrierModel26 (image26 authority pool proof requestHash change program cipher metas wire) program.val true =
      .digest cipher := by
  have cl := carrier_len26 pool proof requestHash change cipher hc
  have il := ix1_len26 metas program hm
  have len : (image26 authority pool proof requestHash change program cipher metas wire).length = 1443 := by
    simp only [image26, List.length_append, header_len26, ix0_len26, cl, il, hw, List.length_cons, List.length_nil]
  set d := image26 authority pool proof requestHash change program cipher metas wire with hd
  have at0 : ∀ n, n < 6 → d[n]! = header26[n]! := fun n h => by
    simp only [hd, image26]
    rw [gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26]; omega),
      gl26 _ _ _ (by simp only [header_len26]; omega)]
  have at1 : ∀ n, 6 ≤ n → n < 75 → d[n]! = (ix0Pre26 authority)[n - 6]! := fun n h1 h2 => by
    simp only [hd, image26]
    rw [gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26]; omega),
      gr26 _ _ _ (by simp only [header_len26]; omega), header_len26]
  have at3 : ∀ n, 419 ≤ n → n < 1049 → d[n]! = (ix1Pre26 metas program)[n - 419]! := fun n h1 h2 => by
    simp only [hd, image26]
    rw [gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il]; omega),
      gr26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl]; omega)]
    simp only [List.length_append, header_len26, ix0_len26, cl]
  have at5 : ∀ n, 1441 ≤ n → d[n]! = [1#u8, 0#u8][n - 1441]! := fun n h1 => by
    simp only [hd, image26]
    rw [gr26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]; omega)]
    simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]
  have r0 : u16At26 d 0 = some (F26 2#u8 0#u8) := by
    rw [rd26 d 0 (by omega), at0 0 (by omega), at0 1 (by omega)]; rfl
  have r2 : u16At26 d 2 = some (F26 6#u8 0#u8) := by
    rw [rd26 d 2 (by omega), at0 2 (by omega), at0 3 (by omega)]; rfl
  have r4 : u16At26 d 4 = some (F26 163#u8 1#u8) := by
    rw [rd26 d 4 (by omega), at0 4 (by omega), at0 5 (by omega)]; rfl
  have r6 : u16At26 d 6 = some (F26 1#u8 0#u8) := by
    rw [rd26 d 6 (by omega), at1 6 (by omega) (by omega), at1 7 (by omega) (by omega)]; rfl
  have r73 : u16At26 d 73 = some (F26 88#u8 1#u8) := by
    rw [rd26 d 73 (by omega), at1 73 (by omega) (by omega), at1 74 (by omega) (by omega)]
    simp only [ix0Pre26]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]
    rfl
  have r419 : u16At26 d 419 = some (F26 18#u8 0#u8) := by
    rw [rd26 d 419 (by omega), at3 419 (by omega) (by omega), at3 420 (by omega) (by omega)]; rfl
  have r1047 : u16At26 d 1047 = some (F26 136#u8 1#u8) := by
    rw [rd26 d 1047 (by omega), at3 1047 (by omega) (by omega), at3 1048 (by omega) (by omega)]
    simp only [ix1Pre26]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]
    rfl
  have r1441 : u16At26 d 1441 = some (F26 1#u8 0#u8) := by
    rw [rd26 d 1441 (by omega), at5 1441 (by omega), at5 1442 (by omega)]; rfl
  have g1 : sysvarRanges26 d 1 = some (1015, 1049, 392) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r4, f163_1, r419, f18_0, r1047, f136_1, len]
    decide
  have g0 : sysvarRanges26 d 0 = some (41, 75, 344) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r2, f6_0, r6, f1_0, r73, f88_1, len]
    decide
  have sProg : List.slice 1015 (1015 + 32) d = program.val := by
    have e : d = (header26 ++ ix0Pre26 authority ++ carrierW26 pool proof requestHash change cipher ++ [18#u8, 0#u8] ++
        metas) ++ program.val ++ ([136#u8, 1#u8] ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image26, ix1Pre26, List.append_assoc]
    have l : (header26 ++ ix0Pre26 authority ++ carrierW26 pool proof requestHash change cipher ++ [18#u8, 0#u8] ++
        metas).length = 1015 := by
      simp only [List.length_append, header_len26, ix0_len26, cl, hm, List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sNoop : List.slice 41 (41 + 32) d = POOL_V1_DELIVERY_CARRIER_PROGRAM.val := by
    have e : d = (header26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val) ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++
        ([88#u8, 1#u8] ++ carrierW26 pool proof requestHash change cipher ++ ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image26, ix0Pre26, List.append_assoc]
    have l : (header26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val).length = 41 := by
      simp only [List.length_append, header_len26, alen26, uv32', List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sCar : List.slice 75 (75 + 344) d = carrierW26 pool proof requestHash change cipher := by
    have e : d = (header26 ++ ix0Pre26 authority) ++ carrierW26 pool proof requestHash change cipher ++
        (ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image26, List.append_assoc]
    have l : (header26 ++ ix0Pre26 authority).length = 75 := by
      simp only [List.length_append, header_len26, ix0_len26]
    rw [e, ← l]; exact slice_split26 _ _ _ 344 cl
  have hc4 : ∀ n, n < 16 → (carrierW26 pool proof requestHash change cipher)[n]! = carrierHead26[n]! := fun n h => by
    simp only [carrierW26, carrierPre26]
    repeat rw [gl26 _ _ _ (by simp only [List.length_append, alen26, uv32', head_len26, List.length_replicate]; omega)]
  have head : (carrierW26 pool proof requestHash change cipher).slice 0 4 = POOL_V1_DELIVERY_CARRIER_MAGIC.val := by
    rw [magic26]
    simp only [carrierW26, carrierPre26, carrierHead26, List.slice, List.drop_zero, List.append_assoc,
      List.cons_append, List.take_succ_cons, List.take_zero, Nat.sub_zero]
  have b4 : (carrierW26 pool proof requestHash change cipher)[4]! = 2#u8 := by rw [hc4 4 (by omega)]; rfl
  have b5 : (carrierW26 pool proof requestHash change cipher)[5]! = 2#u8 := by rw [hc4 5 (by omega)]; rfl
  have b12 : (carrierW26 pool proof requestHash change cipher)[12]! = 2#u8 := by rw [hc4 12 (by omega)]; rfl
  have tail : (carrierW26 pool proof requestHash change cipher).drop 208 = cipher := by
    simp only [carrierW26]
    rw [← pre_len26 pool proof requestHash change, List.drop_left]
  unfold carrierModel26
  simp only [len, show 1443 - 2 = 1441 from rfl, r1441, f1_0, g1, g0, sProg, sNoop, sCar, head, b4, b5, b12, tail]
  simp only [ne_eq, not_true_eq_false, ite_false, ite_true,
    show ¬ (1443 < 2) from by decide, show ¬ ((1 : Nat) = 0) from by decide,
    show ¬ (344 < 320) from by decide, show ¬ (344 > 2700) from by decide,
    show ¬ ((2#u8 : U8) = 0#u8) from by decide]

theorem image_model_transfer26 (hc : cipher.length = 1368) (hm : metas.length = 594) (hw : wire.length = 392) :
    carrierModel26 (imageT26 authority pool proof requestHash recipient change program cipher metas wire) program.val false =
      .digest cipher := by
  have cl := carrierT_len26 pool proof requestHash recipient change cipher hc
  have il := ix1_len26 metas program hm
  have len : (imageT26 authority pool proof requestHash recipient change program cipher metas wire).length = 2675 := by
    simp only [imageT26, List.length_append, headerT_len26, ix0T_len26, cl, il, hw, List.length_cons, List.length_nil]
  set d := imageT26 authority pool proof requestHash recipient change program cipher metas wire with hd
  have at0 : ∀ n, n < 6 → d[n]! = headerT26[n]! := fun n h => by
    simp only [hd, imageT26]
    rw [gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26]; omega),
      gl26 _ _ _ (by simp only [headerT_len26]; omega)]
  have at1 : ∀ n, 6 ≤ n → n < 75 → d[n]! = (ix0PreT26 authority)[n - 6]! := fun n h1 h2 => by
    simp only [hd, imageT26]
    rw [gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26]; omega),
      gr26 _ _ _ (by simp only [headerT_len26]; omega), headerT_len26]
  have at3 : ∀ n, 1651 ≤ n → n < 2281 → d[n]! = (ix1Pre26 metas program)[n - 1651]! := fun n h1 h2 => by
    simp only [hd, imageT26]
    rw [gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl, il]; omega),
      gr26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl]; omega)]
    simp only [List.length_append, headerT_len26, ix0T_len26, cl]
  have at5 : ∀ n, 2673 ≤ n → d[n]! = [1#u8, 0#u8][n - 2673]! := fun n h1 => by
    simp only [hd, imageT26]
    rw [gr26 _ _ _ (by simp only [List.length_append, headerT_len26, ix0T_len26, cl, il, hw]; omega)]
    simp only [List.length_append, headerT_len26, ix0T_len26, cl, il, hw]
  have r0 : u16At26 d 0 = some (F26 2#u8 0#u8) := by
    rw [rd26 d 0 (by omega), at0 0 (by omega), at0 1 (by omega)]; rfl
  have r2 : u16At26 d 2 = some (F26 6#u8 0#u8) := by
    rw [rd26 d 2 (by omega), at0 2 (by omega), at0 3 (by omega)]; rfl
  have r4 : u16At26 d 4 = some (F26 115#u8 6#u8) := by
    rw [rd26 d 4 (by omega), at0 4 (by omega), at0 5 (by omega)]; rfl
  have r6 : u16At26 d 6 = some (F26 1#u8 0#u8) := by
    rw [rd26 d 6 (by omega), at1 6 (by omega) (by omega), at1 7 (by omega) (by omega)]; rfl
  have r73 : u16At26 d 73 = some (F26 40#u8 6#u8) := by
    rw [rd26 d 73 (by omega), at1 73 (by omega) (by omega), at1 74 (by omega) (by omega)]
    simp only [ix0PreT26]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]
    rfl
  have r1651 : u16At26 d 1651 = some (F26 18#u8 0#u8) := by
    rw [rd26 d 1651 (by omega), at3 1651 (by omega) (by omega), at3 1652 (by omega) (by omega)]; rfl
  have r2279 : u16At26 d 2279 = some (F26 136#u8 1#u8) := by
    rw [rd26 d 2279 (by omega), at3 2279 (by omega) (by omega), at3 2280 (by omega) (by omega)]
    simp only [ix1Pre26]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]
    rfl
  have r2673 : u16At26 d 2673 = some (F26 1#u8 0#u8) := by
    rw [rd26 d 2673 (by omega), at5 2673 (by omega), at5 2674 (by omega)]; rfl
  have g1 : sysvarRanges26 d 1 = some (2247, 2281, 392) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r4, f115_6, r1651, f18_0, r2279, f136_1, len]
    decide
  have g0 : sysvarRanges26 d 0 = some (41, 75, 1576) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r2, f6_0, r6, f1_0, r73, f40_6, len]
    decide
  have sProg : List.slice 2247 (2247 + 32) d = program.val := by
    have e : d = (headerT26 ++ ix0PreT26 authority ++ carrierT26 pool proof requestHash recipient change cipher ++ [18#u8, 0#u8] ++
        metas) ++ program.val ++ ([136#u8, 1#u8] ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, imageT26, ix1Pre26, List.append_assoc]
    have l : (headerT26 ++ ix0PreT26 authority ++ carrierT26 pool proof requestHash recipient change cipher ++ [18#u8, 0#u8] ++
        metas).length = 2247 := by
      simp only [List.length_append, headerT_len26, ix0T_len26, cl, hm, List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sNoop : List.slice 41 (41 + 32) d = POOL_V1_DELIVERY_CARRIER_PROGRAM.val := by
    have e : d = (headerT26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val) ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++
        ([40#u8, 6#u8] ++ carrierT26 pool proof requestHash recipient change cipher ++ ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, imageT26, ix0PreT26, List.append_assoc]
    have l : (headerT26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val).length = 41 := by
      simp only [List.length_append, headerT_len26, alen26, uv32', List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sCar : List.slice 75 (75 + 1576) d = carrierT26 pool proof requestHash recipient change cipher := by
    have e : d = (headerT26 ++ ix0PreT26 authority) ++ carrierT26 pool proof requestHash recipient change cipher ++
        (ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, imageT26, List.append_assoc]
    have l : (headerT26 ++ ix0PreT26 authority).length = 75 := by
      simp only [List.length_append, headerT_len26, ix0T_len26]
    rw [e, ← l]; exact slice_split26 _ _ _ 1576 cl
  have hc4 : ∀ n, n < 16 → (carrierT26 pool proof requestHash recipient change cipher)[n]! = carrierHeadT26[n]! := fun n h => by
    simp only [carrierT26, carrierPreT26]
    repeat rw [gl26 _ _ _ (by simp only [List.length_append, alen26, uv32', headT_len26]; omega)]
  have head : (carrierT26 pool proof requestHash recipient change cipher).slice 0 4 = POOL_V1_DELIVERY_CARRIER_MAGIC.val := by
    rw [magic26]
    simp only [carrierT26, carrierPreT26, carrierHeadT26, List.slice, List.drop_zero, List.append_assoc,
      List.cons_append, List.take_succ_cons, List.take_zero, Nat.sub_zero]
  have b4 : (carrierT26 pool proof requestHash recipient change cipher)[4]! = 2#u8 := by rw [hc4 4 (by omega)]; rfl
  have b5 : (carrierT26 pool proof requestHash recipient change cipher)[5]! = 1#u8 := by rw [hc4 5 (by omega)]; rfl
  have b12 : (carrierT26 pool proof requestHash recipient change cipher)[12]! = 2#u8 := by rw [hc4 12 (by omega)]; rfl
  have tail : (carrierT26 pool proof requestHash recipient change cipher).drop 208 = cipher := by
    simp only [carrierT26]
    rw [← preT_len26 pool proof requestHash recipient change, List.drop_left]
  unfold carrierModel26
  simp only [len, show 2675 - 2 = 2673 from rfl, r2673, f1_0, g1, g0, sProg, sNoop, sCar, head, b4, b5, b12, tail]
  simp only [ne_eq, not_true_eq_false, ite_false, ite_true, Bool.false_eq_true,
    show ¬ (2675 < 2) from by decide, show ¬ ((1 : Nat) = 0) from by decide,
    show ¬ (1576 < 320) from by decide, show ¬ (1576 > 2700) from by decide,
    show ¬ ((2#u8 : U8) = 0#u8) from by decide]

/-- A legacy 496-byte v1 withdrawal carrier image is refused by `carrierModel26` with
`InvalidDeliveryCarrier` (for either `withdrawal = true` or `false`). -/
theorem legacy_v1_image_refused26 (w : Bool) (hc : cipher.length = 144) (hm : metas.length = 594) (hw : wire.length = 392) :
    carrierModel26 (imageV1_26 authority pool proof requestHash change program cipher metas wire) program.val w =
      .reject .InvalidDeliveryCarrier := by
  have cl := carrierV1_len26 pool proof requestHash change cipher hc
  have il := ix1_len26 metas program hm
  have len : (imageV1_26 authority pool proof requestHash change program cipher metas wire).length = 1595 := by
    simp only [imageV1_26, List.length_append, headerV1_len26, ix0V1_len26, cl, il, hw, List.length_cons, List.length_nil]
  set d := imageV1_26 authority pool proof requestHash change program cipher metas wire with hd
  have at0 : ∀ n, n < 6 → d[n]! = headerV1_26[n]! := fun n h => by
    simp only [hd, imageV1_26]
    rw [gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26]; omega),
      gl26 _ _ _ (by simp only [headerV1_len26]; omega)]
  have at1 : ∀ n, 6 ≤ n → n < 75 → d[n]! = (ix0PreV1_26 authority)[n - 6]! := fun n h1 h2 => by
    simp only [hd, imageV1_26]
    rw [gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26]; omega),
      gr26 _ _ _ (by simp only [headerV1_len26]; omega), headerV1_len26]
  have at3 : ∀ n, 571 ≤ n → n < 1201 → d[n]! = (ix1Pre26 metas program)[n - 571]! := fun n h1 h2 => by
    simp only [hd, imageV1_26]
    rw [gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il]; omega),
      gr26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl]; omega)]
    simp only [List.length_append, headerV1_len26, ix0V1_len26, cl]
  have at5 : ∀ n, 1593 ≤ n → d[n]! = [1#u8, 0#u8][n - 1593]! := fun n h1 => by
    simp only [hd, imageV1_26]
    rw [gr26 _ _ _ (by simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il, hw]; omega)]
    simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, il, hw]
  have r0 : u16At26 d 0 = some (F26 2#u8 0#u8) := by
    rw [rd26 d 0 (by omega), at0 0 (by omega), at0 1 (by omega)]; rfl
  have r2 : u16At26 d 2 = some (F26 6#u8 0#u8) := by
    rw [rd26 d 2 (by omega), at0 2 (by omega), at0 3 (by omega)]; rfl
  have r4 : u16At26 d 4 = some (F26 59#u8 2#u8) := by
    rw [rd26 d 4 (by omega), at0 4 (by omega), at0 5 (by omega)]; rfl
  have r6 : u16At26 d 6 = some (F26 1#u8 0#u8) := by
    rw [rd26 d 6 (by omega), at1 6 (by omega) (by omega), at1 7 (by omega) (by omega)]; rfl
  have r73 : u16At26 d 73 = some (F26 240#u8 1#u8) := by
    rw [rd26 d 73 (by omega), at1 73 (by omega) (by omega), at1 74 (by omega) (by omega)]
    simp only [ix0PreV1_26]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]
    rfl
  have r571 : u16At26 d 571 = some (F26 18#u8 0#u8) := by
    rw [rd26 d 571 (by omega), at3 571 (by omega) (by omega), at3 572 (by omega) (by omega)]; rfl
  have r1199 : u16At26 d 1199 = some (F26 136#u8 1#u8) := by
    rw [rd26 d 1199 (by omega), at3 1199 (by omega) (by omega), at3 1200 (by omega) (by omega)]
    simp only [ix1Pre26]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]
    rfl
  have r1593 : u16At26 d 1593 = some (F26 1#u8 0#u8) := by
    rw [rd26 d 1593 (by omega), at5 1593 (by omega), at5 1594 (by omega)]; rfl
  have g1 : sysvarRanges26 d 1 = some (1167, 1201, 392) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r4, f59_2, r571, f18_0, r1199, f136_1, len]
    decide
  have g0 : sysvarRanges26 d 0 = some (41, 75, 496) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r2, f6_0, r6, f1_0, r73, f240_1, len]
    decide
  have sProg : List.slice 1167 (1167 + 32) d = program.val := by
    have e : d = (headerV1_26 ++ ix0PreV1_26 authority ++ carrierV1_26 pool proof requestHash change cipher ++ [18#u8, 0#u8] ++
        metas) ++ program.val ++ ([136#u8, 1#u8] ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, imageV1_26, ix1Pre26, List.append_assoc]
    have l : (headerV1_26 ++ ix0PreV1_26 authority ++ carrierV1_26 pool proof requestHash change cipher ++ [18#u8, 0#u8] ++
        metas).length = 1167 := by
      simp only [List.length_append, headerV1_len26, ix0V1_len26, cl, hm, List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sNoop : List.slice 41 (41 + 32) d = POOL_V1_DELIVERY_CARRIER_PROGRAM.val := by
    have e : d = (headerV1_26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val) ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++
        ([240#u8, 1#u8] ++ carrierV1_26 pool proof requestHash change cipher ++ ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, imageV1_26, ix0PreV1_26, List.append_assoc]
    have l : (headerV1_26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val).length = 41 := by
      simp only [List.length_append, headerV1_len26, alen26, uv32', List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sCar : List.slice 75 (75 + 496) d = carrierV1_26 pool proof requestHash change cipher := by
    have e : d = (headerV1_26 ++ ix0PreV1_26 authority) ++ carrierV1_26 pool proof requestHash change cipher ++
        (ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, imageV1_26, List.append_assoc]
    have l : (headerV1_26 ++ ix0PreV1_26 authority).length = 75 := by
      simp only [List.length_append, headerV1_len26, ix0V1_len26]
    rw [e, ← l]; exact slice_split26 _ _ _ 496 cl
  have hc4 : ∀ n, n < 16 → (carrierV1_26 pool proof requestHash change cipher)[n]! = carrierHeadV1_26[n]! := fun n h => by
    simp only [carrierV1_26, carrierPreV1_26]
    repeat rw [gl26 _ _ _ (by simp only [List.length_append, alen26, uv32', headV1_len26, List.length_replicate]; omega)]
  have head : (carrierV1_26 pool proof requestHash change cipher).slice 0 4 = POOL_V1_DELIVERY_CARRIER_MAGIC.val := by
    rw [magic26]
    simp only [carrierV1_26, carrierPreV1_26, carrierHeadV1_26, List.slice, List.drop_zero, List.append_assoc,
      List.cons_append, List.take_succ_cons, List.take_zero, Nat.sub_zero]
  have b4 : (carrierV1_26 pool proof requestHash change cipher)[4]! = 1#u8 := by rw [hc4 4 (by omega)]; rfl
  unfold carrierModel26
  simp only [len, show 1595 - 2 = 1593 from rfl, r1593, f1_0, g1, g0, sProg, sNoop, sCar, head, b4]
  simp only [ne_eq, not_true_eq_false, not_false_eq_true, ite_false, ite_true,
    show ¬ (1595 < 2) from by decide, show ¬ ((1 : Nat) = 0) from by decide,
    show ¬ (496 < 320) from by decide, show ¬ (496 > 2700) from by decide,
    show ¬ ((1#u8 : U8) = 2#u8) from by decide]
end

/-! Concrete settlement-test-suite witnesses (`relayer_stage2` accepted v2 carriers and rejected v1 carrier). -/
open Fixtures in
theorem stage2_withdrawal0_model26 (metas wire : List U8) (hm : metas.length = 594) (hw : wire.length = 392) :
    carrierModel26
      (image26 stage2Authority w0Pool stage2ProofAccount w0RequestHash w0ChangeCommitment stage2PoolProgram
        stage2ChangeCipherV2 metas wire)
      stage2PoolProgram.val true = .digest stage2ChangeCipherV2 :=
  image_model26 stage2Authority w0Pool stage2ProofAccount w0RequestHash w0ChangeCommitment stage2PoolProgram
    stage2ChangeCipherV2 metas wire stage2ChangeCipherV2_len hm hw

open Fixtures in
theorem stage2_transfer0_model26 (metas wire : List U8) (hm : metas.length = 594) (hw : wire.length = 392) :
    carrierModel26
      (imageT26 stage2Authority t0Pool stage2ProofAccount t0RequestHash t0RecipientCommitment t0ChangeCommitment
        stage2PoolProgram stage2TransferCipherV2 metas wire)
      stage2PoolProgram.val false = .digest stage2TransferCipherV2 :=
  image_model_transfer26 stage2Authority t0Pool stage2ProofAccount t0RequestHash t0RecipientCommitment
    t0ChangeCommitment stage2PoolProgram stage2TransferCipherV2 metas wire stage2TransferCipherV2_len hm hw

open Fixtures in
theorem stage2_legacy_v1_withdrawal0_refused26 (w : Bool) (metas wire : List U8)
    (hm : metas.length = 594) (hw : wire.length = 392) :
    carrierModel26
      (imageV1_26 stage2Authority w0Pool stage2ProofAccount w0RequestHash w0ChangeCommitment stage2PoolProgram
        stage2LegacyV1Cipher metas wire)
      stage2PoolProgram.val w = .reject .InvalidDeliveryCarrier :=
  legacy_v1_image_refused26 stage2Authority w0Pool stage2ProofAccount w0RequestHash w0ChangeCommitment
    stage2PoolProgram stage2LegacyV1Cipher metas wire w stage2LegacyV1Cipher_len hm hw

#print axioms image_model26
#print axioms image_model_transfer26
#print axioms legacy_v1_image_refused26
#print axioms stage2_withdrawal0_model26
#print axioms stage2_transfer0_model26
#print axioms stage2_legacy_v1_withdrawal0_refused26
end AspisRefine.Carrier26
end
