import AspisDeliveryCarrierCheck26
import contracts.SdkTypeModels_poolPubkeyEq

/-! The relayer transaction's instructions-sysvar image and the carrier check on it (round 5).

`carrierW26` is the 496-byte ASC8 carrier exactly as the relayer client writes it for a withdrawal
(crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs, `encode_tx_v1_ciphertext_carrier_v2`,
at ca8ecf2f3c4, called from crates/aspis-wallet/src/delivery.rs `terminal_with_delivery` with
carrier ordinal 0 and terminal ordinal 1): magic ASC8, version 1, kind 2 (withdrawal), presence
mask 0b10, digest encoding 1, ordinals 0 and 1 (u16 LE), four reserved zero bytes, then pool,
attempt id (= proof account), proof account, terminal-request SHA-256, recipient commitment (zero
for a withdrawal), change commitment, the zero recipient-ciphertext slot (208..352) and the
144-byte change ciphertext (352..496).

`image26` is the Solana instructions-sysvar serialisation of the two-instruction transaction
[carrier, Pool terminal] that `terminal_with_delivery` returns: u16 instruction count 2, u16 offsets
6 and 571, then per instruction u16 account count, 33-byte metas (flags, key), 32-byte program id,
u16 data length and data, and the trailing u16 current-instruction index 1. The carrier
instruction has one readonly signer meta (the wallet proof authority) and the SPL Noop program id;
the Pool instruction has the 18 metas of the Pool layout, the Pool program id and the 392-byte
terminal wire.

`image_model26`: the byte model accepts this image up to the digest step, and the digest tail is
exactly the change ciphertext. `carrier_accepts26`: with the emitted hash observed at
HASH(domain, ciphertext) = H and the statement digest equal to the bytes of H, the emitted check
returns Ok. `require_carrier26`: the full `require_delivery_carrier_v1` succeeds for a withdrawal
request on an account whose key is the instructions sysvar id, readonly, not a signer, and whose
borrowed data is this image. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace AspisRefine.Carrier26
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest

@[simp] theorem alen26 {N : Usize} (a : Array U8 N) : a.val.length = N.val := a.property

def carrierHead26 : List U8 :=
  [65#u8, 83#u8, 67#u8, 56#u8, 1#u8, 2#u8, 2#u8, 1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

/-- The withdrawal ASC8 carrier, bytes 0..352 (everything before the change ciphertext). -/
def carrierPre26 (pool proof requestHash change : Array U8 32#usize) : List U8 :=
  carrierHead26 ++ pool.val ++ proof.val ++ proof.val ++ requestHash.val ++ List.replicate 32 0#u8 ++
    change.val ++ List.replicate 144 0#u8

def carrierW26 (pool proof requestHash change : Array U8 32#usize) (cipher : List U8) : List U8 :=
  carrierPre26 pool proof requestHash change ++ cipher

def header26 : List U8 := [2#u8, 0#u8, 6#u8, 0#u8, 59#u8, 2#u8]

/-- Carrier instruction up to its data: one readonly signer meta, Noop program id, length 496. -/
def ix0Pre26 (authority : Array U8 32#usize) : List U8 :=
  [1#u8, 0#u8, 1#u8] ++ authority.val ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++ [240#u8, 1#u8]

/-- Pool instruction up to its data: 18 metas, Pool program id, length 392. -/
def ix1Pre26 (metas : List U8) (program : Array U8 32#usize) : List U8 :=
  [18#u8, 0#u8] ++ metas ++ program.val ++ [136#u8, 1#u8]

def image26 (authority pool proof requestHash change program : Array U8 32#usize)
    (cipher metas wire : List U8) : List U8 :=
  header26 ++ ix0Pre26 authority ++ carrierW26 pool proof requestHash change cipher ++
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

example : (core.num.U16.from_le_bytes (Array.make 2#usize [59#u8, 2#u8])).val = 571 := by decide

abbrev F26 (lo hi : U8) : Usize :=
  core.convert.num.FromUsizeU16.from (core.num.U16.from_le_bytes (Array.make 2#usize [lo, hi]))

@[simp] theorem f2_0 : (F26 2#u8 0#u8).val = 2 := v16_26 _ _ _ (by decide)
@[simp] theorem f6_0 : (F26 6#u8 0#u8).val = 6 := v16_26 _ _ _ (by decide)
@[simp] theorem f59_2 : (F26 59#u8 2#u8).val = 571 := v16_26 _ _ _ (by decide)
@[simp] theorem f1_0 : (F26 1#u8 0#u8).val = 1 := v16_26 _ _ _ (by decide)
@[simp] theorem f18_0 : (F26 18#u8 0#u8).val = 18 := v16_26 _ _ _ (by decide)
@[simp] theorem f136_1 : (F26 136#u8 1#u8).val = 392 := v16_26 _ _ _ (by decide)
@[simp] theorem f240_1 : (F26 240#u8 1#u8).val = 496 := v16_26 _ _ _ (by decide)

theorem magic26 : POOL_V1_DELIVERY_CARRIER_MAGIC.val = [65#u8, 83#u8, 67#u8, 56#u8] := by
  unfold POOL_V1_DELIVERY_CARRIER_MAGIC; rfl

theorem slice_split26 (P X R : List U8) (k : Nat) (hx : X.length = k) :
    List.slice P.length (P.length + k) (P ++ X ++ R) = X := by
  simp [List.slice, List.append_assoc, ← hx]

theorem read26 (d P R : List U8) (lo hi : U8) (o : Nat) (hd : d = P ++ lo :: hi :: R) (ho : P.length = o) :
    u16At26 d o = some (F26 lo hi) := by
  subst hd ho; exact u16_split26 P R lo hi

theorem nonzero_zero26 (c : List U8) (k : Nat) (h : ∀ i, k ≤ i → i < 352 → c[i]! = 0#u8) :
    nonzeroFrom26 c k false = false := by
  induction h' : 352 - k generalizing k with
  | zero => rw [nonzeroFrom26.eq_1]; simp; omega
  | succ n ih =>
    rw [nonzeroFrom26.eq_1, if_pos (by omega), h k (le_refl _) (by omega)]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact ih (k + 1) (fun i hi hl => h i (by omega) hl) (by omega)

theorem rd26 (d : List U8) (o : Nat) (h : o + 2 ≤ d.length) : u16At26 d o = some (F26 d[o]! d[o+1]!) := by
  unfold u16At26; simp only [h, if_true]

theorem gl26 (P R : List U8) (n : Nat) (h : n < P.length) : (P ++ R)[n]! = P[n]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem gr26 (P R : List U8) (n : Nat) (h : P.length ≤ n) : (P ++ R)[n]! = R[n - P.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

theorem grep26 (k m : Nat) (h : m < k) : (List.replicate k 0#u8)[m]! = 0#u8 := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, h, if_true, Option.getD_some]

@[simp] theorem uv32' : (32#usize : Usize).val = 32 := rfl
@[simp] theorem header_len26 : header26.length = 6 := rfl
@[simp] theorem head_len26 : carrierHead26.length = 16 := rfl
@[simp] theorem ix0_len26 (a : Array U8 32#usize) : (ix0Pre26 a).length = 69 := by
  simp only [ix0Pre26, List.length_append, alen26, uv32', List.length_cons, List.length_nil]
@[simp] theorem pre_len26 (pool proof requestHash change : Array U8 32#usize) :
    (carrierPre26 pool proof requestHash change).length = 352 := by
  simp only [carrierPre26, List.length_append, alen26, uv32', head_len26, List.length_replicate]
theorem carrier_len26 (pool proof requestHash change : Array U8 32#usize) (cipher : List U8) (hc : cipher.length = 144) :
    (carrierW26 pool proof requestHash change cipher).length = 496 := by
  simp only [carrierW26, List.length_append, pre_len26, hc]
theorem ix1_len26 (metas : List U8) (program : Array U8 32#usize) (hm : metas.length = 594) :
    (ix1Pre26 metas program).length = 630 := by
  simp only [ix1Pre26, List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]

section
variable (authority pool proof requestHash change program : Array U8 32#usize) (cipher metas wire : List U8)

theorem carrier_bytes_zero26 (i : Nat) (h1 : 208 ≤ i) (h2 : i < 352) :
    (carrierW26 pool proof requestHash change cipher)[i]! = 0#u8 := by
  have e : carrierW26 pool proof requestHash change cipher =
      (carrierHead26 ++ pool.val ++ proof.val ++ proof.val ++ requestHash.val ++ List.replicate 32 0#u8 ++ change.val) ++
        (List.replicate 144 0#u8 ++ cipher) := by
    simp only [carrierW26, carrierPre26, List.append_assoc]
  have l : (carrierHead26 ++ pool.val ++ proof.val ++ proof.val ++ requestHash.val ++ List.replicate 32 0#u8 ++ change.val).length = 208 := by
    simp only [List.length_append, alen26, uv32', head_len26, List.length_replicate]
  rw [e, gr26 _ _ _ (by omega), l, gl26 _ _ _ (by simp only [List.length_replicate]; omega), grep26 _ _ (by omega)]

theorem image_model26 (hc : cipher.length = 144) (hm : metas.length = 594) (hw : wire.length = 392) :
    carrierModel26 (image26 authority pool proof requestHash change program cipher metas wire) program.val true =
      .digest cipher := by
  have cl := carrier_len26 pool proof requestHash change cipher hc
  have il := ix1_len26 metas program hm
  have len : (image26 authority pool proof requestHash change program cipher metas wire).length = 1595 := by
    simp only [image26, List.length_append, header_len26, ix0_len26, cl, il, hw, List.length_cons, List.length_nil]
  set d := image26 authority pool proof requestHash change program cipher metas wire with hd
  -- the six-segment association of d: ((((header ++ ix0) ++ carrier) ++ ix1) ++ wire) ++ [1, 0]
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
  have at3 : ∀ n, 571 ≤ n → n < 1201 → d[n]! = (ix1Pre26 metas program)[n - 571]! := fun n h1 h2 => by
    simp only [hd, image26]
    rw [gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il]; omega),
      gr26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl]; omega)]
    simp only [List.length_append, header_len26, ix0_len26, cl]
  have at5 : ∀ n, 1593 ≤ n → d[n]! = [1#u8, 0#u8][n - 1593]! := fun n h1 => by
    simp only [hd, image26]
    rw [gr26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]; omega)]
    simp only [List.length_append, header_len26, ix0_len26, cl, il, hw]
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
    simp only [ix0Pre26]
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
    have e : d = (header26 ++ ix0Pre26 authority ++ carrierW26 pool proof requestHash change cipher ++ [18#u8, 0#u8] ++
        metas) ++ program.val ++ ([136#u8, 1#u8] ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image26, ix1Pre26, List.append_assoc]
    have l : (header26 ++ ix0Pre26 authority ++ carrierW26 pool proof requestHash change cipher ++ [18#u8, 0#u8] ++
        metas).length = 1167 := by
      simp only [List.length_append, header_len26, ix0_len26, cl, hm, List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sNoop : List.slice 41 (41 + 32) d = POOL_V1_DELIVERY_CARRIER_PROGRAM.val := by
    have e : d = (header26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val) ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++
        ([240#u8, 1#u8] ++ carrierW26 pool proof requestHash change cipher ++ ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image26, ix0Pre26, List.append_assoc]
    have l : (header26 ++ [1#u8, 0#u8, 1#u8] ++ authority.val).length = 41 := by
      simp only [List.length_append, header_len26, alen26, uv32', List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sCar : List.slice 75 (75 + 496) d = carrierW26 pool proof requestHash change cipher := by
    have e : d = (header26 ++ ix0Pre26 authority) ++ carrierW26 pool proof requestHash change cipher ++
        (ix1Pre26 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image26, List.append_assoc]
    have l : (header26 ++ ix0Pre26 authority).length = 75 := by
      simp only [List.length_append, header_len26, ix0_len26]
    rw [e, ← l]; exact slice_split26 _ _ _ 496 cl
  have zero := nonzero_zero26 (carrierW26 pool proof requestHash change cipher) 208
    (fun i h1 h2 => carrier_bytes_zero26 pool proof requestHash change cipher i h1 h2)
  have hc4 : ∀ n, n < 16 → (carrierW26 pool proof requestHash change cipher)[n]! = carrierHead26[n]! := fun n h => by
    simp only [carrierW26, carrierPre26]
    repeat rw [gl26 _ _ _ (by simp only [List.length_append, alen26, uv32', head_len26, List.length_replicate]; omega)]
  have head : (carrierW26 pool proof requestHash change cipher).slice 0 4 = POOL_V1_DELIVERY_CARRIER_MAGIC.val := by
    rw [magic26]
    simp only [carrierW26, carrierPre26, carrierHead26, List.slice, List.drop_zero, List.append_assoc,
      List.cons_append, List.take_succ_cons, List.take_zero, Nat.sub_zero]
  have b4 : (carrierW26 pool proof requestHash change cipher)[4]! = 1#u8 := by rw [hc4 4 (by omega)]; rfl
  have b5 : (carrierW26 pool proof requestHash change cipher)[5]! = 2#u8 := by rw [hc4 5 (by omega)]; rfl
  have tail : (carrierW26 pool proof requestHash change cipher).drop 352 = cipher := by
    simp only [carrierW26]
    rw [← pre_len26 pool proof requestHash change, List.drop_left]
  unfold carrierModel26
  simp only [len, show 1595 - 2 = 1593 from rfl, r1593, f1_0, g1, g0, sProg, sNoop, sCar, head, b4, b5, zero, tail]
  simp only [ne_eq, not_true_eq_false, ite_false, ite_true, Bool.false_eq_true, and_false, tail,
    show ¬ (1595 < 2) from by decide, show ¬ ((1 : Nat) = 0) from by decide]
end

#print axioms image_model26

#print axioms u16_split26
#print axioms v16_26
end AspisRefine.Carrier26
end
