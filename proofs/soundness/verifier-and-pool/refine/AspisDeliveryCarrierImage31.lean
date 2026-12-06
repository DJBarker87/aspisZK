import AspisDeliveryCarrierRequire26

/-! Round 9, part 3. The 19-account carrier image of the fee withdrawal and the meta serialisation row.

`image31` is `image26` (AspisDeliveryCarrierImage26.lean) for the fee withdrawal's Pool instruction: 19 account metas (627 bytes)
instead of 18 (594). The terminal wire is the same 392 bytes (a fee only changes the request's public fields, not its length).
The offsets: instruction 1 starts at 571, its metas end at 1200 (program id 1200..1232), data length at 1232, wire at 1234..1626,
current-instruction index at 1626, total 1628 bytes. The first instruction's meta flag byte is a parameter `f0`: the carrier's one
signer meta is the wallet proof authority, and `construct_instructions_data` writes the MESSAGE-level flags, so when the authority is
the fee payer (relayed transaction) the real byte is 3 (signer and writable), not the 1 that `image26` fixes. The carrier model does
not read it (`image_model31` holds for every `f0`).

NAMED RUNTIME ROW `AspisContracts.SOLANA_INSTRUCTIONS_SYSVAR31.metaSerialisation31` (round 9, kind RUNTIME-ROW-ADDED). Source:
solana-instructions-sysvar 2.2.2 (the version in Cargo.lock), src/lib.rs `serialize_instructions` (called by `construct_instructions_data`
and, for the sysvar account the runtime stores, by agave's `SanitizedMessage::decompile_instructions` in solana-message 2.4.0,
src/sanitized.rs, which takes `is_signer: self.is_signer(account_index)` and `is_writable: self.is_writable(account_index)`): per
account meta, one byte `meta_byte` (bit 0 `IS_SIGNER`, bit 1 `IS_WRITABLE`) then the 32 pubkey bytes. The row states that
the runtime's per-meta serialiser `ser` writes that byte and key, and that the program-visible `AccountInfo` flags are those
message-level flags (the `is_signer`/`is_writable` the entrypoint deserialiser hands the program for a top-level instruction; that
second clause is the agave-side fact and its source line has not been checked against an agave checkout here: marked for review). It is a
hypothesis of the carrier theorems, supplied by a satisfier; it is not an axiom. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace AspisContracts.SOLANA_INSTRUCTIONS_SYSVAR31
open Aeneas Aeneas.Std AspisX2

/-- The flag byte of the instructions sysvar: bit 0 signer, bit 1 writable. -/
def flagByte31 (isSigner isWritable : Bool) : U8 :=
  match isSigner, isWritable with
  | false, false => 0#u8
  | true, false => 1#u8
  | false, true => 2#u8
  | true, true => 3#u8

/-- The runtime serialises each account meta as a flag byte followed by the 32 key bytes, and the
`AccountInfo` flags are the message-level flags it serialises. -/
def metaSerialisation31 (ser : Bool → Bool → Array U8 32#usize → List U8)
    (a : Fin 19 → solana_account_info.AccountInfo) (msgSigner msgWritable : Fin 19 → Bool) : Prop :=
  (∀ s w k, ser s w k = flagByte31 s w :: k.val) ∧
  ∀ i, (a i).is_signer = msgSigner i ∧ (a i).is_writable = msgWritable i
end AspisContracts.SOLANA_INSTRUCTIONS_SYSVAR31

noncomputable section
namespace AspisRefine.Carrier31
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2 AspisRefine.PoolHash1
open aspis_statement.pool_v1.delivery_digest AspisRefine.Carrier26

/-- The 19 metas as the runtime writes them: for each account, its flags and key bytes. -/
def metasOf31 (ser : Bool → Bool → Array U8 32#usize → List U8)
    (a : Fin 19 → solana_account_info.AccountInfo) (kb : Fin 19 → Array U8 32#usize) : List U8 :=
  (List.finRange 19).flatMap (fun i => ser (a i).is_signer (a i).is_writable (kb i))

theorem metas_len31 (ser : Bool → Bool → Array U8 32#usize → List U8)
    (a : Fin 19 → solana_account_info.AccountInfo) (kb : Fin 19 → Array U8 32#usize)
    (msgSigner msgWritable : Fin 19 → Bool)
    (row : AspisContracts.SOLANA_INSTRUCTIONS_SYSVAR31.metaSerialisation31 ser a msgSigner msgWritable) :
    (metasOf31 ser a kb).length = 627 := by
  have each : ∀ i, (ser (a i).is_signer (a i).is_writable (kb i)).length = 33 := by
    intro i
    rw [row.1]
    simp
  simp only [metasOf31, List.length_flatMap, each]
  simp [List.map_const', List.sum_replicate, List.length_finRange]

/-- Carrier instruction up to its data: one signer meta with flag byte `f0`, Noop program id, length 496. -/
def ix0Pre31 (authority : Array U8 32#usize) (f0 : U8) : List U8 :=
  [1#u8, 0#u8, f0] ++ authority.val ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++ [240#u8, 1#u8]

/-- Pool instruction up to its data: 19 metas, Pool program id, length 392. -/
def ix1Pre31 (metas : List U8) (program : Array U8 32#usize) : List U8 :=
  [19#u8, 0#u8] ++ metas ++ program.val ++ [136#u8, 1#u8]

def image31 (authority : Array U8 32#usize) (f0 : U8) (pool proof requestHash change program : Array U8 32#usize)
    (cipher metas wire : List U8) : List U8 :=
  header26 ++ ix0Pre31 authority f0 ++ carrierW26 pool proof requestHash change cipher ++
    ix1Pre31 metas program ++ wire ++ [1#u8, 0#u8]

@[simp] theorem ix0_len31 (a : Array U8 32#usize) (f0 : U8) : (ix0Pre31 a f0).length = 69 := by
  simp only [ix0Pre31, List.length_append, alen26, uv32', List.length_cons, List.length_nil]

theorem ix1_len31 (metas : List U8) (program : Array U8 32#usize) (hm : metas.length = 627) :
    (ix1Pre31 metas program).length = 663 := by
  simp only [ix1Pre31, List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]

@[simp] theorem f19_0 : (F26 19#u8 0#u8).val = 19 := v16_26 _ _ _ (by decide)

section
variable (authority : Array U8 32#usize) (f0 : U8)
  (pool proof requestHash change program : Array U8 32#usize) (cipher metas wire : List U8)

theorem image_model31 (hc : cipher.length = 144) (hm : metas.length = 627) (hw : wire.length = 392) :
    carrierModel26 (image31 authority f0 pool proof requestHash change program cipher metas wire) program.val true =
      .digest cipher := by
  have cl := carrier_len26 pool proof requestHash change cipher hc
  have il := ix1_len31 metas program hm
  have len : (image31 authority f0 pool proof requestHash change program cipher metas wire).length = 1628 := by
    simp only [image31, List.length_append, header_len26, ix0_len31, cl, il, hw, List.length_cons, List.length_nil]
  set d := image31 authority f0 pool proof requestHash change program cipher metas wire with hd
  -- the six-segment association of d: ((((header ++ ix0) ++ carrier) ++ ix1) ++ wire) ++ [1, 0]
  have at0 : ∀ n, n < 6 → d[n]! = header26[n]! := fun n h => by
    simp only [hd, image31]
    rw [gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31]; omega),
      gl26 _ _ _ (by simp only [header_len26]; omega)]
  have at1 : ∀ n, 6 ≤ n → n < 75 → d[n]! = (ix0Pre31 authority f0)[n - 6]! := fun n h1 h2 => by
    simp only [hd, image31]
    rw [gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl, il]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31]; omega),
      gr26 _ _ _ (by simp only [header_len26]; omega), header_len26]
  have at3 : ∀ n, 571 ≤ n → n < 1234 → d[n]! = (ix1Pre31 metas program)[n - 571]! := fun n h1 h2 => by
    simp only [hd, image31]
    rw [gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl, il, hw]; omega),
      gl26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl, il]; omega),
      gr26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl]; omega)]
    simp only [List.length_append, header_len26, ix0_len31, cl]
  have at5 : ∀ n, 1626 ≤ n → d[n]! = [1#u8, 0#u8][n - 1626]! := fun n h1 => by
    simp only [hd, image31]
    rw [gr26 _ _ _ (by simp only [List.length_append, header_len26, ix0_len31, cl, il, hw]; omega)]
    simp only [List.length_append, header_len26, ix0_len31, cl, il, hw]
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
    simp only [ix0Pre31]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', List.length_cons, List.length_nil]
    rfl
  have r571 : u16At26 d 571 = some (F26 19#u8 0#u8) := by
    rw [rd26 d 571 (by omega), at3 571 (by omega) (by omega), at3 572 (by omega) (by omega)]; rfl
  have r1199 : u16At26 d 1232 = some (F26 136#u8 1#u8) := by
    rw [rd26 d 1232 (by omega), at3 1232 (by omega) (by omega), at3 1233 (by omega) (by omega)]
    simp only [ix1Pre31]
    rw [gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega),
      gr26 _ _ _ (by simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, alen26, uv32', hm, List.length_cons, List.length_nil]
    rfl
  have r1593 : u16At26 d 1626 = some (F26 1#u8 0#u8) := by
    rw [rd26 d 1626 (by omega), at5 1626 (by omega), at5 1627 (by omega)]; rfl
  have g1 : sysvarRanges26 d 1 = some (1200, 1234, 392) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r4, f59_2, r571, f19_0, r1199, f136_1, len]
    decide
  have g0 : sysvarRanges26 d 0 = some (41, 75, 496) := by
    unfold sysvarRanges26
    simp only [r0, f2_0, r2, f6_0, r6, f1_0, r73, f240_1, len]
    decide
  have sProg : List.slice 1200 (1200 + 32) d = program.val := by
    have e : d = (header26 ++ ix0Pre31 authority f0 ++ carrierW26 pool proof requestHash change cipher ++ [19#u8, 0#u8] ++
        metas) ++ program.val ++ ([136#u8, 1#u8] ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image31, ix1Pre31, List.append_assoc]
    have l : (header26 ++ ix0Pre31 authority f0 ++ carrierW26 pool proof requestHash change cipher ++ [19#u8, 0#u8] ++
        metas).length = 1200 := by
      simp only [List.length_append, header_len26, ix0_len31, cl, hm, List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sNoop : List.slice 41 (41 + 32) d = POOL_V1_DELIVERY_CARRIER_PROGRAM.val := by
    have e : d = (header26 ++ [1#u8, 0#u8, f0] ++ authority.val) ++ POOL_V1_DELIVERY_CARRIER_PROGRAM.val ++
        ([240#u8, 1#u8] ++ carrierW26 pool proof requestHash change cipher ++ ix1Pre31 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image31, ix0Pre31, List.append_assoc]
    have l : (header26 ++ [1#u8, 0#u8, f0] ++ authority.val).length = 41 := by
      simp only [List.length_append, header_len26, alen26, uv32', List.length_cons, List.length_nil]
    rw [e, ← l]; exact slice_split26 _ _ _ 32 (by simp only [alen26, uv32'])
  have sCar : List.slice 75 (75 + 496) d = carrierW26 pool proof requestHash change cipher := by
    have e : d = (header26 ++ ix0Pre31 authority f0) ++ carrierW26 pool proof requestHash change cipher ++
        (ix1Pre31 metas program ++ wire ++ [1#u8, 0#u8]) := by
      simp only [hd, image31, List.append_assoc]
    have l : (header26 ++ ix0Pre31 authority f0).length = 75 := by
      simp only [List.length_append, header_len26, ix0_len31]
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
  simp only [len, show 1628 - 2 = 1626 from rfl, r1593, f1_0, g1, g0, sProg, sNoop, sCar, head, b4, b5, zero, tail]
  simp only [ne_eq, not_true_eq_false, ite_false, ite_true, Bool.false_eq_true, and_false, tail,
    show ¬ (1628 < 2) from by decide, show ¬ ((1 : Nat) = 0) from by decide]
end

#print axioms metas_len31
#print axioms image_model31
end AspisRefine.Carrier31
end
