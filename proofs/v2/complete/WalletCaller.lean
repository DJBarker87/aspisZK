import VerifierTransition

/-!
# `CommonCaller` for the wallet's public statement (`WalletCaller`)

`CommonCaller pub o pay env` joins (i) the encoded public bytes of `pub` against
`publicBytes pay env`, (ii) `StatementValid pub`, and (iii) `StatementMatch pub pay.toStatement`.
For `pub = Builder.pub p` (the statement the honest wallet publishes, `builtStatement`), with the
slices argument `o = none`, all three hold for every `p : Wire.PublicPayment`.
-/

noncomputable section
namespace V2.Complete.VPub

open Aeneas Aeneas.Std AspisV2
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Refine V2.Refine.OnlineProof V2.Refine.Iff V2.Refine.Rev
open V2.ZK3.Campaign.Seeded.Online
open V2.Coupling.R3
open aspis_statement.pool_v1.f5w24_types
open aspis_core.field
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem word_canon (x : M) : CanonM31 (Builder.word x) := by
  have h := ZMod.val_lt x
  change x.val < V2.Sound.p at h
  exact h

theorem word_abs (x : M) : absM31 (Builder.word x) = x := by
  unfold absM31
  change ((x.val : ℕ) : M) = x
  exact ZMod.natCast_zmod_val x

theorem row_match (d : Payment.Digest) : DigestM31Match (Builder.row d) d := by
  intro k
  refine ⟨Builder.word (d k), ?_, word_canon _, word_abs _⟩
  simp only [Builder.row, Builder.valArr, List.getElem?_ofFn]
  simp


section
variable (a : Wire.PublicPayment)

/-- Field-wise transport of `Builder.valid` to the verifier-typed copy. -/
theorem valid_variantV : PaymentPublic24Valid (variantV a) := by
  obtain ⟨hp,hd,hf,hz,hw⟩ := a.valid.1
  have canon (d : Payment.Digest) (i : Fin 10) :
      ((Builder.row d).val[i.val]'(by rw [Array.property]; exact i.isLt)).val < P.val := by
    simp only [Builder.row,Builder.valArr,List.getElem_ofFn]
    rw [P]
    exact ZMod.val_lt (d i)
  have asset : (Builder.word a.data.asset).val < P.val := by rw [P]; exact ZMod.val_lt a.data.asset
  have fee : Builder.word a.data.fee = 0#u32 ↔ Builder.addr32 a.data.payout = Array.repeat 32#usize 0#u8 := by
    rw [Builder.zero,← hz]
    exact ⟨fun h => by apply ZMod.val_injective; exact congrArg UScalar.val h,
      fun h => by rw [h]; rfl⟩
  rw [variantV]
  split
  · exact ⟨mt (Builder.zero _).mp hp,mt (Builder.zero _).mp hd,asset,canon _,canon _,canon _,canon _,hf,fee⟩
  next h =>
    obtain ⟨ha,lt,ne⟩ := hw (Bool.eq_false_iff.mpr h)
    exact ⟨mt (Builder.zero _).mp hp,mt (Builder.zero _).mp hd,asset,fun eq =>
      ha.ne' (congrArg UScalar.val eq),lt,hf,mt (Builder.zero _).mp ne,canon _,canon _,canon _,fee⟩

theorem validate_pubV :
    PaymentPublic24.validate (pubV a).payment = Result.ok (core.result.Result.Ok ()) :=
  payment_public24_validate_ok _ (valid_variantV a)

/-- `StatementValid (pubV a)`. -/
theorem statementValid_pubV : StatementValid (pubV a) := by
  refine ⟨validate_pubV a, ?_⟩
  exact transitionV_pubV a

theorem front_match (f : ℕ → Payment.Digest) (j : Fin 20) :
    ∃ r, (Builder.front f).val[j.val]? = some r ∧ DigestM31Match r (f j.val) := by
  refine ⟨Builder.row (f j.val), ?_, row_match _⟩
  rw [Builder.front, Builder.valArr, List.getElem?_ofFn]
  simp [List.ofFnNthVal, j.isLt]

theorem statementMatch_pubV : StatementMatch (pubV a) a.data.toStatement := by
  refine ⟨?_, ?_, row_match _, fun j => front_match _ j, fun j => front_match _ j⟩
  · unfold pubV variantV
    dsimp only
    by_cases h : a.data.transfer = true
    · rw [if_pos h]
      exact ⟨h, word_canon _, word_abs _, word_canon _, word_abs _, row_match _, row_match _, row_match _, row_match _⟩
    · rw [if_neg h]
      exact ⟨Bool.eq_false_iff.mpr h, word_canon _, word_abs _, word_canon _, word_abs _,
        word_canon _, word_abs _, row_match _, row_match _, row_match _⟩
  · show (Builder.index a).val = _
    simp [Builder.index, Builder.from64]
end

/-! ### The three slices of `publicBytes` and `InputBytesMatch` with `o = some c` -/

open V2.Sound.RO.Exchange.Strict.Run in
/-- A byte as a `U8`. -/
def u8Of (b : UInt8) : U8 :=
  U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)

theorem byte_u8Of (b : UInt8) : byte (u8Of b) = b := by
  apply UInt8.toNat_inj.mp
  rw [byte_val]; simp [u8Of]

theorem bytes_map_u8Of (l : List UInt8) : V2.Refine.bytes (l.map u8Of) = l := by
  simp [V2.Refine.bytes, Function.comp_def, byte_u8Of]

/-- The slice of a byte list of length `n`. -/
def sliceOf (n : Usize) (l : List UInt8) (h : l.length = n.val) : Slice U8 :=
  Array.to_slice (Array.from (n := n) (l.map u8Of) (by rw [List.length_map]; exact h))

theorem sliceOf_val (n : Usize) (l : List UInt8) (h : l.length = n.val) :
    (sliceOf n l h).val = l.map u8Of := by
  have e := Array.from_val (n := n) (l.map u8Of) (by rw [List.length_map]; exact h)
  rw [← e]
  simp [sliceOf, Array.to_slice]

theorem sliceOf_bytes (n : Usize) (l : List UInt8) (h : l.length = n.val) :
    V2.Refine.bytes (sliceOf n l h).val = l := by
  rw [sliceOf_val]; exact bytes_map_u8Of l

theorem sliceOf_length (n : Usize) (l : List UInt8) (h : l.length = n.val) :
    (sliceOf n l h).val.length = n.val := by
  rw [sliceOf_val, List.length_map, h]


section
open V2.Sound.RO.Exchange.Strict.Run

theorem state_length (n : ℕ) (r : Payment.Digest) (f : ℕ → Payment.Digest) :
    (state n r f).length = 848 := by
  simp only [state, List.length_append, u64, le32, encodedLength, List.length_cons, List.length_nil]

variable (a : Wire.PublicPayment)

/-- The three slices of `publicBytes`: payment, live tree state, afterstate. -/
def slicesV : aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices where
  pay_bytes := sliceOf 316#usize (payment a.data a.envelope) (sizes a.data a.envelope).1
  live_tree_bytes := sliceOf 848#usize (state a.data.appendIndex a.data.current a.data.frontier)
    (state_length _ _ _)
  afterstate_bytes := sliceOf 848#usize (state a.data.next a.data.nextRoot a.data.after)
    (state_length _ _ _)

theorem slicesV_sizes : V2.Refine.SliceSizes (slicesV a) :=
  ⟨sliceOf_length _ _ (sizes a.data a.envelope).1, sliceOf_length _ _ (state_length _ _ _),
    sliceOf_length _ _ (state_length _ _ _)⟩

theorem bytes_append' (x y : List U8) : V2.Refine.bytes (x ++ y) = V2.Refine.bytes x ++ V2.Refine.bytes y := by
  simp [V2.Refine.bytes]

theorem lane_bytes_pubV :
    V2.Refine.bytes (laneBytes (pubV a)) =
      [(a.data.nullifier 0).val.toUInt8 &&& 7] ++ u64 a.envelope.anchorSequence.val ++ u64 a.data.sequenceNumber := by
  unfold laneBytes
  simp only [bytes_append']
  have h1 : V2.Refine.bytes [Builder.lane a] = _ := Builder.laneBytes a
  have h2 : V2.Refine.bytes (core.num.U64.to_le_bytes (Builder.sequence a)).val = _ := V2.ProverRefine2.u64_word_bytes (Builder.sequence a)
  have h3 : V2.Refine.bytes (core.num.U64.to_le_bytes (Builder.counter a)).val = _ := V2.ProverRefine2.u64_word_bytes (Builder.counter a)
  change V2.Refine.bytes [Builder.lane a] ++ V2.Refine.bytes (core.num.U64.to_le_bytes (Builder.sequence a)).val ++
    V2.Refine.bytes (core.num.U64.to_le_bytes (Builder.counter a)).val = _
  rw [h1, h2, h3]
  rfl

theorem supplied_slicesV : V2.Refine.supplied (pubV a) (slicesV a) = publicBytes a.data a.envelope := by
  have magic : V2.Refine.bytes identifier.val = "ASF24V01".toUTF8.data.toList := by
    unfold V2.Refine.bytes; rfl
  unfold V2.Refine.supplied slicesV
  simp only [sliceOf_bytes, magic, lane_bytes_pubV, publicBytes, List.append_assoc]


/-- **CommonCaller for the wallet's public statement** (verifier-typed copy `pubV a` of
`Builder.pub a`, slices `slicesV a` cut from `publicBytes`). -/
theorem commonCaller_pubV :
    V2.Refine.Iff.CommonCaller (pubV a) (some (slicesV a)) a.data a.envelope :=
  ⟨⟨slicesV_sizes a, (supplied_slicesV a).symm⟩, statementValid_pubV a, statementMatch_pubV a⟩

#print axioms commonCaller_pubV
end
end V2.Complete.VPub
