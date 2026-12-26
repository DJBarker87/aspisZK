import iff.NonVacuity

/-!
# Concrete Non-Vacuity on the Pinned `V2-PIN-5` Transfer (`8434fcae`) (`iff.TransferNonVacuity`)

Instantiates the unified verifier equivalence (`iff.TopIff`) on the pinned `V2-PIN-5`
Option B3 transfer fixture `docs/v2-128/b3replay/chain-fixtures/step2_transfer_A_to_R_C1`
(`2,037`-byte statement + `65,372`-byte proof; proof SHA-256 `8434fcae46833692...`, magic
`ASPIS5F5`, `output_lane = 2`, `1,254` SHA-256 queries).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff.TransferFixture

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff

/-! ### 1. Elaboration-time loading of `step2_transfer_A_to_R_C1` (`V2-PIN-5`) -/

open Lean Elab Command in
run_cmd do
  let cfDir := ((System.FilePath.mk (← getFileName)).parent.getD ".") / ".." / ".." / "b3replay" / "chain-fixtures"
  let stmtBs ← IO.FS.readBinFile (cfDir / "step2_transfer_A_to_R_C1.statement.bin")
  let proofBs ← IO.FS.readBinFile (cfDir / "step2_transfer_A_to_R_C1.proof.bin")
  unless stmtBs.size == 2037 do throwError "Unexpected statement length: {stmtBs.size}"
  unless proofBs.size == 65372 do throwError "Unexpected proof length: {proofBs.size}"
  let pubList := stmtBs.data.toList.map UInt8.toNat
  let magic16 := (proofBs.extract 0 16).data.toList.map UInt8.toNat
  let headStr := String.ofList ((proofBs.extract 0 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let bodyStr := String.ofList ((proofBs.extract 16 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let tailList := (proofBs.extract 64952 65372).data.toList.map UInt8.toNat
  unless (magic16.map Nat.toUInt8 ++ bodyStr.toList.map (fun c => c.toNat.toUInt8) ++ tailList.map Nat.toUInt8 == proofBs.data.toList) do
    throwError "transfer proof byte conversion failed"
  unless ((headStr.toList.map (fun c => c.toNat.toUInt8)) ++ tailList.map Nat.toUInt8 == proofBs.data.toList) do
    throwError "transfer full-head conversion failed"
  let add (n : Name) (ty v : Expr) := liftCoreM <| addDecl <| Declaration.defnDecl
    (.mk (.mk n [] ty) v .abbrev .safe [n])
  add `V2.Refine.Iff.TransferFixture.transferPubNat (toTypeExpr (List Nat)) (toExpr pubList)
  add `V2.Refine.Iff.TransferFixture.transferProofMagic16 (toTypeExpr (List Nat)) (toExpr magic16)
  add `V2.Refine.Iff.TransferFixture.transferProofHead (mkConst ``String) (mkStrLit headStr)
  add `V2.Refine.Iff.TransferFixture.transferProofBody (mkConst ``String) (mkStrLit bodyStr)
  add `V2.Refine.Iff.TransferFixture.transferProofTail (toTypeExpr (List Nat)) (toExpr tailList)

def transferPubBytes : Bytes := transferPubNat.map Nat.toUInt8
def transferProofMagic16Bytes : Bytes := transferProofMagic16.map Nat.toUInt8
def transferProofBodyBytes : Bytes :=
  List.ofFn fun i : Fin 64936 => (transferProofBody.toList[i.val]?.getD ' ').toNat.toUInt8
def transferProofPrefix : Bytes := transferProofMagic16Bytes ++ transferProofBodyBytes
def transferProofHints : Bytes := transferProofTail.map Nat.toUInt8
def transferProofBytes : Bytes := transferProofPrefix ++ transferProofHints

theorem transferPubBytes_length : transferPubBytes.length = 2037 := by
  rw [transferPubBytes, List.length_map]; rfl
theorem transferProofMagic16_length : transferProofMagic16Bytes.length = 16 := by
  rw [transferProofMagic16Bytes, List.length_map]; rfl
theorem transferProofBody_length : transferProofBodyBytes.length = 64936 := by
  rw [transferProofBodyBytes, List.length_ofFn]
theorem transferProofPrefix_length : transferProofPrefix.length = 64952 := by
  rw [transferProofPrefix, List.length_append, transferProofMagic16_length, transferProofBody_length]
theorem transferProofHints_length : transferProofHints.length = 420 := by
  rw [transferProofHints, List.length_map]; rfl
theorem transferProofBytes_length : transferProofBytes.length = 65372 := by
  rw [transferProofBytes, List.length_append, transferProofPrefix_length, transferProofHints_length]

private def u8OfByte (b : UInt8) : U8 :=
  U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)

private theorem byte_u8OfByte (b : UInt8) : byte (u8OfByte b) = b := by
  apply UInt8.toNat_inj.mp
  rw [byte_val]; simp [u8OfByte]

private theorem map_byte_u8OfByte (xs : Bytes) : (xs.map u8OfByte).map byte = xs := by
  rw [List.map_map]
  have eq : byte ∘ u8OfByte = id := funext byte_u8OfByte
  rw [eq, List.map_id]

def transferProof : Slice U8 :=
  Array.to_slice (Array.from (n := 65372#usize) (transferProofBytes.map u8OfByte)
    (by rw [List.length_map, transferProofBytes_length]; rfl))

theorem transferProof_bytes : bytes transferProof.val = transferProofBytes := by
  unfold bytes transferProof
  rw [Array.val_to_slice, Array.from_val]
  exact map_byte_u8OfByte transferProofBytes

theorem transferProof_take16 :
    (bytes transferProof.val).take 16 = Pin3Wire.pin3MagicBytes ++ [2] ++ List.replicate 7 0 := by
  rw [transferProof_bytes, transferProofBytes, transferProofPrefix, List.append_assoc,
    List.take_append_of_le_length (by rw [transferProofMagic16_length]),
    List.take_of_length_le (by rw [transferProofMagic16_length])]
  unfold transferProofMagic16Bytes transferProofMagic16 Pin3Wire.pin3MagicBytes
  decide

theorem transferProof_magic_pin5 :
    (bytes transferProof.val).take 8 = Pin3Wire.pin3MagicBytes := by
  have h := congrArg (List.take 8) transferProof_take16
  rw [List.take_take] at h
  simpa [Pin3Wire.pin3MagicBytes_length, List.append_assoc] using h

theorem transferProof_byte6_eq_70 : (bytes transferProof.val)[6]? = some (70 : UInt8) := by
  have h := congrArg (fun l : Bytes => l[6]?) transferProof_magic_pin5
  rw [List.getElem?_take_of_lt (by decide)] at h
  exact h.trans (by unfold Pin3Wire.pin3MagicBytes; decide)

def transferSlices : CanonicalPublicSlices where
  pay_bytes := Array.to_slice (Array.from (n := 316#usize)
    (((transferPubNat.drop 8).take 316).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  live_tree_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((transferPubNat.drop 341).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  afterstate_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((transferPubNat.drop 1189).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))

theorem transferSlices_sizes : SliceSizes transferSlices := by
  have hlen : transferPubNat.length = 2037 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [transferSlices, hlen]

/-! ### 2. Concrete transfer public statement (`transferPub`, `transferPay`, `transferEnv`) -/

private def natAnchorRoot : List ℕ :=
  [195074636, 46843731, 1199559990, 925364180, 55085994,
   1159985307, 2090462990, 38530908, 537474722, 781463409]

private def natNullifier : List ℕ :=
  [821423474, 183995397, 1693776816, 73916174, 1755092409,
   269884605, 116570831, 2037139245, 117972768, 853681794]

private def natRecipient : List ℕ :=
  [1546171868, 2066613918, 1528135764, 714936133, 936456733,
   880859190, 1094165044, 1982106936, 373671903, 878246822]

private def natChange : List ℕ :=
  [1334270033, 663536347, 436101967, 1824117618, 1983328064,
   166187245, 547268093, 1246732706, 2017003254, 1698500941]

private def natCurrRoot : List ℕ :=
  [1217428619, 1539690794, 600296055, 635644594, 1889950853,
   289855694, 300004399, 1106226356, 980634469, 615575456]

private def natNextRoot : List ℕ :=
  [232699597, 2024867634, 1063922032, 838554672, 2085160798,
   672777556, 960374250, 198537886, 1390301050, 651842226]

private def natFront0 : List ℕ :=
  [1012486084, 1445823916, 1615480818, 1554771845, 1673079487,
   580998275, 1647464338, 1579917290, 471059460, 166362676]

private def natAfter1 : List ℕ :=
  [904692780, 136639292, 638161291, 1325114881, 428122968,
   1456439465, 776202194, 1646180902, 759670439, 1395037812]

private def natPoolAddr : List ℕ :=
  [0x22, 0x08, 0xc6, 0x37, 0x3d, 0xd3, 0x13, 0xb2,
   0xf2, 0x76, 0xa5, 0x2d, 0x14, 0xfe, 0x93, 0x19,
   0x37, 0x9d, 0xd3, 0x7c, 0x98, 0xaa, 0x3b, 0x58,
   0xb6, 0x4d, 0xfc, 0x98, 0x2d, 0x1a, 0x52, 0x3f]

private def natDomainAddr : List ℕ :=
  [0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
   0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
   0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55,
   0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55, 0x55]

private def natPayoutAddr : List ℕ :=
  [0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09,
   0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09,
   0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09,
   0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09, 0x09]

private def natDeliveryAddr : List ℕ :=
  [0xec, 0x67, 0x8a, 0xf4, 0xeb, 0x7c, 0xf1, 0x38,
   0x94, 0x82, 0x37, 0xe0, 0x9a, 0x09, 0x36, 0x0a,
   0x8f, 0x02, 0x6c, 0x51, 0x8e, 0x8a, 0x45, 0x76,
   0x5e, 0xa0, 0x88, 0x95, 0x24, 0x81, 0x80, 0xdb]

private def m31OfNat (n : ℕ) : aspis_core.field.M31 :=
  U32.ofNat (n % 2147483648) (by
    have := Nat.mod_lt n (by decide : 0 < 2147483648)
    change n % 2147483648 ≤ 4294967295; omega)

private def m31Digest (xs : List ℕ) (hlen : xs.length = 10) : Array aspis_core.field.M31 10#usize :=
  Array.from (n := 10#usize) (xs.map m31OfNat) (by rw [List.length_map, hlen]; rfl)

private def emptyRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]?.getD (Array.repeat 10#usize 0#u32)

private def frontRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 0 then m31Digest natFront0 rfl else emptyRowM31 j

private def afterRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 1 then m31Digest natAfter1 rfl else emptyRowM31 j

private def digestOfNats (xs : List ℕ) : Payment.Digest :=
  fun i => ((xs[i.val]?.getD 0 : ℕ) : M)

private theorem all_eq_u8 (xs ys : List U8) (h : xs.length = ys.length) :
    (List.zip xs ys).allM (fun p => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      Result.ok (decide (¬ b = true))) = Result.ok (decide (xs = ys)) := by
  have hfn : (fun p : U8 × U8 => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      Result.ok (decide (¬ b = true))) = (fun p => Result.ok (decide (p.1 = p.2))) := by
    funext p
    have hne : core.cmp.PartialEqU8.ne p.1 p.2 = Result.ok (decide (p.1 ≠ p.2)) := by
      simp [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.ne]
    rw [hne, bind_ok]
    by_cases h1 : p.1 = p.2 <;> simp [h1]
  rw [hfn]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Pure.pure]
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons, bind_ok]
      by_cases hab : a = b
      · subst hab; simp [ih ys h]
      · simp [hab, Pure.pure]

private theorem partialEqArray_u8_eq (a b : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a.val = b.val)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by change a.val.length = b.val.length; rw [a.property, b.property]
  rw [ite_eq_left hlen]
  exact all_eq_u8 a.val b.val (by rw [a.property, b.property])

private theorem partialEqArray_u8_ne_zero (a : Array U8 32#usize) (i : ℕ) (hi : i < 32)
    (hne : a.val[i]? ≠ some 0#u8) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a (Array.repeat 32#usize 0#u8) =
      Result.ok false := by
  rw [partialEqArray_u8_eq]
  congr 1
  simp only [decide_eq_false_iff_not]
  intro heq
  apply hne
  have := congrArg (fun l : List U8 => l[i]?) heq
  simp only [Array.repeat_val, List.getElem?_replicate, show i < (32#usize).val from hi, ↓reduceIte] at this
  exact this

private theorem partialEqArray_refl_ne {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hzip : ∀ xs : List T,
        (List.zip xs xs).allM (fun p => do
          let b ← inst.ne p.1 p.2
          Result.ok (!b)) = Result.ok true := by
      intro xs; induction xs with
      | nil => simp [Pure.pure]
      | cons x xs ih => simp [List.zip_cons_cons, List.allM_cons, hrefl x, ih, Bind.bind]
    exact hzip a.val
  rw [heq]; simp [Bind.bind]

private theorem digest24_canonical_of_lt (d : Array aspis_core.field.M31 10#usize)
    (hlt : ∀ i : Fin 10, ∃ m, d.val[i.val]? = some m ∧ m.val < p) :
    aspis_statement.poseidon24.digest24_canonical d = Result.ok true := by
  unfold aspis_statement.poseidon24.digest24_canonical
    aspis_statement.poseidon24.digest24_canonical_loop
  have hgo : ∀ (k : ℕ) (i : Usize), i.val + k = 10 →
      aspis_statement.poseidon24.digest24_canonical_loop d i = Result.ok true := by
    intro k; induction k with
    | zero =>
      intro i hi
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hge : ¬(i.val < 10) := by omega
      simp [hge, Pure.pure, Bind.bind]
    | succ k ih =>
      intro i hi
      obtain ⟨m, hm, hmlt⟩ := hlt ⟨i.val, by omega⟩
      have hge_false : ¬(m ≥ aspis_core.field.P) := by
        show ¬(aspis_core.field.P.val ≤ m.val); unfold aspis_core.field.P; change ¬(p ≤ m.val); omega
      have hadd : (Std.Usize.wrapping_add i 1#usize).val + k = 10 := by
        rw [Usize.wrapping_add_val_eq]
        have h10 : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
        change (i.val + 1) % UScalar.size .Usize + k = 10
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
      have hlt10 : i < 10#usize := by show i.val < 10; omega
      have hidx : Array.index_usize d i = Result.ok m := by
        unfold Array.index_usize; rw [show d[i]? = some m from hm]
      rw [if_pos hlt10, hidx, bind_ok, if_neg hge_false]
      simp only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
      have hstep := ih (Std.Usize.wrapping_add i 1#usize) hadd
      unfold aspis_statement.poseidon24.digest24_canonical_loop
        aspis_statement.poseidon24.digest24_canonical_loop.body
        aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS at hstep
      simp only [Aeneas.Std.lift, bind_ok, bind_tc_ok] at hstep
      exact hstep
  exact hgo 10 0#usize rfl

private theorem natDigest_lt_p (xs : List ℕ) (hlen : xs.length = 10)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    ∀ i : Fin 10, ∃ m, (m31Digest xs hlen).val[i.val]? = some m ∧ m.val < p := by
  intro i
  have hlt := hxs i
  have hlen' : i.val < xs.length := by omega
  refine ⟨m31OfNat (xs[i.val]'hlen'), ?_, ?_⟩
  · simp [m31Digest, Array.from_val, List.getElem?_map, List.getElem?_eq_getElem hlen']
  · simp only [List.getElem?_eq_getElem hlen', Option.getD_some] at hlt
    change (xs[i.val]'hlen' % 2147483648) < p
    rw [Nat.mod_eq_of_lt (by unfold p at hlt; omega)]
    exact hlt

private theorem m31Digest_match (xs : List ℕ) (hlen : xs.length = 10)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    DigestM31Match (m31Digest xs hlen) (digestOfNats xs) := by
  intro i
  obtain ⟨m, hm, hmlt⟩ := natDigest_lt_p xs hlen hxs i
  refine ⟨m, hm, hmlt, ?_⟩
  have hlen' : i.val < xs.length := by omega
  have heq : m = m31OfNat (xs[i.val]'hlen') := by
    simp [m31Digest, Array.from_val, List.getElem?_map, List.getElem?_eq_getElem hlen'] at hm
    exact hm.symm
  subst heq
  unfold absM31 digestOfNats
  congr 1
  simp only [List.getElem?_eq_getElem hlen', Option.getD_some]
  have hlt := hxs i
  simp only [List.getElem?_eq_getElem hlen', Option.getD_some] at hlt
  change (xs[i.val]'hlen' % 2147483648) = xs[i.val]'hlen'
  rw [Nat.mod_eq_of_lt (by unfold p at hlt; omega)]

private theorem emptyRowM31_eq_getElem (j : Fin 20) :
    aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j.val]? = some (emptyRowM31 j.val) := by
  have hlen : j.val < aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length := by
    rw [aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property]; simp only [UScalar.ofNatCore_val_eq]; omega
  rw [List.getElem?_eq_getElem hlen]
  simp [emptyRowM31, List.getElem?_eq_getElem hlen]

private theorem emptyRowM31_match (j : Fin 20) :
    DigestM31Match (emptyRowM31 j.val) (digestOfNats (Payment.emptyRoots[j.val]?.getD [])) := by
  have hchk : ∀ lvl : Fin 20, ∀ k : Fin 10,
      let row := (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]?.getD
        (Array.repeat 10#usize 0#u32))
      let m := row.val[k.val]?.getD 0#u32
      m.val < p ∧ m.val = (Payment.emptyRoots[lvl.val]?.getD [])[k.val]?.getD 0 := by
    unfold aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 p Payment.emptyRoots
    decide
  intro k
  have hlt10 : k.val < (emptyRowM31 j.val).val.length := by
    rw [(emptyRowM31 j.val).property]; simp only [UScalar.ofNatCore_val_eq]; exact k.isLt
  refine ⟨(emptyRowM31 j.val).val[k.val], List.getElem?_eq_getElem hlt10, ?_, ?_⟩
  · have hc := (hchk j k).1
    change ((emptyRowM31 j.val).val[k.val]?.getD 0#u32).val < p at hc
    rw [List.getElem?_eq_getElem hlt10, Option.getD_some] at hc
    exact hc
  · have he := (hchk j k).2
    change ((emptyRowM31 j.val).val[k.val]?.getD 0#u32).val = _ at he
    rw [List.getElem?_eq_getElem hlt10, Option.getD_some] at he
    unfold absM31 digestOfNats
    rw [he]

private theorem bounded_append_carry_1 :
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry 1#u64 = Result.ok 1#usize := by
  unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop
  rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body
  have h1 : (0#usize < 20#usize) := by decide
  have h2 : (1#u64 &&& 1#u64) = 1#u64 := by decide
  have h3 : Std.U64.wrapping_shr 1#u64 1#u32 = 0#u64 := by decide
  have h4 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    have h2s : 2 < UScalar.size .Usize := UScalar.hSize 2#usize
    change (0 + 1) % UScalar.size .Usize = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  simp only [h1, ↓reduceIte, Aeneas.Std.lift, h2, h3, h4, bind_ok]
  rw [loop]
  have h5 : (1#usize < 20#usize) := by decide
  have h6 : (0#u64 &&& 1#u64) ≠ 1#u64 := by decide
  simp [h5, h6]

private theorem shr1_ge2 : ∀ n : Fin 20, 2 ≤ n.val →
    (Std.U64.wrapping_shr 1#u64 (U32.ofNat n.val (by have := n.isLt; change n.val ≤ 4294967295; omega)) &&& 1#u64) = 0#u64 := by
  decide

private theorem encodeWords_digestOfNats (xs : List ℕ)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    encodeWords (digestOfNats xs) =
      (List.ofFn fun i : Fin 10 => le32 (xs[i.val]?.getD 0)).flatten := by
  unfold encodeWords digestOfNats
  congr 1; congr 1; funext i
  rw [ZMod.val_natCast_of_lt (hxs i)]

private theorem encodeWords_frontierNats (f : ℕ → List ℕ)
    (hf : ∀ j : Fin 20, ∀ k : Fin 10, (f j.val)[k.val]?.getD 0 < p) :
    encodeWords (fun i : Fin (20 * 10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      digestOfNats (f j.1.val) j.2) =
    (List.ofFn fun i : Fin (20 * 10) =>
      let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
      le32 ((f j.1.val)[j.2.val]?.getD 0)).flatten := by
  unfold encodeWords digestOfNats
  congr 1; congr 1; funext i
  let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
  rw [ZMod.val_natCast_of_lt (hf j.1 j.2)]

private def encodeList10 (xs : List ℕ) : Bytes :=
  (List.ofFn fun i : Fin 10 => le32 (xs[i.val]?.getD 0)).flatten

private def encodeFrontier20 (f : ℕ → List ℕ) : Bytes :=
  (List.ofFn fun i : Fin (20 * 10) =>
    let j := (finProdFinEquiv (m := 20) (n := 10)).symm i
    le32 ((f j.1.val)[j.2.val]?.getD 0)).flatten

private theorem encodeFrontier20_eq_flatten (f : ℕ → List ℕ) :
    encodeFrontier20 f = (List.ofFn fun j : Fin 20 => encodeList10 (f j.val)).flatten := by
  have hmap : (List.ofFn fun j : Fin 20 => encodeList10 (f j.val)) =
      (List.ofFn fun j : Fin 20 => List.ofFn fun k : Fin 10 => le32 ((f j.val)[k.val]?.getD 0)).map List.flatten := by
    rw [List.map_ofFn]; rfl
  rw [hmap, ← List.flatten_flatten]
  unfold encodeFrontier20
  congr 1

private theorem list_split_40 (xs : List UInt8) (h : xs.length = 800) :
    xs = (List.ofFn fun j : Fin 20 => (xs.drop (40 * j.val)).take 40).flatten := by
  have hgo : ∀ (k : ℕ) (ys : List UInt8), ys.length = 40 * k →
      ys = (List.ofFn fun j : Fin k => (ys.drop (40 * j.val)).take 40).flatten := by
    intro k; induction k with
    | zero => intro ys hy; cases ys <;> simp at hy ⊢
    | succ k ih =>
      intro ys hy
      rw [List.ofFn_succ, List.flatten_cons]
      simp only [Fin.val_succ]
      have htail : (ys.drop 40).length = 40 * k := by rw [List.length_drop, hy]; omega
      have hrec := ih (ys.drop 40) htail
      conv_lhs => rw [← List.take_append_drop 40 ys]
      congr 1
      rw [hrec]
      congr 1; congr 1; funext j
      rw [List.drop_drop, show 40 + 40 * j.val = 40 * (j.val + 1) by omega]
  exact hgo 20 xs h

private theorem list_split5 {α : Type} (xs : List α) (h : xs.length = 2037) :
    xs = xs.take 8 ++ (xs.drop 8).take 316 ++ (xs.drop 324).take 17 ++
         (xs.drop 341).take 848 ++ (xs.drop 1189).take 848 := by
  have h1 : xs = xs.take 8 ++ xs.drop 8 := (List.take_append_drop 8 xs).symm
  have h2 : xs.drop 8 = (xs.drop 8).take 316 ++ xs.drop 324 := by
    rw [show (324 : ℕ) = 8 + 316 by decide, ← List.drop_drop]; exact (List.take_append_drop 316 _).symm
  have h3 : xs.drop 324 = (xs.drop 324).take 17 ++ xs.drop 341 := by
    rw [show (341 : ℕ) = 324 + 17 by decide, ← List.drop_drop]; exact (List.take_append_drop 17 _).symm
  have h4 : xs.drop 341 = (xs.drop 341).take 848 ++ xs.drop 1189 := by
    rw [show (1189 : ℕ) = 341 + 848 by decide, ← List.drop_drop]; exact (List.take_append_drop 848 _).symm
  have h5 : xs.drop 1189 = (xs.drop 1189).take 848 := by
    rw [List.take_of_length_le]; rw [List.length_drop, h]
  conv_lhs => rw [h1, h2, h3, h4, h5]
  simp only [List.append_assoc]

private theorem fromLEBytes_cons_nat_iff (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat = b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
  rw [BitVec.fromLEBytes, BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  have hw : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [Nat.mul_add]
  have hb := (BitVec.fromLEBytes bs ++ b).isLt
  rw [BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt hb, BitVec.toNat_append_eq_mul_add]
  simp only [Nat.reducePow]; omega

private theorem u64_to_le_bytes_small (x : U64) (hx : x.val < 256) :
    bytes (core.num.U64.to_le_bytes x).val = [x.val.toUInt8, 0, 0, 0, 0, 0, 0, 0] := by
  have hl : x.bv.toLEBytes.length = 8 := by
    have hp := (core.num.U64.to_le_bytes x).property
    unfold core.num.U64.to_le_bytes at hp
    rw [Array.from_val, List.length_map] at hp
    exact hp
  rcases hsplit : x.bv.toLEBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · simp [hsplit] at hl
  · have hnat : (BitVec.fromLEBytes x.bv.toLEBytes).toNat = x.val := by
      have h := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (b := x.bv) (by decide))
      rw [BitVec.toNat_cast] at h
      exact h.trans (U64.bv_toNat x)
    rw [hsplit] at hnat
    simp only [fromLEBytes_cons_nat_iff] at hnat
    have hnil : (BitVec.fromLEBytes []).toNat = 0 := rfl
    rw [hnil] at hnat
    have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
    have hb4 := b4.isLt; have hb5 := b5.isLt; have hb6 := b6.isLt; have hb7 := b7.isLt
    have e0 : b0.toNat = x.val := by omega
    have e1 : b1.toNat = 0 := by omega
    have e2 : b2.toNat = 0 := by omega
    have e3 : b3.toNat = 0 := by omega
    have e4 : b4.toNat = 0 := by omega
    have e5 : b5.toNat = 0 := by omega
    have e6 : b6.toNat = 0 := by omega
    have e7 : b7.toNat = 0 := by omega
    unfold core.num.U64.to_le_bytes bytes byte
    rw [Array.from_val, hsplit]
    change [b0.toNat.toUInt8, b1.toNat.toUInt8, b2.toNat.toUInt8, b3.toNat.toUInt8,
      b4.toNat.toUInt8, b5.toNat.toUInt8, b6.toNat.toUInt8, b7.toNat.toUInt8] = _
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; rfl
  · simp [hsplit] at hl

private def addrOfNats (xs : List ℕ) : Payment.Address :=
  fun i => ⟨(xs[i.val]?.getD 0) % 256, Nat.mod_lt _ (by decide)⟩

private theorem addr_addrOfNats (xs : List ℕ) (hlen : xs.length = 32) :
    Run.addr (addrOfNats xs) = xs.map Nat.toUInt8 := by
  unfold Run.addr addrOfNats
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, hlen])
  intro i hi _
  have hi' : i < xs.length := by rw [hlen]; simpa [List.length_ofFn] using hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem?_eq_getElem hi', Option.getD_some]
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8]

private theorem addrOfNats_ne_zero (xs : List ℕ) (i : Fin 32) (h : xs[i.val]?.getD 0 % 256 ≠ 0) :
    addrOfNats xs ≠ 0 := by
  intro heq
  have := congrArg Fin.val (congrFun heq i)
  exact h this

private def u8ArrOfNats (xs : List ℕ) (hlen : xs.length = 32) : Array U8 32#usize :=
  Array.from (n := 32#usize) (xs.map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map, hlen]; rfl)

private theorem u8ArrOfNats_match (xs : List ℕ) (hlen : xs.length = 32) :
    ∀ i : Fin 32, ∃ u, (u8ArrOfNats xs hlen).val[i.val]? = some u ∧
      (byte u).toNat = (addrOfNats xs i).val := by
  intro i
  have hi : i.val < xs.length := by omega
  refine ⟨u8OfByte (xs[i.val]'hi).toUInt8, ?_, ?_⟩
  · simp [u8ArrOfNats, Array.from_val, List.getElem?_map, List.getElem?_eq_getElem hi]
  · rw [byte_u8OfByte]
    simp [addrOfNats, List.getElem?_eq_getElem hi, Nat.toUInt8]

private theorem u8ArrOfNats_bytes_eq (xs : List ℕ) (hlen : xs.length = 32) :
    bytes (u8ArrOfNats xs hlen).val = xs.map Nat.toUInt8 := by
  unfold bytes u8ArrOfNats
  rw [Array.from_val, List.map_map]
  simp [Function.comp_def, byte_u8OfByte]


def transferPub : PairForestTerminalStatement24 where
  payment := .PrivateTransfer {
    pool := u8ArrOfNats natPoolAddr rfl
    deployment_domain := u8ArrOfNats natDomainAddr rfl
    anchor_sequence := 0#u64
    anchor_root := m31Digest natAnchorRoot rfl
    nullifier := m31Digest natNullifier rfl
    asset_id := 77#u32
    recipient_commitment := m31Digest natRecipient rfl
    change_commitment := m31Digest natChange rfl
    fee_amount := 37#u32
    fee_payout_token_account := u8ArrOfNats natPayoutAddr rfl
    delivery_digest := u8ArrOfNats natDeliveryAddr rfl
    expiry_slot := 0#u32
  }
  transition := {
    live_snapshot := {
      pool := u8ArrOfNats natPoolAddr rfl
      deployment_domain := u8ArrOfNats natDomainAddr rfl
      sequence := 1#u64
      next_pair_index := 1#u64
      current_root := m31Digest natCurrRoot rfl
      frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => frontRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }
    candidate_afterstate := {
      next_pair_index := 2#u64
      next_root := m31Digest natNextRoot rfl
      next_frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => afterRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }
    output_lane := 2#u8
    checkpoint_sequence := 0#u64
  }

private def frontNats (j : ℕ) : List ℕ :=
  if j = 0 then natFront0 else Payment.emptyRoots[j]?.getD []

private def afterNats (j : ℕ) : List ℕ :=
  if j = 1 then natAfter1 else Payment.emptyRoots[j]?.getD []

def transferPay : Payment.Public where
  transfer := true
  asset := (77 : M)
  fee := (37 : M)
  amount := (0 : M)
  anchor := digestOfNats natAnchorRoot
  nullifier := digestOfNats natNullifier
  recipient := digestOfNats natRecipient
  change := digestOfNats natChange
  nextRoot := digestOfNats natNextRoot
  appendIndex := 1
  frontier := fun j => digestOfNats (frontNats j)
  after := fun j => digestOfNats (afterNats j)
  pool := addrOfNats natPoolAddr
  domain := addrOfNats natDomainAddr
  payout := addrOfNats natPayoutAddr
  destination := fun _ => 0
  livePool := addrOfNats natPoolAddr
  liveDomain := addrOfNats natDomainAddr
  sequenceNumber := 1
  next := 2
  current := digestOfNats natCurrRoot

def transferEnv : Envelope where
  anchorSequence := ⟨0, by decide⟩
  delivery := addrOfNats natDeliveryAddr
  expiry := ⟨0, by decide⟩

/-! ### 3. Discharging `Payment.validate`, `StatementValid`, `StatementMatch`, and `CommonCaller` -/

private theorem carry_transfer : Payment.carry transferPay.toStatement = 1 := rfl

theorem transfer_payment_validate : Payment.validate transferPay = some transferPay.toStatement := by
  have hasset : (77 : M).val < 2 ^ 31 - 1 := by
    change ((77 : ℕ) : M).val < 2 ^ 31 - 1
    rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  have hfee : (37 : M).val < 2 ^ 30 := by
    change ((37 : ℕ) : M).val < 2 ^ 30
    rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  have hfee_pos : (37 : M) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [show (37 : M).val = 37 from ZMod.val_natCast_of_lt (by unfold p; decide)] at hv
    simp at hv
  have hpay : Payment.paymentValid transferPay := by
    refine ⟨addrOfNats_ne_zero natPoolAddr ⟨0, by decide⟩ (by unfold natPoolAddr; decide),
      addrOfNats_ne_zero natDomainAddr ⟨0, by decide⟩ (by unfold natDomainAddr; decide),
      hfee, ?_, fun h => by simp [transferPay] at h⟩
    exact ⟨fun h => absurd h hfee_pos, fun h => absurd h (addrOfNats_ne_zero natPayoutAddr ⟨0, by decide⟩ (by unfold natPayoutAddr; decide))⟩
  have htr : Payment.transitionValid transferPay := by
    refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    have hne1 : j ≠ 1 := hne
    by_cases h0 : j = 0
    · subst h0
      simp only [transferPay, carry_transfer, show 0 < 1 by decide, true_or, ↓reduceIte, afterNats]
      rfl
    · have hbit : (1 : ℕ).testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge2 : 2 ≤ j := by omega
        have hlt : 1 < 2 ^ j := calc 1 < 4 := by decide
          _ = 2 ^ 2 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge2
        simp [Nat.div_eq_of_lt hlt]
      simp only [transferPay, carry_transfer, hbit, or_true, ↓reduceIte, afterNats, hne1]
      rfl
  have hc0 : Payment.canonicalTree transferPay.appendIndex transferPay.current transferPay.frontier := by
    refine ⟨by decide, fun h => by simp [transferPay] at h, ?_⟩
    intro j hj hbit
    have hj0 : j ≠ 0 := by intro h; subst h; simp [transferPay] at hbit
    simp only [transferPay, frontNats, hj0, ↓reduceIte]
    rfl
  have hc1 : Payment.canonicalTree transferPay.next transferPay.nextRoot transferPay.after := by
    refine ⟨by decide, fun h => by simp [transferPay] at h, ?_⟩
    intro j hj hbit
    have hj1 : j ≠ 1 := by
      intro h; subst h
      change Nat.testBit 2 1 = false at hbit
      exact absurd hbit (by decide)
    simp only [transferPay, afterNats, hj1, ↓reduceIte]
    rfl
  exact (Payment.validated transferPay transferPay.toStatement).mpr ⟨⟨hpay, htr, hc0, hc1⟩, rfl⟩

theorem transfer_statementValid : StatementValid transferPub := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
  have hrec : ∀ i : Fin 10, natRecipient[i.val]?.getD 0 < p := by unfold natRecipient p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
  refine ⟨?_, u8ArrOfNats natPoolAddr rfl, u8ArrOfNats natDomainAddr rfl, rfl, rfl, ?_⟩
  · -- PaymentPublic24.validate (V2-PIN-5 Option B3: no cm[9] != 0 check)
    unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate transferPub
    dsimp only
    rw [partialEqArray_u8_ne_zero _ 0 (by decide) (by unfold u8ArrOfNats natPoolAddr; decide), bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_u8_ne_zero _ 0 (by decide) (by unfold u8ArrOfNats natDomainAddr; decide), bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hasset : ¬(77#u32 ≥ aspis_core.field.P) := by unfold aspis_core.field.P; decide
    have hvl : aspis_statement.spend.VALUE_LIMIT = Result.ok 1073741824#u32 := by
      unfold aspis_statement.spend.VALUE_LIMIT; rfl
    have hfee_lt : ¬(37#u32 ≥ 1073741824#u32) := by decide
    simp only [hasset, ↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natAnchorRoot rfl hanch), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natNullifier rfl hnull), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natRecipient rfl hrec), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natChange rfl hchg), bind_ok]
    simp only [↓reduceIte, hvl, bind_ok, hfee_lt]
    rw [partialEqArray_u8_ne_zero _ 0 (by decide) (by unfold u8ArrOfNats natPayoutAddr; decide), bind_ok]
    simp only [show ((37#u32 = 0#u32) != false) = false by decide, Bool.false_eq_true, ↓reduceIte]
  · unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 transferPub
    dsimp only
    have hu8_ne : ∀ x : U8, core.cmp.PartialEqU8.ne x x = Result.ok false := fun x => by
      simp [core.cmp.impls.PartialEqU8.ne]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_refl_ne core.cmp.PartialEqU8 hu8_ne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcap : aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = Result.ok 1048576#u64 := by
      unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
      rfl
    have hseq : (1#u64 != 1#u64) = false := by decide
    have hltcap : ¬(1#u64 ≥ 1048576#u64) := by decide
    have hchk : U64.checked_add 1#u64 1#u64 = some 2#u64 := rfl
    have hoptne : core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
        (some 2#u64) (some 2#u64) = Result.ok false := by
      change (do let b ← core.cmp.PartialEqU64.eq 2#u64 2#u64; Result.ok (!b)) = Result.ok false
      simp [core.cmp.impls.PartialEqU64.eq, liftFun2]
    simp only [hseq, Bool.false_eq_true, ↓reduceIte, hcap, hltcap, hchk, Aeneas.Std.lift, hoptne,
      bind_ok, bounded_append_carry_1]
    let fArr := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => frontRowM31 j.val)
      (by rw [List.length_ofFn]; rfl)
    let aArr := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => afterRowM31 j.val)
      (by rw [List.length_ofFn]; rfl)
    have hm31_refl : ∀ x : aspis_core.field.M31,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = Result.ok false := by
      intro x
      change (do let b ← Result.ok (decide (x = x)); Result.ok (!b)) = Result.ok false
      simp
    have hloop : ∀ (k : ℕ) (lvl : Usize), lvl.val + k = 20 →
        aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop fArr aArr 1#u64 1#usize lvl =
          Result.ok (.Ok ()) := by
      intro k; induction k with
      | zero =>
        intro lvl hlvl
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
        have hge : ¬(lvl < 20#usize) := by show ¬(lvl.val < 20); omega
        simp [hge]
      | succ k ih =>
        intro lvl hlvl
        have hstep_lvl : (Std.Usize.wrapping_add lvl 1#usize).val + k = 20 := by
          rw [Usize.wrapping_add_val_eq]
          have h20 : 20 < UScalar.size .Usize := UScalar.hSize 20#usize
          change (lvl.val + 1) % UScalar.size .Usize + k = 20
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hbody : aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
            fArr aArr 1#u64 1#usize lvl =
            Result.ok (.cont (Std.Usize.wrapping_add lvl 1#usize)) := by
          unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
          have hlt20 : lvl < 20#usize := by show lvl.val < 20; omega
          simp only [hlt20, ↓reduceIte]
          by_cases h1 : lvl = 1#usize
          · subst h1; simp [Aeneas.Std.lift]
          · have hne1 : (lvl != 1#usize) = true := bne_iff_ne.mpr h1
            simp only [hne1, ↓reduceIte]
            have ha_get : aArr.val[lvl.val]? = some (afterRowM31 lvl.val) := by
              simp only [aArr, Array.from_val, List.getElem?_ofFn, show lvl.val < 20 by omega, ↓reduceDIte]
            have he_get := emptyRowM31_eq_getElem ⟨lvl.val, by omega⟩
            have ha_idx : Array.index_usize aArr lvl = Result.ok (afterRowM31 lvl.val) := by
              simp [Array.index_usize, ha_get]
            have he_idx : Array.index_usize aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl =
                Result.ok (emptyRowM31 lvl.val) := by
              simp [Array.index_usize, he_get]
            by_cases h0 : lvl.val = 0
            · have hlt1 : lvl < 1#usize := by show lvl.val < 1; omega
              have ha0 : afterRowM31 lvl.val = emptyRowM31 lvl.val := by rw [h0]; rfl
              simp [hlt1, he_idx, ha_idx, ha0, partialEqArray_refl_ne _ hm31_refl, Aeneas.Std.lift]
            · have hnotlt1 : ¬(lvl < 1#usize) := by show ¬(lvl.val < 1); omega
              have hcast : UScalar.cast .U32 lvl = U32.ofNat lvl.val (by change lvl.val ≤ 4294967295; omega) := by
                apply UScalar.eq_of_val_eq
                rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by show lvl.val < 2 ^ 32; omega)]; rfl
              simp only [hnotlt1, ↓reduceIte, Aeneas.Std.lift, hcast, bind_ok]
              have hge2 : 2 ≤ lvl.val := by
                have : lvl.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
                omega
              have hshr0 := shr1_ge2 ⟨lvl.val, by omega⟩ hge2
              have hae : afterRowM31 lvl.val = emptyRowM31 lvl.val := by
                unfold afterRowM31; rw [ite_eq_right (by omega)]
              simp [hshr0, he_idx, ha_idx, hae, partialEqArray_refl_ne _ hm31_refl]
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; rw [hbody, bind_ok]
        exact ih _ hstep_lvl
    exact hloop 20 0#usize rfl

theorem transfer_statementMatch : StatementMatch transferPub transferPay.toStatement where
  payment_variant := by
    have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
    have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
    have hrec : ∀ i : Fin 10, natRecipient[i.val]?.getD 0 < p := by unfold natRecipient p; decide
    have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
    refine ⟨rfl, ?_, rfl, ?_, rfl,
      m31Digest_match natAnchorRoot rfl hanch,
      m31Digest_match natNullifier rfl hnull,
      m31Digest_match natRecipient rfl hrec,
      m31Digest_match natChange rfl hchg⟩
    · unfold CanonM31 p; decide
    · unfold CanonM31 p; decide
  append_index := rfl
  next_root := m31Digest_match natNextRoot rfl (by unfold natNextRoot p; decide)
  frontier := by
    intro j
    refine ⟨frontRowM31 j.val, ?_, ?_⟩
    · simp only [transferPub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (frontRowM31 j.val) (digestOfNats (frontNats j.val))
      unfold frontRowM31 frontNats
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceIte]; exact m31Digest_match natFront0 rfl (by unfold natFront0 p; decide)
      · simp only [h0, ↓reduceIte]; exact emptyRowM31_match j
  after := by
    intro j
    refine ⟨afterRowM31 j.val, ?_, ?_⟩
    · simp only [transferPub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (afterRowM31 j.val) (digestOfNats (afterNats j.val))
      unfold afterRowM31 afterNats
      by_cases h1 : j.val = 1
      · simp only [h1, ↓reduceIte]; exact m31Digest_match natAfter1 rfl (by unfold natAfter1 p; decide)
      · simp only [h1, ↓reduceIte]; exact emptyRowM31_match j

private def transferPayBytesComputed : Bytes :=
  "ASP24PT1".toUTF8.data.toList ++
  natPoolAddr.map Nat.toUInt8 ++
  natDomainAddr.map Nat.toUInt8 ++
  u64 0 ++ le32 77 ++
  encodeList10 natAnchorRoot ++
  encodeList10 natNullifier ++
  encodeList10 natRecipient ++
  encodeList10 natChange ++
  le32 37 ++
  natPayoutAddr.map Nat.toUInt8 ++
  natDeliveryAddr.map Nat.toUInt8 ++
  le32 0

theorem transfer_publicBytes_eq : publicBytes transferPay transferEnv = transferPubBytes := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
  have hrec : ∀ i : Fin 10, natRecipient[i.val]?.getD 0 < p := by unfold natRecipient p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
  have hcurr : ∀ i : Fin 10, natCurrRoot[i.val]?.getD 0 < p := by unfold natCurrRoot p; decide
  have hnext : ∀ i : Fin 10, natNextRoot[i.val]?.getD 0 < p := by unfold natNextRoot p; decide
  have hempty_lt : ∀ j : Fin 20, ∀ k : Fin 10, (Payment.emptyRoots[j.val]?.getD [])[k.val]?.getD 0 < p := by
    unfold Payment.emptyRoots p; decide
  have hf0_lt : ∀ k : Fin 10, natFront0[k.val]?.getD 0 < p := by unfold natFront0 p; decide
  have ha1_lt : ∀ k : Fin 10, natAfter1[k.val]?.getD 0 < p := by unfold natAfter1 p; decide
  have hf : ∀ j : Fin 20, ∀ k : Fin 10, (frontNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold frontNats
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]; exact hf0_lt k
    · simp only [h0, ↓reduceIte]; exact hempty_lt j k
  have ha : ∀ j : Fin 20, ∀ k : Fin 10, (afterNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold afterNats
    by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceIte]; exact ha1_lt k
    · simp only [h1, ↓reduceIte]; exact hempty_lt j k
  have hasset_v : (77 : M).val = 77 := by
    change ((77 : ℕ) : M).val = 77; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hfee_v : (37 : M).val = 37 := by
    change ((37 : ℕ) : M).val = 37; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hnul0 : (digestOfNats natNullifier 0).val = 821423474 := by
    unfold digestOfNats
    change ((821423474 : ℕ) : M).val = 821423474
    exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have h_hdr : "ASF24V01".toUTF8.data.toList = transferPubBytes.take 8 := by
    unfold transferPubBytes; decide
  have h_pay : transferPayBytesComputed = (transferPubBytes.drop 8).take 316 := by
    unfold transferPayBytesComputed transferPubBytes encodeList10
      natPoolAddr natDomainAddr natPayoutAddr natDeliveryAddr
      natAnchorRoot natNullifier natRecipient natChange le32 u64
    decide
  have h_lane : ([(821423474 : ℕ).toUInt8 &&& 7] ++ u64 0 ++ u64 1) =
      (transferPubBytes.drop 324).take 17 := by
    unfold transferPubBytes u64 le32; decide
  have h_live_head : u64 1 ++ encodeList10 natCurrRoot = (transferPubBytes.drop 341).take 48 := by
    unfold transferPubBytes encodeList10 natCurrRoot u64 le32; decide
  have hf_eq : ∀ j : Fin 20,
      encodeList10 (frontNats j.val) = (((transferPubBytes.drop 389).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold transferPubBytes encodeList10 frontNats natFront0 Payment.emptyRoots le32; decide)
  have h_live : u64 1 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats =
      (transferPubBytes.drop 341).take 848 := by
    have hsp : (transferPubBytes.drop 341).take 848 =
        (transferPubBytes.drop 341).take 48 ++ (transferPubBytes.drop 389).take 800 := by
      have := (List.take_append_drop 48 ((transferPubBytes.drop 341).take 848)).symm
      rw [List.take_take, show min 48 848 = 48 by decide, List.drop_take, List.drop_drop,
        show 341 + 48 = 389 by decide, show 848 - 48 = 800 by decide] at this
      exact this
    rw [hsp, h_live_head, encodeFrontier20_eq_flatten]
    conv_rhs => rw [list_split_40 ((transferPubBytes.drop 389).take 800) (by simp [transferPubBytes_length])]
    exact congrArg (List.append _) (congrArg List.flatten (congrArg List.ofFn (funext hf_eq)))
  have h_after_head : u64 2 ++ encodeList10 natNextRoot = (transferPubBytes.drop 1189).take 48 := by
    unfold transferPubBytes encodeList10 natNextRoot u64 le32; decide
  have ha_eq : ∀ j : Fin 20,
      encodeList10 (afterNats j.val) = (((transferPubBytes.drop 1237).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold transferPubBytes encodeList10 afterNats natAfter1 Payment.emptyRoots le32; decide)
  have h_after : u64 2 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats =
      (transferPubBytes.drop 1189).take 848 := by
    have hsp : (transferPubBytes.drop 1189).take 848 =
        (transferPubBytes.drop 1189).take 48 ++ (transferPubBytes.drop 1237).take 800 := by
      have := (List.take_append_drop 48 ((transferPubBytes.drop 1189).take 848)).symm
      rw [List.take_take, show min 48 848 = 48 by decide, List.drop_take, List.drop_drop,
        show 1189 + 48 = 1237 by decide, show 848 - 48 = 800 by decide] at this
      exact this
    rw [hsp, h_after_head, encodeFrontier20_eq_flatten]
    conv_rhs => rw [list_split_40 ((transferPubBytes.drop 1237).take 800) (by simp [transferPubBytes_length])]
    exact congrArg (List.append _) (congrArg List.flatten (congrArg List.ofFn (funext ha_eq)))
  unfold publicBytes Run.payment Run.state transferPay transferEnv
  simp only [↓reduceIte,
    addr_addrOfNats natPoolAddr rfl, addr_addrOfNats natDomainAddr rfl,
    addr_addrOfNats natPayoutAddr rfl, addr_addrOfNats natDeliveryAddr rfl,
    hasset_v, hfee_v, hnul0,
    encodeWords_digestOfNats natAnchorRoot hanch,
    encodeWords_digestOfNats natNullifier hnull,
    encodeWords_digestOfNats natRecipient hrec,
    encodeWords_digestOfNats natChange hchg,
    encodeWords_digestOfNats natCurrRoot hcurr,
    encodeWords_digestOfNats natNextRoot hnext,
    encodeWords_frontierNats frontNats hf,
    encodeWords_frontierNats afterNats ha]
  change "ASF24V01".toUTF8.data.toList ++ transferPayBytesComputed ++
    ([(821423474 : ℕ).toUInt8 &&& 7] ++ u64 0 ++ u64 1) ++
    (u64 1 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats) ++
    (u64 2 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats) = transferPubBytes
  rw [h_hdr, h_pay, h_lane, h_live, h_after, ← list_split5 transferPubBytes transferPubBytes_length]

theorem transfer_publicMatch_slices :
    PublicMatch transferPub (some transferSlices) (publicBytes transferPay transferEnv) := by
  refine ⟨transferSlices_sizes, ?_⟩
  rw [transfer_publicBytes_eq]
  have hp : bytes transferSlices.pay_bytes.val = (transferPubBytes.drop 8).take 316 := by
    unfold bytes transferSlices transferPubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hl : bytes transferSlices.live_tree_bytes.val = (transferPubBytes.drop 341).take 848 := by
    unfold bytes transferSlices transferPubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have ha : bytes transferSlices.afterstate_bytes.val = (transferPubBytes.drop 1189).take 848 := by
    unfold bytes transferSlices transferPubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hid : bytes identifier.val = transferPubBytes.take 8 := by
    unfold bytes identifier byte transferPubBytes; decide
  have hlane : bytes (laneBytes transferPub) = (transferPubBytes.drop 324).take 17 := by
    have h1 : laneBytes transferPub =
        [2#u8] ++ (core.num.U64.to_le_bytes 0#u64).val ++ (core.num.U64.to_le_bytes 1#u64).val := rfl
    rw [h1]
    have hb0 : bytes (core.num.U64.to_le_bytes 0#u64).val = [0, 0, 0, 0, 0, 0, 0, 0] :=
      u64_to_le_bytes_small 0#u64 (by decide)
    have hb1 : bytes (core.num.U64.to_le_bytes 1#u64).val = [1, 0, 0, 0, 0, 0, 0, 0] :=
      u64_to_le_bytes_small 1#u64 (by decide)
    unfold bytes
    simp only [List.map_append]
    change bytes [2#u8] ++ bytes (core.num.U64.to_le_bytes 0#u64).val ++
      bytes (core.num.U64.to_le_bytes 1#u64).val = _
    rw [hb0, hb1]
    unfold bytes byte transferPubBytes; decide
  unfold supplied
  rw [hid, hp, hlane, hl, ha, ← list_split5 transferPubBytes transferPubBytes_length]

theorem transfer_inputBytesMatch_slices :
    InputBytesMatch transferPub (some transferSlices) (publicBytes transferPay transferEnv) :=
  (inputBytesMatch_iff_publicMatch_of_valid transfer_statementValid (some transferSlices) _).mpr
    transfer_publicMatch_slices

theorem transfer_commonCaller :
    CommonCaller transferPub (some transferSlices) transferPay transferEnv :=
  ⟨transfer_inputBytesMatch_slices, transfer_statementValid, transfer_statementMatch⟩

/-! ### 4. Unique scan order on the pinned V2-PIN-5 transfer (`8434fcae`, `1,254` queries) -/

def transferResidues : List (Fin (2 ^ 21)) :=
  [1643537, 1564598, 156416, 2014486, 195144, 1233703, 1207691,
   1072789, 433122, 1384616, 338517, 1801730, 1311211, 182774,
   347377, 1886394, 1892638, 1229653, 288149, 887609, 1348226]

def transferResidue (j : Fin 21) : Fin (2 ^ 21) :=
  transferResidues[j.val]'(by rw [transferResidues]; exact j.isLt)

def transferOrd (j : Fin 21) : Line₁ :=
  Exchange.line.symm (transferResidue j)

theorem transfer_order_not_sorted :
    (Exchange.line (transferOrd 0)).val > (Exchange.line (transferOrd 1)).val := by
  simp [transferOrd, transferResidue, transferResidues]

private theorem transfer_hint_first (j : Fin 21) :
    hint transferProofBytes j 0 = Payload.word transferProofHints (20 * j.val) := by
  unfold hint Payload.word transferProofBytes
  have hget (k : ℕ) : (transferProofPrefix ++ transferProofHints)[64952 + 20 * j.val + k]? =
      transferProofHints[20 * j.val + k]? := by
    rw [List.getElem?_append_right (by rw [transferProofPrefix_length]; omega),
      transferProofPrefix_length, show 64952 + 20 * j.val + k - 64952 = 20 * j.val + k by omega]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
  have h0 := hget 0; simp only [Nat.add_zero] at h0
  rw [h0, hget 1, hget 2, hget 3]

def checkTransferRow (j : Fin 21) : Bool :=
  Payload.word transferProofHints (20 * j.val) * (fastPoint (transferResidue j).val).1 % pNat == 1

theorem check_transfer_rows (j : Fin 21) : checkTransferRow j = true := by
  fin_cases j <;> decide

theorem transfer_order_unique {lines : Fin 21 → Line₁}
    (geo : hints (bytes transferProof.val) lines) : lines = transferOrd := by
  rw [transferProof_bytes] at geo
  funext j
  apply line_of_inverse _ _ _ (geo j 0).2
  apply coord_inverse
  rw [transfer_hint_first, transferOrd, Equiv.apply_symm_apply]
  exact beq_iff_eq.mp (check_transfer_rows j)

/-! ### 5. Headline equivalence specialized to the pinned V2-PIN-5 transfer (`8434fcae`) -/

theorem transfer_verify_iff_model_recorded_pure {Q : ℕ}
    {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations) (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler z))
      transferPub (some transferSlices) transferProof s = Result.ok (.Ok ()) ↔
    ModelAccepted transferPay transferEnv Q z transferProofBytes := by
  rw [← transferProof_bytes]
  exact verify_iff_model_recorded_pure alloc transfer_commonCaller hClean

#print axioms transferProof_magic_pin5
#print axioms transferProof_byte6_eq_70
#print axioms transfer_payment_validate
#print axioms transfer_statementValid
#print axioms transfer_statementMatch
#print axioms transfer_publicBytes_eq
#print axioms transfer_commonCaller
#print axioms transfer_order_unique
#print axioms transfer_verify_iff_model_recorded_pure

end V2.Refine.Iff.TransferFixture
end
