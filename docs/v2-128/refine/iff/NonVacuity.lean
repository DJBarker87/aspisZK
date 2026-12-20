import iff.TopIff
import rev.FixtureScan
import fwd8.Fixture8

/-!
# Concrete Non-Vacuity on the Pinned `V2-PIN-1` Lane-0 Withdrawal Fixture (`iff.NonVacuity`)

Instantiates the unified verifier equivalence (`iff.TopIff`) on the concrete lane-0 withdrawal
fixture `docs/v2-128/refine/rev/withdrawal.bin` (67,489 bytes = 2,037 public + 80 claims +
65,372 proof; proof SHA-256 `f4725dc30cf8b86333ab82701fe196239e03fbe3a24309196832283a9ed4d923`,
public bytes SHA-256 `f38d74b0b7376deb990a7603304f6e72be20225308a10e233c1da6f1856532fa`),
proving inside Lean 4.36.0-rc2 (zero `sorry`, zero `native_decide`, zero `solana_hash` axioms):

1. `fixture_payment_validate`: `Payment.validate fixturePay = some fixturePay.toStatement`.
2. `fixture_statementValid`: `StatementValid fixturePub` (both `PaymentPublic24.validate` and
   `validate_transition_24` return `Result.ok (.Ok ())`).
3. `fixture_statementMatch`: `StatementMatch fixturePub fixturePay.toStatement`.
4. `fixture_publicBytes_eq`: `publicBytes fixturePay fixtureEnv = fixturePubBytes` (exact
   2,037-byte match against `withdrawal.bin[0..2037)`).
5. `fixture_commonCaller`: `CommonCaller fixturePub (some fixtureSlices) fixturePay fixtureEnv`
   (simultaneously discharging `InputBytesMatch`, `StatementValid`, and `StatementMatch`).
6. `fixture_order_unique`, `fixture_order_eq_rev_indices`, `fixture_order_not_sorted`: the 420
   inverse-hint bytes at the tail of `withdrawal.bin` uniquely determine the 21-element query
   tuple `fixtureOrd`, matching `Rev.Withdrawal.indices` (`[1484042, 1135989, ..., 1680114]`),
   which is non-monotone (`1484042 > 1135989`).
7. `fixture_stopsMinimal_scan`: concrete `StopsMinimal` scan boundary on `Rev.Withdrawal.blocks`
   (request indices 160, 162, 164): 7 distinct indices after 7 draws (< 21), 15 after 15 draws
   (< 21), and 21 after 23 draws (`stops.scan = 2`).
8. `fixture_verify_iff_model_recorded_pure`, `fixture_soundness_bound_at_2_96`,
   `fixture_soundness_bound_at_2_127`: concrete non-vacuous specializations of the headline
   equivalence and soundness bounds with `CommonCaller` and `Payment.validate` fully discharged
   and ZERO `solana_hash` axioms.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace V2.Refine.Iff.Fixture

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff

/-! ### 1. Elaboration-time loading of `docs/v2-128/refine/rev/withdrawal.bin` -/

open Lean Elab Command in
run_cmd do
  let file := ((System.FilePath.mk (← getFileName)).parent.getD ".") / ".." / "rev" / "withdrawal.bin"
  let bs ← IO.FS.readBinFile file
  unless bs.size == 67489 do throwError "Unexpected withdrawal.bin length: {bs.size}"
  let pubList := (bs.extract 0 2037).data.toList.map UInt8.toNat
  let proofBs := bs.extract 2117 67489
  let headStr := String.ofList ((proofBs.extract 0 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let tailList := (proofBs.extract 64952 65372).data.toList.map UInt8.toNat
  unless ((headStr.toList.map (fun c => c.toNat.toUInt8)) ++ tailList.map Nat.toUInt8 == proofBs.data.toList) do
    throwError "withdrawal.bin proof byte conversion failed"
  let add (n : Name) (ty v : Expr) := liftCoreM <| addDecl <| Declaration.defnDecl
    (.mk (.mk n [] ty) v .abbrev .safe [n])
  add `V2.Refine.Iff.Fixture.withdrawalPubNat (toTypeExpr (List Nat)) (toExpr pubList)
  add `V2.Refine.Iff.Fixture.withdrawalProofHead (mkConst ``String) (mkStrLit headStr)
  add `V2.Refine.Iff.Fixture.withdrawalProofTail (toTypeExpr (List Nat)) (toExpr tailList)

def fixturePubBytes : Bytes := withdrawalPubNat.map Nat.toUInt8

def fixtureProofPrefix : Bytes :=
  List.ofFn fun i : Fin 64952 => (withdrawalProofHead.toList[i.val]?.getD ' ').toNat.toUInt8

def fixtureProofHints : Bytes := withdrawalProofTail.map Nat.toUInt8
def fixtureProofBytes : Bytes := fixtureProofPrefix ++ fixtureProofHints

theorem fixturePubBytes_length : fixturePubBytes.length = 2037 := by
  rw [fixturePubBytes, List.length_map]; rfl

theorem fixtureProofPrefix_length : fixtureProofPrefix.length = 64952 := by
  rw [fixtureProofPrefix, List.length_ofFn]

theorem fixtureProofHints_length : fixtureProofHints.length = 420 := by
  rw [fixtureProofHints, List.length_map]; rfl

theorem fixtureProofBytes_length : fixtureProofBytes.length = 65372 := by
  rw [fixtureProofBytes, List.length_append, fixtureProofPrefix_length, fixtureProofHints_length]

private def u8OfByte (b : UInt8) : U8 :=
  U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)

private theorem byte_u8OfByte (b : UInt8) : byte (u8OfByte b) = b := by
  apply UInt8.toNat_inj.mp
  rw [byte_val]; simp [u8OfByte]

private theorem map_byte_u8OfByte (xs : Bytes) : (xs.map u8OfByte).map byte = xs := by
  rw [List.map_map]
  have eq : byte ∘ u8OfByte = id := funext byte_u8OfByte
  rw [eq, List.map_id]

def fixtureProof : Slice U8 :=
  Array.to_slice (Array.from (n := 65372#usize) (fixtureProofBytes.map u8OfByte)
    (by rw [List.length_map, fixtureProofBytes_length]; rfl))

theorem fixtureProof_bytes : bytes fixtureProof.val = fixtureProofBytes := by
  unfold bytes fixtureProof
  rw [Array.val_to_slice, Array.from_val]
  exact map_byte_u8OfByte fixtureProofBytes

theorem fixtureProof_len : fixtureProof.val.length = 65372 := by
  rw [← bytes_length, fixtureProof_bytes, fixtureProofBytes_length]

def fixtureSlices : CanonicalPublicSlices where
  pay_bytes := Array.to_slice (Array.from (n := 316#usize)
    (((withdrawalPubNat.drop 8).take 316).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  live_tree_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((withdrawalPubNat.drop 341).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))
  afterstate_bytes := Array.to_slice (Array.from (n := 848#usize)
    (((withdrawalPubNat.drop 1189).take 848).map fun n => u8OfByte n.toUInt8)
    (by rw [List.length_map]; rfl))

theorem fixtureSlices_sizes : SliceSizes fixtureSlices := by
  have hlen : withdrawalPubNat.length = 2037 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [fixtureSlices, hlen]

/-! ### 2. Concrete public statement (`fixturePub`, `fixturePay`, `fixtureEnv`) -/

private def natAnchorRoot : List ℕ :=
  [1188737977, 640975658, 590911107, 1729738859, 2010054925,
   769252732, 1403231030, 293573392, 1586397670, 938817671]

private def natNullifier : List ℕ :=
  [2068612944, 505673134, 1442374026, 2010532533, 693608785,
   475082671, 69322343, 2016404648, 1605029935, 1363652594]

private def natChange : List ℕ :=
  [1136217553, 2109817854, 166637972, 329194215, 1052175064,
   1057271766, 930741811, 226209824, 1750601286, 1595404911]

private def natCurrRoot : List ℕ :=
  [31133524, 940395931, 640364489, 326562492, 1482795704,
   1865459289, 480136577, 1055206060, 1037662978, 1467229018]

private def natNextRoot : List ℕ :=
  [571150853, 1175169150, 385520555, 1888767172, 1736779082,
   1890850615, 411717348, 243453516, 627640484, 446344504]

private def natFront0 : List ℕ :=
  [872537860, 393824850, 1851263627, 1184476242, 50649320,
   1155887480, 1824773148, 102693941, 689530214, 1867819406]

private def natFront2 : List ℕ :=
  [154851181, 243945977, 2029773705, 1243645020, 766505728,
   915297840, 1030131388, 542576955, 551972422, 416997391]

private def natAfter1 : List ℕ :=
  [1280465665, 418826673, 229199025, 1604308093, 184210544,
   337343412, 1267535697, 1102610932, 1838568140, 299139015]

private def m31OfNat (n : ℕ) : aspis_core.field.M31 :=
  U32.ofNat (n % 2147483648) (by
    have := Nat.mod_lt n (by decide : 0 < 2147483648)
    change n % 2147483648 ≤ 4294967295; omega)

private def m31Digest (xs : List ℕ) (hlen : xs.length = 10) : Array aspis_core.field.M31 10#usize :=
  Array.from (n := 10#usize) (xs.map m31OfNat) (by rw [List.length_map, hlen]; rfl)

private def emptyRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[j]?.getD (Array.repeat 10#usize 0#u32)

private def frontRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 0 then m31Digest natFront0 rfl
  else if j = 2 then m31Digest natFront2 rfl
  else emptyRowM31 j

private def afterRowM31 (j : ℕ) : Array aspis_core.field.M31 10#usize :=
  if j = 1 then m31Digest natAfter1 rfl
  else if j = 2 then m31Digest natFront2 rfl
  else emptyRowM31 j

def fixturePub : PairForestTerminalStatement24 where
  payment := .Withdrawal {
    pool := Array.repeat 32#usize 0x41#u8
    deployment_domain := Array.repeat 32#usize 0x55#u8
    anchor_sequence := 1#u64
    anchor_root := m31Digest natAnchorRoot rfl
    nullifier := m31Digest natNullifier rfl
    asset_id := 77#u32
    amount := 700#u32
    destination_token_account := Array.repeat 32#usize 0x88#u8
    change_commitment := m31Digest natChange rfl
    fee_amount := 37#u32
    fee_payout_token_account := Array.repeat 32#usize 0x99#u8
    delivery_digest := Array.repeat 32#usize 0xbb#u8
  }
  transition := {
    live_snapshot := {
      pool := Array.repeat 32#usize 0x41#u8
      deployment_domain := Array.repeat 32#usize 0x55#u8
      sequence := 5#u64
      next_pair_index := 5#u64
      current_root := m31Digest natCurrRoot rfl
      frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => frontRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }
    candidate_afterstate := {
      next_pair_index := 6#u64
      next_root := m31Digest natNextRoot rfl
      next_frontier := Array.from (n := 20#usize) (List.ofFn fun j : Fin 20 => afterRowM31 j.val)
        (by rw [List.length_ofFn]; rfl)
    }
    output_lane := 0#u8
    checkpoint_sequence := 1#u64
  }

private def constAddr (v : Fin 256) : Payment.Address := fun _ => v

private def digestOfNats (xs : List ℕ) : Payment.Digest :=
  fun k => ((xs[k.val]?.getD 0 : ℕ) : M)

private def frontNats (j : ℕ) : List ℕ :=
  if j = 0 then natFront0
  else if j = 2 then natFront2
  else Payment.emptyRoots[j]?.getD []

private def afterNats (j : ℕ) : List ℕ :=
  if j = 1 then natAfter1
  else if j = 2 then natFront2
  else Payment.emptyRoots[j]?.getD []

def fixturePay : Payment.Public where
  transfer := false
  asset := (77 : M)
  fee := (37 : M)
  amount := (700 : M)
  anchor := digestOfNats natAnchorRoot
  nullifier := digestOfNats natNullifier
  recipient := fun _ => 0
  change := digestOfNats natChange
  nextRoot := digestOfNats natNextRoot
  appendIndex := 5
  frontier := fun j => digestOfNats (frontNats j)
  after := fun j => digestOfNats (afterNats j)
  pool := constAddr ⟨0x41, by decide⟩
  domain := constAddr ⟨0x55, by decide⟩
  payout := constAddr ⟨0x99, by decide⟩
  destination := constAddr ⟨0x88, by decide⟩
  livePool := constAddr ⟨0x41, by decide⟩
  liveDomain := constAddr ⟨0x55, by decide⟩
  sequenceNumber := 5
  next := 6
  current := digestOfNats natCurrRoot

def fixtureEnv : Envelope where
  anchorSequence := ⟨1, by decide⟩
  delivery := constAddr ⟨0xbb, by decide⟩

/-! ### 3. Discharging `Payment.validate`, `StatementValid`, `StatementMatch`, and `CommonCaller` -/

private theorem constAddr_ne_zero {v : Fin 256} (hv : v.val ≠ 0) : constAddr v ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  exact hv (congrArg Fin.val h0)

private theorem carry_fixture : Payment.carry fixturePay.toStatement = 1 := rfl

theorem fixture_payment_validate : Payment.validate fixturePay = some fixturePay.toStatement := by
  rw [Payment.validated]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · -- paymentValid
    refine ⟨constAddr_ne_zero (by decide), constAddr_ne_zero (by decide), ?_, ?_, ?_⟩
    · change ((37 : ℕ) : M).val < 2 ^ 30
      rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
    · constructor
      · intro h; exfalso
        have hv : ((37 : ℕ) : M).val = 0 := by change fixturePay.fee.val = 0; rw [h]; rfl
        rw [ZMod.val_natCast_of_lt (by unfold p; decide)] at hv; exact absurd hv (by decide)
      · intro h; exact absurd h (constAddr_ne_zero (by decide))
    · intro _
      refine ⟨?_, ?_, constAddr_ne_zero (by decide)⟩
      · change 0 < ((700 : ℕ) : M).val
        rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
      · change ((700 : ℕ) : M).val < 2 ^ 30
        rw [ZMod.val_natCast_of_lt (by unfold p; decide)]; decide
  · -- transitionValid
    refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    intro j hj hne
    rw [carry_fixture] at hne ⊢
    change digestOfNats (afterNats j) =
      if j < 1 ∨ (5 : ℕ).testBit j = false then Payment.emptyAt j else digestOfNats (frontNats j)
    unfold afterNats frontNats digestOfNats Payment.emptyAt
    interval_cases j <;> simp_all [show (5 : ℕ).testBit 2 = true by decide]
  · -- canonicalTree 5
    refine ⟨by decide, (fun h => by cases h), ?_⟩
    intro j hj hbit
    change digestOfNats (frontNats j) = Payment.emptyAt j
    unfold frontNats digestOfNats Payment.emptyAt
    interval_cases j <;> simp_all [fixturePay, show (5 : ℕ).testBit 2 = true by decide]
  · -- canonicalTree 6
    refine ⟨by decide, (fun h => by cases h), ?_⟩
    intro j hj hbit
    change digestOfNats (afterNats j) = Payment.emptyAt j
    unfold afterNats digestOfNats Payment.emptyAt
    interval_cases j <;> simp_all [fixturePay, show (6 : ℕ).testBit 1 = true by decide,
      show (6 : ℕ).testBit 2 = true by decide]

private theorem all_eq_u8 (xs ys : List U8) (h : xs.length = ys.length) :
    List.allM (fun (x, y) => do
      let b ← core.cmp.PartialEqU8.ne x y
      Result.ok (decide (¬ b = true))) (List.zip xs ys) =
    Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all; rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have e := ih ys (by simpa using h)
      by_cases eq : a = b
      · subst b
        simp [liftFun2] at e ⊢
        exact e
      · have ne : a.val ≠ b.val := fun v => eq (UScalar.val_eq_imp _ _ v)
        simp [liftFun2, eq, ne]
        rfl

private theorem partialEqArray_u8_repeat_eq (a b : U8) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.repeat 32#usize a) (Array.repeat 32#usize b) =
    Result.ok (decide (a = b)) := by
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      (Array.repeat 32#usize a) (Array.repeat 32#usize b) =
      Result.ok (decide ((Array.repeat 32#usize a).val = (Array.repeat 32#usize b).val)) := by
    unfold core.array.equality.PartialEqArray.eq
    have hl : (Array.repeat 32#usize a).val.length = (Array.repeat 32#usize b).val.length := by simp
    rw [ite_eq_left (show (Array.repeat 32#usize a).length = (Array.repeat 32#usize b).length from hl)]
    exact all_eq_u8 _ _ hl
  rw [heq]; congr 1; simp only [Array.repeat_val, decide_eq_decide]
  exact ⟨fun h => by have := congrArg List.head? h; simpa using this, fun h => by rw [h]⟩

private theorem partialEqArray_refl_ne {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hloop : ∀ xs : List T,
        List.allM (fun (x, y) => do
            let b' ← inst.ne x y
            Result.ok (decide (¬ b' = true)))
          (List.zip xs xs) = Result.ok true := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.zip_cons_cons, List.allM_cons]
        have h1 : (do let b' ← inst.ne x x; Result.ok (decide (¬ b' = true))) = Result.ok true := by
          rw [hrefl x]; simp
        have hstep : ∀ (r : Result Bool), r = Result.ok true →
            (do let b ← r; if b = true then List.allM (fun (x, y) => do
                let b' ← inst.ne x y; Result.ok (decide (¬ b' = true))) (List.zip xs xs) else pure false) =
              List.allM (fun (x, y) => do let b' ← inst.ne x y; Result.ok (decide (¬ b' = true))) (List.zip xs xs) := by
          intro r hr; subst hr; simp [Bind.bind]
        exact (hstep _ h1).trans ih
    exact hloop a.val
  unfold core.array.equality.PartialEqArray.ne
  rw [heq]; simp [Bind.bind]

private theorem digest24_canonical_of_lt (d : Array aspis_core.field.M31 10#usize)
    (hlt : ∀ i : Fin 10, ∃ m, d.val[i.val]? = some m ∧ m.val < p) :
    aspis_statement.poseidon24.digest24_canonical d = Result.ok true := by
  unfold aspis_statement.poseidon24.digest24_canonical
  have hloop : ∀ (k : ℕ) (i : Usize), i.val + k = 10 →
      aspis_statement.poseidon24.digest24_canonical_loop d i = Result.ok true := by
    intro k; induction k with
    | zero =>
      intro i hi
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]; unfold aspis_statement.poseidon24.digest24_canonical_loop.body
      have hge : ¬(i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
        unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
        show ¬(i.val < 10); omega
      simp [hge]
    | succ k ih =>
      intro i hi
      have hbody : aspis_statement.poseidon24.digest24_canonical_loop.body d i =
          Result.ok (.cont (Std.Usize.wrapping_add i 1#usize)) := by
        unfold aspis_statement.poseidon24.digest24_canonical_loop.body
        have hlti : i < aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
          unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
          show i.val < 10; omega
        obtain ⟨m, hm, hmp⟩ := hlt ⟨i.val, by omega⟩
        have hidx : Array.index_usize d i = Result.ok m := by
          simp [Array.index_usize, hm]
        have hnotge : ¬(m ≥ aspis_core.field.P) := by
          unfold aspis_core.field.P p at *
          show ¬(m.val ≥ 2147483647); omega
        simp only [hlti, ↓reduceIte, hidx, bind_ok, hnotge, Aeneas.Std.lift]
      unfold aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]; rw [hbody, bind_ok]
      refine ih _ ?_
      rw [Usize.wrapping_add_val_eq]
      have h10 : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
      change (i.val + 1) % UScalar.size .Usize + k = 10
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact hloop 10 0#usize rfl

private theorem natDigest_lt_p (xs : List ℕ) (hlen : xs.length = 10)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    ∀ i : Fin 10, ∃ m, (m31Digest xs hlen).val[i.val]? = some m ∧ m.val < p := by
  intro i
  refine ⟨m31OfNat (xs[i.val]?.getD 0), ?_, ?_⟩
  · simp only [m31Digest, Array.from_val, List.getElem?_map,
      List.getElem?_eq_getElem (show i.val < xs.length by omega), Option.getD_some, Option.map_some]
  · have hlt := hxs i
    unfold m31OfNat p at *
    change (xs[i.val]?.getD 0) % 2147483648 < 2147483647
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hlt

private theorem m31Digest_match (xs : List ℕ) (hlen : xs.length = 10)
    (hxs : ∀ i : Fin 10, xs[i.val]?.getD 0 < p) :
    DigestM31Match (m31Digest xs hlen) (digestOfNats xs) := by
  intro k
  refine ⟨m31OfNat (xs[k.val]?.getD 0), ?_, ?_, ?_⟩
  · simp only [m31Digest, Array.from_val, List.getElem?_map,
      List.getElem?_eq_getElem (show k.val < xs.length by omega), Option.getD_some, Option.map_some]
  · have hlt := hxs k
    unfold CanonM31 m31OfNat p at *
    change (xs[k.val]?.getD 0) % 2147483648 < 2147483647
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hlt
  · have hlt := hxs k
    unfold absM31 m31OfNat digestOfNats p at *
    change (((xs[k.val]?.getD 0) % 2147483648 : ℕ) : M) = ((xs[k.val]?.getD 0 : ℕ) : M)
    rw [Nat.mod_eq_of_lt (by omega)]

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

private theorem bounded_append_carry_5 :
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry 5#u64 = Result.ok 1#usize := by
  unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry
    aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop
  rw [loop]; unfold aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body
  have h1 : (0#usize < 20#usize) := by decide
  have h2 : (5#u64 &&& 1#u64) = 1#u64 := by decide
  have h3 : Std.U64.wrapping_shr 5#u64 1#u32 = 2#u64 := by decide
  have h4 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    have h2s : 2 < UScalar.size .Usize := UScalar.hSize 2#usize
    change (0 + 1) % UScalar.size .Usize = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  simp only [h1, ↓reduceIte, Aeneas.Std.lift, h2, h3, h4, bind_ok]
  rw [loop]
  have h5 : (1#usize < 20#usize) := by decide
  have h6 : (2#u64 &&& 1#u64) ≠ 1#u64 := by decide
  simp [h5, h6]

private theorem shr5_ge3 : ∀ n : Fin 20, 3 ≤ n.val →
    (Std.U64.wrapping_shr 5#u64 (U32.ofNat n.val (by have := n.isLt; change n.val ≤ 4294967295; omega)) &&& 1#u64) = 0#u64 := by
  decide

theorem fixture_statementValid : StatementValid fixturePub := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by
    unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by
    unfold natNullifier p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by
    unfold natChange p; decide
  refine ⟨?_, Array.repeat 32#usize 0x41#u8, Array.repeat 32#usize 0x55#u8, rfl, rfl, ?_⟩
  · -- PaymentPublic24.validate
    unfold aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate fixturePub
    dsimp only
    rw [partialEqArray_u8_repeat_eq 0x41#u8 0#u8, bind_ok]
    simp only [show decide (0x41#u8 = 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [partialEqArray_u8_repeat_eq 0x55#u8 0#u8, bind_ok]
    simp only [show decide (0x55#u8 = 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hasset : ¬(77#u32 ≥ aspis_core.field.P) := by unfold aspis_core.field.P; decide
    have hamt0 : ¬(700#u32 = 0#u32) := by decide
    have hvl : aspis_statement.spend.VALUE_LIMIT = Result.ok 1073741824#u32 := by
      unfold aspis_statement.spend.VALUE_LIMIT; rfl
    have hamt_lt : ¬(700#u32 ≥ 1073741824#u32) := by decide
    have hfee_lt : ¬(37#u32 ≥ 1073741824#u32) := by decide
    simp only [hasset, hamt0, hvl, hamt_lt, ↓reduceIte, bind_ok]
    rw [partialEqArray_u8_repeat_eq 0x88#u8 0#u8, bind_ok]
    simp only [show decide (0x88#u8 = 0#u8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natAnchorRoot rfl hanch), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natNullifier rfl hnull), bind_ok]
    simp only [↓reduceIte]
    rw [digest24_canonical_of_lt _ (natDigest_lt_p natChange rfl hchg), bind_ok]
    simp only [↓reduceIte, hfee_lt]
    rw [partialEqArray_u8_repeat_eq 0x99#u8 0#u8, bind_ok]
    simp only [show decide (0x99#u8 = 0#u8) = false by decide,
      show ((37#u32 = 0#u32) != false) = false by decide, Bool.false_eq_true, ↓reduceIte]
  · -- validate_transition_24
    unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 fixturePub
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
    have hseq : (5#u64 != 5#u64) = false := by decide
    have hltcap : ¬(5#u64 ≥ 1048576#u64) := by decide
    have hchk : U64.checked_add 5#u64 1#u64 = some 6#u64 := rfl
    have hoptne : core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
        (some 6#u64) (some 6#u64) = Result.ok false := by
      change (do let b ← core.cmp.PartialEqU64.eq 6#u64 6#u64; Result.ok (!b)) = Result.ok false
      simp [core.cmp.impls.PartialEqU64.eq, liftFun2]
    simp only [hseq, Bool.false_eq_true, ↓reduceIte, hcap, hltcap, hchk, Aeneas.Std.lift, hoptne,
      bind_ok, bounded_append_carry_5]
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
        aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop fArr aArr 5#u64 1#usize lvl =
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
            fArr aArr 5#u64 1#usize lvl =
            Result.ok (.cont (Std.Usize.wrapping_add lvl 1#usize)) := by
          unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
          have hlt20 : lvl < 20#usize := by show lvl.val < 20; omega
          simp only [hlt20, ↓reduceIte]
          by_cases h1 : lvl = 1#usize
          · subst h1
            simp [Aeneas.Std.lift]
          · have hne1 : (lvl != 1#usize) = true := bne_iff_ne.mpr h1
            simp only [hne1, ↓reduceIte]
            have ha_get : aArr.val[lvl.val]? = some (afterRowM31 lvl.val) := by
              simp only [aArr, Array.from_val, List.getElem?_ofFn, show lvl.val < 20 by omega, ↓reduceDIte]
            have hf_get : fArr.val[lvl.val]? = some (frontRowM31 lvl.val) := by
              simp only [fArr, Array.from_val, List.getElem?_ofFn, show lvl.val < 20 by omega, ↓reduceDIte]
            have he_get := emptyRowM31_eq_getElem ⟨lvl.val, by omega⟩
            have ha_idx : Array.index_usize aArr lvl = Result.ok (afterRowM31 lvl.val) := by
              simp [Array.index_usize, ha_get]
            have hf_idx : Array.index_usize fArr lvl = Result.ok (frontRowM31 lvl.val) := by
              simp [Array.index_usize, hf_get]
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
              by_cases h2 : lvl.val = 2
              · have hshr : (Std.U64.wrapping_shr 5#u64 (U32.ofNat lvl.val (by change lvl.val ≤ 4294967295; omega)) &&& 1#u64) ≠ 0#u64 := by
                  have h2' : U32.ofNat lvl.val (by change lvl.val ≤ 4294967295; omega) = 2#u32 :=
                    UScalar.eq_of_val_eq h2
                  rw [h2']; decide
                have ha2 : afterRowM31 lvl.val = frontRowM31 lvl.val := by rw [h2]; rfl
                simp [hshr, hf_idx, ha_idx, ha2, partialEqArray_refl_ne _ hm31_refl]
              · have hge3 : 3 ≤ lvl.val := by
                  have : lvl.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
                  omega
                have hshr0 := shr5_ge3 ⟨lvl.val, by omega⟩ hge3
                have hae : afterRowM31 lvl.val = emptyRowM31 lvl.val := by
                  unfold afterRowM31; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                simp [hshr0, he_idx, ha_idx, hae, partialEqArray_refl_ne _ hm31_refl]
        unfold aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
        rw [loop]; rw [hbody, bind_ok]
        exact ih _ hstep_lvl
    exact hloop 20 0#usize rfl

theorem fixture_statementMatch : StatementMatch fixturePub fixturePay.toStatement where
  payment_variant := by
    have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
    have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
    have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
    refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl,
      m31Digest_match natAnchorRoot rfl hanch,
      m31Digest_match natNullifier rfl hnull,
      m31Digest_match natChange rfl hchg⟩
    · unfold CanonM31 p; decide
    · unfold CanonM31 p; decide
    · unfold CanonM31 p; decide
  append_index := rfl
  next_root := m31Digest_match natNextRoot rfl (by unfold natNextRoot p; decide)
  frontier := by
    intro j
    refine ⟨frontRowM31 j.val, ?_, ?_⟩
    · simp only [fixturePub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (frontRowM31 j.val) (digestOfNats (frontNats j.val))
      unfold frontRowM31 frontNats
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceIte]
        exact m31Digest_match natFront0 rfl (by unfold natFront0 p; decide)
      · by_cases h2 : j.val = 2
        · simp only [h2, ↓reduceIte]
          exact m31Digest_match natFront2 rfl (by unfold natFront2 p; decide)
        · simp only [h0, h2, ↓reduceIte]
          exact emptyRowM31_match j
  after := by
    intro j
    refine ⟨afterRowM31 j.val, ?_, ?_⟩
    · simp only [fixturePub, Array.from_val, List.getElem?_ofFn, j.isLt, ↓reduceDIte]
    · change DigestM31Match (afterRowM31 j.val) (digestOfNats (afterNats j.val))
      unfold afterRowM31 afterNats
      by_cases h1 : j.val = 1
      · simp only [h1, ↓reduceIte]
        exact m31Digest_match natAfter1 rfl (by unfold natAfter1 p; decide)
      · by_cases h2 : j.val = 2
        · simp only [h2, ↓reduceIte]
          exact m31Digest_match natFront2 rfl (by unfold natFront2 p; decide)
        · simp only [h1, h2, ↓reduceIte]
          exact emptyRowM31_match j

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

private def fixturePayBytesComputed : Bytes :=
  "ASP24WD1".toUTF8.data.toList ++
  List.replicate 32 (0x41 : UInt8) ++
  List.replicate 32 (0x55 : UInt8) ++
  u64 1 ++ le32 77 ++
  encodeList10 natAnchorRoot ++
  encodeList10 natNullifier ++
  (le32 700 ++ List.replicate 32 (0x88 : UInt8) ++ le32 0) ++
  encodeList10 natChange ++
  le32 37 ++
  List.replicate 32 (0x99 : UInt8) ++
  List.replicate 32 (0xbb : UInt8) ++
  le32 0

private theorem addr_constAddr (v : Fin 256) :
    Run.addr (constAddr v) = List.replicate 32 v.val.toUInt8 := by
  unfold Run.addr constAddr
  apply List.ext_getElem (by simp)
  intro i hi _; simp

theorem fixture_publicBytes_eq : publicBytes fixturePay fixtureEnv = fixturePubBytes := by
  have hanch : ∀ i : Fin 10, natAnchorRoot[i.val]?.getD 0 < p := by unfold natAnchorRoot p; decide
  have hnull : ∀ i : Fin 10, natNullifier[i.val]?.getD 0 < p := by unfold natNullifier p; decide
  have hchg : ∀ i : Fin 10, natChange[i.val]?.getD 0 < p := by unfold natChange p; decide
  have hcurr : ∀ i : Fin 10, natCurrRoot[i.val]?.getD 0 < p := by unfold natCurrRoot p; decide
  have hnext : ∀ i : Fin 10, natNextRoot[i.val]?.getD 0 < p := by unfold natNextRoot p; decide
  have hempty_lt : ∀ j : Fin 20, ∀ k : Fin 10, (Payment.emptyRoots[j.val]?.getD [])[k.val]?.getD 0 < p := by
    unfold Payment.emptyRoots p; decide
  have hf0_lt : ∀ k : Fin 10, natFront0[k.val]?.getD 0 < p := by unfold natFront0 p; decide
  have hf2_lt : ∀ k : Fin 10, natFront2[k.val]?.getD 0 < p := by unfold natFront2 p; decide
  have ha1_lt : ∀ k : Fin 10, natAfter1[k.val]?.getD 0 < p := by unfold natAfter1 p; decide
  have hf : ∀ j : Fin 20, ∀ k : Fin 10, (frontNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold frontNats
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]; exact hf0_lt k
    · by_cases h2 : j.val = 2
      · simp only [h2, ↓reduceIte]; exact hf2_lt k
      · simp only [h0, h2, ↓reduceIte]; exact hempty_lt j k
  have ha : ∀ j : Fin 20, ∀ k : Fin 10, (afterNats j.val)[k.val]?.getD 0 < p := by
    intro j k; unfold afterNats
    by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceIte]; exact ha1_lt k
    · by_cases h2 : j.val = 2
      · simp only [h2, ↓reduceIte]; exact hf2_lt k
      · simp only [h1, h2, ↓reduceIte]; exact hempty_lt j k
  have h77 : (77 : M).val = 77 := by
    change ((77 : ℕ) : M).val = 77; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have h700 : (700 : M).val = 700 := by
    change ((700 : ℕ) : M).val = 700; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have h37 : (37 : M).val = 37 := by
    change ((37 : ℕ) : M).val = 37; exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have hnul0 : (digestOfNats natNullifier 0).val = 2068612944 := by
    unfold digestOfNats natNullifier
    exact ZMod.val_natCast_of_lt (by unfold p; decide)
  have h_hdr : "ASF24V01".toUTF8.data.toList = fixturePubBytes.take 8 := by
    unfold fixturePubBytes; decide
  have h_pay : fixturePayBytesComputed = (fixturePubBytes.drop 8).take 316 := by
    unfold fixturePayBytesComputed fixturePubBytes encodeList10
      natAnchorRoot natNullifier natChange u64 le32
    decide
  have h_lane : [(2068612944 : ℕ).toUInt8 &&& 7] ++ u64 1 ++ u64 5 =
      (fixturePubBytes.drop 324).take 17 := by
    unfold fixturePubBytes u64 le32; decide
  have h_live_head : u64 5 ++ encodeList10 natCurrRoot = (fixturePubBytes.drop 341).take 48 := by
    unfold fixturePubBytes encodeList10 natCurrRoot u64 le32; decide
  have h_live_front : ∀ j : Fin 20,
      encodeList10 (frontNats j.val) = (((fixturePubBytes.drop 389).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold fixturePubBytes encodeList10 frontNats natFront0 natFront2 Payment.emptyRoots le32; decide)
  have h_live : u64 5 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats =
      (fixturePubBytes.drop 341).take 848 := by
    have hsp : (fixturePubBytes.drop 341).take 848 =
        (fixturePubBytes.drop 341).take 48 ++ (fixturePubBytes.drop 389).take 800 := by
      have := (List.take_append_drop 48 ((fixturePubBytes.drop 341).take 848)).symm
      simpa [List.take_take, List.drop_take, List.drop_drop] using this
    have hf_eq : (List.ofFn fun j : Fin 20 => encodeList10 (frontNats j.val)) =
        (List.ofFn fun j : Fin 20 => (((fixturePubBytes.drop 389).take 800).drop (40 * j.val)).take 40) := by
      congr 1; funext j; exact h_live_front j
    rw [hsp, h_live_head, encodeFrontier20_eq_flatten,
      list_split_40 ((fixturePubBytes.drop 389).take 800) (by simp [fixturePubBytes_length]), hf_eq]
  have h_after_head : u64 6 ++ encodeList10 natNextRoot = (fixturePubBytes.drop 1189).take 48 := by
    unfold fixturePubBytes encodeList10 natNextRoot u64 le32; decide
  have h_after_front : ∀ j : Fin 20,
      encodeList10 (afterNats j.val) = (((fixturePubBytes.drop 1237).take 800).drop (40 * j.val)).take 40 := by
    intro j
    fin_cases j <;> (unfold fixturePubBytes encodeList10 afterNats natAfter1 natFront2 Payment.emptyRoots le32; decide)
  have h_after : u64 6 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats =
      (fixturePubBytes.drop 1189).take 848 := by
    have hsp : (fixturePubBytes.drop 1189).take 848 =
        (fixturePubBytes.drop 1189).take 48 ++ (fixturePubBytes.drop 1237).take 800 := by
      have := (List.take_append_drop 48 ((fixturePubBytes.drop 1189).take 848)).symm
      simpa [List.take_take, List.drop_take, List.drop_drop] using this
    have ha_eq : (List.ofFn fun j : Fin 20 => encodeList10 (afterNats j.val)) =
        (List.ofFn fun j : Fin 20 => (((fixturePubBytes.drop 1237).take 800).drop (40 * j.val)).take 40) := by
      congr 1; funext j; exact h_after_front j
    rw [hsp, h_after_head, encodeFrontier20_eq_flatten,
      list_split_40 ((fixturePubBytes.drop 1237).take 800) (by simp [fixturePubBytes_length]), ha_eq]
  unfold publicBytes Run.payment Run.state
  dsimp only [fixturePay, fixtureEnv, Bool.false_eq_true, ↓reduceIte]
  rw [addr_constAddr, addr_constAddr, addr_constAddr, addr_constAddr, addr_constAddr,
    h77, h700, h37, hnul0,
    encodeWords_digestOfNats natAnchorRoot hanch,
    encodeWords_digestOfNats natNullifier hnull,
    encodeWords_digestOfNats natChange hchg,
    encodeWords_digestOfNats natCurrRoot hcurr,
    encodeWords_digestOfNats natNextRoot hnext,
    encodeWords_frontierNats frontNats hf,
    encodeWords_frontierNats afterNats ha]
  change "ASF24V01".toUTF8.data.toList ++ fixturePayBytesComputed ++
    [(2068612944 : ℕ).toUInt8 &&& 7] ++ u64 1 ++ u64 5 ++
    (u64 5 ++ encodeList10 natCurrRoot ++ encodeFrontier20 frontNats) ++
    (u64 6 ++ encodeList10 natNextRoot ++ encodeFrontier20 afterNats) = fixturePubBytes
  rw [list_split5 fixturePubBytes fixturePubBytes_length,
    ← h_hdr, ← h_pay, ← h_lane, ← h_live, ← h_after]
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

theorem fixture_publicMatch_slices :
    PublicMatch fixturePub (some fixtureSlices) (publicBytes fixturePay fixtureEnv) := by
  refine ⟨fixtureSlices_sizes, ?_⟩
  rw [fixture_publicBytes_eq]
  have hp : bytes fixtureSlices.pay_bytes.val = (fixturePubBytes.drop 8).take 316 := by
    unfold bytes fixtureSlices fixturePubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hl : bytes fixtureSlices.live_tree_bytes.val = (fixturePubBytes.drop 341).take 848 := by
    unfold bytes fixtureSlices fixturePubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have ha : bytes fixtureSlices.afterstate_bytes.val = (fixturePubBytes.drop 1189).take 848 := by
    unfold bytes fixtureSlices fixturePubBytes
    rw [Array.val_to_slice, Array.from_val, List.map_map, List.map_take, List.map_drop]
    simp [Function.comp_def, byte_u8OfByte]
  have hid : bytes identifier.val = fixturePubBytes.take 8 := by
    unfold bytes identifier byte fixturePubBytes; decide
  have hlane : bytes (laneBytes fixturePub) = (fixturePubBytes.drop 324).take 17 := by
    have h1 : laneBytes fixturePub =
        [0#u8] ++ (core.num.U64.to_le_bytes 1#u64).val ++ (core.num.U64.to_le_bytes 5#u64).val := rfl
    rw [h1]
    have hb1 : bytes (core.num.U64.to_le_bytes 1#u64).val = [1, 0, 0, 0, 0, 0, 0, 0] :=
      u64_to_le_bytes_small 1#u64 (by decide)
    have hb5 : bytes (core.num.U64.to_le_bytes 5#u64).val = [5, 0, 0, 0, 0, 0, 0, 0] :=
      u64_to_le_bytes_small 5#u64 (by decide)
    unfold bytes
    simp only [List.map_append]
    change bytes [0#u8] ++ bytes (core.num.U64.to_le_bytes 1#u64).val ++
      bytes (core.num.U64.to_le_bytes 5#u64).val = _
    rw [hb1, hb5]
    unfold bytes byte fixturePubBytes; decide
  unfold supplied
  rw [hid, hp, hlane, hl, ha, ← list_split5 fixturePubBytes fixturePubBytes_length]

theorem fixture_inputBytesMatch_slices :
    InputBytesMatch fixturePub (some fixtureSlices) (publicBytes fixturePay fixtureEnv) :=
  (inputBytesMatch_iff_publicMatch_of_valid fixture_statementValid (some fixtureSlices) _).mpr
    fixture_publicMatch_slices

theorem fixture_commonCaller :
    CommonCaller fixturePub (some fixtureSlices) fixturePay fixtureEnv :=
  ⟨fixture_inputBytesMatch_slices, fixture_statementValid, fixture_statementMatch⟩

/-! ### 4. Unique scan order and concrete `StopsMinimal` scan boundary on `withdrawal.bin` -/

def fixtureResidue (j : Fin 21) : Fin (2 ^ 21) :=
  Rev.Withdrawal.residues[j.val]'(by rw [Rev.Withdrawal.residues]; exact j.isLt)

def fixtureOrd (j : Fin 21) : Line₁ :=
  Exchange.line.symm (fixtureResidue j)

theorem fixture_order_eq_rev_indices (j : Fin 21) :
    fixtureOrd j = Rev.Withdrawal.indices[j.val]'(by
      rw [Rev.Withdrawal.indices, List.length_map, Rev.Withdrawal.residues]; exact j.isLt) := by
  simp [fixtureOrd, fixtureResidue, Rev.Withdrawal.indices]

theorem fixture_order_not_sorted :
    (Exchange.line (fixtureOrd 0)).val > (Exchange.line (fixtureOrd 1)).val := by
  simp [fixtureOrd, fixtureResidue, Rev.Withdrawal.residues]

private theorem fixture_hint_first (j : Fin 21) :
    hint fixtureProofBytes j 0 = Payload.word fixtureProofHints (20 * j.val) := by
  unfold hint Payload.word fixtureProofBytes
  have hget (k : ℕ) : (fixtureProofPrefix ++ fixtureProofHints)[64952 + 20 * j.val + k]? =
      fixtureProofHints[20 * j.val + k]? := by
    rw [List.getElem?_append_right (by rw [fixtureProofPrefix_length]; omega),
      fixtureProofPrefix_length, show 64952 + 20 * j.val + k - 64952 = 20 * j.val + k by omega]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
  have h0 := hget 0; simp only [Nat.add_zero] at h0
  rw [h0, hget 1, hget 2, hget 3]

def checkFixtureRow (j : Fin 21) : Bool :=
  Payload.word fixtureProofHints (20 * j.val) * (fastPoint (fixtureResidue j).val).1 % pNat == 1

theorem check_fixture_rows (j : Fin 21) : checkFixtureRow j = true := by
  fin_cases j <;> decide

/-- The 420 hint bytes of `withdrawal.bin` (`f4725dc30cf8...`) uniquely determine the 21 queried
fibres `fixtureOrd`, matching `Rev.Withdrawal.indices` (`[1484042, 1135989, ..., 1680114]`). -/
theorem fixture_order_unique {lines : Fin 21 → Line₁}
    (geo : hints (bytes fixtureProof.val) lines) : lines = fixtureOrd := by
  rw [fixtureProof_bytes] at geo
  funext j
  apply line_of_inverse _ _ _ (geo j 0).2
  apply coord_inverse
  rw [fixture_hint_first, fixtureOrd, Equiv.apply_symm_apply]
  exact beq_iff_eq.mp (check_fixture_rows j)

/-- Concrete `StopsMinimal` scan boundary on `Rev.Withdrawal.blocks` (SHA-256 outputs at request
indices 160, 162, 164): 7 distinct indices after 7 draws (< 21), 15 after 15 draws (< 21), and
21 after 23 draws (`stops.scan = 2`), agreeing with `Rev.Withdrawal.withdrawal_scan`. -/
theorem fixture_stopsMinimal_scan :
    scanOrderProbe Rev.Withdrawal.blocks = some Rev.Withdrawal.indices ∧
    (∃ S, Partial.scan 7 (fun i : Fin 7 => Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩) ∅ = some S ∧ S.card < 21) ∧
    (∃ S, Partial.scan 15 (fun i : Fin 15 => Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩) ∅ = some S ∧ S.card < 21) ∧
    (∃ S, Partial.scan 23 (fun i : Fin 23 => Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩) ∅ = some S ∧ S.card = 21) := by
  have hread21 : ∀ i : Fin 21,
      Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩ =
        some (Exchange.line.symm (Rev.Withdrawal.residues[i.val]'(by rw [Rev.Withdrawal.residues]; exact i.isLt))) := by
    intro i
    rw [Rev.Withdrawal.unpack_blocks]
    fin_cases i <;> rfl
  have hscan_prefix : ∀ (n : ℕ) (hn : n ≤ 21) (rs : List (Fin (2 ^ 21)))
      (hlen : rs.length = n) (_hnd : rs.Nodup)
      (_hmatch : ∀ i : Fin n, Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩ =
        some (Exchange.line.symm (rs[i.val]'(by rw [hlen]; exact i.isLt)))),
      Partial.scan n (fun i : Fin n => Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩) ∅ =
        some (rs.map Exchange.line.symm).toFinset ∧ (rs.map Exchange.line.symm).toFinset.card = n := by
    intro n hn rs hlen hnd hmatch
    have hgo : ∀ (k : ℕ) (stream : Fin k → Option Line₁) (acc : Finset Line₁) (xs : List Line₁)
        (hxl : xs.length = k), xs.Nodup → (∀ x ∈ xs, x ∉ acc) → acc.card + k ≤ 21 →
        (∀ i : Fin k, stream i = some (xs[i.val]'(by rw [hxl]; exact i.isLt))) →
        Partial.scan k stream acc = some (acc ∪ xs.toFinset) := by
      intro k; induction k with
      | zero =>
        intro stream acc xs hxl _ _ _ _
        cases xs with
        | nil => simp [Partial.scan]
        | cons _ _ => simp at hxl
      | succ k ih =>
        intro stream acc xs hxl hxnd hdisj hcard hst
        cases xs with
        | nil => simp at hxl
        | cons a xs =>
          have hlt21 : acc.card ≠ 21 := by omega
          have h0 : stream 0 = some a := by simpa using hst ⟨0, Nat.zero_lt_succ k⟩
          rw [Partial.scan, ite_eq_right hlt21, h0]
          simp only [Option.bind_eq_bind, Option.bind_some]
          have ha_not : a ∉ acc := hdisj a List.mem_cons_self
          have hcard' : (insert a acc).card + k ≤ 21 := by
            rw [Finset.card_insert_of_notMem ha_not]; omega
          have hdisj' : ∀ x ∈ xs, x ∉ insert a acc := by
            intro x hx hmem
            rcases Finset.mem_insert.mp hmem with rfl | hacc
            · exact (List.nodup_cons.mp hxnd).1 hx
            · exact hdisj x (List.mem_cons_of_mem _ hx) hacc
          have hrec := ih (Fin.tail stream) (insert a acc) xs (by simpa using hxl)
            (List.nodup_cons.mp hxnd).2 hdisj' hcard' (fun i => hst i.succ)
          have hins : @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => Classical.propDecidable (a = b)) a acc =
              @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => instDecidableEqProd a b) a acc := by
            ext x; simp
          rw [hins, hrec]
          congr 1; ext x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]; tauto
    have hscan := hgo n _ ∅ (rs.map Exchange.line.symm) (by rw [List.length_map, hlen])
      (hnd.map Exchange.line.symm.injective) (by simp) (by simpa using hn)
      (fun i => by simpa using hmatch i)
    rw [Finset.empty_union] at hscan
    exact ⟨hscan, by rw [List.toFinset_card_of_nodup (hnd.map Exchange.line.symm.injective), List.length_map, hlen]⟩
  refine ⟨Rev.Withdrawal.withdrawal_scan, ?_, ?_, ?_⟩
  · let rs7 := Rev.Withdrawal.residues.take 7
    have h7 := hscan_prefix 7 (by decide) rs7 rfl (by decide) (fun i => by
      simpa [rs7] using hread21 ⟨i.val, by omega⟩)
    exact ⟨_, h7.1, by omega⟩
  · let rs15 := Rev.Withdrawal.residues.take 15
    have h15 := hscan_prefix 15 (by decide) rs15 rfl (by decide) (fun i => by
      simpa [rs15] using hread21 ⟨i.val, by omega⟩)
    exact ⟨_, h15.1, by omega⟩
  · have h21 : Partial.scan 21 (fun i : Fin 21 => Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩) ∅ =
        some Rev.Withdrawal.indices.toFinset ∧ Rev.Withdrawal.indices.toFinset.card = 21 :=
      hscan_prefix 21 le_rfl Rev.Withdrawal.residues rfl (by decide) hread21
    have hstep_full : ∀ (n N : ℕ) (hle : n ≤ N) (f : Fin N → Option Line₁) (acc S : Finset Line₁),
        Partial.scan n (fun i => f ⟨i.val, by omega⟩) acc = some S → S.card = 21 →
        Partial.scan N f acc = some S := by
      intro n; induction n with
      | zero =>
        intro N _ f acc S h0 hcard
        simp only [Partial.scan, Option.some.injEq] at h0; subst h0
        cases N with
        | zero => simp [Partial.scan]
        | succ N => rw [Partial.scan, ite_eq_left hcard]
      | succ n ih =>
        intro N hle f acc S hsn hcard
        cases N with
        | zero => omega
        | succ N =>
          rw [Partial.scan]
          rw [Partial.scan] at hsn
          by_cases hc : acc.card = 21
          · rw [ite_eq_left hc] at hsn ⊢; exact hsn
          · rw [ite_eq_right hc] at hsn ⊢
            cases h0 : f 0 with
            | none =>
              have h0' : f ⟨(0 : Fin (n + 1)).val, by omega⟩ = none := h0
              simp only [h0', Option.bind_eq_bind, Option.bind_none] at hsn
              cases hsn
            | some a =>
              have h0' : f ⟨(0 : Fin (n + 1)).val, by omega⟩ = some a := h0
              simp only [h0', Option.bind_eq_bind, Option.bind_some] at hsn ⊢
              have hsn' : Partial.scan n (fun i => Fin.tail f ⟨i.val, by omega⟩) (insert a acc) = some S := by
                have hfin : (fun i : Fin n => Fin.tail f ⟨i.val, by omega⟩) =
                    Fin.tail (fun i : Fin (n + 1) => f ⟨i.val, by omega⟩) := rfl
                rw [hfin]
                have hins : @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => instDecidableEqProd a b) a acc =
                    @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => Classical.propDecidable (a = b)) a acc := by
                  ext x; simp
                rw [hins]; exact hsn
              have hres := ih N (by omega) (Fin.tail f) (insert a acc) S hsn' hcard
              have hins : @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => Classical.propDecidable (a = b)) a acc =
                  @insert Line₁ (Finset Line₁) (@Finset.instInsert Line₁ fun a b => instDecidableEqProd a b) a acc := by
                ext x; simp
              rw [hins]; exact hres
    have h23 := hstep_full 21 23 (by decide)
      (fun i : Fin 23 => Partial.unpack Rev.Withdrawal.blocks ⟨i.val, by omega⟩)
      ∅ Rev.Withdrawal.indices.toFinset h21.1 h21.2
    exact ⟨Rev.Withdrawal.indices.toFinset, h23, h21.2⟩

/-! ### 5. Non-vacuous specialization of the headline equivalence & soundness bounds -/

/-- Headline biconditional specialized to the concrete lane-0 withdrawal fixture
(`withdrawal.bin`, proof SHA-256 `f4725dc30cf8...`), with `CommonCaller` fully discharged
and ZERO `solana_hash` axioms. -/
theorem fixture_verify_iff_model_recorded_pure {Q : ℕ}
    {s : SolanaDigest} {z : Exchange.Trace}
    (alloc : VerifierAllocations) (hClean : CleanTrace Q z) :
    verify_unobserved_with_slices (pureDispatch (recordedHandler z))
      fixturePub (some fixtureSlices) fixtureProof s = Result.ok (.Ok ()) ↔
    ModelAccepted fixturePay fixtureEnv Q z fixtureProofBytes := by
  rw [← fixtureProof_bytes]
  exact verify_iff_model_recorded_pure alloc fixture_commonCaller hClean

/-- Soundness bound at `Q = 2^96` specialized to the concrete lane-0 withdrawal public payment
and envelope (`Payment.validate fixturePay = some fixturePay.toStatement` discharged,
ZERO `solana_hash` axioms). -/
theorem fixture_soundness_bound_at_2_96 (alloc : VerifierAllocations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 96) =>
        VerifierWireFailure fixturePay fixtureEnv (2 ^ 96) (byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  iff_soundness_bound_at_2_96 fixturePay fixtureEnv alloc u bch

/-- Soundness bound at `Q = 2^127` specialized to the concrete lane-0 withdrawal public payment
and envelope (ZERO `solana_hash` axioms). -/
theorem fixture_soundness_bound_at_2_127 (alloc : VerifierAllocations)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (V2.Sound.event fun y : Words (2 ^ 127) =>
        VerifierWireFailure fixturePay fixtureEnv (2 ^ 127) (byteRun u (2 ^ 127) [] y)) <
      2 / 5 :=
  iff_soundness_bound_at_2_127 fixturePay fixtureEnv alloc u bch

#print axioms fixture_payment_validate
#print axioms fixture_statementValid
#print axioms fixture_statementMatch
#print axioms fixture_publicBytes_eq
#print axioms fixture_publicMatch_slices
#print axioms fixture_inputBytesMatch_slices
#print axioms fixture_commonCaller
#print axioms fixture_order_unique
#print axioms fixture_order_eq_rev_indices
#print axioms fixture_order_not_sorted
#print axioms fixture_stopsMinimal_scan
#print axioms fixture_verify_iff_model_recorded_pure
#print axioms fixture_soundness_bound_at_2_96
#print axioms fixture_soundness_bound_at_2_127

end V2.Refine.Iff.Fixture
end
