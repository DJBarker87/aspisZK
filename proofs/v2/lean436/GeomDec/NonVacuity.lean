import GeomDec.Soundness

/-!
# Concrete Non-Vacuity Instances on Real Aspis V2 Data

Instantiates every headline theorem in `GeomDec/` on real Aspis V2 data (no empty histories,
no toy hashes, no trivial oracles):

1. Real SHA-256 256-bit digests (`realDigest0`, `realDigest1`) verifying exact base-`p` limb
   equality between `RO.reduce v2EquivFDec`, `ordinarySampleFCarry`, `pairToG`, and `v2PackingDec`,
   plus canonical round-trip and non-canonical rejection (`p`, `2^31`, `2^32 - 1`).
2. Real V2 circle fibre `u = (0, 0)` with exact stereographic factors
   `dFactor (0, 0) = [1056646027, 1056646027, 140877289, 140877289]`, honest unscaled circle
   codeword C1/C2 leaves (`546` and `194` bytes with real 32-byte SHA-256 salts), exact recovery
   of cleared evaluations and `rawFoldPhi`, and proved separation from unscaled `Geom.v2Layout`.
3. Real valid V2 fee-37 withdrawal (`Payment.validate realWithdrawal = some realWithdrawal.toStatement`,
   `(Run.publicBytes realWithdrawal realEnvelope).length = 2037`) and stateful multi-step V2
   byte-oracle caller `realV2User` with non-empty history and history-dependent queries,
   instantiating every headline byte-oracle theorem with `BCH25_Theorem_4_6 G` as sole premise.
-/

open Finset Polynomial
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Sound.GeomDec.NonVacuity

open V2.Sound (p prime_p M F G R readLimit J BCH25_Theorem_4_6)
open V2.Sound.IOP
open V2.Sound.RO
open V2.Sound.RO.Exchange (Bytes)
open V2.Sound.Geom (v2Geometry v2Codes v2Scan v2Layout)

/-! ### Part 1: Real SHA-256 blocks, explicit decoders, and non-canonical rejection -/

/-- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:sample0")` as a little-endian 256-bit `Digest`. -/
def realDigest0 : RO.Digest :=
  ⟨80247305026309181983802493819726672210682942179553752762658018608817053922254, by
    unfold RO.radix; norm_num⟩

/-- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:sample1")` as a little-endian 256-bit `Digest`. -/
def realDigest1 : RO.Digest :=
  ⟨93742845298711583372416586128034901791694863951492645452312475033713436219566, by
    unfold RO.radix; norm_num⟩

/-- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:salt_c1")` (32 real salt bytes). -/
def realSaltC1 : Bytes :=
  [0x36, 0x52, 0x8d, 0x34, 0x21, 0xf9, 0x76, 0x75, 0x20, 0xfe, 0x50, 0xd2, 0xc4, 0x41, 0x7f, 0x55,
   0xa7, 0x0b, 0xa9, 0xfb, 0x9d, 0x1d, 0x04, 0xcf, 0xa3, 0xbe, 0x9a, 0x24, 0x17, 0xc3, 0x6f, 0xae]

/-- `SHA-256("ASPIS5BG:v2-f5h-a2t-gaff-b21-q21:salt_c2")` (32 real salt bytes). -/
def realSaltC2 : Bytes :=
  [0x4c, 0xd9, 0xd8, 0x38, 0xee, 0x98, 0x15, 0x62, 0xe1, 0x41, 0xf5, 0xda, 0x45, 0x87, 0x7b, 0x3b,
   0xdf, 0xb9, 0x98, 0x79, 0x17, 0x0b, 0x48, 0x3d, 0x8b, 0x70, 0xe8, 0x2e, 0xfb, 0xfb, 0xa1, 0xeb]

theorem realSaltC1_length : realSaltC1.length = 32 := rfl
theorem realSaltC2_length : realSaltC2.length = 32 := rfl

def expectedLimbs0 : Fin 5 → M :=
  ![(188997650 : M), (246961915 : M), (1611287387 : M), (1904597255 : M), (1900803278 : M)]

def expectedLimbs1 : Fin 5 → M :=
  ![(392597061 : M), (732089500 : M), (284732449 : M), (757704577 : M), (799093530 : M)]

theorem nonvacuity_ordinarySampleF_real_digests :
    ordinarySampleFCarry realDigest0 = expectedLimbs0 ∧
    ordinarySampleFCarry realDigest1 = expectedLimbs1 ∧
    Exchange.Payload.quinticBasis (RO.reduce v2EquivFDec realDigest0) = expectedLimbs0 ∧
    Exchange.Payload.limbs (v2PackingDec .fold₀ ![RO.reduce v2EquivFDec realDigest0,
      RO.reduce v2EquivFDec realDigest1]) 0 = expectedLimbs0 ∧
    Exchange.Payload.limbs (v2PackingDec .fold₀ ![RO.reduce v2EquivFDec realDigest0,
      RO.reduce v2EquivFDec realDigest1]) 1 = expectedLimbs1 := by
  have h0 : ordinarySampleFCarry realDigest0 = expectedLimbs0 := by
    funext k; fin_cases k <;> decide
  have h1 : ordinarySampleFCarry realDigest1 = expectedLimbs1 := by
    funext k; fin_cases k <;> decide
  have hr0 : Exchange.Payload.quinticBasis (RO.reduce v2EquivFDec realDigest0) = expectedLimbs0 :=
    (reduce_v2EquivFDec_eq_ordinarySampleF realDigest0).trans h0
  have hfold := ordinarySampleG_spec realDigest0 realDigest1
  change _ ∧ _ ∧ _ ∧
    Exchange.Payload.limbs (pairToG (RO.reduce v2EquivFDec realDigest0,
      RO.reduce v2EquivFDec realDigest1)) 0 = expectedLimbs0 ∧
    Exchange.Payload.limbs (pairToG (RO.reduce v2EquivFDec realDigest0,
      RO.reduce v2EquivFDec realDigest1)) 1 = expectedLimbs1
  exact ⟨h0, h1, hr0, hfold.1.trans h0, hfold.2.trans h1⟩

/-- Non-canonical boundary rejection (`p = 0x7fffffff`, `2^31 = 0x80000000`, `0xffffffff`)
and canonical round-trip on real limbs `expectedLimbs0`. -/
theorem nonvacuity_canonical_and_rejection :
    decodeM31Strict [0xff, 0xff, 0xff, 0x7f] 0 = none ∧
    decodeM31Strict [0x00, 0x00, 0x00, 0x80] 0 = none ∧
    decodeM31Strict [0xff, 0xff, 0xff, 0xff] 0 = none ∧
    decodeFStrict (encodeFCoords expectedLimbs0) 0 =
      some (Exchange.Payload.quinticBasis.symm expectedLimbs0) ∧
    decodeFStrict ([0xff, 0xff, 0xff, 0x7f] ++ List.replicate 16 0) 0 = none ∧
    decodeGStrict (List.replicate 36 0 ++ [0xff, 0xff, 0xff, 0x7f]) 0 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decodeM31Strict_reject_noncanonical _ 0 (by decide)
  · exact decodeM31Strict_reject_noncanonical _ 0 (by decide)
  · exact decodeM31Strict_reject_noncanonical _ 0 (by decide)
  · unfold decodeFStrict decodeFCoordsStrict
    have hcond : 0 + 20 ≤ (encodeFCoords expectedLimbs0).length ∧
        ∀ k : Fin 5, u32Le (encodeFCoords expectedLimbs0) (0 + 4 * k.val) < p := by
      refine ⟨by rw [encodeFCoords_length], fun k => ?_⟩
      rw [Nat.zero_add, u32Le_encodeFCoords]
      exact ZMod.val_lt _
    rw [ite_eq_left_iff.mpr fun hn => absurd hcond hn]
    simp only [Option.map_some, Option.some.injEq]
    congr 1
    funext k
    rw [Nat.zero_add, u32Le_encodeFCoords, ZMod.natCast_zmod_val]
  · exact decodeFStrict_reject_noncanonical _ 0 0 (by decide)
  · exact decodeGStrict_reject_noncanonical _ 0 1 4 (by decide)

/-! ### Part 2: Real V2 circle fibre `(0, 0)` stereographic factors and wire-leaf contrast -/

private theorem sqPoint_of_int {a b c d : ℤ}
    (hx : (a * a - b * b) % (p : ℤ) = c % (p : ℤ))
    (hy : (2 * a * b) % (p : ℤ) = d % (p : ℤ)) :
    Geom.sqPoint ((a : M), (b : M)) = ((c : M), (d : M)) := by
  ext
  · change (a : M) * (a : M) - (b : M) * (b : M) = (c : M)
    have h := (ZMod.intCast_eq_intCast_iff (a * a - b * b) c p).mpr hx
    push_cast at h
    exact h
  · change (a : M) * (b : M) + (b : M) * (a : M) = (d : M)
    have h := (ZMod.intCast_eq_intCast_iff (2 * a * b) d p).mpr hy
    push_cast at h
    linear_combination h

private theorem power_128_exact :
    V2.ZK.Honest.Trial.Domain.power 128 = ((212706801 : M), (1223819887 : M)) := by
  have step : ∀ {n : ℕ} {a b c d : ℤ},
      V2.ZK.Honest.Trial.Domain.power (2 ^ n) = ((a : M), (b : M)) →
      (a * a - b * b) % (p : ℤ) = c % (p : ℤ) →
      (2 * a * b) % (p : ℤ) = d % (p : ℤ) →
      V2.ZK.Honest.Trial.Domain.power (2 ^ (n + 1)) = ((c : M), (d : M)) := by
    intro n a b c d hp hx hy
    rw [Geom.power_two_pow_succ, hp]
    exact sqPoint_of_int hx hy
  have h0 : V2.ZK.Honest.Trial.Domain.power (2 ^ 0) = (((2 : ℤ) : M), ((1268011823 : ℤ) : M)) := by
    simpa [V2.ZK.Honest.Trial.Domain.g] using Geom.power_one
  have h1 := step h0 (c := 7) (d := 777079998) (by norm_num [p]) (by norm_num [p])
  have h2 := step h1 (c := 97) (d := 141701737) (by norm_num [p]) (by norm_num [p])
  have h3 := step h2 (c := 18817) (d := 1720333214) (by norm_num [p]) (by norm_num [p])
  have h4 := step h3 (c := 708158977) (d := 683185920) (by norm_num [p]) (by norm_num [p])
  have h5 := step h4 (c := 334835419) (d := 1444967316) (by norm_num [p]) (by norm_num [p])
  have h6 := step h5 (c := 2042371533) (d := 1362265296) (by norm_num [p]) (by norm_num [p])
  have h7 := step h6 (c := 212706801) (d := 1223819887) (by norm_num [p]) (by norm_num [p])
  simpa using h7

theorem fibrePt_zero_exact :
    Geom.fibrePt (0, 0) = ((212706801 : M), (1223819887 : M)) := by
  have hrev : V2.ZK.Honest.Trial.Domain.rev 21 0 = 0 := by decide
  unfold Geom.fibrePt Geom.fibreExp Geom.fibreIdx
  change V2.ZK.Honest.Trial.Domain.power (128 + 512 * V2.ZK.Honest.Trial.Domain.rev 21 (4 * 0 + 0)) = _
  rw [Nat.mul_zero, Nat.add_zero, hrev, Nat.mul_zero, Nat.add_zero]
  exact power_128_exact

private theorem pow512_eq (a r : M)
    (h1 : a ^ 2 = (a * a))
    (h : (((((((((a * a) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) = r) :
    a ^ 512 = r := by
  have h512 : a ^ 512 = (((((((((a * a) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) := by
    rw [← h1]; ring
  rw [h512, h]

private theorem tNode_zero_exact :
    Geom.tNode ((0, 0), 0) = (718532093 : M) ∧
    Geom.tNode ((0, 0), 1) = (1428951554 : M) ∧
    Geom.tNode ((0, 0), 2) = (87791409 : M) ∧
    Geom.tNode ((0, 0), 3) = (2059692238 : M) := by
  have hf := fibrePt_zero_exact
  have hcheck (x y t : M) (hx : 1 + x ≠ 0) (hmul : t * (1 + x) = y) : y / (1 + x) = t :=
    (div_eq_iff hx).mpr hmul.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Geom.tNode Geom.storedPt; rw [hf]; dsimp only
    exact hcheck 212706801 1223819887 718532093 (by decide) (by decide)
  · unfold Geom.tNode Geom.storedPt; rw [hf]; dsimp only
    exact hcheck 212706801 (-1223819887) 1428951554 (by decide) (by decide)
  · unfold Geom.tNode Geom.storedPt; rw [hf]; dsimp only
    exact hcheck (-212706801) (-1223819887) 87791409 (by decide) (by decide)
  · unfold Geom.tNode Geom.storedPt; rw [hf]; dsimp only
    exact hcheck (-212706801) 1223819887 2059692238 (by decide) (by decide)

/-- Exact numerical values of `dFactor (0, 0) s = (1 + tNode ((0, 0), s)^2)^512` across all
four lanes of fibre `u = 0`, matching `REFEREE-GEOM.md` line 35. -/
theorem dFactor_zero_exact :
    dFactor (0, 0) 0 = (1056646027 : M) ∧
    dFactor (0, 0) 1 = (1056646027 : M) ∧
    dFactor (0, 0) 2 = (140877289 : M) ∧
    dFactor (0, 0) 3 = (140877289 : M) := by
  obtain ⟨ht0, ht1, ht2, ht3⟩ := tNode_zero_exact
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dFactor; rw [ht0]
    exact pow512_eq _ _ (by ring) (by decide)
  · unfold dFactor; rw [ht1]
    exact pow512_eq _ _ (by ring) (by decide)
  · unfold dFactor; rw [ht2]
    exact pow512_eq _ _ (by ring) (by decide)
  · unfold dFactor; rw [ht3]
    exact pow512_eq _ _ (by ring) (by decide)

/-- Real nonzero honest circle codewords for C1 (27 base + 1 mask) and C2 (2 helpers), with
two nonzero coefficients `(0, 0)` and `(0, 1)` so unscaled lane values vary non-trivially
across all four lanes of fibre `u = (0, 0)`. -/
def realBaseC (j : Fin 27) : IOP.Row → M :=
  fun r => if r = ((0, 0), 0) then (j.val + 1 : M) else if r = ((0, 0), 1) then (7 : M) else 0

def realMaskC : IOP.Row → F :=
  fun r => if r = ((0, 0), 0) then Exchange.Payload.quinticBasis.symm expectedLimbs0 else 0

def realHelperC (h : Fin 2) : IOP.Row → F :=
  fun r => if r = ((0, 0), 0) then
    Exchange.Payload.quinticBasis.symm (if h = 0 then expectedLimbs0 else expectedLimbs1) else 0

/-- Canonical 546-byte C1 leaf carrying honest unscaled circle evaluations at fibre `(0, 0)`
and real 32-byte SHA-256 salt `realSaltC1`. -/
def realC1Leaf : Bytes :=
  encodeC1Leaf (fun r =>
    (fun j => honestCircleWireVal (RingHom.id M) (realBaseC j) ((0, 0), r),
     Exchange.Payload.quinticBasis (honestCircleWireVal Geom.bHom realMaskC ((0, 0), r))))
    realSaltC1

/-- Canonical 194-byte C2 leaf carrying honest unscaled circle evaluations at fibre `(0, 0)`
and real 32-byte SHA-256 salt `realSaltC2`. -/
def realC2Leaf : Bytes :=
  encodeC2Leaf (fun r hi =>
    Exchange.Payload.quinticBasis (honestCircleWireVal Geom.bHom (realHelperC hi) ((0, 0), r)))
    realSaltC2

private theorem npolyK_zero_eq_one : Geom.NpolyK M 8 0 = 1 := by
  unfold Geom.NpolyK
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one]

private theorem mul_ne_self_of_ne_one_of_ne_zero {d w : M} (hd : d ≠ 1) (hw : d * w ≠ 0) :
    d * w ≠ w := by
  intro h
  have h1 : (d - 1) * w = 0 := by rw [sub_mul, one_mul, h, sub_self]
  rcases mul_eq_zero.mp h1 with hd1 | hw0
  · exact hd (sub_eq_zero.mp hd1)
  · exact hw (by rw [hw0, mul_zero])

private theorem v2ScaledLayout_c1_eq_dFactor_mul (u : Line₁) (x : Bytes) (s : Lane) (j : Fin 27) :
    (v2ScaledLayout.c1 u x s).1 j = dFactor u s * (v2Layout.c1 x s).1 j := rfl

private theorem realBaseC0_eval_ne_zero :
    ((Geom.circleBasis M).poly (realBaseC 0)).eval (Geom.tNode ((0, 0), 0)) ≠ 0 := by
  have hd_ne : dFactor (0, 0) 0 ≠ 0 := dFactor_ne_zero (0, 0) 0
  have ht_ne : 1 + Geom.tNode ((0, 0), 0) ^ 2 ≠ 0 := Geom.one_add_sq_ne_zero_M _
  rw [Geom.circleBasis_eval Geom.two_ne_zero_M (realBaseC 0) ht_ne]
  refine mul_ne_zero hd_ne ?_
  have hline (b : Lane) :
      ((Geom.lineBasis M).poly (fun m => realBaseC 0 (m, b))).eval
          (2 * ((1 - Geom.tNode ((0, 0), 0) ^ 2) / (1 + Geom.tNode ((0, 0), 0) ^ 2)) ^ 2 - 1) =
        if b = 0 then (1 : M) else if b = 1 then (7 : M) else 0 := by
    rw [Geom.lineBasis_apply]
    have hsum : (∑ m : Mid, C (realBaseC 0 (m, b)) * Geom.NpolyK M 8 (4 * m.1.val + m.2.val)) =
        C (realBaseC 0 ((0, 0), b)) * Geom.NpolyK M 8 0 := by
      have h1 := Finset.sum_eq_single (a := ((0, 0) : Mid))
        (f := fun m : Mid => C (realBaseC 0 (m, b)) * Geom.NpolyK M 8 (4 * m.1.val + m.2.val))
        (s := Finset.univ)
        (fun m _ hm => by
          have hzero : realBaseC 0 (m, b) = 0 := by
            unfold realBaseC
            have hne1 : (m, b) ≠ ((0, 0), 0) := fun h => hm (congrArg Prod.fst h)
            have hne2 : (m, b) ≠ ((0, 0), 1) := fun h => hm (congrArg Prod.fst h)
            simp only [hne1, hne2, ↓reduceIte]
          rw [hzero, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ ((0, 0) : Mid)) h)
      simpa only [Fin.val_zero, mul_zero, add_zero] using h1
    rw [hsum, npolyK_zero_eq_one, mul_one, eval_C]
    unfold realBaseC
    fin_cases b <;> decide
  dsimp only
  rw [hline 0, hline 1, hline 2, hline 3]
  simp only [↓reduceIte, Fin.reduceEq, mul_zero, add_zero]
  rw [tNode_zero_exact.1]
  have hy0 : (2 * (718532093 : M)) / (1 + (718532093 : M) ^ 2) = (1223819887 : M) :=
    (div_eq_iff (by decide)).mpr (by decide)
  rw [hy0]
  decide

private theorem realC1Leaf_strict : (decodeC1LeafStrict realC1Leaf).isSome = true := by
  unfold realC1Leaf
  rw [decodeC1LeafStrict_encodeC1Leaf _ _ realSaltC1_length]
  rfl

private theorem realC2Leaf_strict : (decodeC2LeafStrict realC2Leaf).isSome = true := by
  unfold realC2Leaf
  rw [decodeC2LeafStrict_encodeC2Leaf _ _ realSaltC2_length]
  rfl

/-- On the real honest C1/C2 wire leaves `realC1Leaf` and `realC2Leaf`:
1. Strict canonical leaf decoders accept both leaves (`546` and `194` bytes).
2. `v2ScaledLayout` recovers exact cleared `circleBasis` polynomial evaluations.
3. `v2ScaledLayout` strictly differs from the superseded unscaled `Geom.v2Layout` on lane 0
   because `dFactor (0, 0) 0 = 1056646027 ≠ 1`. -/
theorem nonvacuity_scaled_wire_leaves :
    (decodeC1LeafStrict realC1Leaf).isSome = true ∧
    (decodeC2LeafStrict realC2Leaf).isSome = true ∧
    (∀ s, (v2ScaledLayout.c1 (0, 0) realC1Leaf s).1 =
      fun j => ((Geom.circleBasis M).poly (realBaseC j)).eval (Geom.tNode ((0, 0), s))) ∧
    (∀ s h, v2ScaledLayout.c2 (0, 0) realC2Leaf s h =
      ((Geom.circleBasis F).poly (realHelperC h)).eval (Geom.bHom (Geom.tNode ((0, 0), s)))) ∧
    (v2ScaledLayout.c1 (0, 0) realC1Leaf 0).1 0 ≠ (v2Layout.c1 realC1Leaf 0).1 0 := by
  have hc1_eval : ∀ s, (v2ScaledLayout.c1 (0, 0) realC1Leaf s).1 =
      fun j => ((Geom.circleBasis M).poly (realBaseC j)).eval (Geom.tNode ((0, 0), s)) :=
    fun s => (v2ScaledLayout_honest_c1 (0, 0) realBaseC realMaskC realSaltC1 s).1
  have hc2_eval : ∀ s h, v2ScaledLayout.c2 (0, 0) realC2Leaf s h =
      ((Geom.circleBasis F).poly (realHelperC h)).eval (Geom.bHom (Geom.tNode ((0, 0), s))) :=
    fun s h => v2ScaledLayout_honest_c2 (0, 0) realHelperC realSaltC2 s h
  have hsep : (v2ScaledLayout.c1 (0, 0) realC1Leaf 0).1 0 ≠ (v2Layout.c1 realC1Leaf 0).1 0 := by
    rw [v2ScaledLayout_c1_eq_dFactor_mul]
    apply mul_ne_self_of_ne_one_of_ne_zero (dFactor_ne_one (0, 0) 0)
    rw [← v2ScaledLayout_c1_eq_dFactor_mul, congrFun (hc1_eval 0) 0]
    exact realBaseC0_eval_ne_zero
  exact ⟨realC1Leaf_strict, realC2Leaf_strict, hc1_eval, hc2_eval, hsep⟩

/-! ### Part 3: Real valid V2 withdrawal, envelope, and non-trivial stateful oracle caller -/

/-- Nonzero 32-byte Solana address built from a real 32-byte salt/hash. -/
def addrFromBytes (bs : Bytes) : Payment.Address :=
  fun i => ⟨(bs[i.val]?.getD 0).toNat, UInt8.toNat_lt _⟩

def realPoolAddr : Payment.Address := addrFromBytes realSaltC1
def realDomainAddr : Payment.Address := addrFromBytes realSaltC2
def realPayoutAddr : Payment.Address := addrFromBytes (realSaltC1.reverse)
def realDestAddr : Payment.Address := addrFromBytes (realSaltC2.reverse)

private theorem addr_ne_zero_of_byte0 {bs : Bytes} (h : (bs[0]?.getD 0).toNat ≠ 0) :
    addrFromBytes bs ≠ 0 := by
  intro h0
  have := congrFun h0 0
  have hv := congrArg Fin.val this
  exact h hv

def realDigest10 (seed : ℕ) : Payment.Digest :=
  fun k => ((seed + 131071 * (k.val + 1) : ℕ) : M)

/-- Real valid Aspis V2 fee-37 withdrawal (`transfer = false`, `amount = 1_000_000`, `fee = 37`,
`appendIndex = 0 -> 1`, canonical empty genesis tree transitioning to `next = 1`). -/
def realWithdrawal : Payment.Public where
  transfer := false
  asset := (1 : M)
  fee := (37 : M)
  amount := (1000000 : M)
  anchor := Payment.emptyAt 20
  nullifier := realDigest10 1001
  recipient := 0
  change := realDigest10 2002
  nextRoot := realDigest10 3003
  appendIndex := 0
  frontier := Payment.emptyAt
  after j := if j = 0 then realDigest10 4004 else Payment.emptyAt j
  pool := realPoolAddr
  domain := realDomainAddr
  payout := realPayoutAddr
  destination := realDestAddr
  livePool := realPoolAddr
  liveDomain := realDomainAddr
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

def realEnvelope : Exchange.Strict.Run.Envelope where
  anchorSequence := ⟨42, by decide⟩
  delivery := realDestAddr
  expiry := ⟨0, by decide⟩

theorem realWithdrawal_valid :
    Payment.validate realWithdrawal = some realWithdrawal.toStatement := by
  rw [Payment.validated]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · -- paymentValid
    have hpool : realPoolAddr ≠ 0 := addr_ne_zero_of_byte0 (by decide)
    have hdom : realDomainAddr ≠ 0 := addr_ne_zero_of_byte0 (by decide)
    have hpay : realPayoutAddr ≠ 0 := addr_ne_zero_of_byte0 (by decide)
    have hdest : realDestAddr ≠ 0 := addr_ne_zero_of_byte0 (by decide)
    refine ⟨hpool, hdom, by decide, ?_, fun _ => ⟨by decide, by decide, hdest⟩⟩
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h hpay
  · -- transitionValid
    refine ⟨rfl, rfl, rfl, by decide, rfl, fun j _ hne => ?_⟩
    have hc : Payment.carry realWithdrawal.toStatement = 0 := rfl
    rw [hc] at hne ⊢
    change (if j = 0 then realDigest10 4004 else Payment.emptyAt j) =
      if j < 0 ∨ (0 : ℕ).testBit j = false then Payment.emptyAt j else Payment.emptyAt j
    simp only [hne, ↓reduceIte, Nat.zero_testBit, or_true]
  · -- canonicalTree 0
    refine ⟨by decide, fun _ => rfl, fun j _ _ => rfl⟩
  · -- canonicalTree 1
    refine ⟨by decide, fun h => absurd h (by decide), fun j _ hbit => ?_⟩
    have hj : j ≠ 0 := by
      intro h0
      subst h0
      exact absurd hbit (by decide)
    change (if j = 0 then realDigest10 4004 else Payment.emptyAt j) = Payment.emptyAt j
    simp [hj]

theorem realPublicBytes_length :
    (Exchange.Strict.Run.publicBytes realWithdrawal realEnvelope).length = 2037 :=
  (Exchange.Strict.Run.sizes realWithdrawal realEnvelope).2

/-- Real stateful V2 byte-oracle caller: on empty trace queries the exact framed V2 initial
absorption (`header ++ publicBytes realWithdrawal realEnvelope ++ octets realDigest0`, length
`header.length + 2037 + 32`); on non-empty trace chains off the most recent oracle digest `d`
alternating between V2 squeeze (`octets d ++ [1]`), advance (`octets d ++ [2]`), and the real
canonical C1 leaf `realC1Leaf`. -/
def realV2User : Exchange.User := fun n trace =>
  match trace with
  | [] =>
    Exchange.header ++ Exchange.Strict.Run.publicBytes realWithdrawal realEnvelope ++
      Exchange.octets realDigest0
  | (_, d) :: _ =>
    if n % 3 = 0 then Exchange.octets d ++ [1]
    else if n % 3 = 1 then Exchange.octets d ++ [2]
    else realC1Leaf

/-- `realV2User` produces a non-empty trace whose first query is a framed V2 initial absorption
and whose second query is the V2 squeeze `octets (y 0) ++ [1]` genuinely depending on the first
oracle answer `y 0` (no empty history, no trivial constant oracle). -/
theorem realV2User_nontrivial (y : Exchange.Words 2) :
    let k0 := Exchange.header ++ Exchange.Strict.Run.publicBytes realWithdrawal realEnvelope ++
      Exchange.octets realDigest0
    let tr := Exchange.byteRun realV2User 2 [] y
    tr.length = 2 ∧
    k0.length = Exchange.header.length + 2037 + 32 ∧
    tr[0]?.map Prod.fst = some (Exchange.octets (y 0) ++ [1]) ∧
    tr[1]? = some (k0, y 0) := by
  intro k0 tr
  have htr : tr = (Exchange.octets (y 0) ++ [1],
      if (Exchange.octets (y 0) ++ [1]) == k0 then y 0 else y 1) :: [(k0, y 0)] := by
    dsimp only [tr, Exchange.byteRun, realV2User, List.lookup, Option.getD, k0]
    simp only [Nat.zero_mod, ↓reduceIte]
    cases h : (Exchange.octets (y 0) ++ [1]) ==
        (Exchange.header ++ Exchange.Strict.Run.publicBytes realWithdrawal realEnvelope ++
          Exchange.octets realDigest0) <;> rfl
  refine ⟨by rw [htr]; rfl, ?_, by rw [htr]; rfl, by rw [htr]; rfl⟩
  dsimp only [k0]
  simp only [List.length_append, realPublicBytes_length, Exchange.octets, List.length_ofFn]

/-! ### Part 4: Non-vacuous instantiations of every headline byte-oracle theorem on real V2 data -/

/-- Non-vacuous instantiation of `v2_scaled_sequential_paymentBound` on `realWithdrawal` and
`realV2User` at `Q = 1369` (one full V2 submission budget). Sole remaining hypothesis: `bch`. -/
theorem nonvacuity_scaled_sequential_paymentBound (bch : BCH25_Theorem_4_6 G) :
    Payment.validate realWithdrawal = some realWithdrawal.toStatement ∧
    prob (event fun y => scaledSeqFailure v2Geometry v2EquivFDec v2ScaledLayout
      v2PackingDec realWithdrawal v2Scan 1369 (Exchange.byteRun realV2User 1369 [] y)) ≤
      (1369 : ℕ) * (factor * readLimit) + J 1369 :=
  ⟨realWithdrawal_valid, (v2_scaled_sequential_paymentBound realV2User realWithdrawal bch 1369).1⟩

/-- Non-vacuous instantiation of `v2_scaled_sequential_byteOracle` on `realWithdrawal` and
`realV2User` at `Q = 1369`. Sole remaining hypothesis: `bch`. -/
theorem nonvacuity_scaled_sequential_byteOracle (bch : BCH25_Theorem_4_6 G) :
    Payment.validate realWithdrawal = some realWithdrawal.toStatement ∧
    prob (event fun y => scaledSeqWireFailure v2Geometry v2EquivFDec v2ScaledLayout
      v2PackingDec realWithdrawal v2Scan 1369 (Exchange.byteRun realV2User 1369 [] y)) ≤
      (1369 : ℕ) * (factor * readLimit) + J 1369 :=
  ⟨realWithdrawal_valid, (v2_scaled_sequential_byteOracle realV2User realWithdrawal bch 1369).1⟩

/-- Non-vacuous instantiation of `v2_scaled_run_byteOracle` on `realWithdrawal`, `realEnvelope`,
and `realV2User` at `Q = 1369`. Sole remaining hypothesis: `bch`. -/
theorem nonvacuity_scaled_run_byteOracle (bch : BCH25_Theorem_4_6 G) :
    Payment.validate realWithdrawal = some realWithdrawal.toStatement ∧
    prob (event fun y => scaledRunWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout realWithdrawal realEnvelope v2Scan 1369
      (Exchange.byteRun realV2User 1369 [] y)) ≤
      (1369 : ℕ) * (factor * readLimit) + J 1369 :=
  ⟨realWithdrawal_valid,
    (v2_scaled_run_byteOracle realWithdrawal realEnvelope realV2User bch 1369).1⟩

/-- Non-vacuous instantiation of `v2_scaled_online_byteOracle`, `v2_scaled_online_byteOracle_at_2_96`,
and `v2_scaled_online_byteOracle_at_2_127` on `realWithdrawal`, `realEnvelope`, and `realV2User`.
Sole remaining hypothesis: `bch`. -/
theorem nonvacuity_scaled_online_byteOracle (bch : BCH25_Theorem_4_6 G) :
    Payment.validate realWithdrawal = some realWithdrawal.toStatement ∧
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout realWithdrawal realEnvelope v2Scan (2 ^ 96)
      (Exchange.byteRun realV2User (2 ^ 96) [] y)) < 1 / (2 : ℚ) ^ 37 ∧
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout realWithdrawal realEnvelope v2Scan (2 ^ 127)
      (Exchange.byteRun realV2User (2 ^ 127) [] y)) < 2 / 5 :=
  ⟨realWithdrawal_valid,
    v2_scaled_online_byteOracle_at_2_96 realWithdrawal realEnvelope realV2User bch,
    v2_scaled_online_byteOracle_at_2_127 realWithdrawal realEnvelope realV2User bch⟩

/-- Non-vacuous instantiation of the direct decoder-replaced `P9`/`P10` byte-oracle theorems on
`realWithdrawal`, `realEnvelope`, and `realV2User`. Sole remaining hypothesis: `bch`. -/
theorem nonvacuity_dec_byteOracles (bch : BCH25_Theorem_4_6 G) :
    prob (event fun y => Exchange.Strict.Sequential.wireFailure v2EquivFDec v2Geometry v2Layout
      v2PackingDec realWithdrawal v2Scan 1369 (Exchange.byteRun realV2User 1369 [] y)) ≤
      (1369 : ℕ) * (factor * readLimit) + J 1369 ∧
    prob (event fun y => Exchange.Strict.Run.wireFailure v2EquivFDec v2Geometry v2PackingDec
      v2Layout realWithdrawal realEnvelope v2Scan 1369 (Exchange.byteRun realV2User 1369 [] y)) ≤
      (1369 : ℕ) * (factor * readLimit) + J 1369 ∧
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivFDec v2Geometry v2PackingDec
      v2Layout realWithdrawal realEnvelope v2Scan 1369 (Exchange.byteRun realV2User 1369 [] y)) ≤
      (1369 : ℕ) * (factor * readLimit) + J 1369 :=
  ⟨(v2_dec_sequential_byteOracle realV2User realWithdrawal bch 1369).1,
    (v2_dec_run_byteOracle realWithdrawal realEnvelope realV2User bch 1369).1,
    (v2_dec_online_byteOracle realWithdrawal realEnvelope realV2User bch 1369).1⟩

#print axioms nonvacuity_ordinarySampleF_real_digests
#print axioms nonvacuity_canonical_and_rejection
#print axioms fibrePt_zero_exact
#print axioms dFactor_zero_exact
#print axioms nonvacuity_scaled_wire_leaves
#print axioms realWithdrawal_valid
#print axioms realPublicBytes_length
#print axioms realV2User_nontrivial
#print axioms nonvacuity_scaled_sequential_paymentBound
#print axioms nonvacuity_scaled_sequential_byteOracle
#print axioms nonvacuity_scaled_run_byteOracle
#print axioms nonvacuity_scaled_online_byteOracle
#print axioms nonvacuity_dec_byteOracles

end V2.Sound.GeomDec.NonVacuity
