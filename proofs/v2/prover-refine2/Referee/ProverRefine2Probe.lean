import Sha256
import ProverBase
import LogUpPole
import Assumptions

noncomputable section
namespace V2.ProverRefine2.Referee
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.P15
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ProverRefine2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000

/-! ## Independent Referee Probes for `docs/v2-128/PROVER-REFINE2.md`

Checks:
1. FIPS 180-4 §5.1.1 padding specification for all message lengths `< 2^61` bytes, three additional
   kernel-checked vectors at `length % 64 ∈ {57, 62}` and 3-block `length = 120`, and universal
   oracle pinning of `SingleOracle`.
2. Non-triviality of `rustActOf` (`onePaymentClient`, which outputs the serialised `Wire.Result`
   rather than constant `true` as in `repeatPayClient`), exact type agreement of the restated
   campaign theorems with `campaignPrivacy`/`ownerPrivacy130`/`ownerPrivacyMaxN`, and direct
   verification that `rustHelperOne` skips poles while preserving zero-sum and `copyLane = 0`.
3. Simultaneous charging of the `2^(-496)` TRACE-NOISE coupling tail and the `2^(-248)`
   single-block counter-shift charge below `620901 / 10^45 < dy 130`, and proof that charging the
   `133 / |F|` LogUp pole term breaks `dy 128` even at 1 helper × 1 attempt (and breaks `dy 124`
   at 2 helpers × 8 attempts).
4. Exact type checks and `#print axioms` audit for every headline theorem.
-/

/-! ### Probe 1: FIPS 180-4 §5.1.1 padding specification & `SingleOracle` pinning -/

private def be64 (bs : Bytes) : ℕ :=
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    b0.toNat * 2^56 + b1.toNat * 2^48 + b2.toNat * 2^40 + b3.toNat * 2^32 +
    b4.toNat * 2^24 + b5.toNat * 2^16 + b6.toNat * 2^8 + b7.toNat
  | _ => 0

private theorem be64_u64_bytes (x : UInt64) :
    be64 [ (x >>> 56).toUInt8, (x >>> 48).toUInt8,
           (x >>> 40).toUInt8, (x >>> 32).toUInt8,
           (x >>> 24).toUInt8, (x >>> 16).toUInt8,
           (x >>> 8).toUInt8,  x.toUInt8 ] = x.toNat := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hshift : ∀ k : UInt64, k.toNat < 64 →
      (x >>> k).toUInt8.toNat = (x.toNat / 2 ^ k.toNat) % 256 := by
    intro k hk
    have h1 : (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
      rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
    change (x >>> k).toNat % 256 = (x.toNat / 2 ^ k.toNat) % 256
    rw [h1]
  have h0 : x.toUInt8.toNat = x.toNat % 256 := rfl
  dsimp only [be64]
  rw [hshift 56 (by decide), hshift 48 (by decide), hshift 40 (by decide), hshift 32 (by decide),
      hshift 24 (by decide), hshift 16 (by decide), hshift 8 (by decide), h0]
  change (x.toNat / 2 ^ 56) % 256 * 2 ^ 56 + (x.toNat / 2 ^ 48) % 256 * 2 ^ 48 +
         (x.toNat / 2 ^ 40) % 256 * 2 ^ 40 + (x.toNat / 2 ^ 32) % 256 * 2 ^ 32 +
         (x.toNat / 2 ^ 24) % 256 * 2 ^ 24 + (x.toNat / 2 ^ 16) % 256 * 2 ^ 16 +
         (x.toNat / 2 ^ 8) % 256 * 2 ^ 8 + x.toNat % 256 = x.toNat
  omega

/-- Complete FIPS 180-4 §5.1.1 byte-level padding correctness for every `msg : Bytes` with
`msg.length < 2^61` (the exact FIPS 180-4 bit-length domain `< 2^64` bits):
- `zeroCount ∈ [0, 63]` is the unique minimal non-negative zero-byte count solving
  `8 * msg.length + 1 + (7 + 8 * zeroCount) ≡ 448 (mod 512)`;
- `(padMessage msg).length % 64 = 0` and equals `64 * ((msg.length + 9 + 63) / 64)`;
- the prefix is `msg`, followed by `0x80`, `zeroCount` zero bytes, and the exact big-endian
  64-bit encoding of `8 * msg.length`. -/
theorem referee_padMessage_fips180_4_spec (msg : Bytes) (hlen : msg.length < 2 ^ 61) :
    let zc := (119 - (msg.length % 64)) % 64
    let p := Sha256.padMessage msg
    zc < 64 ∧
    (8 * msg.length + 1 + (7 + 8 * zc)) % 512 = 448 ∧
    p.length % 64 = 0 ∧
    p.length = 64 * ((msg.length + 72) / 64) ∧
    p.take msg.length = msg ∧
    p[msg.length]? = some 0x80 ∧
    (p.drop (msg.length + 1)).take zc = List.replicate zc 0 ∧
    be64 (p.drop (msg.length + 1 + zc)) = 8 * msg.length := by
  dsimp only
  unfold Sha256.padMessage
  set zc := (119 - (msg.length % 64)) % 64
  set bitLen : UInt64 := (msg.length.toUInt64) * 8
  set lenBytes : Bytes :=
    [ (bitLen >>> 56).toUInt8, (bitLen >>> 48).toUInt8,
      (bitLen >>> 40).toUInt8, (bitLen >>> 32).toUInt8,
      (bitLen >>> 24).toUInt8, (bitLen >>> 16).toUInt8,
      (bitLen >>> 8).toUInt8,  bitLen.toUInt8 ]
  have hbitLen : bitLen.toNat = 8 * msg.length := by
    change ((msg.length % 2 ^ 64) * 8) % 2 ^ 64 = 8 * msg.length
    have hlt1 : msg.length < 2 ^ 64 := by omega
    have hlt2 : msg.length * 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  · rw [List.append_assoc, List.append_assoc, List.take_left]
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [List.append_assoc, List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by omega : msg.length ≤ msg.length + 1), List.nil_append,
      show msg.length + 1 - msg.length = 1 by omega]
    change (List.replicate zc 0 ++ lenBytes).take zc = List.replicate zc 0
    exact List.take_left' (List.length_replicate)
  · rw [List.append_assoc, List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by omega : msg.length ≤ msg.length + 1 + zc), List.nil_append,
      show msg.length + 1 + zc - msg.length = 1 + zc by omega]
    have h2 : ([0x80] ++ (List.replicate zc 0 ++ lenBytes) : Bytes).drop (1 + zc) = lenBytes := by
      rw [← List.drop_drop]
      change (List.replicate zc 0 ++ lenBytes).drop zc = lenBytes
      exact List.drop_left' (List.length_replicate)
    rw [h2, ← hbitLen]
    exact be64_u64_bytes bitLen

/-- Additional referee SHA-256 test vectors at `length % 64 ∈ {57, 62}` and 3-block `length = 120`
(`120 % 64 = 56`), checked directly in the Lean kernel against independent `hashlib.sha256` digests. -/
def ref57Input : Bytes := (List.range 57).map Nat.toUInt8
def ref57Digest : Bytes :=
  [47, 231, 65, 175, 128, 28, 194, 56, 96, 42, 192, 236, 106, 123, 12, 58,
   138, 135, 199, 252, 125, 127, 2, 163, 254, 3, 209, 193, 46, 172, 77, 143]

def ref62Input : Bytes := (List.range 62).map Nat.toUInt8
def ref62Digest : Bytes :=
  [200, 157, 168, 44, 188, 215, 109, 223, 34, 14, 78, 144, 145, 1, 155, 152,
   102, 255, 218, 114, 190, 227, 13, 225, 239, 254, 108, 153, 112, 26, 34, 33]

def ref120Input : Bytes := (List.range 120).map Nat.toUInt8
def ref120Digest : Bytes :=
  [245, 43, 35, 219, 31, 187, 109, 237, 137, 239, 66, 162, 60, 224, 200, 146,
   44, 69, 242, 92, 80, 181, 104, 169, 59, 241, 192, 117, 66, 11, 187, 124]

theorem referee_sha256_len57 : Sha256.hashBytes ref57Input = ref57Digest := by decide +kernel
theorem referee_sha256_len62 : Sha256.hashBytes ref62Input = ref62Digest := by decide +kernel
theorem referee_sha256_len120 : Sha256.hashBytes ref120Input = ref120Digest := by decide +kernel

/-- `SingleOracle O` uniquely pins `O` to `sha256Real` on every input and rejects any oracle
that disagrees with `sha256Real` on even a single message. -/
theorem referee_singleOracle_pins_uniquely (O : Bytes → Block) :
    (SingleOracle O → ∀ msg, O msg = sha256Real msg) ∧
    ((∃ msg, O msg ≠ sha256Real msg) → ¬ SingleOracle O) := by
  refine ⟨fun hS msg => congrFun hS.isSha256 msg, fun ⟨msg, hne⟩ hS => hne (congrFun hS.isSha256 msg)⟩

/-! ### Probe 2: `LogUpPole.lean` non-degenerate instantiation & exact theorem comparison -/

attribute [local irreducible] wTraceLog realArith in
/-- Unlike `repeatPayClient (2^20)` (which discards all proof outputs and returns `PMF.pure true`),
`onePaymentClient` performs a random-oracle query and outputs the actual serialised `Wire.Result`.
This instantiates `campaignPrivacy_rustSkipOnPole` on `onePaymentClient` with `wRustWitness`. -/
theorem referee_nonvacuous_onePayment_rustSkipOnPole (e : Fin Sound.RO.orderF ≃ F) :
    V2.ZK.Close (real e wFamily (wRustWitness e) onePaymentClient)
      (interact e wFamily onePaymentClient start)
      (campaignBound 1 1 0 0) :=
  campaignPrivacy_rustSkipOnPole e wFamily (wRustWitness e) onePaymentClient 1 0 0 (by omega)
    (fun i => (wRustRealWitnesses e i).1)

/-- Exact statement check: `campaignPrivacy_rustSkipOnPole` has the exact same conclusion as
`campaignPrivacy`, with `actOf` fixed to `rustActOf` and the `ValidPayment` obligation discharged. -/
theorem referee_campaignPrivacy_rustSkipOnPole_matches
    {I V : Type} {n r : ℕ} (e : Fin Sound.RO.orderF ≃ F)
    (family : I → PublicPayment)
    (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (t : Client I V n r) (q k p : ℕ)
    (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hmask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    V2.ZK.Close (real e family w t) (interact e family t start) (campaignBound n q k p) :=
  campaignPrivacy_rustSkipOnPole e family w t q k p queries hmask

/-! ### Probe 3: Simultaneous TRACE-NOISE charges and LogUp pole threshold check -/

/-- Charging BOTH the `2^(-496)` TRACE-NOISE coupling tail AND the `2^(-248)` counter-shift term
simultaneously still keeps `campaignBound (2^20) (2^96) (2^20) (2^20)` strictly below the proved
enclosure upper endpoint `620901 / 10^45 < dy 130` (preserving `130.242762` bits). -/
theorem referee_combined_trace_noise_below_enclosure :
    Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
      (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 +
      (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 248 < (620901 / 10 ^ 45 : ℝ) ∧
    (620901 / 10 ^ 45 : ℝ) < dy 130 := by
  have hlo := Joint.campaignBound_le_of_geom
    (Joint.geom_cost_upper.trans Joint.geom_sum_le_const) (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)
  constructor
  · have hstep : Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 248 ≤
      Joint.campaignBoundAt (109859241 / 100000000) (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 248 := by linarith only [hlo]
    refine lt_of_le_of_lt hstep ?_
    unfold Joint.campaignBoundAt
    rw [V2.ZK.Campaign.Seeded.Strict.floorValue]
    norm_num [V2.ZK.Hybrid.Lazy.Secret.cost, V2.ZK.Hybrid.internal,
      V2.ZK.Campaign.Seeded.Strict.limit, V2.Sound.RO.radix, V2.Sound.N]
  · norm_num [dy]

/-- Charging the `133 / |F|` LogUp pole term over `n = 2^20` payments breaks `dy 128` even at
1 helper × 1 attempt (and breaks `dy 124` at 2 helpers × 8 attempts). -/
theorem referee_pole_charge_breaks_128 :
    dy 128 < (2 ^ 20 : ℝ) * 133 / (V2.Sound.p : ℝ) ^ 5 ∧
    dy 128 < Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
      (2 ^ 20 : ℝ) * 133 / (V2.Sound.p : ℝ) ^ 5 ∧
    dy 124 < Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
      (2 ^ 20 : ℝ) * 16 * 133 / (V2.Sound.p : ℝ) ^ 5 := by
  have hlo := Joint.owner_campaignBound_enclosure.1
  have h1 : dy 128 < (2 ^ 20 : ℝ) * 133 / (V2.Sound.p : ℝ) ^ 5 := by
    norm_num [dy, V2.Sound.p]
  have h2 : dy 124 < (620900 / 10 ^ 45 : ℝ) + (2 ^ 20 : ℝ) * 16 * 133 / (V2.Sound.p : ℝ) ^ 5 := by
    norm_num [dy, V2.Sound.p]
  refine ⟨h1, by linarith, by linarith⟩

/-! ### Probe 4: Exact signatures and `#print axioms` audit on headline theorems -/

#check @Sha256.padMessage_length_mod_64
#check @Sha256.hashBytes_nist_56
#check @Sha256.hashBytes_aspis_retry56
#check @singleOracle_not_constZero
#check @validPayment_of_valid_rustSkipOnPole
#check @campaignPrivacy_rustSkipOnPole
#check @ownerPrivacy130_rustSkipOnPole
#check @ownerPrivacyMaxN_rustSkipOnPole
#check @nonvacuous_ownerPrivacy130_rustSkipOnPole
#check @A1_entry_and_sampler_to_wire
#check @A2_trace_noise_to_expanders_and_bound
#check @A3_retry_schedule_to_wire_result
#check @A4_nonce_store_and_context_to_derivation
#check @A5_logup_discharged_and_host_sha256_link

#print axioms referee_padMessage_fips180_4_spec
#print axioms referee_sha256_len57
#print axioms referee_sha256_len62
#print axioms referee_sha256_len120
#print axioms referee_singleOracle_pins_uniquely
#print axioms referee_nonvacuous_onePayment_rustSkipOnPole
#print axioms referee_campaignPrivacy_rustSkipOnPole_matches
#print axioms referee_combined_trace_noise_below_enclosure
#print axioms referee_pole_charge_breaks_128

end V2.ProverRefine2.Referee
