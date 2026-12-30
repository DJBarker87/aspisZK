import complete9.ChoiceToAir9
import complete9.EmptyRootsNK9
import nkwallet.join.Client7NK
import WalletCaller

/-!
# Compositional Bridge from Any Reachable Honest Payment Choice to R16 Witness Builder & Verifier Statement (`complete9/ChoiceBridgeNK9`)

Eliminates every unlinked payment/prover/verifier parameter from the `complete9` headlines by
defining the model payment, R16 client witness-builder arguments, translated prover input,
valid 139-link AIR trace, verifier statement, and canonical public slices directly as functions
of an arbitrary reachable honest wallet choice `ch : HonestPaymentChoice9`:

1. `HonestPaymentChoice9.toPublicPayment`: constructs `Wire.PublicPayment` with `pinnedFingerprints`
   and proves `Payment.validPublic` unconditionally from `ch` (including exact post-append
   frontier and canonical-tree invariants).
2. `HonestPaymentChoice9.toArgsNK`: constructs the exact `V2.ClientProof.NK.ArgsNK` passed to the
   translated R16 client witness builder `AspisV2ClientPin8.f5w24_prover.client_wallet.transfer` /
   `.withdrawal`, using the 24-level Option B3 Merkle path of `ch` and the split-key `(sk, nk)`.
3. `choice_inputs8NK`: derives `V2.NKWallet.Join.Client7NK.Inputs8NK` directly from `Reachable9`,
   `HistoryNoCollision9`, and `ch` (discharging `ValidInputNK`, `fieldsNK = inputs`, `correctTree`,
   and `fingerprints = pinnedFingerprints`).
4. `choice_built_clauses_nk`: derives `TransitionOK u.pub`, `encode_public_bytes`, and all 27
   column-agreement clauses (`hcols`) for `u := ch.toInputPairNK hReach hNoColl` and
   `valid := ch.toValidTraceNK hReach hNoColl`.
5. `choice_commonCaller_nk` and `choice_verifier_statement_payment_eq`: instantiates
   `pub_v := ch.toVerifierStatement` and `o := some ch.toVerifierSlices`, derives
   `InputBytesMatch`, `StatementValid`, and `StatementMatch` directly from `VPub.commonCaller_pubV`,
   and proves `ch.toVerifierStatement.payment = ch.toPaymentPublic24`.
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.KeysProof
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev
open V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online
open V2.ProverRefine2
open V2.Coupling.R3
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Perm
open V2.ClientProof.Construction V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Runtime.NK V2.ClientProof.RealHooks.NK
open V2.NKWallet.Join.Client7NK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! ## 1. Address and Digest Conversion Bridges -/

/-- Convert a 32-byte Rust array to `Payment.Address` (`Fin 32 → Fin 256`). -/
def arr32ToAddr (a : Array U8 32#usize) : Payment.Address :=
  fun i => ⟨(a.val[i.val]'(by rw [a.property]; exact i.isLt)).val, by scalar_tac⟩

theorem addr32_arr32ToAddr (a : Array U8 32#usize) :
    Builder.addr32 (arr32ToAddr a) = a := by
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem (by rw [Array.property, a.property])
  intro i hi _
  have hi32 : i < 32 := by rw [Array.property] at hi; exact hi
  apply UScalar.eq_of_val_eq
  simp only [Builder.addr32, Builder.valArr, List.getElem_ofFn, arr32ToAddr, UScalar.ofNatCore_val_eq]
  rfl

theorem arr32ToAddr_eq_zero_iff (a : Array U8 32#usize) :
    arr32ToAddr a = 0 ↔ a = zeroArr32 := by
  rw [← Builder.zero, addr32_arr32ToAddr]
  rfl

theorem partialEq_zeroArr32_false_ne {a : Array U8 32#usize}
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a zeroArr32 = Result.ok false) :
    a ≠ zeroArr32 := by
  rw [array_eq_u8_iff] at h
  have hd : decide (a = zeroArr32) = false := Result.ok_injective h
  exact of_decide_eq_false hd

theorem partialEq_zeroArr32_true_eq {a : Array U8 32#usize}
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a zeroArr32 = Result.ok true) :
    a = zeroArr32 := by
  rw [array_eq_u8_iff] at h
  have hd : decide (a = zeroArr32) = true := Result.ok_injective h
  exact of_decide_eq_true hd

theorem digestToRust24_eq_row (d : Digest24) :
    digestToRust24 d = Builder.row d := by
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem (by simp [digestToRust24, Builder.row, Builder.valArr])
  intro i hi _
  have hi10 : i < 10 := by simpa [digestToRust24] using hi
  apply UScalar.eq_of_val_eq
  simp only [digestToRust24, Array.make_val, Builder.row, Builder.valArr, List.getElem_ofFn,
    mToRustM31, Builder.word, UScalar.ofNatCore_val_eq]
  rfl

theorem mToRustM31_eq_word (x : M) : mToRustM31 x = Builder.word x := by
  apply UScalar.eq_of_val_eq
  simp [mToRustM31, Builder.word]

theorem clean_row (d : Digest24) : Forest.clean (Builder.row d) := by
  intro j hj m hm
  have hlt : j < (Builder.row d).val.length := by rw [(Builder.row d).property]; exact hj
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hm
  rw [← hm]
  exact digestCanonical_row d ⟨j, hj⟩

/-! ## 2. Exact Post-Append Carry and Frontier Identities -/

private theorem mod_mul_two (n m : ℕ) :
    n % (2 ^ m * 2) = n % 2 ^ m + 2 ^ m * ((n / 2 ^ m) % 2) := by
  have hdm := Nat.div_add_mod n (2 ^ m)
  have hdm2 := Nat.div_add_mod (n / 2 ^ m) 2
  have hq : n = 2 ^ m * 2 * (n / 2 ^ m / 2) + (n % 2 ^ m + 2 ^ m * ((n / 2 ^ m) % 2)) := by
    calc n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := hdm.symm
      _ = 2 ^ m * (2 * (n / 2 ^ m / 2) + (n / 2 ^ m) % 2) + n % 2 ^ m := by rw [hdm2]
      _ = 2 ^ m * 2 * (n / 2 ^ m / 2) + (n % 2 ^ m + 2 ^ m * ((n / 2 ^ m) % 2)) := by ring
  have hlt : n % 2 ^ m + 2 ^ m * ((n / 2 ^ m) % 2) < 2 ^ m * 2 := by
    have hlt1 : n % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hle : 2 ^ m * ((n / 2 ^ m) % 2) ≤ 2 ^ m := by
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ m) with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  conv_lhs => rw [hq]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem mod_two_pow_of_all_ones (n c : ℕ) (hall : ∀ j < c, n.testBit j = true) :
    ∀ m ≤ c, n % 2 ^ m = 2 ^ m - 1 := by
  intro m
  induction m with
  | zero => intro _; simp [Nat.mod_one]
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hbit := hall m (by omega)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hbit
    have hodd : (n / 2 ^ m) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ m) with h0 | h1
      · simp [h0] at hbit
      · exact h1
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
    rw [hpow, mod_mul_two, hprev, hodd, mul_one]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

private theorem carryBit9_eq_20_all_ones (n : ℕ) (heq : carryBit9 n = 20) :
    ∀ j < 20, n.testBit j = true := by
  have haux : ∀ k ≤ 20, carryBit9Aux n k = 20 → ∀ j, 20 - k ≤ j → j < 20 → n.testBit j = true := by
    intro k
    induction k with
    | zero => intro _ _ j hj1 hj2; omega
    | succ k ih =>
      intro hk hval j hj1 hj2
      unfold carryBit9Aux at hval
      by_cases hb : n.testBit (20 - (k + 1)) = true
      · rw [ite_eq_left hb] at hval
        by_cases he : j = 20 - (k + 1)
        · rw [he]; exact hb
        · exact ih (by omega) hval j (by omega) hj2
      · rw [ite_eq_right hb] at hval
        omega
  exact fun j hj => haux 20 le_rfl heq j (by omega) hj

theorem carryBit9_eq_paymentCarry (s : Payment.Statement) :
    carryBit9 s.appendIndex = Payment.carry s := by
  have hspec := carryBit9_spec s.appendIndex
  by_cases hcLt : carryBit9 s.appendIndex < 20
  · have ⟨hc0, hc1⟩ := hspec.2 hcLt
    unfold Payment.carry
    cases hf : (List.range 20).find? (fun j => !(s.appendIndex.testBit j)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf (carryBit9 s.appendIndex) (List.mem_range.mpr hcLt)
      simp [hc0] at hnone
    | some k =>
      simp only [Option.getD_some]
      have hkLt : k < 20 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hk0 : s.appendIndex.testBit k = false := by
        have hs := List.find?_some hf; simpa using hs
      have hck : ¬ (k < carryBit9 s.appendIndex) := fun hlt => by
        have := hc1 k hlt; rw [hk0] at this; cases this
      have hkc : ¬ (carryBit9 s.appendIndex < k) := by
        intro hlt
        have hspecP : Payment.carry s = k := by unfold Payment.carry; rw [hf]; rfl
        have ⟨_, hbefore⟩ := V2.ClientProof.Round.carry_spec s (by rw [hspecP]; exact hkLt)
        rw [hspecP] at hbefore
        have := hbefore (carryBit9 s.appendIndex) hlt
        rw [hc0] at this; cases this
      omega
  · have hc20 : carryBit9 s.appendIndex = 20 := by omega
    have hall := carryBit9_eq_20_all_ones s.appendIndex hc20
    rw [hc20]
    unfold Payment.carry
    cases hf : (List.range 20).find? (fun j => !(s.appendIndex.testBit j)) with
    | none => rfl
    | some k =>
      have hkLt : k < 20 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hk0 : s.appendIndex.testBit k = false := by
        have hs := List.find?_some hf; simpa using hs
      rw [hall k hkLt] at hk0; cases hk0

private theorem succ_bits_from_carry (n c : ℕ) (hc0 : n.testBit c = false)
    (hc1 : ∀ j < c, n.testBit j = true) :
    (∀ j < c, (n + 1).testBit j = false) ∧
    (∀ j, c < j → (n + 1) / 2 ^ j = n / 2 ^ j ∧ (n + 1).testBit j = n.testBit j) := by
  have hmc := mod_two_pow_of_all_ones n c hc1 c le_rfl
  have heven : (n / 2 ^ c) % 2 = 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at hc0
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ c) with h0 | h1
    · exact h0
    · simp [h1] at hc0
  let q := n / 2 ^ (c + 1)
  have hdiv_c : n / 2 ^ c = 2 * q := by
    have h1 : n / 2 ^ (c + 1) = (n / 2 ^ c) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have h2 := Nat.div_add_mod (n / 2 ^ c) 2
    rw [heven, add_zero] at h2
    dsimp only [q]; rw [h1]; omega
  have hpos_c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hn_eq : n = 2 ^ (c + 1) * q + (2 ^ c - 1) := by
    have h1 := Nat.div_add_mod n (2 ^ c)
    rw [hdiv_c, hmc] at h1
    have hpow : 2 ^ (c + 1) * q = 2 ^ c * (2 * q) := by ring
    omega
  have hn1_eq : n + 1 = 2 ^ c * (2 * q + 1) := by
    have hpow : 2 ^ (c + 1) * q = 2 ^ c * (2 * q) := by ring
    calc n + 1 = 2 ^ (c + 1) * q + (2 ^ c - 1) + 1 := by rw [hn_eq]
      _ = 2 ^ c * (2 * q) + ((2 ^ c - 1) + 1) := by rw [hpow]; ring
      _ = 2 ^ c * (2 * q) + 2 ^ c := by rw [Nat.sub_add_cancel hpos_c]
      _ = 2 ^ c * (2 * q + 1) := by ring
  constructor
  · intro j hj
    have hdvd : 2 ^ (j + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨k, hk⟩ := hdvd
    have hmul : n + 1 = 2 ^ j * (2 * (k * (2 * q + 1))) := by
      rw [hn1_eq, hk, Nat.pow_succ]; ring
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul, Nat.mul_div_right _ (Nat.two_pow_pos j)]
    simp [Nat.and_comm, Nat.and_one_is_mod]
  · intro j hj
    obtain ⟨r, rfl⟩ : ∃ r, j = (c + 1) + r := ⟨j - (c + 1), by omega⟩
    have hpow : 2 ^ (c + 1 + r) = 2 ^ (c + 1) * 2 ^ r := Nat.pow_add 2 (c + 1) r
    have hpos1 : 0 < 2 ^ (c + 1) := Nat.two_pow_pos (c + 1)
    have h1 : (n + 1) / 2 ^ (c + 1) = q := by
      have heq1 : n + 1 = 2 ^ c + 2 ^ (c + 1) * q := by
        calc n + 1 = 2 ^ c * (2 * q + 1) := hn1_eq
          _ = 2 ^ c + 2 ^ (c + 1) * q := by rw [Nat.pow_succ]; ring
      have hlt1 : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [heq1, Nat.add_mul_div_left _ _ hpos1, Nat.div_eq_of_lt hlt1, zero_add]
    have h2 : n / 2 ^ (c + 1) = q := rfl
    have hdiv : (n + 1) / 2 ^ (c + 1 + r) = n / 2 ^ (c + 1 + r) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1, h2]
    refine ⟨hdiv, ?_⟩
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]

theorem afterLane_frontier_other (l : LaneState9) (leaf : Digest24) (hRoom : l.appendIndex < 2 ^ 20)
    (j : ℕ) (hj : j < 20) (hne : j ≠ carryBit9 l.appendIndex) :
    let l' : LaneState9 := ⟨l.leaves ++ [leaf]⟩
    l'.frontier j =
      if j < carryBit9 l.appendIndex ∨ l.appendIndex.testBit j = false then emptyNode9 j else l.frontier j := by
  intro l'
  have hspec := carryBit9_spec l.appendIndex
  have hlen : l'.leaves.length = l.appendIndex + 1 := by simp [l', LaneState9.appendIndex]
  by_cases hcLt : carryBit9 l.appendIndex < 20
  · have ⟨hc0, hc1⟩ := hspec.2 hcLt
    have ⟨hlow, hhigh⟩ := succ_bits_from_carry l.appendIndex (carryBit9 l.appendIndex) hc0 hc1
    by_cases hlt : j < carryBit9 l.appendIndex
    · rw [ite_eq_left (Or.inl hlt)]
      unfold LaneState9.frontier
      rw [hlen, hlow j hlt]; simp
    · have hgt : carryBit9 l.appendIndex < j := by omega
      obtain ⟨hdiv, hbit⟩ := hhigh j hgt
      by_cases htb : l.appendIndex.testBit j = false
      · rw [ite_eq_left (Or.inr htb)]
        unfold LaneState9.frontier
        rw [hlen, hbit, htb]; simp
      · have htb1 : l.appendIndex.testBit j = true := Bool.eq_true_of_not_eq_false htb
        rw [ite_eq_right (by intro hor; rcases hor with h1 | h2; exact hlt h1; exact htb h2)]
        unfold LaneState9.frontier
        change (if l'.leaves.length.testBit j then _ else _) = (if l.appendIndex.testBit j then _ else _)
        rw [hlen, hbit, htb1, hdiv]
        simp only [↓reduceIte]
        have hpos : 1 ≤ l.appendIndex / 2 ^ j := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at htb1
          have hodd : (l.appendIndex / 2 ^ j) % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one (l.appendIndex / 2 ^ j) with h0 | h1
            · simp [h0] at htb1
            · exact h1
          generalize l.appendIndex / 2 ^ j = m at hodd ⊢
          omega
        have hle : ((l.appendIndex / 2 ^ j) - 1) * 2 ^ j + 2 ^ j ≤ l.leaves.length := by
          have hmul : ((l.appendIndex / 2 ^ j) - 1) * 2 ^ j + 2 ^ j = (l.appendIndex / 2 ^ j) * 2 ^ j := by
            calc _ = ((l.appendIndex / 2 ^ j) - 1 + 1) * 2 ^ j := by ring
              _ = (l.appendIndex / 2 ^ j) * 2 ^ j := by rw [Nat.sub_add_cancel hpos]
          rw [hmul, Nat.mul_comm]
          exact Nat.mul_div_le l.leaves.length (2 ^ j)
        exact subtreeAt_append_left l.leaves [leaf] j (((l.appendIndex / 2 ^ j) - 1) * 2 ^ j) hle
  · have hc20 : carryBit9 l.appendIndex = 20 := by omega
    have hall := carryBit9_eq_20_all_ones l.appendIndex hc20
    have hmod20 := mod_two_pow_of_all_ones l.appendIndex 20 hall 20 le_rfl
    rw [Nat.mod_eq_of_lt hRoom] at hmod20
    have hsucc : l'.leaves.length = 2 ^ 20 := by rw [hlen, hmod20]; decide
    rw [hc20, ite_eq_left (Or.inl hj)]
    unfold LaneState9.frontier
    rw [hsucc]
    have hbit0 : (2 ^ 20).testBit j = false := by
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ 20 := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨k, hk⟩ := hdvd
      have hmul : 2 ^ 20 = 2 ^ j * (2 * k) := by rw [hk, Nat.pow_succ]; ring
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hmul, Nat.mul_div_right _ (Nat.two_pow_pos j)]
      simp [Nat.and_comm, Nat.and_one_is_mod]
    rw [hbit0]; simp

/-! ## 3. Canonical `Wire.PublicPayment` Derived Directly from `ch : HonestPaymentChoice9` -/

namespace HonestPaymentChoice9

variable {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
  {dk : B32 → Digest24} {enc40 : Digest24 → B40}
  {cfg : PoolConfig9} {accountSeed : B32}
  {S : SystemState9 cfg} {currentSlot : ℕ}

/-- Algebraic `Payment.Public` derived directly from the honest wallet choice `ch`. -/
def toPaymentPublic (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    Payment.Public where
  transfer := match ch.kind with | .privateTransfer => true | .withdrawal => false
  asset := cfg.assetId
  fee := (ch.feeVal.val : M)
  amount := match ch.kind with | .privateTransfer => 0 | .withdrawal => (ch.outVal.val : M)
  anchor := ch.ckpt.globalRoot
  nullifier := ch.nullifier
  recipient := match ch.kind with | .privateTransfer => ch.recCm | .withdrawal => zeroDigest24
  change := ch.chgCm
  nextRoot := ch.afterLane.root
  appendIndex := ch.beforeLane.appendIndex
  frontier := ch.beforeLane.frontier
  after := ch.afterLane.frontier
  pool := arr32ToAddr ch.poolArr
  domain := arr32ToAddr ch.domainArr
  payout := arr32ToAddr ch.feePayoutAccount
  destination := arr32ToAddr ch.destAccount
  livePool := arr32ToAddr ch.poolArr
  liveDomain := arr32ToAddr ch.domainArr
  sequenceNumber := ch.beforeLane.appendIndex
  next := ch.beforeLane.appendIndex + 1
  current := ch.beforeLane.root

/-- Exact `Envelope` (`anchorSequence`, `delivery`, `expiry`) derived directly from `ch`. -/
def toEnvelope (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    Exchange.Strict.Run.Envelope where
  anchorSequence := ⟨ch.ckptSeq.val, by scalar_tac⟩
  delivery := arr32ToAddr ch.deliveryDigest
  expiry := ⟨ch.expirySlot.val, by scalar_tac⟩

theorem toPaymentPublic_valid (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    Payment.validPublic ch.toPaymentPublic := by
  have hFeeLt : ((ch.feeVal.val : M)).val < 2 ^ 30 := by
    have hlt : ch.feeVal.val < V2.Sound.p := lt_trans ch.feeVal.isLt (by decide)
    rw [ZMod.val_natCast_of_lt hlt]; exact ch.feeVal.isLt
  have hFeeZeroIff : ((ch.feeVal.val : M)) = 0 ↔ arr32ToAddr ch.feePayoutAccount = 0 := by
    rw [arr32ToAddr_eq_zero_iff]
    have hlt : ch.feeVal.val < V2.Sound.p := lt_trans ch.feeVal.isLt (by decide)
    have hm0 : ((ch.feeVal.val : M)) = 0 ↔ ch.feeVal.val = 0 := by
      constructor
      · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this
      · intro h; rw [h, Nat.cast_zero]
    rw [hm0]
    constructor
    · intro h0; exact partialEq_zeroArr32_true_eq (ch.hFeeZero h0)
    · intro hz; by_contra hne
      exact partialEq_zeroArr32_false_ne (ch.hFeePos (Nat.pos_of_ne_zero hne)) hz
  have hPayValid : Payment.paymentValid ch.toPaymentPublic := by
    refine ⟨?_, ?_, hFeeLt, hFeeZeroIff, ?_⟩
    · change arr32ToAddr ch.poolArr ≠ 0
      rw [ne_eq, arr32ToAddr_eq_zero_iff]; exact partialEq_zeroArr32_false_ne ch.hPoolNz
    · change arr32ToAddr ch.domainArr ≠ 0
      rw [ne_eq, arr32ToAddr_eq_zero_iff]; exact partialEq_zeroArr32_false_ne ch.hDomainNz
    · intro htr
      cases hk : ch.kind with
      | privateTransfer => simp [toPaymentPublic, hk] at htr
      | withdrawal =>
        have hlt : ch.outVal.val < V2.Sound.p := lt_trans ch.outVal.isLt (by decide)
        have hamt : ch.toPaymentPublic.amount = (ch.outVal.val : M) := by simp [toPaymentPublic, hk]
        refine ⟨?_, ?_, ?_⟩
        · rw [hamt, ZMod.val_natCast_of_lt hlt]; exact ch.hOutPos
        · rw [hamt, ZMod.val_natCast_of_lt hlt]; exact ch.outVal.isLt
        · change arr32ToAddr ch.destAccount ≠ 0
          rw [ne_eq, arr32ToAddr_eq_zero_iff]; exact partialEq_zeroArr32_false_ne (ch.hDestNz hk)
  have hTransValid : Payment.transitionValid ch.toPaymentPublic := by
    refine ⟨rfl, rfl, rfl, ch.hLaneRoom, rfl, fun j hj hne => ?_⟩
    have hcEq : carryBit9 ch.beforeLane.appendIndex = Payment.carry ch.toPaymentPublic.toStatement :=
      carryBit9_eq_paymentCarry ch.toPaymentPublic.toStatement
    have hfr := afterLane_frontier_other ch.beforeLane ch.outputPairLeaf ch.hLaneRoom j hj (by rwa [hcEq])
    have hfr' : ch.afterLane.frontier j =
        if j < carryBit9 ch.beforeLane.appendIndex ∨ ch.beforeLane.appendIndex.testBit j = false
        then emptyNode9 j else ch.beforeLane.frontier j := hfr
    have hgoal : ch.afterLane.frontier j =
        if j < Payment.carry ch.toPaymentPublic.toStatement ∨ ch.beforeLane.appendIndex.testBit j = false
        then Payment.emptyAt j else ch.beforeLane.frontier j := by
      rw [hfr', hcEq]
      by_cases hc : j < Payment.carry ch.toPaymentPublic.toStatement ∨ ch.beforeLane.appendIndex.testBit j = false
      · simp only [hc, ↓reduceIte]
        exact emptyNode9_eq_emptyAt j (by omega)
      · simp only [hc, ↓reduceIte]
    exact hgoal
  have hCanBefore : Payment.canonicalTree ch.toPaymentPublic.appendIndex
      ch.toPaymentPublic.current ch.toPaymentPublic.frontier := by
    refine ⟨le_of_lt ch.hLaneRoom, ?_, ?_⟩
    · intro h0
      change ch.beforeLane.root = Payment.emptyAt 20
      have hnil : ch.beforeLane.leaves = [] := List.eq_nil_of_length_eq_zero h0
      unfold LaneState9.root
      rw [hnil]
      have hsub : subtreeAt nodeCompress9 zeroDigest24 20 0 [] = emptyNode9 20 := by
        have haux : ∀ d, subtreeAt nodeCompress9 zeroDigest24 d 0 [] = emptyNode9 d := fun d => by
          cases d <;> rfl
        exact haux 20
      rw [hsub]
      exact emptyNode9_eq_emptyAt 20 le_rfl
    · intro j hj hbit
      have hbit' : ch.beforeLane.appendIndex.testBit j = false := hbit
      have hfr : ch.beforeLane.frontier j = emptyNode9 j := by
        unfold LaneState9.frontier
        change (if ch.beforeLane.appendIndex.testBit j then _ else emptyNode9 j) = _
        rw [hbit']; simp
      exact hfr.trans (emptyNode9_eq_emptyAt j (by omega))
  have hCanAfter : Payment.canonicalTree ch.toPaymentPublic.next
      ch.toPaymentPublic.nextRoot ch.toPaymentPublic.after := by
    refine ⟨by have h : ch.beforeLane.appendIndex < 2 ^ 20 := ch.hLaneRoom; change ch.beforeLane.appendIndex + 1 ≤ 2 ^ 20; omega,
      fun h0 => absurd h0 (Nat.succ_ne_zero _), ?_⟩
    intro j hj hbit
    have hbit' : (ch.beforeLane.appendIndex + 1).testBit j = false := hbit
    have hfr : ch.afterLane.frontier j = emptyNode9 j := by
      unfold LaneState9.frontier
      have hlen : ch.afterLane.leaves.length = ch.beforeLane.appendIndex + 1 := by
        simp [afterLane, LaneState9.appendIndex]
      rw [hlen, hbit']; simp
    exact hfr.trans (emptyNode9_eq_emptyAt j (by omega))
  exact ⟨hPayValid, hTransValid, hCanBefore, hCanAfter⟩

/-- Complete `Wire.PublicPayment` derived directly from `ch` (with `pinnedFingerprints`). -/
def toPublicPayment (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    Wire.PublicPayment where
  data := ch.toPaymentPublic
  valid := ch.toPaymentPublic_valid
  envelope := ch.toEnvelope
  fingerprints := pinnedFingerprints

/-- Verifier-typed `PairForestTerminalStatement24` derived directly from `ch`. -/
def toVerifierStatement (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24 :=
  V2.Complete.VPub.pubV ch.toPublicPayment

/-- Canonical public slices derived directly from `ch`. -/
def toVerifierSlices (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    AspisV2.aspis_r1_cost_probe.f5w24_verify.CanonicalPublicSlices :=
  V2.Complete.VPub.slicesV ch.toPublicPayment

/-- `ch.toVerifierStatement.payment` is literally `ch.toPaymentPublic24`. -/
theorem toVerifierStatement_payment_eq
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    ch.toVerifierStatement.payment = ch.toPaymentPublic24 := by
  have hSeq : Builder.sequence ch.toPublicPayment = ch.ckptSeq := by
    apply UScalar.eq_of_val_eq
    simp [Builder.sequence, Builder.from64, toPublicPayment, toEnvelope]
  have hExp : Builder.expiry ch.toPublicPayment = ch.expirySlot := by
    apply UScalar.eq_of_val_eq
    simp [Builder.expiry, Builder.from32, toPublicPayment, toEnvelope]
  have hFee : Builder.word (ch.feeVal.val : M) = U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) := by
    apply UScalar.eq_of_val_eq
    have hlt : ch.feeVal.val < V2.Sound.p := lt_trans ch.feeVal.isLt (by decide)
    simp [Builder.word, ZMod.val_natCast_of_lt hlt]
  have hOut : Builder.word (ch.outVal.val : M) = U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac) := by
    apply UScalar.eq_of_val_eq
    have hlt : ch.outVal.val < V2.Sound.p := lt_trans ch.outVal.isLt (by decide)
    simp [Builder.word, ZMod.val_natCast_of_lt hlt]
  unfold toVerifierStatement V2.Complete.VPub.pubV V2.Complete.VPub.variantV
    V2.Complete.VPub.transferV V2.Complete.VPub.withdrawV toPaymentPublic24
  cases hk : ch.kind
  · rw [hSeq, hExp]
    simp only [toPublicPayment, toPaymentPublic, toEnvelope, hk, ↓reduceIte,
      addr32_arr32ToAddr, digestToRust24_eq_row, mToRustM31_eq_word, hFee]
  · rw [hSeq, hExp]
    simp only [toPublicPayment, toPaymentPublic, toEnvelope, hk, Bool.false_eq_true, ↓reduceIte,
      addr32_arr32ToAddr, digestToRust24_eq_row, mToRustM31_eq_word, hFee, hOut]

/-! ## 4. R16 Client Witness-Builder Arguments (`toArgsNK`) & Merkle Walk Equivalence -/

theorem inNote_leafIdx_lt9
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    ch.inNote.leafIdx < 2 ^ 20 := by
  have hInv := reachable9_invariants H dk enc40 cfg accountSeed hReach
  have h1 := (hInv.noteInLane ⟨ch.owned.noteIdx, ch.hNoteIdx⟩).2.1
  have h2 := hInv.laneBound ch.inNote.lane
  change ch.inNote.leafIdx < (S.pool.lanes ch.inNote.lane).appendIndex at h1
  omega

/-- Concrete `AspisV2ClientPin8...PairInputNoteWitness24` (`InputNK`) built from `ch`. -/
def toInputNK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    V2.ClientProof.NK.InputNK where
  auth_secret := Builder.row ch.toSpendWitness.sk
  nullifier_key := Builder.row ch.toSpendWitness.nk
  value := U32.ofNat ch.inNote.value.val (by have := ch.inNote.value.isLt; scalar_tac)
  salt := Builder.row ch.inNote.salt
  pair_leaf :=
    { first_commitment := Builder.row (if ch.inNote.slot then ch.inNote.siblingCm else ch.inNote.commitment)
      second_occupied := if ch.inNote.secondOccupied then 1#u32 else 0#u32
      second_commitment := Builder.row (if ch.inNote.slot then ch.inNote.commitment else ch.inNote.siblingCm)
      second_occupancy_inverse := 0#u32 }
  selected_second := ch.inNote.slot
  membership_siblings := Array.make 20#usize (List.ofFn fun j : Fin 20 =>
    Builder.row (subtreePath9 (ch.ckpt.laneLeaves ch.inNote.lane) 20 ch.inNote.leafIdx j).2)
  membership_index := U32.ofNat ch.inNote.leafIdx (by have := ch.inNote_leafIdx_lt9 hReach; scalar_tac)
  input_lane := U8.ofNat ch.inNote.lane.val (by have := ch.inNote.lane.isLt; scalar_tac)
  super_root_siblings := Array.make 3#usize (List.ofFn fun j : Fin 3 =>
    Builder.row (superTreePath9 ch.ckpt.laneRoot ch.inNote.lane j).2)

/-- Exact `V2.ClientProof.NK.ArgsNK` passed to the translated R16 client witness builder
`AspisV2ClientPin8.f5w24_prover.client_wallet.transfer` / `.withdrawal`. -/
def toArgsNK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    V2.ClientProof.NK.ArgsNK :=
  let x := unstatement (Builder.pub ch.toPublicPayment)
  let inp := ch.toInputNK hReach
  let chgOut : OutputNoteWitness24 :=
    ⟨Builder.row ch.chgOwner, U32.ofNat ch.chgVal.val (by have := ch.chgVal.isLt; scalar_tac)⟩
  match hp : x.payment with
  | .PrivateTransfer p =>
    let recOut : OutputNoteWitness24 :=
      ⟨Builder.row ch.recOwner, U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac)⟩
    .send p inp recOut chgOut x.transition.live_snapshot x.transition.output_lane x.transition.checkpoint_sequence
  | .Withdrawal p =>
    .withdraw p inp chgOut x.transition.live_snapshot x.transition.output_lane x.transition.checkpoint_sequence

theorem fieldsNK_toArgsNK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    fieldsNK (ch.toArgsNK hReach) = inputs ch.toPublicPayment := by
  dsimp only [toArgsNK, inputs]
  split <;> simp [fieldsNK, *]

end HonestPaymentChoice9

/-! ## 5. Walk & Append-Tree Bridges for `OpeningNK` and `correctTree` -/

private theorem localBit_eq_testBit (idx : U32) (i : Usize) (hi : i.val < 20) :
    (localBit idx i = 0#u32) ↔ idx.val.testBit i.val = false := by
  have hcast : (UScalar.cast .U32 i).val = i.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change i.val < 2 ^ 32; omega)]
  have hshr : (U32.wrapping_shr idx (UScalar.cast .U32 i)).val = idx.val / 2 ^ i.val := by
    change (idx.bv >>> ((UScalar.cast .U32 i).val % UScalarTy.U32.numBits)).toNat = idx.bv.toNat / 2 ^ i.val
    rw [hcast, show UScalarTy.U32.numBits = 32 from rfl, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hval : (localBit idx i).val = (idx.val / 2 ^ i.val) % 2 := by
    unfold localBit
    change ((U32.wrapping_shr idx (UScalar.cast .U32 i)).bv &&& 1#32).toNat = _
    rw [BitVec.toNat_and]
    change (U32.wrapping_shr idx (UScalar.cast .U32 i)).val &&& 1 = _
    rw [hshr, Nat.and_one_is_mod]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  constructor
  · intro h0
    have hv : (localBit idx i).val = 0 := congrArg UScalar.val h0
    rw [hval] at hv; simp [hv]
  · intro hf
    apply UScalar.eq_of_val_eq
    rw [hval]
    rcases Nat.mod_two_eq_zero_or_one (idx.val / 2 ^ i.val) with h0 | h1
    · exact h0
    · simp [h1] at hf

private theorem upperBit_eq_testBit (lane : U8) (i : Usize) (hi : i.val < 3) :
    (upperBit lane i = 0#u32) ↔ lane.val.testBit i.val = false := by
  have hcast32 : (UScalar.cast .U32 i).val = i.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change i.val < 2 ^ 32; omega)]
  have hshr : (U8.wrapping_shr lane (UScalar.cast .U32 i)).val = lane.val / 2 ^ i.val := by
    change (lane.bv >>> ((UScalar.cast .U32 i).val % UScalarTy.U8.numBits)).toNat = lane.bv.toNat / 2 ^ i.val
    rw [hcast32, show UScalarTy.U8.numBits = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hval : (upperBit lane i).val = (lane.val / 2 ^ i.val) % 2 := by
    unfold upperBit
    change (UScalar.cast .U32 (U8.wrapping_shr lane (UScalar.cast .U32 i) &&& 1#u8)).val = _
    have hlt32 : (U8.wrapping_shr lane (UScalar.cast .U32 i) &&& 1#u8).val < 2 ^ 32 := by
      have h8 := (U8.wrapping_shr lane (UScalar.cast .U32 i) &&& 1#u8).hBounds
      change (U8.wrapping_shr lane (UScalar.cast .U32 i) &&& 1#u8).val < 2 ^ 8 at h8
      omega
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ hlt32]
    change ((U8.wrapping_shr lane (UScalar.cast .U32 i)).bv &&& 1#8).toNat = _
    rw [BitVec.toNat_and]
    change (U8.wrapping_shr lane (UScalar.cast .U32 i)).val &&& 1 = _
    rw [hshr, Nat.and_one_is_mod]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  constructor
  · intro h0
    have hv : (upperBit lane i).val = 0 := congrArg UScalar.val h0
    rw [hval] at hv; simp [hv]
  · intro hf
    apply UScalar.eq_of_val_eq
    rw [hval]
    rcases Nat.mod_two_eq_zero_or_one (lane.val / 2 ^ i.val) with h0 | h1
    · exact h0
    · simp [h1] at hf

private theorem low_eq_testBit (idx : U64) (i : Usize) (hi : i.val < 20) :
    (V2.ClientProof.Construction.low idx i = 0#u64) ↔ idx.val.testBit i.val = false := by
  have hcast : (UScalar.cast .U32 i).val = i.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change i.val < 2 ^ 32; omega)]
  have hshr : (U64.wrapping_shr idx (UScalar.cast .U32 i)).val = idx.val / 2 ^ i.val := by
    change (idx.bv >>> ((UScalar.cast .U32 i).val % UScalarTy.U64.numBits)).toNat = idx.bv.toNat / 2 ^ i.val
    rw [hcast, show UScalarTy.U64.numBits = 64 from rfl, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hval : (V2.ClientProof.Construction.low idx i).val = (idx.val / 2 ^ i.val) % 2 := by
    unfold V2.ClientProof.Construction.low
    change ((U64.wrapping_shr idx (UScalar.cast .U32 i)).bv &&& 1#64).toNat = _
    rw [BitVec.toNat_and]
    change (U64.wrapping_shr idx (UScalar.cast .U32 i)).val &&& 1 = _
    rw [hshr, Nat.and_one_is_mod]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  constructor
  · intro h0
    have hv : (V2.ClientProof.Construction.low idx i).val = 0 := congrArg UScalar.val h0
    rw [hval] at hv; simp [hv]
  · intro hf
    apply UScalar.eq_of_val_eq
    rw [hval]
    rcases Nat.mod_two_eq_zero_or_one (idx.val / 2 ^ i.val) with h0 | h1
    · exact h0
    · simp [h1] at hf

private theorem merklePathFold_cons (cur : Digest24) (n : ℕ) (p : Fin (n + 1) → Bool × Digest24) :
    merklePathFold nodeCompress9 cur (n + 1) p =
      merklePathFold nodeCompress9
        (merkleStep nodeCompress9 cur (p ⟨0, Nat.zero_lt_succ n⟩).1 (p ⟨0, Nat.zero_lt_succ n⟩).2)
        n (fun j : Fin n => p ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  have h := merklePathFold_append cur 1 n
    (fun _ : Fin 1 => p ⟨0, Nat.zero_lt_succ n⟩)
    (fun j : Fin n => p ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
  have hfun : (fun i : Fin (1 + n) =>
      if hi : i.val < 1 then p ⟨0, Nat.zero_lt_succ n⟩
      else p ⟨(i.val - 1) + 1, by omega⟩) =
      (fun i : Fin (1 + n) => p ⟨i.val, by omega⟩) := by
    funext i
    by_cases hi : i.val < 1
    · have h0 : i.val = 0 := by omega
      simp [h0]
    · have hsub : i.val - 1 + 1 = i.val := by omega
      simp [hi, hsub]
  rw [hfun] at h
  have h1 : merklePathFold nodeCompress9 cur 1 (fun _ : Fin 1 => p ⟨0, Nat.zero_lt_succ n⟩) =
      merkleStep nodeCompress9 cur (p ⟨0, Nat.zero_lt_succ n⟩).1 (p ⟨0, Nat.zero_lt_succ n⟩).2 := rfl
  rw [h1] at h
  have hcast : ∀ (m : ℕ) (hm : 1 + n = m) (q : Fin m → Bool × Digest24),
      merklePathFold nodeCompress9 cur (1 + n) (fun i => q ⟨i.val, by omega⟩) =
      merklePathFold nodeCompress9 cur m q := by
    intro m hm q; subst hm; rfl
  rw [← hcast (n + 1) (Nat.add_comm 1 n) p]
  exact h

private theorem walk_eq_merklePathFold (d : ℕ) (hd : d ≤ 20) (sibs : List Words) (bit : Usize → U32)
    (path : Fin d → Bool × Digest24)
    (hsib : ∀ k : Fin d, Path.get sibs k.val = Builder.row (path k).2)
    (hbit : ∀ i : Usize, (hi : i.val < d) → (bit i = 0#u32) ↔ (path ⟨i.val, hi⟩).1 = false) :
    ∀ (n : ℕ) (i : Usize) (cur : Digest24) (hrem : i.val + n = d),
      V2.ClientProof.Construction.walk sibs bit n i (Builder.row cur) =
        Builder.row (merklePathFold nodeCompress9 cur n
          (fun j : Fin n => path ⟨i.val + j.val, by omega⟩)) := by
  intro n
  induction n with
  | zero =>
    intro i cur _; rfl
  | succ n ih =>
    intro i cur hrem
    have hiLt : i.val < d := by omega
    have hstep : branchAt (Builder.row cur) (Path.get sibs i.val) (bit i) =
        Builder.row (merkleStep nodeCompress9 cur (path ⟨i.val, hiLt⟩).1 (path ⟨i.val, hiLt⟩).2) := by
      rw [hsib ⟨i.val, hiLt⟩]
      unfold branchAt orient merkleStep
      by_cases hb : bit i = 0#u32
      · have hpf : (path ⟨i.val, hiLt⟩).1 = false := (hbit i hiLt).mp hb
        rw [ite_eq_left hb, hpf]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact parent_row_eq cur (path ⟨i.val, hiLt⟩).2
      · have hpt : (path ⟨i.val, hiLt⟩).1 = true :=
          Bool.eq_true_of_not_eq_false (fun hf => hb ((hbit i hiLt).mpr hf))
        rw [ite_eq_right hb, hpt]; simp only [↓reduceIte]
        exact parent_row_eq (path ⟨i.val, hiLt⟩).2 cur
    have hinc : (V2.ClientProof.Interval.inc i).val = i.val + 1 :=
      V2.ClientProof.Interval.number i 20#usize (by change i.val < 20; omega)
    unfold V2.ClientProof.Construction.walk
    have h1 : V2.ClientProof.Construction.walk sibs bit n (V2.ClientProof.Interval.inc i)
        (branchAt (Builder.row cur) (Path.get sibs i.val) (bit i)) =
        V2.ClientProof.Construction.walk sibs bit n (V2.ClientProof.Interval.inc i)
          (Builder.row (merkleStep nodeCompress9 cur (path ⟨i.val, hiLt⟩).1 (path ⟨i.val, hiLt⟩).2)) :=
      congrArg (V2.ClientProof.Construction.walk sibs bit n (V2.ClientProof.Interval.inc i)) hstep
    have h2 := ih (V2.ClientProof.Interval.inc i)
      (merkleStep nodeCompress9 cur (path ⟨i.val, hiLt⟩).1 (path ⟨i.val, hiLt⟩).2)
      (by rw [hinc]; omega)
    have h3 : merklePathFold nodeCompress9
          (merkleStep nodeCompress9 cur (path ⟨i.val, hiLt⟩).1 (path ⟨i.val, hiLt⟩).2) n
          (fun j : Fin n => path ⟨(V2.ClientProof.Interval.inc i).val + j.val, by omega⟩) =
        merklePathFold nodeCompress9 cur (n + 1)
          (fun j : Fin (n + 1) => path ⟨i.val + j.val, by omega⟩) := by
      rw [merklePathFold_cons]
      congr 1
      funext j
      have hidx : (V2.ClientProof.Interval.inc i).val + j.val = i.val + (j.val + 1) := by
        rw [hinc]; omega
      exact congrArg path (Fin.ext hidx)
    exact h1.trans (h2.trans (congrArg Builder.row h3))

private theorem superTreePath9_fst_eq_testBit (r : Fin 8 → Digest24) (l : Fin 8) (k : Fin 3) :
    (superTreePath9 r l k).1 = l.val.testBit k.val := by
  fin_cases l <;> fin_cases k <;> rfl

private theorem forestClean_row (d : Digest24) :
    V2.ClientProof.Forest.clean (Builder.row d) := by
  intro k hk x hx
  have hlen : (Builder.row d).val.length = 10 := by simpa using (Builder.row d).property
  rw [List.getElem?_eq_getElem (by omega)] at hx
  have hxEq : x = (Builder.row d).val[k]'(by omega) := Option.some.inj hx.symm
  rw [hxEq]
  exact digestCanonical_row d ⟨k, hk⟩

private theorem array_ofFn_members {n : Usize} (f : Fin n.val → Digest24) :
    members (Array.make n (List.ofFn fun j => Builder.row (f j))) := by
  intro d hd
  simp only [Array.make, Array.from_val, List.mem_ofFn] at hd
  obtain ⟨j, rfl⟩ := hd
  exact digestCanonical_row (f j)

private theorem front_members (f : ℕ → Digest24) :
    members (Builder.front f) := by
  intro d hd
  simp only [Builder.front, Builder.valArr, List.mem_ofFn] at hd
  obtain ⟨j, rfl⟩ := hd
  exact digestCanonical_row (f j.val)

private theorem path_get_front (f : ℕ → Digest24) (k : ℕ) (hk : k < 20) :
    Path.get (Builder.front f).val k = Builder.row (f k) := by
  have hk' : k < (20#usize).val := hk
  unfold Path.get Builder.front
  rw [Builder.valArr, List.getElem?_ofFn, dite_eq_left hk', Option.getD_some]

private theorem array_update_val_set {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α)
    (hi : i.val < N.val) {y : Array α N} (hupd : Array.update a i x = .ok y) :
    y.val = a.val.set i.val x := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  have hget : a[i]? = some (a.val[i.val]'hlen) := by
    change a.val[i.val]? = _; exact List.getElem?_eq_getElem hlen
  unfold Array.update at hupd
  rw [hget] at hupd
  have hy := Result.ok_injective hupd
  rw [← hy]
  exact Array.from_val _ _

private theorem path_get_set_self (a : Front) (i : Usize) (x : Words) (hi : i.val < 20)
    {y : Front} (hy : y.val = a.val.set i.val x) :
    Path.get y.val i.val = x := by
  have hya : i.val < y.val.length := by rw [y.property]; exact hi
  rw [Path.get, List.getElem?_eq_getElem hya, Option.getD_some]
  simp only [hy, List.getElem_set_self]

private theorem path_get_set_ne (a : Front) (i : Usize) (x : Words) {y : Front}
    (hy : y.val = a.val.set i.val x) (k : Fin 20) (hne : k.val ≠ i.val) :
    Path.get y.val k.val = Path.get a.val k.val := by
  have hya : k.val < y.val.length := by rw [y.property]; exact k.isLt
  have haa : k.val < a.val.length := by rw [a.property]; exact k.isLt
  rw [Path.get, List.getElem?_eq_getElem hya, Option.getD_some,
    Path.get, List.getElem?_eq_getElem haa, Option.getD_some]
  simp only [hy, List.getElem_set_ne (Ne.symm hne)]

private theorem append_one_loop_spec (l : LaneState9) (leaf : Digest24) (hRoom : l.appendIndex < 2 ^ 20) :
    let sFront := Builder.front l.frontier
    let sIdx : U64 := UScalar.ofNatCore l.appendIndex (lt_trans hRoom (by decide))
    let l' : LaneState9 := ⟨l.leaves ++ [leaf]⟩
    let c := carryBit9 l.appendIndex
    ∀ (n : ℕ) (i : Usize) (a : Front),
      i.val + n = 20 →
      (∀ k : Fin 20, k.val < i.val → Path.get a.val k.val = Builder.row (l'.frontier k.val)) →
      (∀ k : Fin 20, i.val ≤ k.val → Path.get a.val k.val = Builder.row (l.frontier k.val)) →
      ∃ f : Front,
        IncrementalMerkleTree24.append_one_loop sFront sIdx a
          (Builder.row (appendFoldStep9 l.appendIndex l.frontier leaf i.val))
          (decide (c < i.val)) i =
            .ok (f, Builder.row (appendFoldStep9 l.appendIndex l.frontier leaf 20)) ∧
        ∀ k : Fin 20, Path.get f.val k.val = Builder.row (l'.frontier k.val) := by
  intro sFront sIdx l' c
  have hspec := carryBit9_spec l.appendIndex
  have hcAllLt : ∀ j < c, l.appendIndex.testBit j = true := by
    intro j hj
    by_cases hcLt : c < 20
    · exact (hspec.2 hcLt).2 j hj
    · have hc20 : c = 20 := by omega
      exact carryBit9_eq_20_all_ones l.appendIndex hc20 j (by omega)
  intro n
  induction n with
  | zero =>
    intro i a hrem hlt _
    have hi20 : i = 20#usize := UScalar.val_eq_imp _ _ (by change i.val = 20; omega)
    subst hi20
    refine ⟨a, ?_, fun k => hlt k k.isLt⟩
    unfold IncrementalMerkleTree24.append_one_loop
    rw [loop.eq_1]
    simp only [IncrementalMerkleTree24.append_one_loop.body, TREE_DEPTH_24,
      lt_self_iff_false, ite_false, bind_ok]
    rfl
  | succ n ih =>
    intro i a hrem hlt hge
    have hiLt : i.val < 20 := by omega
    have yes : i < TREE_DEPTH_24 := by unfold TREE_DEPTH_24; exact hiLt
    have hinc : (V2.ClientProof.Interval.inc i).val = i.val + 1 :=
      V2.ClientProof.Interval.number i 20#usize hiLt
    have hread : Array.index_usize sFront i = .ok (Builder.row (l.frontier i.val)) := by
      have ⟨hr, _⟩ := readSibling sFront i (front_members l.frontier) hiLt
      rwa [path_get_front l.frontier i.val hiLt] at hr
    have hempty := Path.readEmpty i (by omega)
    have hatLevel : ∀ x y : Words, merkle_node_compress_24 x y = .ok (Path.parent x y) :=
      fun x y => (node x y).choose_spec.1
    have hbitIff : (V2.ClientProof.Construction.low sIdx i = 0#u64) ↔ l.appendIndex.testBit i.val = false := by
      simpa [sIdx] using low_eq_testBit sIdx i hiLt
    by_cases hbit : V2.ClientProof.Construction.low sIdx i = 0#u64
    · have htbF : l.appendIndex.testBit i.val = false := hbitIff.mp hbit
      have hgeC : c ≤ i.val := by
        by_contra hltC
        have htbT := hcAllLt i.val (by omega)
        rw [htbT] at htbF; exact Bool.noConfusion htbF
      have hnextCur : Path.parent (Builder.row (appendFoldStep9 l.appendIndex l.frontier leaf i.val))
          (Path.empty i.val) =
          Builder.row (appendFoldStep9 l.appendIndex l.frontier leaf (V2.ClientProof.Interval.inc i).val) := by
        rw [hinc, ← row_emptyNode9_eq_pathEmpty i.val (by omega), parent_row_eq]
        apply congrArg Builder.row
        conv_rhs => unfold appendFoldStep9
        simp [htbF]
        rfl
      obtain ⟨y, hupd⟩ := updateFront a i (Builder.row (appendFoldStep9 l.appendIndex l.frontier leaf i.val)) hiLt
      have hyVal := array_update_val_set a i _ hiLt hupd
      by_cases heqC : i.val = c
      · have hcLt20 : c < 20 := by omega
        have ⟨hc0, hc1⟩ := hspec.2 hcLt20
        have hplF : decide (c < i.val) = false := decide_eq_false (by omega)
        have hplNext : decide (c < (V2.ClientProof.Interval.inc i).val) = true :=
          decide_eq_true (by rw [hinc]; omega)
        have hylt : ∀ k : Fin 20, k.val < (V2.ClientProof.Interval.inc i).val →
            Path.get y.val k.val = Builder.row (l'.frontier k.val) := by
          intro k hk
          rw [hinc] at hk
          by_cases hki : k.val = i.val
          · rw [hki, path_get_set_self a i _ hiLt hyVal, heqC]
            exact congrArg Builder.row (appendFoldStep9_carry l leaf c hc0 hc1)
          · rw [path_get_set_ne a i _ hyVal k hki]
            exact hlt k (by omega)
        have hyge : ∀ k : Fin 20, (V2.ClientProof.Interval.inc i).val ≤ k.val →
            Path.get y.val k.val = Builder.row (l.frontier k.val) := by
          intro k hk
          rw [hinc] at hk
          rw [path_get_set_ne a i _ hyVal k (by omega)]
          exact hge k (by omega)
        obtain ⟨f, happ, hf⟩ := ih (V2.ClientProof.Interval.inc i) y (by rw [hinc]; omega) hylt hyge
        refine ⟨f, ?_, hf⟩
        unfold IncrementalMerkleTree24.append_one_loop
        rw [loop.eq_1]
        rw [hplF]
        simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def sFront sIdx a _ false i,
          yes, ite_true, lift, bind_ok, ← V2.ClientProof.Construction.low.eq_def, hbit, Bool.false_eq_true, ite_false,
          hupd, hempty, hatLevel, uncurry, hnextCur]
        rw [← hplNext]
        exact happ
      · have hgtC : c < i.val := by omega
        have hplT : decide (c < i.val) = true := decide_eq_true hgtC
        have hplNext : decide (c < (V2.ClientProof.Interval.inc i).val) = true :=
          decide_eq_true (by rw [hinc]; omega)
        have halt : ∀ k : Fin 20, k.val < (V2.ClientProof.Interval.inc i).val →
            Path.get a.val k.val = Builder.row (l'.frontier k.val) := by
          intro k hk
          rw [hinc] at hk
          by_cases hki : k.val = i.val
          · rw [hge k (by omega)]
            have hfr := afterLane_frontier_other l leaf hRoom k.val k.isLt (by omega)
            rw [hfr, ite_eq_left (Or.inr (by rwa [hki]))]
            congr 1
            unfold LaneState9.frontier
            change (if l.appendIndex.testBit k.val then _ else emptyNode9 k.val) = emptyNode9 k.val
            rw [hki, htbF]; simp
          · exact hlt k (by omega)
        have hage : ∀ k : Fin 20, (V2.ClientProof.Interval.inc i).val ≤ k.val →
            Path.get a.val k.val = Builder.row (l.frontier k.val) := by
          intro k hk; rw [hinc] at hk; exact hge k (by omega)
        obtain ⟨f, happ, hf⟩ := ih (V2.ClientProof.Interval.inc i) a (by rw [hinc]; omega) halt hage
        refine ⟨f, ?_, hf⟩
        unfold IncrementalMerkleTree24.append_one_loop
        rw [loop.eq_1]
        rw [hplT]
        simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def sFront sIdx a _ true i,
          yes, ite_true, lift, bind_ok, ← V2.ClientProof.Construction.low.eq_def, hbit, Bool.false_eq_true, ite_false,
          hempty, hatLevel, uncurry, hnextCur]
        rw [← hplNext]
        exact happ
    · have htbT : l.appendIndex.testBit i.val = true :=
        Bool.eq_true_of_not_eq_false (fun hf => hbit (hbitIff.mpr hf))
      have hneC : i.val ≠ c := by
        intro he
        have hcLt20 : c < 20 := by omega
        have hc0 := (hspec.2 hcLt20).1
        rw [he, hc0] at htbT; exact Bool.noConfusion htbT
      have hnextCur : Path.parent (Builder.row (l.frontier i.val))
          (Builder.row (appendFoldStep9 l.appendIndex l.frontier leaf i.val)) =
          Builder.row (appendFoldStep9 l.appendIndex l.frontier leaf (V2.ClientProof.Interval.inc i).val) := by
        rw [hinc, parent_row_eq]
        apply congrArg Builder.row
        conv_rhs => unfold appendFoldStep9
        simp [htbT]
        rfl
      by_cases hltC : i.val < c
      · have hplF : decide (c < i.val) = false := decide_eq_false (by omega)
        have hplNext : decide (c < (V2.ClientProof.Interval.inc i).val) = false :=
          decide_eq_false (by rw [hinc]; omega)
        obtain ⟨y, hupd⟩ := updateFront a i (Path.empty i.val) hiLt
        have hyVal := array_update_val_set a i _ hiLt hupd
        have hylt : ∀ k : Fin 20, k.val < (V2.ClientProof.Interval.inc i).val →
            Path.get y.val k.val = Builder.row (l'.frontier k.val) := by
          intro k hk
          rw [hinc] at hk
          by_cases hki : k.val = i.val
          · rw [hki, path_get_set_self a i _ hiLt hyVal, ← row_emptyNode9_eq_pathEmpty i.val (by omega)]
            have hfr := afterLane_frontier_other l leaf hRoom i.val hiLt hneC
            rw [hfr, ite_eq_left (Or.inl hltC)]
          · rw [path_get_set_ne a i _ hyVal k hki]
            exact hlt k (by omega)
        have hyge : ∀ k : Fin 20, (V2.ClientProof.Interval.inc i).val ≤ k.val →
            Path.get y.val k.val = Builder.row (l.frontier k.val) := by
          intro k hk
          rw [hinc] at hk
          rw [path_get_set_ne a i _ hyVal k (by omega)]
          exact hge k (by omega)
        obtain ⟨f, happ, hf⟩ := ih (V2.ClientProof.Interval.inc i) y (by rw [hinc]; omega) hylt hyge
        refine ⟨f, ?_, hf⟩
        unfold IncrementalMerkleTree24.append_one_loop
        rw [loop.eq_1]
        rw [hplF]
        simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def sFront sIdx a _ false i,
          yes, ite_true, lift, bind_ok, ← V2.ClientProof.Construction.low.eq_def, hbit, Bool.false_eq_true, ite_false,
          hempty, hupd, hread, hatLevel, uncurry, hnextCur]
        rw [← hplNext]
        exact happ
      · have hgtC : c < i.val := by omega
        have hplT : decide (c < i.val) = true := decide_eq_true hgtC
        have hplNext : decide (c < (V2.ClientProof.Interval.inc i).val) = true :=
          decide_eq_true (by rw [hinc]; omega)
        have halt : ∀ k : Fin 20, k.val < (V2.ClientProof.Interval.inc i).val →
            Path.get a.val k.val = Builder.row (l'.frontier k.val) := by
          intro k hk
          rw [hinc] at hk
          by_cases hki : k.val = i.val
          · rw [hge k (by omega)]
            have hfr := afterLane_frontier_other l leaf hRoom k.val k.isLt (by omega)
            rw [hfr, ite_eq_right (by intro hor; rcases hor with h1 | h2; omega; rw [hki, htbT] at h2; exact Bool.noConfusion h2)]
          · exact hlt k (by omega)
        have hage : ∀ k : Fin 20, (V2.ClientProof.Interval.inc i).val ≤ k.val →
            Path.get a.val k.val = Builder.row (l.frontier k.val) := by
          intro k hk; rw [hinc] at hk; exact hge k (by omega)
        obtain ⟨f, happ, hf⟩ := ih (V2.ClientProof.Interval.inc i) a (by rw [hinc]; omega) halt hage
        refine ⟨f, ?_, hf⟩
        unfold IncrementalMerkleTree24.append_one_loop
        rw [loop.eq_1]
        rw [hplT]
        simp only [IncrementalMerkleTree24.append_one_loop.body.eq_def sFront sIdx a _ true i,
          yes, ite_true, lift, bind_ok, ← V2.ClientProof.Construction.low.eq_def, hbit, Bool.false_eq_true, ite_false,
          hread, hatLevel, uncurry, hnextCur]
        rw [← hplNext]
        exact happ

/-! ## 6. `ValidInputNK`, `correctTree`, and `Inputs8NK` Derived Directly from `ch` -/

namespace HonestPaymentChoice9

variable {H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32}
  {dk : B32 → Digest24} {enc40 : Digest24 → B40}
  {cfg : PoolConfig9} {accountSeed : B32}
  {S : SystemState9 cfg} {currentSlot : ℕ}

theorem openingNK_toInputNK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    OpeningNK (ch.toInputNK hReach) (Builder.word cfg.assetId)
      (Builder.row ch.ckpt.globalRoot) (Builder.row ch.nullifier) := by
  have hInv := reachable9_invariants H dk enc40 cfg accountSeed hReach
  have hBundle := choice_spend_relation_valid9 hReach hNoColl ch
  have hAsset : ch.inNote.asset = cfg.assetId := (hInv.noteInLane ⟨ch.owned.noteIdx, ch.hNoteIdx⟩).1
  have hSlotOcc : ch.inNote.slot = true → ch.inNote.secondOccupied = true :=
    (hInv.noteInLane ⟨ch.owned.noteIdx, ch.hNoteIdx⟩).2.2.2
  have hLeafIdxLt : ch.inNote.leafIdx < 2 ^ 20 := ch.inNote_leafIdx_lt9 hReach
  have hPref := hInv.ckptsPrefix ch.ckpt ch.hCkptMem ch.inNote.lane
  have hLeafEq : (S.pool.lanes ch.inNote.lane).leaves.getD ch.inNote.leafIdx zeroDigest24 = ch.inNote.pairLeaf :=
    (hInv.noteInLane ⟨ch.owned.noteIdx, ch.hNoteIdx⟩).2.2.1
  obtain ⟨rest, hRest⟩ := hPref
  have hGetLeaf : (ch.ckpt.laneLeaves ch.inNote.lane).getD ch.inNote.leafIdx zeroDigest24 =
      ch.inNote.pairLeaf := by
    have hInCkpt' : ch.inNote.leafIdx < (ch.ckpt.laneLeaves ch.inNote.lane).length := ch.hInCkpt
    calc (ch.ckpt.laneLeaves ch.inNote.lane).getD ch.inNote.leafIdx zeroDigest24
        = (ch.ckpt.laneLeaves ch.inNote.lane ++ rest).getD ch.inNote.leafIdx zeroDigest24 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hInCkpt']
      _ = (S.pool.lanes ch.inNote.lane).leaves.getD ch.inNote.leafIdx zeroDigest24 := by
          rw [hRest]
      _ = ch.inNote.pairLeaf := hLeafEq
  refine
    { auth := digestCanonical_row _
      key := digestCanonical_row _
      salt := digestCanonical_row _
      first := digestCanonical_row _
      second := digestCanonical_row _
      bit := by dsimp [toInputNK]; cases ch.inNote.secondOccupied <;> simp
      occupied := fun hsel => by
        dsimp [toInputNK] at hsel ⊢
        rw [hSlotOcc hsel]; rfl
      commitment := fun ak o cak hak co ho => by
        have hakEq : ak = Builder.row ch.toSpendWitness.ak := by
          apply sameWords cak (digestCanonical_row _)
          rw [hak, digest24_row9, hBundle.authKey]
          exact authDigest9_eq_sponge ch.toSpendWitness.sk
        have hoEq : o = Builder.row ch.toSpendWitness.owner := by
          apply sameWords co (digestCanonical_row _)
          rw [ho, hakEq, digest24_row9, hBundle.splitOwner]
          exact splitOwner9_eq_ownerInitNK ch.toSpendWitness.ak ch.toSpendWitness.nk
        have hChosen : chosenNK (ch.toInputNK hReach) = Builder.row ch.inNote.commitment := by
          unfold chosenNK toInputNK
          cases ch.inNote.slot <;> rfl
        rw [hoEq, hChosen, digest24_row9]
        have hnc := noteCommit9_eq_note ch.toSpendWitness.owner ch.inNote.salt
          ch.inNote.value.val ch.inNote.value.isLt cfg.assetId
        have hvalEq : (ch.toInputNK hReach).value = U32.ofNat ch.inNote.value.val (by scalar_tac) := by
          apply UScalar.eq_of_val_eq; simp [toInputNK]
        have h1 : V2.ClientProof.Construction.note (Builder.row ch.toSpendWitness.owner)
            (Builder.row ch.inNote.salt) (ch.toInputNK hReach).value (Builder.word cfg.assetId) =
            noteCommit9 ch.toSpendWitness.owner ch.inNote.value.val cfg.assetId ch.inNote.salt :=
          (congrArg (fun v => V2.ClientProof.Construction.note (Builder.row ch.toSpendWitness.owner)
            (Builder.row ch.inNote.salt) v (Builder.word cfg.assetId)) hvalEq).trans hnc
        refine h1.trans ?_
        change noteCommit9 ch.inNote.owner ch.inNote.value.val cfg.assetId ch.inNote.salt = ch.inNote.commitment
        rw [← hAsset]
        rfl
      siblings := array_ofFn_members _
      upper := array_ofFn_members _
      membership := by
        unfold rootNK
        have hLeaf : Path.leaf (ch.toInputNK hReach).pair_leaf = Builder.row ch.inNote.pairLeaf := by
          have hpair : ch.inNote.pairLeaf =
              pairHash9 ch.inNote.secondOccupied
                (if ch.inNote.slot then ch.inNote.siblingCm else ch.inNote.commitment)
                (if ch.inNote.slot then ch.inNote.commitment else ch.inNote.siblingCm) := by
            unfold CreatedNote9.pairLeaf
            cases ch.inNote.slot <;> rfl
          rw [hpair]
          exact leaf_row_eq
            (if ch.inNote.slot then ch.inNote.siblingCm else ch.inNote.commitment)
            (if ch.inNote.slot then ch.inNote.commitment else ch.inNote.siblingCm)
            ch.inNote.secondOccupied
        have hW20 := walk_eq_merklePathFold 20 le_rfl
          (ch.toInputNK hReach).membership_siblings.val
          (localBit (ch.toInputNK hReach).membership_index)
          (subtreePath9 (ch.ckpt.laneLeaves ch.inNote.lane) 20 ch.inNote.leafIdx)
          (fun k => by
            simp only [toInputNK, Path.get, Array.make, Array.from_val,
              List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.getD_some])
          (fun i hi => by
            have hlb := localBit_eq_testBit (ch.toInputNK hReach).membership_index i hi
            have hval : (ch.toInputNK hReach).membership_index.val = ch.inNote.leafIdx := by
              simp [toInputNK]
            rw [hval] at hlb
            exact hlb)
          20 0#usize ch.inNote.pairLeaf rfl
        have h20fold : merklePathFold nodeCompress9 ch.inNote.pairLeaf 20
            (fun j : Fin 20 => subtreePath9 (ch.ckpt.laneLeaves ch.inNote.lane) 20 ch.inNote.leafIdx
              ⟨(0#usize).val + j.val, by change 0 + j.val < 20; omega⟩) =
            ch.ckpt.laneRoot ch.inNote.lane := by
          have h20eq : (fun j : Fin 20 =>
              subtreePath9 (ch.ckpt.laneLeaves ch.inNote.lane) 20 ch.inNote.leafIdx
                ⟨(0#usize).val + j.val, by change 0 + j.val < 20; omega⟩) =
              subtreePath9 (ch.ckpt.laneLeaves ch.inNote.lane) 20 ch.inNote.leafIdx := by
            funext j; simp
          rw [h20eq, ← hGetLeaf]
          exact merklePathFold_subtreePath9 (ch.ckpt.laneLeaves ch.inNote.lane) 20 0 ch.inNote.leafIdx
            (by decide) (Nat.zero_le _) (by simpa using hLeafIdxLt)
        have hMid : V2.ClientProof.Construction.walk
            (ch.toInputNK hReach).membership_siblings.val
            (localBit (ch.toInputNK hReach).membership_index) 20 0#usize
            (Path.leaf (ch.toInputNK hReach).pair_leaf) =
            Builder.row (ch.ckpt.laneRoot ch.inNote.lane) :=
          (congrArg _ hLeaf).trans (hW20.trans (congrArg Builder.row h20fold))
        have hW3 := walk_eq_merklePathFold 3 (by decide)
          (ch.toInputNK hReach).super_root_siblings.val
          (upperBit (ch.toInputNK hReach).input_lane)
          (superTreePath9 ch.ckpt.laneRoot ch.inNote.lane)
          (fun k => by
            simp only [toInputNK, Path.get, Array.make, Array.from_val,
              List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.getD_some])
          (fun i hi => by
            have hub := upperBit_eq_testBit (ch.toInputNK hReach).input_lane i hi
            have hval : (ch.toInputNK hReach).input_lane.val = ch.inNote.lane.val := by
              simp [toInputNK]
            rw [hval] at hub
            rw [hub, superTreePath9_fst_eq_testBit])
          3 0#usize (ch.ckpt.laneRoot ch.inNote.lane) rfl
        have h3fold : merklePathFold nodeCompress9 (ch.ckpt.laneRoot ch.inNote.lane) 3
            (fun j : Fin 3 => superTreePath9 ch.ckpt.laneRoot ch.inNote.lane
              ⟨(0#usize).val + j.val, by change 0 + j.val < 3; omega⟩) =
            ch.ckpt.globalRoot := by
          have h3eq : (fun j : Fin 3 =>
              superTreePath9 ch.ckpt.laneRoot ch.inNote.lane
                ⟨(0#usize).val + j.val, by change 0 + j.val < 3; omega⟩) =
              superTreePath9 ch.ckpt.laneRoot ch.inNote.lane := by
            funext j; simp
          rw [h3eq]
          exact merklePathFold_superTreePath9 ch.ckpt.laneRoot ch.inNote.lane
        exact (congrArg _ hMid).trans (hW3.trans (congrArg Builder.row h3fold))
      serial := by
        rw [digest24_row9]
        exact nullifierNK9_eq_nf ch.toSpendWitness.nk ch.inNote.salt }

theorem outputOpeningNK_rec
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    OutputOpeningNK (ch.toInputNK hReach) (Builder.word cfg.assetId)
      ⟨Builder.row ch.recOwner, U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac)⟩
      AspisV2Client.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT
      (Builder.row ch.recCm) := by
  refine ⟨digestCanonical_row _, fun d cd hd => ?_⟩
  have hdEq : d = Builder.row ch.recSalt := by
    apply sameWords cd (digestCanonical_row _)
    rw [hd, digest24_row9]
    exact d1NK9_eq_squeeze true ch.toSpendWitness.nk ch.inNote.salt
  rw [hdEq, digest24_row9]
  exact noteCommit9_eq_note ch.recOwner ch.recSalt ch.outVal.val ch.outVal.isLt cfg.assetId

theorem outputOpeningNK_chg
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    OutputOpeningNK (ch.toInputNK hReach) (Builder.word cfg.assetId)
      ⟨Builder.row ch.chgOwner, U32.ofNat ch.chgVal.val (by have := ch.chgVal.isLt; scalar_tac)⟩
      AspisV2Client.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT
      (Builder.row ch.chgCm) := by
  refine ⟨digestCanonical_row _, fun d cd hd => ?_⟩
  have hdEq : d = Builder.row ch.chgSalt := by
    apply sameWords cd (digestCanonical_row _)
    rw [hd, digest24_row9]
    exact d1NK9_eq_squeeze false ch.toSpendWitness.nk ch.inNote.salt
  rw [hdEq, digest24_row9]
  exact noteCommit9_eq_note ch.chgOwner ch.chgSalt ch.chgVal.val ch.chgVal.isLt cfg.assetId

theorem live_toSnapshot
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    Live (unstatement (Builder.pub ch.toPublicPayment)).transition.live_snapshot := by
  have hidxVal : (Builder.index ch.toPublicPayment).val = ch.beforeLane.appendIndex := by
    simp [Builder.index, Builder.from64, toPublicPayment, toPaymentPublic]
  refine
    { sequence := by
        apply UScalar.eq_of_val_eq
        simp [unstatement, Builder.pub, Builder.counter, Builder.index, Builder.from64,
          toPublicPayment, toPaymentPublic]
      capacity := by
        change (Builder.index ch.toPublicPayment).val < 1048576
        rw [hidxVal]; exact ch.hLaneRoom
      rootBound := digestCanonical_row _
      front := front_members _
      initial := fun h0 => by
        change Builder.row ch.beforeLane.root = Path.empty 20
        have hlen0 : ch.beforeLane.leaves.length = 0 := by
          have hv := congrArg UScalar.val h0
          change (Builder.index ch.toPublicPayment).val = 0 at hv
          rwa [hidxVal] at hv
        have hnil : ch.beforeLane.leaves = [] := List.eq_nil_of_length_eq_zero hlen0
        have hroot : ch.beforeLane.root = emptyNode9 20 := by
          unfold LaneState9.root
          rw [hnil]
          have haux : ∀ d, subtreeAt nodeCompress9 zeroDigest24 d 0 [] = emptyNode9 d := fun d => by
            cases d <;> rfl
          exact haux 20
        rw [hroot]
        exact row_emptyNode9_eq_pathEmpty 20 le_rfl
      empty := fun i hi hlow => by
        change Path.get (Builder.front ch.beforeLane.frontier).val i.val = Path.empty i.val
        rw [path_get_front ch.beforeLane.frontier i.val hi]
        have htb : ch.beforeLane.appendIndex.testBit i.val = false := by
          have hiff := low_eq_testBit (Builder.index ch.toPublicPayment) i hi
          rw [hidxVal] at hiff
          exact hiff.mp hlow
        have hfr : ch.beforeLane.frontier i.val = emptyNode9 i.val := by
          unfold LaneState9.frontier
          change (if ch.beforeLane.appendIndex.testBit i.val then _ else emptyNode9 i.val) = _
          rw [htb]; simp
        rw [hfr]
        exact row_emptyNode9_eq_pathEmpty i.val (by omega) }

theorem validInputNK_toArgsNK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    ValidInputNK (ch.toArgsNK hReach) := by
  have hPubValid := Builder.valid ch.toPublicPayment
  have hFeeWord : Builder.word (ch.feeVal.val : M) =
      U32.ofNat ch.feeVal.val (by have := ch.feeVal.isLt; scalar_tac) := by
    apply UScalar.eq_of_val_eq
    have hlt : ch.feeVal.val < V2.Sound.p := lt_trans ch.feeVal.isLt (by decide)
    simp [Builder.word, ZMod.val_natCast_of_lt hlt]
  have hOutWord : Builder.word (ch.outVal.val : M) =
      U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac) := by
    apply UScalar.eq_of_val_eq
    have hlt : ch.outVal.val < V2.Sound.p := lt_trans ch.outVal.isLt (by decide)
    simp [Builder.word, ZMod.val_natCast_of_lt hlt]
  have hFeeVal : (Builder.word (ch.feeVal.val : M)).val = ch.feeVal.val := by
    rw [hFeeWord]; simp
  have hOutVal : (Builder.word (ch.outVal.val : M)).val = ch.outVal.val := by
    rw [hOutWord]; simp
  have hPoolNe : Builder.addr32 (arr32ToAddr ch.poolArr) ≠ blank := by
    rw [addr32_arr32ToAddr]
    exact partialEq_zeroArr32_false_ne ch.hPoolNz
  have hDomNe : Builder.addr32 (arr32ToAddr ch.domainArr) ≠ blank := by
    rw [addr32_arr32ToAddr]
    exact partialEq_zeroArr32_false_ne ch.hDomainNz
  have hPayoutIff : Builder.word (ch.feeVal.val : M) = 0#u32 ↔
      Builder.addr32 (arr32ToAddr ch.feePayoutAccount) = blank := by
    rw [addr32_arr32ToAddr]
    constructor
    · intro hf
      have hv : ch.feeVal.val = 0 := by rw [← hFeeVal, hf]; rfl
      exact partialEq_zeroArr32_true_eq (ch.hFeeZero hv)
    · intro hz
      apply UScalar.eq_of_val_eq
      rw [hFeeVal]
      by_contra hne
      exact partialEq_zeroArr32_false_ne (ch.hFeePos (Nat.pos_of_ne_zero hne)) hz
  have hFields : PublicFields
      (Builder.addr32 (arr32ToAddr ch.poolArr))
      (Builder.addr32 (arr32ToAddr ch.domainArr))
      (Builder.addr32 (arr32ToAddr ch.feePayoutAccount))
      (Builder.word (ch.feeVal.val : M))
      (Builder.word cfg.assetId)
      (Builder.row ch.ckpt.globalRoot)
      (Builder.row ch.nullifier)
      (Builder.row ch.chgCm) :=
    { poolSet := hPoolNe
      domainSet := hDomNe
      payoutSet := hPayoutIff
      assetBound := by
        change (Builder.word cfg.assetId).val < 2147483647
        simp only [Builder.word, UScalar.ofNatCore_val_eq]
        exact ZMod.val_lt cfg.assetId
      anchorBound := forestClean_row _
      nullifierBound := forestClean_row _
      changeBound := forestClean_row _ }
  have hAmtsSend : Amounts (ch.toInputNK hReach).value
      (U32.ofNat ch.outVal.val (by have := ch.outVal.isLt; scalar_tac))
      (U32.ofNat ch.chgVal.val (by have := ch.chgVal.isLt; scalar_tac))
      (Builder.word (ch.feeVal.val : M)) :=
    { positive := by simp [ch.hOutPos]
      limit := by simp [toInputNK]
      total := by
        simp [toInputNK, hFeeVal]
        have h : ch.inNote.value.val = ch.outVal.val + ch.chgVal.val + ch.feeVal.val := ch.hBal
        omega }
  have hLive := ch.live_toSnapshot
  have hOpen := ch.openingNK_toInputNK hReach hNoColl
  have hChg := ch.outputOpeningNK_chg hReach
  unfold toArgsNK
  cases hk : ch.kind
  · -- privateTransfer
    have hx : (unstatement (Builder.pub ch.toPublicPayment)).payment =
        .PrivateTransfer
          ⟨Builder.addr32 (arr32ToAddr ch.poolArr),
           Builder.addr32 (arr32ToAddr ch.domainArr),
           Builder.sequence ch.toPublicPayment,
           Builder.row ch.ckpt.globalRoot,
           Builder.row ch.nullifier,
           Builder.word cfg.assetId,
           Builder.row ch.recCm,
           Builder.row ch.chgCm,
           Builder.word (ch.feeVal.val : M),
           Builder.addr32 (arr32ToAddr ch.feePayoutAccount),
           Builder.addr32 (arr32ToAddr ch.deliveryDigest),
           Builder.expiry ch.toPublicPayment⟩ := by
      simp [unstatement, Builder.pub, Builder.variant, Builder.transfer,
        toPublicPayment, toPaymentPublic, toEnvelope, hk]
    change ValidInputNK (match hp : (unstatement (Builder.pub ch.toPublicPayment)).payment with
      | .PrivateTransfer p => _
      | .Withdrawal p => _)
    split
    · next p hp =>
      have hpEq : p = ⟨Builder.addr32 (arr32ToAddr ch.poolArr),
           Builder.addr32 (arr32ToAddr ch.domainArr),
           Builder.sequence ch.toPublicPayment,
           Builder.row ch.ckpt.globalRoot,
           Builder.row ch.nullifier,
           Builder.word cfg.assetId,
           Builder.row ch.recCm,
           Builder.row ch.chgCm,
           Builder.word (ch.feeVal.val : M),
           Builder.addr32 (arr32ToAddr ch.feePayoutAccount),
           Builder.addr32 (arr32ToAddr ch.deliveryDigest),
           Builder.expiry ch.toPublicPayment⟩ := by
        rw [hx] at hp; exact AspisV2Client.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.PrivateTransfer.inj hp.symm
      subst hpEq
      exact
        { fields := hFields
          recipient := forestClean_row _
          amounts := hAmtsSend
          opening := hOpen
          payment := ch.outputOpeningNK_rec hReach
          change := hChg
          live := hLive }
    · next p hp => rw [hx] at hp; exact AspisV2Client.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.noConfusion hp
  · -- withdrawal
    have hx : (unstatement (Builder.pub ch.toPublicPayment)).payment =
        .Withdrawal
          ⟨Builder.addr32 (arr32ToAddr ch.poolArr),
           Builder.addr32 (arr32ToAddr ch.domainArr),
           Builder.sequence ch.toPublicPayment,
           Builder.row ch.ckpt.globalRoot,
           Builder.row ch.nullifier,
           Builder.word cfg.assetId,
           Builder.word (ch.outVal.val : M),
           Builder.addr32 (arr32ToAddr ch.destAccount),
           Builder.row ch.chgCm,
           Builder.word (ch.feeVal.val : M),
           Builder.addr32 (arr32ToAddr ch.feePayoutAccount),
           Builder.addr32 (arr32ToAddr ch.deliveryDigest),
           Builder.expiry ch.toPublicPayment⟩ := by
      simp [unstatement, Builder.pub, Builder.variant, Builder.withdraw,
        toPublicPayment, toPaymentPublic, toEnvelope, hk]
    change ValidInputNK (match hp : (unstatement (Builder.pub ch.toPublicPayment)).payment with
      | .PrivateTransfer p => _
      | .Withdrawal p => _)
    split
    · next p hp => rw [hx] at hp; exact AspisV2Client.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.noConfusion hp
    · next p hp =>
      have hpEq : p = ⟨Builder.addr32 (arr32ToAddr ch.poolArr),
           Builder.addr32 (arr32ToAddr ch.domainArr),
           Builder.sequence ch.toPublicPayment,
           Builder.row ch.ckpt.globalRoot,
           Builder.row ch.nullifier,
           Builder.word cfg.assetId,
           Builder.word (ch.outVal.val : M),
           Builder.addr32 (arr32ToAddr ch.destAccount),
           Builder.row ch.chgCm,
           Builder.word (ch.feeVal.val : M),
           Builder.addr32 (arr32ToAddr ch.feePayoutAccount),
           Builder.addr32 (arr32ToAddr ch.deliveryDigest),
           Builder.expiry ch.toPublicPayment⟩ := by
        rw [hx] at hp; exact AspisV2Client.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.Withdrawal.inj hp.symm
      subst hpEq
      exact
        { fields := hFields
          destination := by
            dsimp only
            rw [addr32_arr32ToAddr]
            exact partialEq_zeroArr32_false_ne (ch.hDestNz hk)
          amounts := by
            change Amounts (ch.toInputNK hReach).value (Builder.word (ch.outVal.val : M)) _ _
            rw [hOutWord]
            exact hAmtsSend
          opening := hOpen
          change := hChg
          live := hLive }

theorem correctTree_toPublicPayment
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    correctTree ch.toPublicPayment := by
  intro t idx happ
  have hPair : (match (inputs ch.toPublicPayment).payment with
      | .PrivateTransfer p =>
        AspisV2Client.aspis_statement.poseidon24.pair_leaf_compress_24
          p.recipient_commitment p.change_commitment true
      | .Withdrawal p =>
        AspisV2Client.aspis_statement.poseidon24.pair_leaf_compress_24
          p.change_commitment (Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO) false) =
      .ok (Builder.row ch.outputPairLeaf) := by
    have hZero : Array.repeat 10#usize AspisV2Client.aspis_core.field.M31.ZERO =
        Builder.row zeroDigest24 := by
      apply sameWords
      · intro i
        simp only [Array.repeat, Array.from_val, List.getElem_replicate,
          AspisV2Client.aspis_core.field.M31.ZERO]; decide
      · exact digestCanonical_row zeroDigest24
      · funext k
        rw [digest24_row9]
        simp only [digest24OfArray, Array.repeat, Array.from_val, List.getElem_replicate,
          AspisV2Client.aspis_core.field.M31.ZERO, zeroDigest24]
        rfl
    unfold inputs outputPairLeaf
    cases hk : ch.kind
    · simp only [unstatement, Builder.pub, Builder.variant, Builder.transfer,
        toPublicPayment, toPaymentPublic, hk, ↓reduceIte]
      exact pair_leaf_compress_row_eq ch.recCm ch.chgCm true
    · simp only [unstatement, Builder.pub, Builder.variant, Builder.withdraw,
        toPublicPayment, toPaymentPublic, hk, Bool.false_eq_true, ↓reduceIte, hZero]
      exact pair_leaf_compress_row_eq ch.chgCm zeroDigest24 false
  have hAppStep : (tree (inputs ch.toPublicPayment).snapshot).append_one (Builder.row ch.outputPairLeaf) =
      .ok (.Ok (t, idx)) := by
    unfold Fields.append candidate at happ
    cases hp : (inputs ch.toPublicPayment).payment <;> rw [hp] at happ hPair <;>
      simp only [hPair, bind_tc_ok] at happ
    · exact happ
    · exact happ
  have hLoop := append_one_loop_spec ch.beforeLane ch.outputPairLeaf ch.hLaneRoom
    20 0#usize (Builder.front ch.beforeLane.frontier) rfl
    (fun k hk => absurd hk (Nat.not_lt_zero _))
    (fun k _ => path_get_front ch.beforeLane.frontier k.val k.isLt)
  obtain ⟨f, hfLoop, hfElem⟩ := hLoop
  have hIdxEq : (inputs ch.toPublicPayment).snapshot.next_pair_index =
      UScalar.ofNatCore ch.beforeLane.appendIndex (lt_trans ch.hLaneRoom (by decide)) := by
    apply UScalar.eq_of_val_eq
    simp [inputs, unstatement, Builder.pub, Builder.index, Builder.from64,
      toPublicPayment, toPaymentPublic]
  have hFrontEq : (inputs ch.toPublicPayment).snapshot.frontier = Builder.front ch.beforeLane.frontier := rfl
  have hRoomNat : ch.beforeLane.appendIndex < 1048576 := ch.hLaneRoom
  have hRoomSucc : ch.beforeLane.appendIndex + 1 < 2 ^ 64 := by omega
  have hNoFull : ¬ (UScalar.ofNatCore ch.beforeLane.appendIndex (lt_trans ch.hLaneRoom (by decide)) : U64) ≥
      1048576#u64 := by
    change ¬ (1048576 ≤ ch.beforeLane.appendIndex)
    omega
  have hCanLeaf := checked (digestCanonical_row ch.outputPairLeaf)
  have hAppVal : (tree (inputs ch.toPublicPayment).snapshot).append_one (Builder.row ch.outputPairLeaf) =
      .ok (.Ok (⟨UScalar.ofNatCore (ch.beforeLane.appendIndex + 1) hRoomSucc,
        Builder.row (appendFoldStep9 ch.beforeLane.appendIndex ch.beforeLane.frontier ch.outputPairLeaf 20), f⟩,
        UScalar.ofNatCore ch.beforeLane.appendIndex (lt_trans ch.hLaneRoom (by decide)))) := by
    unfold tree AspisV2Client.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.append_one
    rw [hIdxEq, hFrontEq]
    have hadd : U64.wrapping_add (UScalar.ofNatCore ch.beforeLane.appendIndex (lt_trans ch.hLaneRoom (by decide : 2 ^ 20 < 2 ^ 64))) 1#u64 =
        (UScalar.ofNatCore (ch.beforeLane.appendIndex + 1) hRoomSucc : U64) := by
      apply UScalar.eq_of_val_eq
      rw [U64.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have hdecF : decide (carryBit9 ch.beforeLane.appendIndex < (0#usize).val) = false := by
      simp
    rw [hdecF] at hfLoop
    simp only [capacityEq, bind_ok, hNoFull, ite_false, hCanLeaf, ite_true]
    have hstep1 := congrArg (fun m => do
        let p ← m
        let i1 ← lift (U64.wrapping_add (UScalar.ofNatCore ch.beforeLane.appendIndex (lt_trans ch.hLaneRoom (by decide : 2 ^ 20 < 2 ^ 64))) 1#u64)
        Result.ok ((core.result.Result.Ok
          (({ next_leaf_index := i1, root := p.2, frontier := p.1 } : IncrementalMerkleTree24),
            (UScalar.ofNatCore ch.beforeLane.appendIndex (lt_trans ch.hLaneRoom (by decide : 2 ^ 20 < 2 ^ 64)) : U64))) :
          core.result.Result (IncrementalMerkleTree24 × U64) Unit)) hfLoop
    refine hstep1.trans ?_
    simp only [bind_tc_ok, lift, hadd]
  have htEq : t = ⟨UScalar.ofNatCore (ch.beforeLane.appendIndex + 1) hRoomSucc,
      Builder.row (appendFoldStep9 ch.beforeLane.appendIndex ch.beforeLane.frontier ch.outputPairLeaf 20), f⟩ :=
    congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (hAppStep.symm.trans hAppVal)))
  have hfEq : f = Builder.front ch.afterLane.frontier := by
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem (by rw [f.property, (Builder.front ch.afterLane.frontier).property])
    intro k hk _
    have hk20 : k < 20 := by rwa [f.property] at hk
    have h1 := hfElem ⟨k, hk20⟩
    simp only [Path.get, List.getElem?_eq_getElem hk, Option.getD_some] at h1
    rw [h1]
    simp only [Builder.front, Builder.valArr, List.getElem_ofFn, afterLane]
  have hRootEq : appendFoldStep9 ch.beforeLane.appendIndex ch.beforeLane.frontier ch.outputPairLeaf 20 =
      ch.afterLane.root :=
    appendFoldStep9_root ch.beforeLane ch.outputPairLeaf ch.hLaneRoom
  rw [htEq, hfEq, hRootEq]
  unfold state unstatement Builder.pub
  dsimp only
  congr 1

/-! ## 7. Composed `Inputs8NK`, `InputPair`, `ValidTrace`, and Verifier Bridge for `ch` -/

/-- Complete `Inputs8NK` witness for the single-step payment family derived directly from `ch`. -/
theorem choice_inputs8NK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    Inputs8NK (fun _ _ : Unit => ch.toPublicPayment) (fun _ _ : Unit => ch.toArgsNK hReach) where
  valid := fun _ _ => ch.validInputNK_toArgsNK hReach hNoColl
  fields_match := fun _ _ => ch.fieldsNK_toArgsNK hReach
  correct_tree := fun _ _ => ch.correctTree_toPublicPayment
  fingerprints := fun _ _ => rfl

/-- Canonical translated R16 `V2.Coupling.NK.InputPair` built directly from `ch` by
`AspisV2ClientPin8.f5w24_prover.client_wallet.transfer` / `.withdrawal`. -/
def toInputPairNK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    V2.Coupling.NK.InputPair :=
  inputOf (fun _ _ : Unit => ch.toPublicPayment) (fun _ _ : Unit => ch.toArgsNK hReach)
    (ch.choice_inputs8NK hReach hNoColl).toInputsR16NK () ()

/-- Valid 139-link `baseNK` AIR trace built directly from `ch` by `AspisV2ClientPin8`. -/
def toValidTraceNK
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    ValidTrace (Payment.baseNK (Wire.statement ch.toPublicPayment).statement v2Geometry) :=
  validOfNK v2Geometry (fun _ _ : Unit => ch.toPublicPayment)
    (fun _ _ : Unit => ch.toArgsNK hReach) (ch.choice_inputs8NK hReach hNoColl) () ()

/-- All three prover-bridge clauses (`TransitionOK`, 2,037-byte public encoding, and column
correspondence with `ch.toValidTraceNK`) derived directly from `ch`, `hReach`, and `hNoColl`. -/
theorem choice_built_clauses_nk
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    let u := ch.toInputPairNK hReach hNoColl
    let valid := ch.toValidTraceNK hReach hNoColl
    V2.Prover8.Term.TransitionOK u.pub ∧
    (∃ v, u.pub.encode_public_bytes = Result.ok (.Ok v) ∧
      V2.ProverRefine2.bytes v.val = List.ofFn (Wire.statement ch.toPublicPayment).bytes.bytes) ∧
    ∀ c : Fin 27, (V2.Coupling.NK.Fifteen.Client.column u c).val.length = 1024 ∧
      ∀ rowIdx : Fin 1024, ∃ y, (V2.Coupling.NK.Fifteen.Client.column u c).val[rowIdx.val]? = some y ∧
        y.val < 2147483647 ∧ (y.val : M) = valid.1 c (Payment.number.symm rowIdx) := by
  intro u valid
  have honest := ch.choice_inputs8NK hReach hNoColl
  obtain ⟨v, hv, hb, _⟩ := bytesNK (ch.toArgsNK hReach) (honest.valid () ()) ch.toPublicPayment
    (honest.fields_match () ()) (honest.correct_tree () ())
  have hcols : ColumnsNK (trOf (fun _ _ : Unit => ch.toPublicPayment)
      (fun _ _ : Unit => ch.toArgsNK hReach) honest.toInputsR16NK () ()) :=
    (builtNK (ch.toArgsNK hReach) (honest.valid () ())).2.1
  refine ⟨?_, ⟨v, ?_, hb⟩, ?_⟩
  · change V2.Prover8.Term.TransitionOK
      (V2.ClientProof.statement (publishedNK (ch.toArgsNK hReach) (honest.valid () ())))
    rw [builtStatementNK (ch.toArgsNK hReach) (honest.valid () ()) ch.toPublicPayment
      (honest.fields_match () ()) (honest.correct_tree () ())]
    exact V2.ClientProof.transitionOK_builder_pub ch.toPublicPayment
  · change (V2.ClientProof.statement (publishedNK (ch.toArgsNK hReach) (honest.valid () ()))).encode_public_bytes =
      Result.ok (.Ok v)
    rw [encode]
    exact hv
  · intro c
    refine ⟨(hcols c).1, fun rowIdx => ?_⟩
    simp only [u, valid, toInputPairNK, toValidTraceNK, inputOf, inputNK, validOfNK,
      V2.Coupling.R3.Witness.logical, Equiv.apply_symm_apply]
    exact cellsNK _ hcols c rowIdx

/-- Verifier-side caller bridge (`InputBytesMatch`, `StatementValid`, `StatementMatch`) derived
directly for `ch.toVerifierStatement` and `some ch.toVerifierSlices` from `WalletCaller.commonCaller_pubV`. -/
theorem choice_commonCaller_nk
    (ch : HonestPaymentChoice9 H dk enc40 cfg accountSeed S currentSlot) :
    InputBytesMatch ch.toVerifierStatement (some ch.toVerifierSlices)
      (Strict.Run.publicBytes ch.toPublicPayment.data ch.toPublicPayment.envelope) ∧
    StatementValid ch.toVerifierStatement ∧
    StatementMatch ch.toVerifierStatement ch.toPublicPayment.data.toStatement :=
  V2.Complete.VPub.commonCaller_pubV ch.toPublicPayment

end HonestPaymentChoice9

#print axioms HonestPaymentChoice9.toVerifierStatement_payment_eq
#print axioms HonestPaymentChoice9.choice_inputs8NK
#print axioms HonestPaymentChoice9.choice_built_clauses_nk
#print axioms HonestPaymentChoice9.choice_commonCaller_nk

end V2.Complete9
