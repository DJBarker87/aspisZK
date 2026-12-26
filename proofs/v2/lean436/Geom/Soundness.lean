import Geom.Codes
import Sound.Record
import P4.Exact
import P8.Interactive
import P10.Sequential

/-!
# Instantiated Aspis V2 soundness theorems on `v2Geometry`

This module constructs the concrete non-vacuous V2 domain (`v2Domain`), fibre scan (`v2Scan`),
field encoding (`v2EquivF`), random-oracle packing (`v2Packing`), and exact V2 byte/Merkle
leaf layout (`v2Layout`, with `v2Paths : Run.Paths v2Layout`), and instantiates all headline
soundness theorems (`Record.bound`, `Concrete.exact_registered`, `Payment.interactive`,
`Sequential.paymentBound`, `Sequential.byteOracle`, `Run.byteOracle`, and
`Run.Online.byteOracle`) at the concrete V2 circle geometry `v2Geometry` with `v2Codes`
discharged.

It also proves exact rational bit-level bounds for the per-submission error (`< 2^(-133.5)`),
the per-query online error (`< 2^(-133.5)`), the online bound at `Q = 2^96` (`< 2^(-37)`),
and the online bound at `Q = 2^127` (`< 2/5 < 1/2`).
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Sound.Geom

open V2.Sound (M F G R H unit133 readLimit submitLimit J BCH25_Theorem_4_6)
open V2.Sound.IOP
open V2.Sound.RO

/-! ### Concrete V2 auxiliary data (domain, scan, encoding, packing, byte/Merkle layout) -/

/-- Concrete V2 `Record.Domain` matching `v2Geometry`. -/
def v2Domain : Record.Domain where
  circle c := bHom (tNode c)
  line₁ u := toG (yNode u)
  line₂ v := toG (zNode v)
  distinct := bHom.injective.comp tNode_inj
  first := toG.injective.comp yNode_inj
  second := toG.injective.comp zNode_inj

theorem v2Domain_nodes : Record.nodes v2Domain = v2Nodes := rfl

/-- Concrete V2 fibre scan covering all `2^21` fibres without duplicates. -/
def v2Scan : IOP.Scan where
  order := (Finset.univ : Finset Line₁).toList
  distinct := Finset.nodup_toList _
  all := by
    ext i
    simp

/-- Concrete equivalence `Fin orderF ≃ F`. -/
def v2EquivF : Fin RO.orderF ≃ F := (Fintype.equivFin F).symm

/-- Concrete random-oracle packing for `IOP.Game v2Geometry Record.excluded`. -/
def v2Packing : RO.Packing (RO.v2 v2EquivF) (IOP.Game v2Geometry Record.excluded) :=
  (RO.encodable v2EquivF v2Geometry).some

/-! ### Binary Merkle path length and injectivity (21 levels) -/

private theorem runPath_length (i n : ℕ) : (Exchange.Strict.Run.path i n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Exchange.Strict.Run.path, ih]

private theorem runPath_mod (a n : ℕ) :
    Exchange.Strict.Run.path (a % 2 ^ n) n = Exchange.Strict.Run.path a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Exchange.Strict.Run.path, List.cons.injEq]
    constructor
    · congr 1
      have hdiv : a % 2 ^ (n + 1) / 2 ^ n = a / 2 ^ n % 2 := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [hdiv, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2))]
    · have hmod : a % 2 ^ (n + 1) % 2 ^ n = a % 2 ^ n :=
        Nat.mod_mod_of_dvd a ⟨2, by rw [pow_succ]⟩
      rw [← ih (a % 2 ^ (n + 1)), hmod, ih]

private theorem runPath_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : Exchange.Strict.Run.path a n = Exchange.Strict.Run.path b n) : a = b := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    simp only [Exchange.Strict.Run.path, List.cons.injEq] at h
    have hbit : a / 2 ^ n % 2 = b / 2 ^ n % 2 := by
      have hb' := h.1
      by_cases ha1 : a / 2 ^ n % 2 = 1
      · simp only [ha1, decide_true, Bool.true_eq, decide_eq_true_eq] at hb'
        omega
      · simp only [ha1, decide_false, Bool.false_eq, decide_eq_false_iff_not] at hb'
        have ha0 : a / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
        have hb0 : b / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
    have ha_hi : a / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) n)]
      simpa [pow_succ, mul_comm] using ha
    have hb_hi : b / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) n)]
      simpa [pow_succ, mul_comm] using hb
    have hdiv_eq : a / 2 ^ n = b / 2 ^ n := by
      rw [← Nat.mod_eq_of_lt ha_hi, ← Nat.mod_eq_of_lt hb_hi, hbit]
    have hmod_eq : a % 2 ^ n = b % 2 ^ n := by
      apply ih (Nat.mod_lt _ (pow_pos (by decide) n)) (Nat.mod_lt _ (pow_pos (by decide) n))
      rw [runPath_mod, runPath_mod]
      exact h.2
    rw [← Nat.div_add_mod a (2 ^ n), ← Nat.div_add_mod b (2 ^ n), hdiv_eq, hmod_eq]

/-! ### Exact V2 leaf byte decoder and Merkle layout (`f5w24_format.rs`, `P9/Wire.lean`) -/

/-- Decode a quintic element `F` from `20` little-endian bytes starting at `off`. -/
def decodeFAt (x : Exchange.Bytes) (off : ℕ) : F :=
  Exchange.Payload.quinticBasis.symm fun k : Fin 5 =>
    (Exchange.Payload.word x (off + 4 * k.val) : M)

/-- Decode a decic element `G` from `40` little-endian bytes starting at `off`. -/
def decodeGAt (x : Exchange.Bytes) (off : ℕ) : G :=
  Exchange.Payload.limbs.symm fun j : Fin 2 => fun k : Fin 5 =>
    (Exchange.Payload.word x (off + 20 * j.val + 4 * k.val) : M)

/-- Concrete V2 byte/Merkle layout matching `openingsAt` (`P9/Wire.lean:127-131`) and
`f5w24_format.rs:34-40` (`[0x10, 0x71]` C1 leaf, `[0x10, 0xf1]` C2 leaf, `[0x10, 0x72]` folded leaf,
and 21-level binary Merkle paths). -/
def v2Layout : RO.Layout M F G Exchange.Bytes where
  zero := []
  c1 x s :=
    let baseOff := 2 + 128 * s.val
    (fun j : Fin 27 => (Exchange.Payload.word x (baseOff + 4 * j.val) : M),
     decodeFAt x (baseOff + 108))
  c2 x s h := decodeFAt x (2 + 40 * s.val + 20 * h.val)
  fold x s := decodeGAt x (2 + 40 * s.val)
  path i := Exchange.Strict.Run.path (Exchange.line i).val 21
  height i := runPath_length _ 21
  distinct i j h := by
    apply Exchange.line.injective
    apply Fin.ext
    exact runPath_inj (Exchange.line i).isLt (Exchange.line j).isLt h
  foldedPath i := Exchange.Strict.Run.path i.val 21
  foldedHeight i := runPath_length _ 21
  foldedDistinct i j h := by
    apply Fin.ext
    exact runPath_inj (lt_trans i.isLt (by decide : 2 ^ 19 < 2 ^ 21))
      (lt_trans j.isLt (by decide : 2 ^ 19 < 2 ^ 21)) h

/-- `v2Layout` satisfies the strict run path specification (`P10/Wire.lean:43-45`). -/
theorem v2Paths : Exchange.Strict.Run.Paths v2Layout where
  main _ := rfl
  folded _ := rfl

/-- Every geometry divisor checked in `Run.Nodes` (`P10/Merkle.lean:70-85`) is nonzero on every
V2 fibre. -/
theorem v2_all_divisors_ne_zero (i : Line₁) (k : Fin 5) :
    Exchange.Strict.Run.divisor i k ≠ 0 :=
  run_divisor_ne_zero i k

/-! ### Exact rational bit-level bounds -/

/-- Per-submission soundness error `R` is strictly below `2^(-133.5)` (`submitLimit^2 < 2^(-267)`)
and strictly below `2^(-133)`. -/
theorem v2_per_submission_bits :
    R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 ∧ R < 1 / (2 : ℚ) ^ 133 :=
  ⟨submission_bound, fractional_limits.2, (stark_terms .queries).2⟩

/-- Per-query online soundness factor satisfies `factor * readLimit < R < 2^(-133.5)` and
`readLimit^5 < 2^(-668)` (`readLimit < 2^(-133.6)`), with `factor - 1 < 2^(-95)`. -/
theorem v2_per_query_bits :
    factor * readLimit < R ∧ (factor * readLimit) ^ 2 < 1 / (2 : ℚ) ^ 267 ∧
      readLimit ^ 5 < 1 / (2 : ℚ) ^ 668 ∧ factor - 1 < 1 / (2 : ℚ) ^ 95 := by
  have hfr_pos : 0 ≤ factor * readLimit := by
    have hf : (1 : ℚ) ≤ factor := le_trans (le_max_left 1 _) (le_max_left _ _)
    have hr : (0 : ℚ) ≤ readLimit := by unfold readLimit; exact mul_nonneg (by norm_num) unit_pos.le
    exact mul_nonneg (by linarith) hr
  have hfr_le : factor * readLimit ≤ submitLimit := factor_read.le.trans submission_bound
  refine ⟨factor_read, ?_, fractional_limits.1, factor_small⟩
  exact (pow_le_pow_left₀ hfr_pos hfr_le 2).trans_lt fractional_limits.2

private theorem J_formula (Q : ℕ) :
    J Q = (3 * (Q : ℚ) ^ 2 + (Q : ℚ)) / (2 : ℚ) ^ 257 := by
  unfold J
  have hc : (Q.choose 2 : ℚ) = (Q : ℚ) * ((Q : ℚ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    cases Q with
    | zero => norm_num
    | succ n =>
      have hdvd : 2 ∣ (n + 1) * n := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      have hcast : (((n + 1) * n / 2 : ℕ) : ℚ) * 2 = ((n + 1) * n : ℕ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      push_cast at hcast ⊢
      linarith
  rw [hc, show (2 : ℚ) ^ 257 = 2 * (2 : ℚ) ^ 256 by rw [pow_succ']]
  ring

/-- At `Q = 2^96` oracle calls, the instantiated online byte-oracle bound is strictly below `2^(-37)`. -/
theorem v2_bound_at_2_96 :
    (2 ^ 96 : ℕ) * (factor * readLimit) + J (2 ^ 96) < 1 / (2 : ℚ) ^ 37 := by
  have hfr : factor * readLimit ≤ submitLimit := factor_read.le.trans submission_bound
  have h1 : ((2 ^ 96 : ℕ) : ℚ) * (factor * readLimit) ≤ (7 / 10 : ℚ) / (2 : ℚ) ^ 37 := by
    have hmul := mul_le_mul_of_nonneg_left hfr (show (0 : ℚ) ≤ ((2 ^ 96 : ℕ) : ℚ) by positivity)
    refine hmul.trans_eq ?_
    unfold submitLimit unit133
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℚ) ^ 133 = (2 : ℚ) ^ 96 * (2 : ℚ) ^ 37 by rw [← pow_add]]
    field_simp
  have h2 : J (2 ^ 96) < (1 / 10 : ℚ) / (2 : ℚ) ^ 37 := by
    rw [J_formula, Nat.cast_pow, Nat.cast_ofNat]
    rw [show ((2 : ℚ) ^ 96) ^ 2 = (2 : ℚ) ^ 192 by rw [← pow_mul]]
    have hnum : 3 * (2 : ℚ) ^ 192 + (2 : ℚ) ^ 96 ≤ 4 * (2 : ℚ) ^ 192 := by
      have : (2 : ℚ) ^ 96 ≤ (2 : ℚ) ^ 192 := pow_le_pow_right₀ (by norm_num) (by decide)
      linarith
    have hle : (3 * (2 : ℚ) ^ 192 + (2 : ℚ) ^ 96) / (2 : ℚ) ^ 257 ≤ 1 / (2 : ℚ) ^ 63 := by
      refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add,
        show (2 : ℚ) ^ 257 = (2 : ℚ) ^ 194 * (2 : ℚ) ^ 63 by rw [← pow_add]]
      field_simp
    refine hle.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (10 : ℚ) * (2 : ℚ) ^ 37 < (2 : ℚ) ^ 63 := by
      have h10 : (10 : ℚ) < (2 : ℚ) ^ 4 := by norm_num
      have h41 : (2 : ℚ) ^ 41 ≤ (2 : ℚ) ^ 63 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hm := mul_lt_mul_of_pos_right h10 (by positivity : (0 : ℚ) < (2 : ℚ) ^ 37)
      rw [← pow_add] at hm
      linarith
    linarith
  linarith

/-- At `Q = 2^127` oracle calls, the instantiated online byte-oracle bound is strictly below `2/5`
(and hence below `1/2`, dominated by the SHA-256 birthday term `J(2^127) ≈ 3/8`). -/
theorem v2_bound_at_2_127 :
    (2 ^ 127 : ℕ) * (factor * readLimit) + J (2 ^ 127) < 2 / 5 := by
  have hfr : factor * readLimit ≤ submitLimit := factor_read.le.trans submission_bound
  have h1 : ((2 ^ 127 : ℕ) : ℚ) * (factor * readLimit) ≤ 7 / 640 := by
    have hmul := mul_le_mul_of_nonneg_left hfr (show (0 : ℚ) ≤ ((2 ^ 127 : ℕ) : ℚ) by positivity)
    refine hmul.trans_eq ?_
    unfold submitLimit unit133
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℚ) ^ 133 = (2 : ℚ) ^ 127 * (2 : ℚ) ^ 6 by rw [← pow_add]]
    field_simp
    norm_num
  have h2 : J (2 ^ 127) < 3 / 8 + 1 / 640 := by
    rw [J_formula, Nat.cast_pow, Nat.cast_ofNat]
    rw [show ((2 : ℚ) ^ 127) ^ 2 = (2 : ℚ) ^ 254 by rw [← pow_mul], add_div]
    have ha : 3 * (2 : ℚ) ^ 254 / (2 : ℚ) ^ 257 = 3 / 8 := by
      rw [show (2 : ℚ) ^ 257 = (2 : ℚ) ^ 254 * (2 : ℚ) ^ 3 by rw [← pow_add]]
      field_simp
      norm_num
    have hb : (2 : ℚ) ^ 127 / (2 : ℚ) ^ 257 < 1 / 640 := by
      rw [show (2 : ℚ) ^ 257 = (2 : ℚ) ^ 127 * (2 : ℚ) ^ 130 by rw [← pow_add]]
      rw [div_mul_cancel_left₀ (by positivity : (2 : ℚ) ^ 127 ≠ 0)]
      have h640 : (640 : ℚ) < (2 : ℚ) ^ 10 := by norm_num
      have h10 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ 130 := pow_le_pow_right₀ (by norm_num) (by decide)
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (h640.trans_le h10)
    rw [ha]
    exact add_lt_add_right hb (3 / 8)
  linarith

/-- At `Q = 2^128` oracle calls, the linear STARK term alone stays below `7 / 320 < 2^(-5)`. -/
theorem v2_stark_term_at_2_128 :
    ((2 ^ 128 : ℕ) : ℚ) * (factor * readLimit) ≤ 7 / 320 := by
  have hfr : factor * readLimit ≤ submitLimit := factor_read.le.trans submission_bound
  have hmul := mul_le_mul_of_nonneg_left hfr (show (0 : ℚ) ≤ ((2 ^ 128 : ℕ) : ℚ) by positivity)
  refine hmul.trans_eq ?_
  unfold submitLimit unit133
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℚ) ^ 133 = (2 : ℚ) ^ 128 * (2 : ℚ) ^ 5 by rw [← pow_add]]
  field_simp
  norm_num

/-! ### Instantiated headline soundness theorems on `v2Geometry` -/

/-- Instantiated `Record.bound` on the concrete V2 circle domain `v2Domain`. -/
theorem v2_record_bound (P : Record.Prover v2Domain) (bch : BCH25_Theorem_4_6 G) :
    prob (failure Record.excluded eHom (Record.nodes v2Domain) (Record.strategy v2Domain P)) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 :=
  ⟨(Record.bound v2Domain P bch).1, submission_bound, fractional_limits.2⟩

attribute [-instance] Fintype.decidablePiFintype in
/-- Instantiated `Concrete.exact_registered` at `v2Geometry` with `v2Codes` discharged. -/
theorem v2_exact_registered (A : Air F G)
    (s : Strategy (IOP.Game v2Geometry Record.excluded))
    (P : IOP.Prover v2Geometry Record.excluded)
    (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (rows : RowLayout v2Geometry A perm air)
    (tables : ∀ r, Tables v2Geometry A Record.excluded
      (IOP.run v2Geometry Record.excluded P r) r s bits layout)
    (bch : BCH25_Theorem_4_6 G) :
    prob (event fun r : IOP.Coins v2Geometry Record.excluded =>
      Unexplained v2Geometry A Record.excluded
        (IOP.run v2Geometry Record.excluded P r) r v2Scan perm air) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 :=
  ⟨(Concrete.exact_registered v2Geometry A s P v2Scan perm air v2Codes rows tables bch).1,
    submission_bound, fractional_limits.2⟩

attribute [-instance] Fintype.decidablePiFintype in
/-- Instantiated interactive payment soundness (`P8/Interactive.lean`) at `v2Geometry` and `v2Scan`
with `v2Codes` discharged: per-submission unexplained-acceptance probability is at most
`R ≤ submitLimit < 2^(-133.5)`. -/
theorem v2_payment_interactive (s : Payment.Statement)
    (P : IOP.Prover v2Geometry Record.excluded) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun w : IOP.Coins v2Geometry Record.excluded =>
      Unexplained v2Geometry (Payment.completeAir s v2Geometry) Record.excluded
        (IOP.run v2Geometry Record.excluded P w) w v2Scan Payment.perm
        (Payment.relation s v2Geometry)) ≤ R ∧
      R ≤ submitLimit ∧ submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 :=
  ⟨(Payment.interactive v2Geometry s v2Codes P v2Scan bch).1,
    submission_bound, fractional_limits.2⟩

/-- Instantiated sequential payment bound (`P9/Bound.lean`) at `v2Geometry`, `v2Layout`,
`v2Packing`, and `v2Scan` with `v2Codes` discharged. -/
theorem v2_sequential_paymentBound (u : Exchange.User) (p : Payment.Public)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.failure v2EquivF v2Geometry v2Layout
      v2Packing p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Sequential.paymentBound u v2EquivF v2Geometry v2Layout v2Packing p v2Scan
    v2Codes bch Q

/-- Instantiated sequential wire byte-oracle bound (`P9/Wire.lean`) at `v2Geometry` with
`v2Codes` discharged. -/
theorem v2_sequential_byteOracle (u : Exchange.User) (p : Payment.Public)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.wireFailure v2EquivF v2Geometry v2Layout
      v2Packing p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Sequential.byteOracle u v2EquivF v2Geometry v2Layout v2Packing p v2Scan
    v2Codes bch Q

/-- Instantiated strict run byte-oracle bound (`P10/Wire.lean`) at `v2Geometry`, `v2Layout`,
`v2Packing`, and `v2Scan` with both `v2Paths` and `v2Codes` discharged. -/
theorem v2_run_byteOracle (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.wireFailure v2EquivF v2Geometry v2Packing v2Layout
      p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Run.byteOracle v2EquivF v2Geometry v2Packing v2Layout p env v2Scan u
    v2Paths v2Codes bch Q

/-- Headline online byte-oracle soundness theorem (`P10/Sequential.lean`) instantiated at the
concrete Aspis V2 circle geometry `v2Geometry`, `v2Layout`, `v2Packing`, and `v2Scan`, with
`v2Paths` and `v2Codes` fully discharged. -/
theorem v2_online_byteOracle (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivF v2Geometry v2Packing
      v2Layout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Run.Online.byteOracle v2EquivF v2Geometry v2Packing v2Layout p env v2Scan u
    v2Paths v2Codes bch Q

/-- Concrete numeric instantiation of `v2_online_byteOracle` at `Q = 2^96` oracle calls
(`prob < 2^(-37)`). -/
theorem v2_online_byteOracle_at_2_96 (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivF v2Geometry v2Packing
      v2Layout p env v2Scan (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y)) < 1 / (2 : ℚ) ^ 37 :=
  (v2_online_byteOracle p env u bch (2 ^ 96)).1.trans_lt v2_bound_at_2_96

/-- Concrete numeric instantiation of `v2_online_byteOracle` at `Q = 2^127` oracle calls
(`prob < 2/5 < 1/2`). -/
theorem v2_online_byteOracle_at_2_127 (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivF v2Geometry v2Packing
      v2Layout p env v2Scan (2 ^ 127) (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  (v2_online_byteOracle p env u bch (2 ^ 127)).1.trans_lt v2_bound_at_2_127

#print axioms v2Domain
#print axioms v2Scan
#print axioms v2Layout
#print axioms v2Paths
#print axioms v2_all_divisors_ne_zero
#print axioms v2_per_submission_bits
#print axioms v2_per_query_bits
#print axioms v2_bound_at_2_96
#print axioms v2_bound_at_2_127
#print axioms v2_stark_term_at_2_128
#print axioms v2_record_bound
#print axioms v2_exact_registered
#print axioms v2_payment_interactive
#print axioms v2_sequential_paymentBound
#print axioms v2_sequential_byteOracle
#print axioms v2_run_byteOracle
#print axioms v2_online_byteOracle
#print axioms v2_online_byteOracle_at_2_96
#print axioms v2_online_byteOracle_at_2_127

end V2.Sound.Geom
