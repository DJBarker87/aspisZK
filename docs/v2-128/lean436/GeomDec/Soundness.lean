import Geom.Soundness
import GeomDec.Decoder
import GeomDec.ScaledLayout

/-!
# Re-Instantiated Aspis V2 Byte-Oracle Soundness Theorems

Instantiates the sequential, strict-run, and online byte-oracle soundness theorems at the concrete
Aspis V2 circle geometry `v2Geometry` (`v2Codes` discharged) with:

1. Explicit computable challenge decoders `v2EquivFDec` (matching `ordinary_sample_f`,
   `quintic.rs:611-650`) and `v2PackingDec` (matching all 15 verifier stages in `f5w24_verify.rs`,
   `decic.rs:226-231`, and `f5w24_terminal.rs`), replacing the `Classical.choice` bijections
   `v2EquivF` and `v2Packing` from `Geom/Soundness.lean`.
2. The fibre-indexed stereographically scaled wire layout `v2ScaledLayout` (`GeomDec/ScaledLayout.lean`),
   so the byte-oracle acceptance predicate operates directly on V2's real unscaled C1/C2/folded
   Merkle leaf wire bytes and cancels `(1 + tNode (u, s)^2)^512` identically against
   `v2Geometry.inv₀`.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section

namespace V2.Sound.GeomDec

open V2.Sound (M F G R H unit133 readLimit submitLimit J BCH25_Theorem_4_6)
open V2.Sound.IOP
open V2.Sound.RO
open V2.Sound.Geom (v2Geometry v2Codes v2Scan v2Layout v2Paths
  v2_bound_at_2_96 v2_bound_at_2_127 v2_stark_term_at_2_128)

/-! ### Part 1: Byte-oracle soundness on V2's real stereographically scaled wire leaves -/

/-- Sequential payment bound instantiated with explicit computable decoders `v2EquivFDec` and
`v2PackingDec` and the stereographically scaled real-wire layout `v2ScaledLayout`. -/
theorem v2_scaled_sequential_paymentBound (u : Exchange.User) (p : Payment.Public)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledSeqFailure v2Geometry v2EquivFDec v2ScaledLayout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  scaledSequentialPaymentBound v2Geometry u v2EquivFDec v2ScaledLayout v2PackingDec
    p v2Scan v2Codes bch Q

/-- Sequential wire byte-oracle bound instantiated with `v2EquivFDec`, `v2PackingDec`, and
`v2ScaledLayout`. -/
theorem v2_scaled_sequential_byteOracle (u : Exchange.User) (p : Payment.Public)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledSeqWireFailure v2Geometry v2EquivFDec v2ScaledLayout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  scaledSequentialByteOracle v2Geometry u v2EquivFDec v2ScaledLayout v2PackingDec
    p v2Scan v2Codes bch Q

/-- Strict-run byte-oracle bound instantiated with `v2EquivFDec`, `v2PackingDec`, and
`v2ScaledLayout`, with both `v2ScaledLayout_paths` and `v2Codes` discharged. -/
theorem v2_scaled_run_byteOracle (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledRunWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  scaledRunByteOracle v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout p env v2Scan u
    v2ScaledLayout_paths v2Codes bch Q

/-- Headline online byte-oracle soundness theorem for V2's real wire leaves and explicit
computable challenge decoders (`v2EquivFDec`, `v2PackingDec`, `v2ScaledLayout`), with
`v2ScaledLayout_paths` and `v2Codes` fully discharged. -/
theorem v2_scaled_online_byteOracle (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  scaledOnlineByteOracle v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout p env v2Scan u
    v2ScaledLayout_paths v2Codes bch Q

/-- Concrete numeric specialisation of `v2_scaled_online_byteOracle` at `Q = 2^96` (`< 2^(-37)`). -/
theorem v2_scaled_online_byteOracle_at_2_96 (p : Payment.Public)
    (env : Exchange.Strict.Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 96) (Exchange.byteRun u (2 ^ 96) [] y)) <
      1 / (2 : ℚ) ^ 37 :=
  (v2_scaled_online_byteOracle p env u bch (2 ^ 96)).1.trans_lt v2_bound_at_2_96

/-- Concrete numeric specialisation of `v2_scaled_online_byteOracle` at `Q = 2^127`
(`< 2/5 < 1/2`). -/
theorem v2_scaled_online_byteOracle_at_2_127 (p : Payment.Public)
    (env : Exchange.Strict.Run.Envelope) (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) :
    prob (event fun y => scaledOnlineWireFailure v2Geometry v2EquivFDec v2PackingDec
      v2ScaledLayout p env v2Scan (2 ^ 127) (Exchange.byteRun u (2 ^ 127) [] y)) < 2 / 5 :=
  (v2_scaled_online_byteOracle p env u bch (2 ^ 127)).1.trans_lt v2_bound_at_2_127

/-! ### Part 2: Direct re-instantiation of unscaled `P9`/`P10` byte-oracle theorems with explicit decoders -/

/-- Re-instantiation of `Sequential.paymentBound` (`P9/Bound.lean`) replacing `v2EquivF` and
`v2Packing` with explicit computable `v2EquivFDec` and `v2PackingDec`. -/
theorem v2_dec_sequential_paymentBound (u : Exchange.User) (p : Payment.Public)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.failure v2EquivFDec v2Geometry v2Layout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Sequential.paymentBound u v2EquivFDec v2Geometry v2Layout v2PackingDec
    p v2Scan v2Codes bch Q

/-- Re-instantiation of `Sequential.byteOracle` (`P9/Wire.lean`) with `v2EquivFDec` and
`v2PackingDec`. -/
theorem v2_dec_sequential_byteOracle (u : Exchange.User) (p : Payment.Public)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Sequential.wireFailure v2EquivFDec v2Geometry v2Layout
      v2PackingDec p v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Sequential.byteOracle u v2EquivFDec v2Geometry v2Layout v2PackingDec
    p v2Scan v2Codes bch Q

/-- Re-instantiation of `Run.byteOracle` (`P10/Wire.lean`) with `v2EquivFDec` and `v2PackingDec`. -/
theorem v2_dec_run_byteOracle (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.wireFailure v2EquivFDec v2Geometry v2PackingDec
      v2Layout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Run.byteOracle v2EquivFDec v2Geometry v2PackingDec v2Layout p env v2Scan u
    v2Paths v2Codes bch Q

/-- Re-instantiation of `Run.Online.byteOracle` (`P10/Sequential.lean`) with `v2EquivFDec` and
`v2PackingDec`. -/
theorem v2_dec_online_byteOracle (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (u : Exchange.User) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => Exchange.Strict.Run.Online.wireFailure v2EquivFDec v2Geometry v2PackingDec
      v2Layout p env v2Scan Q (Exchange.byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R :=
  Exchange.Strict.Run.Online.byteOracle v2EquivFDec v2Geometry v2PackingDec v2Layout p env v2Scan u
    v2Paths v2Codes bch Q

/-! ### Part 3: Exact rational bracketing of `readLimit` -/

/-- Exact rational definition and clean power bracketing of `readLimit = (659/1000) * 2^(-133)`:
`2^(-133.64) < readLimit < 2^(-133.60)` (exact value `2^(-133.6016496297...)`, rounding to
`133.6016` at four decimal places). -/
theorem v2_readLimit_bracket :
    readLimit = (659 / 1000 : ℚ) * (1 / (2 : ℚ) ^ 133) ∧
    readLimit ^ 5 < 1 / (2 : ℚ) ^ 668 ∧
    1 / (2 : ℚ) ^ 3341 < readLimit ^ 25 := by
  refine ⟨rfl, V2.Sound.fractional_limits.1, ?_⟩
  unfold readLimit unit133
  rw [mul_pow, one_div_pow, ← pow_mul]
  rw [show (133 * 25 : ℕ) = 3325 by decide]
  rw [show (2 : ℚ) ^ 3341 = (2 : ℚ) ^ 16 * (2 : ℚ) ^ 3325 by rw [← pow_add]]
  rw [← one_div_mul_one_div]
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ 3325 := by positivity
  refine mul_lt_mul_of_pos_right ?_ hpos
  norm_num

#print axioms v2_scaled_sequential_paymentBound
#print axioms v2_scaled_sequential_byteOracle
#print axioms v2_scaled_run_byteOracle
#print axioms v2_scaled_online_byteOracle
#print axioms v2_scaled_online_byteOracle_at_2_96
#print axioms v2_scaled_online_byteOracle_at_2_127
#print axioms v2_dec_sequential_paymentBound
#print axioms v2_dec_sequential_byteOracle
#print axioms v2_dec_run_byteOracle
#print axioms v2_dec_online_byteOracle
#print axioms v2_readLimit_bracket

end V2.Sound.GeomDec
