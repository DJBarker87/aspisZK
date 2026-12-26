import Counts7
import Single7

noncomputable section
namespace V2.Closeout7
open Sound.RO Compose Redirect2 Campaign V2Model
open Funds2.RuntimeRows24 Funds5 Funds11 Funds12 Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem rounded_error (Q k L : ℕ) :
    (error Q k L : ℝ) ≤
      (Q:ℝ) * (2:ℝ) ^ (-(668:ℝ)/5) + (k:ℝ) * (1 / 2^133) + shaTerm L := by
  have sub : factor * submission ≤ Sound.unit133 := by
    have h := error_single (L := 0) (Nat.zero_le _)
    simpa only [error, allowance, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one,
      one_mul, Sound.J, Nat.choose_zero_succ, div_eq_mul_inv, mul_zero, add_zero] using h.le
  have hs : ((factor * submission : ℚ) : ℝ) ≤ 1 / 2^133 := by
    simpa only [Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr sub
  rw [error, allowance, mul_add, mul_left_comm factor (Q : ℚ), mul_left_comm factor (k : ℚ),
    Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_mul (k : ℚ), Rat.cast_natCast]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left byteRead_lt.le (Nat.cast_nonneg Q))
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k))) le_rfl

variable {I V : Type} [Nonempty I] {h m n r L k : ℕ}
    {G : Game I V h m n r L k} {W : Wallet G}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap (Seeds n) h L}
    {events : Compose.Sample (Seeds n) h L → List LedgerEvent24}
    {offers : Compose.Sample (Seeds n) h L → Nat → Option (Fin k)}
    {external reserveWork U : ℕ}

theorem PoolResult.queries (result : PoolResult G W spec cpi events offers external reserveWork U)
    (Q : ℕ) (counts : ∀ s x, Counts (G.queries s x) L Q k) :
    mass G.experiment.law G.experiment.starkFailure ≤
      (Q:ℝ) * (2:ℝ) ^ (-(668:ℝ)/5) + (k:ℝ) * (1 / 2^133) + shaTerm L :=
  (result.staged Q (fun s x => fits_of_counts (counts s x))).1.trans (rounded_error Q k L)

/-- The empty log is a regression test for the indices. A verifier replay
with queries needs the single-submission theorem at positive L. -/
theorem empty_log (B : Game I V h m 1 0 0 1) (w : Wallet B)
    {v : VaultCustodySpec B.pool.pid} {c : CpiMap (Seeds 1) h 0}
    {es : Compose.Sample (Seeds 1) h 0 → List LedgerEvent24}
    {os : Compose.Sample (Seeds 1) h 0 → Nat → Option (Fin 1)}
    (result : PoolResult B w v c es os external reserveWork U) :
    Single B w v c es os external reserveWork U :=
  single B w (fun _ _ => empty_fits _) result

#print axioms rounded_error
#print axioms PoolResult.queries
#print axioms empty_log
end V2.Closeout7
