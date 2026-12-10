import E2EExtractionRestated

/-!
# E2EOldPremiseIdealised — what a fixed-oracle `ExtractedAt` would need, in an idealised oracle model

Eighth pass.  NOT a proof that `ExtractedAt` is unsatisfiable at the real hash.  Two pieces:

1. `not_extractedAt_of_bad_ctx` (exact, no model): `ExtractedAt dc lc run` fails as soon as ONE
   verifier-accepted context `c` of the run (`RunContext19`) has no extractor output.
2. `idealised_no_false_accept_le` (a theorem about an idealised model, stated below): if a
   fixed witness-free statement has `M = 2^a` well-formed candidate proofs and, at a uniformly random
   oracle, each is accepted independently with probability `p = 2^-b`, then the probability
   that NO candidate is accepted is at most `2^-(a-b)`.

The model assumptions are NOT theorems about the verifier: per-candidate acceptance probability
at least `2^-b` (soundness gives only an upper bound), independence, and the count of well-formed
candidates are all assumed.  See the Eighth pass section of `E2E-F16-RESULT.md`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.OldPremiseIdealised

open AspisE2E.ExtractionRestated AspisE2E.TerminalRootAcceptance AspisRefine.Payment AspisRefine.Pool
open AspisR1 OraclePortStoredExperimentC4 AspisBlitzRustConv AspisBlitzRustConvW5 AspisRefine.Stage2

theorem not_extractedAt_of_bad_ctx (dc : DataCells) (lc : LamportCells) (run : PaymentRun19)
    (c : EntryContext) (hrc : RunContext19 dc lc run c) (hbad : ¬ ExtractedCtx c) :
    ¬ ExtractedAt dc lc run :=
  fun h => hbad (h c hrc)

/-- Weight of an accept pattern over `M` candidates under independent acceptance probability `p`. -/
def patWeight (p : ℚ) {M : ℕ} (f : Fin M → Bool) : ℚ :=
  ∏ i, if f i then p else 1 - p

theorem patWeight_allReject (p : ℚ) (M : ℕ) :
    patWeight p (fun _ : Fin M => false) = (1 - p) ^ M := by
  simp [patWeight]

theorem allReject_mul_le_one (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : ℕ) :
    (1 - p) ^ M * (1 + (M : ℚ) * p) ≤ 1 := by
  have h1 : 1 + (M : ℚ) * p ≤ (1 + p) ^ M := one_add_mul_le_pow (by linarith) M
  have h2 : (1 - p) ^ M * (1 + p) ^ M ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  exact le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) M)) h2

/-- `M = 2^a` candidates, per-candidate acceptance probability `2^-b`, `b ≤ a`: probability that none is
accepted is at most `2^-(a-b)`. -/
theorem idealised_no_false_accept_le (a b : ℕ) (hab : b ≤ a) :
    patWeight (1 / (2 : ℚ) ^ b) (fun _ : Fin (2 ^ a) => false) ≤ 1 / (2 : ℚ) ^ (a - b) := by
  rw [patWeight_allReject]
  have hp0 : (0 : ℚ) ≤ 1 / 2 ^ b := by positivity
  have hp1 : (1 : ℚ) / 2 ^ b ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have key := allReject_mul_le_one (1 / (2 : ℚ) ^ b) hp0 hp1 (2 ^ a)
  have hMp : ((2 ^ a : ℕ) : ℚ) * (1 / (2 : ℚ) ^ b) = (2 : ℚ) ^ (a - b) := by
    push_cast
    rw [pow_sub₀ _ (by norm_num) hab]
    ring
  rw [hMp] at key
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (a - b) := by positivity
  have hx : 0 ≤ (1 - 1 / (2 : ℚ) ^ b) ^ (2 ^ a) := pow_nonneg (by linarith) _
  rw [le_div_iff₀ hpos]
  nlinarith

/-- The numbers of the seventh-pass argument: `2^446520` candidate proofs of 55,815 bytes (the count is
the model's assumption), per-candidate acceptance `2^-100`. -/
theorem idealised_instance :
    patWeight (1 / (2 : ℚ) ^ 100) (fun _ : Fin (2 ^ 446520) => false) ≤ 1 / (2 : ℚ) ^ (446520 - 100) :=
  idealised_no_false_accept_le 446520 100 (by norm_num)

#print axioms not_extractedAt_of_bad_ctx
#print axioms idealised_no_false_accept_le
#print axioms idealised_instance

end AspisE2E.OldPremiseIdealised
end
