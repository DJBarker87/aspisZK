import E2EPoolCostFProofs
import E2EPoolCostFAudit
import E2EExtractorCost
import contracts.CoreSliceIteratorModel_poolChunks8_2

/-!
# E2EPoolCostF — failure-aware Poseidon2 cost of the Aeneas Pool (job cost-k, T09)

Phase E of M-F1-7 (`E2EPoolCost`) proved `≤ 64` permutation calls for every ACCEPTED execution of
`processor.process_instruction` (`PoolRun`, `process_instruction … = ok result`).  The reduction
that simulates the Pool also pays for instructions that are rejected, so that count was not enough
(`M-F1-7-RESULT.md` §24 item 2; `E2E-ASSEMBLY.md` §7, T09).

This file proves the count on EVERY outcome.  The counted copy `C.processor.process_instruction`
(generated text, `E2EPoolCostFMirrors`; failure-aware monad, `E2EPoolCostFCore`) satisfies, for every
input `(program_id, accounts, data)`:

`C.processor.process_instruction program_id accounts data 0 = outc (process_instruction program_id accounts data) n`
for some `n ≤ 64`,

i.e. the counted copy has exactly the outcome of the real function and, if that outcome terminates,
it executed at most 64 permutation calls before returning:

* `ok (Ok ())`: accepted;
* `ok (Err e)`: rejected with a `ProgramError` value at any stage;
* `fail e`: an Aeneas failure (panic, overflow, out-of-bounds index …) at any stage;
* `div`: the extracted model diverges; the counted copy diverges too and no count is defined.  This
  lemma does not exclude divergence of the extracted model; see `COST-K-RESULT.md` §1.4.

The only hypothesis is the adopted slice-iterator projection contract `FieldProjection2 view`
(for the three chunks of the note commitment), obtained from the adopted row `poolChunksM31_12`.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace AspisE2E.PoolCostF

open AspisX2 Aeneas Aeneas.Std Result ControlFlow Error
open AspisContracts.CoreSliceIteratorModel

/-- **T09, per instruction.**  Every Pool instruction, whatever its outcome: the counted copy started
at `0` has the same outcome as the real `process_instruction`, with a final count `n ≤ 64`. -/
theorem pool_instruction_cost_any (view : FieldView2) (proj : FieldProjection2 view)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) :
    ∃ n, n ≤ 64 ∧ C.processor.process_instruction program_id accounts data 0
      = outc (processor.process_instruction program_id accounts data) n := by
  obtain ⟨n, h1, h2⟩ := sim_processor_process_instruction view proj program_id accounts data 0
  exact ⟨n, by omega, h2⟩

/-- Accepted (`Ok`) or rejected with a `ProgramError` value (`Err`): count `≤ 64`. -/
theorem pool_instruction_cost_value (view : FieldView2) (proj : FieldProjection2 view)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) (res : core.result.Result Unit solana_program_error.ProgramError)
    (h : processor.process_instruction program_id accounts data = Result.ok res) :
    ∃ n, n ≤ 64 ∧ C.processor.process_instruction program_id accounts data 0
      = Result.ok (.ok res, n) := by
  obtain ⟨n, h1, h2⟩ := pool_instruction_cost_any view proj program_id accounts data
  exact ⟨n, h1, by rw [h2, h, outc_ok]⟩

/-- Aeneas failure at any stage: the counted copy returns the same error with a count `≤ 64`. -/
theorem pool_instruction_cost_fail (view : FieldView2) (proj : FieldProjection2 view)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice Std.U8) (e : Error)
    (h : processor.process_instruction program_id accounts data = Result.fail e) :
    ∃ n, n ≤ 64 ∧ C.processor.process_instruction program_id accounts data 0
      = Result.ok (.error e, n) := by
  obtain ⟨n, h1, h2⟩ := pool_instruction_cost_any view proj program_id accounts data
  exact ⟨n, h1, by rw [h2, h, outc_fail]⟩

/-- One Pool instruction submitted by the adversary, with no condition on its outcome. -/
structure PoolSubmission where
  program_id : solana_pubkey.Pubkey
  accounts : Slice solana_account_info.AccountInfo
  data : Slice Std.U8

/-- The real outcome of the submission. -/
def PoolSubmission.outcome (x : PoolSubmission) :
    Result (core.result.Result Unit solana_program_error.ProgramError) :=
  processor.process_instruction x.program_id x.accounts x.data

/-- Final counter of a counted run (`0` if it diverges). -/
def countOf {α : Type} (r : Result (Except Error α × Nat)) : Nat :=
  match r.match with
  | .ok p => p.2
  | _ => 0

theorem countOf_ok {α : Type} (t : Except Error α) (n : Nat) : countOf (Result.ok (t, n)) = n := by
  simp only [countOf, Result.match.ok]

theorem countOf_div {α : Type} : countOf (Result.div : Result (Except Error α × Nat)) = 0 := by
  simp only [countOf, Result.match.div]

/-- Number of Poseidon2 permutation calls the real Pool code executes on the submission before it
returns: the final counter of the counted copy started at `0` (read off the run itself, no choice;
`0` when the run diverges). -/
def PoolSubmission.count (x : PoolSubmission) : Nat :=
  countOf (C.processor.process_instruction x.program_id x.accounts x.data 0)

/-- Generic form: a counted run with the outcome of `r` at some `n ≤ 64` has `countOf ≤ 64` and
the outcome of `r` at its own count. -/
theorem countOf_spec {α : Type} (m : Result (Except Error α × Nat)) (r : Result α) (n : Nat)
    (hn : n ≤ 64) (h : m = outc r n) : m = outc r (countOf m) ∧ countOf m ≤ 64 := by
  rcases result_trichotomy r with ⟨a, ha⟩ | ⟨e, ha⟩ | ha
  · subst ha; rw [outc_ok] at h; subst h; rw [countOf_ok, outc_ok]; exact ⟨rfl, hn⟩
  · subst ha; rw [outc_fail] at h; subst h; rw [countOf_ok, outc_fail]; exact ⟨rfl, hn⟩
  · subst ha; rw [outc_div] at h; subst h; rw [countOf_div, outc_div]; exact ⟨rfl, by omega⟩

/-- The counted run has the real outcome, and its final count is `count ≤ 64`. -/
theorem PoolSubmission.count_spec (view : FieldView2) (proj : FieldProjection2 view)
    (x : PoolSubmission) :
    C.processor.process_instruction x.program_id x.accounts x.data 0 = outc x.outcome x.count ∧
    x.count ≤ 64 := by
  obtain ⟨n, h1, h2⟩ := pool_instruction_cost_any view proj x.program_id x.accounts x.data
  exact countOf_spec _ _ n h1 h2

theorem PoolSubmission.count_le (view : FieldView2) (proj : FieldProjection2 view)
    (x : PoolSubmission) : x.count ≤ 64 :=
  (x.count_spec view proj).2

/-- The count does not depend on the projection view: it is read off the counted run. Only its
bound uses the adopted contract.  From the adopted row `poolChunksM31_12`. -/
theorem PoolSubmission.count_le_of_chunks (h : poolChunksM31_12) (x : PoolSubmission) :
    x.count ≤ 64 := by
  obtain ⟨view, proj, _⟩ := full_implies_eight2 h
  exact x.count_le view proj

/-! ### Campaign account over all submitted Pool instructions -/

/-- Extractor permutation calls for one submission with their bound: `0` when the extractor is
not run on it.  Packaged with the bound (as `SpendInstance.countBounded`) so that neither the
elaborator nor the kernel ever unfolds the extractor's count (a very large term). -/
def extBounded : Option ExtractorCost.SpendInstance → {n : Nat // n ≤ 8000}
  | none => ⟨0, Nat.zero_le _⟩
  | some s => s.countBounded

def extCount (o : Option ExtractorCost.SpendInstance) : Nat := (extBounded o).1

theorem extCount_le (o : Option ExtractorCost.SpendInstance) : extCount o ≤ 8000 :=
  (extBounded o).2

/-- The instrumented reduction `B = (A, Pool, E)` over a campaign of `k` Pool instructions submitted
by the adversary, ACCEPTED OR NOT.  `sub i` is the `i`-th submission; `ext i` is the spend instance
on which the extractor is run for submission `i` (`none` when it is not run, e.g. a rejected or
non-terminal instruction). -/
structure CampaignRun (k : Nat) where
  sub : Fin k → PoolSubmission
  ext : Fin k → Option ExtractorCost.SpendInstance

/-- Poseidon2 permutation calls of the reduction: the adversary's own `Q_P`, the extractor's counted
calls, and the Pool's counted calls on every submission. -/
def CampaignRun.reductionQueries {k : Nat} (r : CampaignRun k) (Q_P : Nat) : Nat :=
  Q_P + (∑ i, extCount (r.ext i)) + ∑ i, (r.sub i).count

/-- **T09, campaign.**  `Q_P + 8064 k` bounds the reduction's permutation calls, `k` counting every
submitted Pool instruction (accepted, rejected, or failing). -/
theorem CampaignRun.reductionQueries_le (h : poolChunksM31_12) {k : Nat} (r : CampaignRun k)
    (Q_P : Nat) : r.reductionQueries Q_P ≤ Q_P + 8064 * k := by
  unfold CampaignRun.reductionQueries
  have h1 : (∑ i, extCount (r.ext i)) ≤ ∑ _i : Fin k, 8000 :=
    Finset.sum_le_sum fun i _ => extCount_le (r.ext i)
  have h2 : (∑ i, (r.sub i).count) ≤ ∑ _i : Fin k, 64 :=
    Finset.sum_le_sum fun i _ => (r.sub i).count_le_of_chunks h
  have h3 : (∑ _i : Fin k, 8000) = 8000 * k := by simp [mul_comm]
  have h4 : (∑ _i : Fin k, 64) = 64 * k := by simp [mul_comm]
  omega

/-- The account consumed by the campaign theorems: the reduction's Poseidon2 query count `Q_P_tot`
is at most the count of an instrumented reduction run over `k` submitted Pool instructions.  The
identification of one call of `permute_optimized_untraced` (counted by `tick`) with one oracle
query, and of `Q_P` with the adversary's own queries, is the definition of the query-counting
experiment (modelling step M1 in `COST-K-RESULT.md`), not a theorem. -/
def QueryAccountAll (Q_P k Q_P_tot : Nat) : Prop :=
  ∃ r : CampaignRun k, Q_P_tot ≤ r.reductionQueries Q_P

theorem QueryAccountAll.bound {Q_P k Q_P_tot : Nat} (hA : QueryAccountAll Q_P k Q_P_tot)
    (h : poolChunksM31_12) : Q_P_tot ≤ Q_P + 8064 * k := by
  obtain ⟨r, hr⟩ := hA
  exact le_trans hr (r.reductionQueries_le h Q_P)

/-- Non-vacuity: every campaign run gives an account with `Q_P_tot` equal to its own count. -/
theorem QueryAccountAll.of_run {k : Nat} (r : CampaignRun k) (Q_P : Nat) :
    QueryAccountAll Q_P k (r.reductionQueries Q_P) :=
  ⟨r, le_refl _⟩

#print axioms pool_instruction_cost_any
#print axioms pool_instruction_cost_value
#print axioms pool_instruction_cost_fail
#print axioms PoolSubmission.count_spec
#print axioms PoolSubmission.count_le_of_chunks
#print axioms CampaignRun.reductionQueries_le
#print axioms QueryAccountAll.bound
#print axioms sim_processor_process_instruction

end AspisE2E.PoolCostF
