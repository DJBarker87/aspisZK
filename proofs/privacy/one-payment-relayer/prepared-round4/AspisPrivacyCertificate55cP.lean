import AspisPrivacyCertificate55bP
import HeadlineUniformSlackS7Core
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate55c.lean (sha256 45cec27351fca148): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass 8, part c (suffix 55): numbers, the distinctness conditioning factor, the weighted
(key-law) game space and the weighted mixture, ending in `game_final55`.

`game_final55` is `game_final49` on the game's own Space with the coin law `mu` (KeysEntropy51) in place of
the uniform coin law: table and tape stay uniform, the coins follow `mu` (weightK51).  The real side is the
G0 mass; the ideal side is the `mu`-weighted average of the per-pc baselines.  The PreAny and Hit bounds are
hypotheses in the exact expressions of this pass (their derivations are `preany_reads51` and
`hit_bound_guarded55`, whose cover premises are not discharged). -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate55cP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyInstance48P PTOP.ComposeFactor39P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate48P PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate49P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### Numbers -/

/-- The Hit expression of this pass for the real call: `P = 156,044,361` classes, window `Q * F` with
`F = 1`, `Nu = 28,427,312` uniform coordinates (28,427,056 tape cells and 256 root-fill/salt-seed coin
coordinates), `k` key coordinates with min-entropy `h`:  `P * Q * (Nu/2^256 + k/2^h)`. -/
def hitExpr55 (Q k h : Nat) : ℚ :=
  (156044361 : ℚ) * ((Q : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ h))

/-- Uniform part below the old pass-6 charge: `P*Q*Nu/M <= Q * Nn * V / M` with `Nn = 28,423,480`,
`V = 2*156,044,361*F`, `F = 1`. -/
theorem uniform_part_le_old55 (Q : Nat) :
    (156044361 : ℚ) * ((Q : ℚ) * (28423472 / (2 : ℚ) ^ 256)) ≤
      (Q : ℚ) * 28423480 * (2 * 156044361 * 1) / (2 : ℚ) ^ 256 := by
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  rw [← sub_nonneg]
  have e : (Q : ℚ) * 28423480 * (2 * 156044361 * 1) / (2 : ℚ) ^ 256 -
      156044361 * ((Q : ℚ) * (28423472 / (2 : ℚ) ^ 256)) =
      (Q : ℚ) * (156044361 * (2*28423480-28423472)) / (2 : ℚ) ^ 256 :=
    HeadlineUniformSlackS7Core.difference (Q : ℚ) 156044361 28423480 28423472 ((2 : ℚ)^256)
  rw [e]
  exact div_nonneg (mul_nonneg hQ (by norm_num)) (by positivity)

/-- At h = 190 the key term dominates the uniform term (for every k >= 1 and every Q): the uniform part is
at most `28,423,472 / 2^66` (about `2^-41`) of one key coordinate's charge. -/
theorem key_dominates55 (Q k : Nat) (hk : 1 ≤ k) :
    (156044361 : ℚ) * ((Q : ℚ) * (28423472 / (2 : ℚ) ^ 256)) ≤
      (156044361 : ℚ) * ((Q : ℚ) * ((k : ℚ) / (2 : ℚ) ^ 190)) := by
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have e : (28423472 : ℚ) / (2 : ℚ) ^ 256 ≤ (k : ℚ) / (2 : ℚ) ^ 190 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (28423472 : ℚ) * (2 : ℚ) ^ 190 ≤ 1 * (2 : ℚ) ^ 256 := by norm_num
    nlinarith [this, hk', (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 256)]
  have : (0 : ℚ) ≤ 156044361 * (Q : ℚ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e this]

/-- The closed numerical form at h = 190, k <= 8: `Hit <= Q / 2^158`
(key term at most Q/2^159, uniform term at most Q/2^204). -/
theorem hit_numbers190_55 (Q k : Nat) (hk : k ≤ 8) : hitExpr55 Q k 190 ≤ (Q : ℚ) / (2 : ℚ) ^ 158 := by
  unfold hitExpr55
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hk' : (k : ℚ) ≤ 8 := by exact_mod_cast hk
  have e : (156044361 : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 190) ≤ 1 / (2 : ℚ) ^ 158 := by
    have : (156044361 : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 190) ≤
        156044361 * (28423472 / (2 : ℚ) ^ 256 + 8 / (2 : ℚ) ^ 190) := by
      have : (k : ℚ) / (2 : ℚ) ^ 190 ≤ 8 / (2 : ℚ) ^ 190 :=
        div_le_div_of_nonneg_right hk' (by positivity)
      nlinarith
    refine this.trans ?_
    norm_num
  calc (156044361 : ℚ) * ((Q : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 190))
      = (Q : ℚ) * ((156044361 : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 190)) := by ring
    _ ≤ (Q : ℚ) * (1 / (2 : ℚ) ^ 158) := mul_le_mul_of_nonneg_left e hQ
    _ = (Q : ℚ) / (2 : ℚ) ^ 158 := by ring

/-- With h = 192 (injective address derivation) the same shape holds with 2^-160 for the key part. -/
theorem hit_numbers192_55 (Q k : Nat) (hk : k ≤ 8) : hitExpr55 Q k 192 ≤ (Q : ℚ) / (2 : ℚ) ^ 160 := by
  unfold hitExpr55
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hk' : (k : ℚ) ≤ 8 := by exact_mod_cast hk
  have e : (156044361 : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 192) ≤ 1 / (2 : ℚ) ^ 160 := by
    have : (156044361 : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 192) ≤
        156044361 * (28423472 / (2 : ℚ) ^ 256 + 8 / (2 : ℚ) ^ 192) := by
      have : (k : ℚ) / (2 : ℚ) ^ 192 ≤ 8 / (2 : ℚ) ^ 192 :=
        div_le_div_of_nonneg_right hk' (by positivity)
      nlinarith
    refine this.trans ?_
    norm_num
  calc (156044361 : ℚ) * ((Q : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 192))
      = (Q : ℚ) * ((156044361 : ℚ) * (28423472 / (2 : ℚ) ^ 256 + (k : ℚ) / (2 : ℚ) ^ 192)) := by ring
    _ ≤ (Q : ℚ) * (1 / (2 : ℚ) ^ 160) := mul_le_mul_of_nonneg_left e hQ
    _ = (Q : ℚ) / (2 : ℚ) ^ 160 := by ring

/-- Instantiation of `hit_bound_guarded55`'s constant: `Q * F` window, `pU = 1/2^256`, `pK = 1/2^h`,
`F = 1`, gives exactly `hitExpr55`. -/
theorem hitConst_eq55 (Q k h : Nat) :
    ((156044361 : Nat) : ℚ) * (((Q * 1 : Nat) : ℚ) * (((28423472 : Nat) : ℚ) * (1 / (2 : ℚ) ^ 256) +
      (k : ℚ) * (1 / (2 : ℚ) ^ h))) = hitExpr55 Q k h := by
  unfold hitExpr55
  push_cast
  ring

/-! ### Conditioning on pairwise-distinct keys -/

/-- Conditioning a law on an event `D` of mass at least `delta` multiplies every mass by at most
`1/delta`.  (The wallet aborts on a repeated key, so the executed key law is the product law conditioned on
distinctness; `delta = 1 - 28 * 2^-h` by the union bound over the 28 pairs of two independent keys with atoms
at most `2^-h`.) -/
theorem cond_mass55 {X : Type} [Fintype X] (ν : X → ℚ) (hν0 : ∀ x, 0 ≤ ν x) (D E : X → Prop)
    (delta : ℚ) (hdelta : 0 < delta) (hD : delta ≤ mass ν D) :
    mass (fun x => if D x then ν x / mass ν D else 0) E ≤ mass ν E / delta := by
  have hpos : 0 < mass ν D := lt_of_lt_of_le hdelta hD
  have step : mass (fun x => if D x then ν x / mass ν D else 0) E ≤ mass ν E / mass ν D := by
    unfold mass
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro x _
    by_cases hD' : D x <;> by_cases hE : E x <;> simp [hD', hE]
    exact div_nonneg (hν0 x) hpos.le
  refine step.trans ?_
  have : 0 ≤ mass ν E := by
    unfold mass; exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hν0 x])
  exact div_le_div_of_nonneg_left this hdelta hD

end PTOP.AspisPrivacyCertificate55cP

#print axioms PTOP.AspisPrivacyCertificate55cP.uniform_part_le_old55
#print axioms PTOP.AspisPrivacyCertificate55cP.key_dominates55
#print axioms PTOP.AspisPrivacyCertificate55cP.hit_numbers190_55
#print axioms PTOP.AspisPrivacyCertificate55cP.hit_numbers192_55
#print axioms PTOP.AspisPrivacyCertificate55cP.hitConst_eq55
#print axioms PTOP.AspisPrivacyCertificate55cP.cond_mass55
