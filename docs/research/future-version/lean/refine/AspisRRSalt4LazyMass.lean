import AspisRRSalt4Lazy

/-! RR-SALT round 4, item 3 (first piece, probabilistic part): the real touch arm of `genR2`
against the lazily sampled oracle.

`lazy_touch_arm2`: for every campaign `C`, decoder `D`, call `m0 < n` and count `K` such that, for
every complete oracle and every seed vector, the view before call `m0` has at most `K`
adversary-origin entries,
`mean_t Round154.mass (genR2 P acc (tapeOf t) C D) (TouchObs P m0 (tapeOf t m0)) <= 8 K / (2^256 - 1)`,
the mean over the `8 n` independent uniform non-zero seeds. It is `real_touch_arm2` (fixed
oracle) lifted by round 195's `lazyMean_family_bound` and the deterministic implication
`touch_obs_view`. The multiplier is the number `8` of attempts per call; no family factor. The
count `K` constrains neither the queries nor the submission of the adversary.

Scope: adversary-origin entries before the sampler segment of call `m0` (see `TouchObs`). It
is not the whole Outside event, and it is not transported to the model's `genN`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt4
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3
attribute [local instance] Classical.propDecidable

theorem lazy_touch_arm2 {n : Nat} (P : PubData) (acc : AccFn) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (m0 : Nat) (hm : m0 < n) (K : Nat)
    (budget : ∀ (H : Bytes → State) (t : Fin (8 * n) → RoundSalt2.NZ),
      (advEntries (viewG (callCodeR2 P acc) P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C
        Round168.Fixed.initial m0)).length ≤ K) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      Round154.mass (genR2 P acc (AspisRR.RoundSalt3.tapeOf t) C D)
        (TouchObs P m0 (AspisRR.RoundSalt3.tapeOf t m0))) ≤ (8 * K : ℚ) / ((2 : ℚ)^256 - 1) := by
  refine AspisRR.Round195.lazyMean_family_bound
    (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      Round104.materialize (genR2 P acc (AspisRR.RoundSalt3.tapeOf t) C D))
    (fun _ => emptyTable)
    (fun t r => if TouchObs P m0 (AspisRR.RoundSalt3.tapeOf t m0) r.2 then (1 : ℚ) else 0)
    ((8 * K : ℚ) / ((2 : ℚ)^256 - 1)) ?_
  intro H
  have ce : complete emptyTable H = H := by funext a; rfl
  have pt : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (if TouchObs P m0 (AspisRR.RoundSalt3.tapeOf t m0)
        (eval (complete emptyTable H) (Round104.materialize
          (genR2 P acc (AspisRR.RoundSalt3.tapeOf t) C D))).2 then (1 : ℚ) else 0) ≤
      (if ∃ q ∈ advEntries (viewG (callCodeR2 P acc) P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C
            Round168.Fixed.initial m0),
          ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144),
            q = addrR P m0 (AspisRR.RoundSalt3.tapeOf t m0) k f i
        then (1 : ℚ) else 0) := by
    intro t
    rw [ce, Round104.materialize_eval]
    by_cases hT : TouchObs P m0 (AspisRR.RoundSalt3.tapeOf t m0)
        (run H (genR2 P acc (AspisRR.RoundSalt3.tapeOf t) C D))
    · rw [if_pos hT]
      have := touch_obs_view (callCodeR2 P acc) P acc (AspisRR.RoundSalt3.tapeOf t) H m0 C D hm hT
      obtain ⟨q, hq, hk⟩ := this
      rw [if_pos ⟨q, hq, hk⟩]
    · rw [if_neg hT]
      split <;> norm_num
  refine le_trans (FS.mean_mono pt) ?_
  exact real_touch_arm2 P acc C H m0 hm K (fun t => budget H t)

#print axioms lazy_touch_arm2
end AspisRR.RoundSalt4
end
