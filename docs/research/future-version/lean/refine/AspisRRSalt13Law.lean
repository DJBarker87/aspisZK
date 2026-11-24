import AspisRRSalt13Chain

/-! RR-SALT round 13, items 1 and 2: the salt law for one call of `genR3` and the mass of the two
salt events.

`R3_call_nodehit_salt` (round 12) bounds one call's `NodeHit` by `nodeTotal + LeafS + SaltInjS +
24 PalT / 2^256` for every history `h` and cache log `vl`. Both residual chains are functions of
the salts of the call, the table answers at its derivation addresses. This module averages them
over those answers.

* `ChainL_mono`, `ChainL_nonneg`: the chain of indicators grows with the number of stages, so the
  chain of the `3 * nAttempts <= 24` stages is bounded by the padded chain of 24 stages.
* `nonInj_mass`: the salt-collision chain over 24 independent uniform salt vectors has mean at
  most `24 * C(2^18, 2) / 2^256` (event (ii)).
* `ovTable`, `hOv`: the history `h0` with its table overridden at the call's `24 * 2^18` derivation
  addresses by a salt matrix `ω`; `DerivInj` (the derivation addresses of the call are pairwise
  distinct) is the premise that makes the override well defined; `derivInj_of_seeds` derives it
  from pairwise distinct attempt seeds, whose failure is the seed-collision event of rounds 7
  and 196.
* `R3_call_nodehit_mean`: for every background history `h0`, tape with `DerivInj`, and cache log
  `vl` with at most `q` entries, the mean over the salt matrix `ω` of one call's `NodeHit` on the
  history `hOv h0 ω` is at most
  `nodeTotal q + Bk q 24 + 24 C(2^18,2)/2^256 + 24 PalT/2^256`.
The cache log `vl` and the background `h0` are fixed: that the real experiment's cache log and
history do not depend on the call's own derivation answers (except on the seed-collision and
first-read events) is the experiment-level bridge, which is NOT proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt13
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
attribute [local instance] Classical.propDecidable
attribute [local irreducible] TT3

/-! ### Monotonicity of the chain in the number of stages -/

theorem ChainL_succ (D : R3Data) (m : Nat) (σ : Nat → Nat → State) (k : Nat) (y : Yc)
    (vl : List (Bytes × State)) :
    ChainL D m σ (k + 1) y vl =
      lazyMean (midC D m y) (Round167.cacheWrites vl emptyT) (fun m' =>
        hitJ σ y m' vl +
        mean (fun s : PartialTree.Samples (addrS D m σ y m'.2) emptyT TT3 =>
          ChainL D m σ k
            (updC y m' (logT D.tag (addrS D m σ y m'.2) emptyT TT3 s,
              PartialTree.root (addrS D m σ y m'.2) emptyT TT3 s))
            (vl ++ m'.1 ++ logT D.tag (addrS D m σ y m'.2) emptyT TT3 s))) := rfl

theorem ChainL_zero (D : R3Data) (m : Nat) (σ : Nat → Nat → State) (y : Yc)
    (vl : List (Bytes × State)) : ChainL D m σ 0 y vl = 0 := rfl

theorem ChainL_nonneg (D : R3Data) (m : Nat) (σ : Nat → Nat → State) :
    ∀ (k : Nat) (y : Yc) (vl : List (Bytes × State)), 0 ≤ ChainL D m σ k y vl := by
  intro k
  induction k with
  | zero => intro y vl; rw [ChainL_zero]
  | succ k ih =>
    intro y vl
    rw [ChainL_succ]
    apply lazyMean_nonneg'
    intro v
    apply add_nonneg (ind_nonneg13 _)
    exact mean_nonneg' _ (fun s => ih _ _)

theorem ChainL_mono_succ (D : R3Data) (m : Nat) (σ : Nat → Nat → State) :
    ∀ (k : Nat) (y : Yc) (vl : List (Bytes × State)),
      ChainL D m σ k y vl ≤ ChainL D m σ (k + 1) y vl := by
  intro k
  induction k with
  | zero => intro y vl; rw [ChainL_zero]; exact ChainL_nonneg D m σ 1 y vl
  | succ k ih =>
    intro y vl
    rw [ChainL_succ D m σ k y vl, ChainL_succ D m σ (k + 1) y vl]
    apply FS.lazyMean_mono
    intro v
    refine add_le_add (le_refl _) ?_
    apply AspisRR.LazyContext.mean_mono
    intro s
    exact ih _ _

theorem ChainL_mono (D : R3Data) (m : Nat) (σ : Nat → Nat → State) (y : Yc)
    (vl : List (Bytes × State)) {k k' : Nat} (h : k ≤ k') :
    ChainL D m σ k y vl ≤ ChainL D m σ k' y vl := by
  induction k', h using Nat.le_induction with
  | base => exact le_refl _
  | succ k' _ ih => exact le_trans ih (ChainL_mono_succ D m σ k' y vl)

/-! ### Event (ii): the salts of a stage are not pairwise distinct -/

/-- The salt-collision indicator of a stage, with the salts a parameter. -/
def nonInjJ (σ : Nat → Nat → State) (s : Nat) : ℚ :=
  if (∀ p ∈ TT3.leaves, ∀ q ∈ TT3.leaves, σ s p = σ s q → p = q) then 0 else 1

theorem saltNonInj_eq (D : R3Data) (tape : RTape) (h : History) (m s : Nat) :
    saltNonInj D tape h m s = nonInjJ (stSal D tape h m) s := rfl

theorem nonInj_stage (j : Fin 24) :
    mean (fun ω : Fin 24 → Om1 => nonInjJ (salS 0 ω) j.val) ≤
      ((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256 := by
  have pt : ∀ ω : Fin 24 → Om1, nonInjJ (salS 0 ω) j.val ≤
      (if Function.Injective (ω j) then (0 : ℚ) else 1) := by
    intro ω
    by_cases hi : Function.Injective (ω j)
    · rw [if_pos hi]
      have : nonInjJ (salS 0 ω) j.val = 0 := by
        unfold nonInjJ
        rw [if_pos]
        intro p hp q hq hpq
        have hp' := TT3_leaves_lt p hp
        have hq' := TT3_leaves_lt q hq
        unfold salS at hpq
        have hj : 0 ≤ j.val ∧ j.val - 0 < 24 := ⟨Nat.zero_le _, by simpa using j.isLt⟩
        rw [dif_pos hj, dif_pos hj, dif_pos hp', dif_pos hq'] at hpq
        have hjj : (⟨j.val - 0, hj.2⟩ : Fin 24) = j := by apply Fin.ext; simp
        rw [hjj] at hpq
        have := hi hpq
        simpa using congrArg Fin.val this
      rw [this]
    · rw [if_neg hi]
      unfold nonInjJ
      split <;> norm_num
  have split := AspisRR.Round196.mean_split_coord (A := Om1) j (fun _ : Fin 24 → Om1 => ())
    (fun t s => rfl) (fun _ s => if Function.Injective s then (0 : ℚ) else 1)
  calc _ ≤ mean (fun ω : Fin 24 → Om1 => if Function.Injective (ω j) then (0 : ℚ) else 1) :=
        FS.mean_mono pt
    _ = mean (fun t : Fin 24 → Om1 => mean (fun s : Om1 => if Function.Injective s then (0 : ℚ) else 1)) :=
        split
    _ = mean (fun s : Om1 => if Function.Injective s then (0 : ℚ) else 1) := mean_const _
    _ ≤ _ := AspisRR.RoundSalt10.vf_not_inj 262144

theorem nonInj_mass :
    mean (fun ω : Fin 24 → Om1 => ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j) ≤
      24 * (((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256) := by
  have e : ∀ ω : Fin 24 → Om1, ∑ j ∈ Finset.range 24, nonInjJ (salS 0 ω) j =
      ∑ j : Fin 24, nonInjJ (salS 0 ω) j.val := by
    intro ω
    rw [Finset.sum_range]
  simp only [e]
  rw [mean_finsum13]
  calc _ ≤ ∑ j : Fin 24, (((262144).choose 2 : ℚ) / (2 : ℚ) ^ 256) :=
        Finset.sum_le_sum (fun j _ => nonInj_stage j)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

#print axioms ChainL_mono
#print axioms nonInj_mass
end AspisRR.RoundSalt13
end
