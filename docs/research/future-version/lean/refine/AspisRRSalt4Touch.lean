import AspisRRSalt4View
import AspisRRSalt3Seed

/-! RR-SALT round 4, item 1 (re-proved results): the real touch arm for any published code with
the congruence property, and for `genR2` (the exhausted call publishes nothing).

`real_touch_armG` is round 3's `real_touch_arm` with the code `callCodeR` replaced by an
arbitrary code family `cc` satisfying `hcc` (it reads the tape only at its own call index).
`real_touch_arm2` is the instance `cc := callCodeR2 P acc`, with `hcc := callCodeR2_congr`.
Statement unchanged otherwise: for a fixed complete oracle `H`, a campaign `C`, a call `m0 < n`,
and a count budget `K` on the adversary-origin entries of the view before call `m0`, the mass over
the `8 n` independent uniform non-zero seeds of "some adversary-origin entry before call `m0` is a
real salt address of call `m0` (any attempt, family, leaf index)" is at most `8 K / (2^256 - 1)`.
The multiplier `8` is the number of attempts of call `m0`; there is no family factor. The count
`K` does not restrict what the adversary queries or submits. Scope as in round 3: fixed oracle;
adversary-origin entries before call `m0`. -/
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

/-- `inv` of `adaptive_seed_guess` for the real run: the view before call `m0` does not depend on
any one seed coordinate of call `m0`. -/
theorem view_inv_G (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (hcc : ∀ (tape tape' : RTape) (H : Bytes → State) (seed : Fin 1) (hx : History),
      tape hx.replies.length = tape' hx.replies.length →
      eval H (cc tape seed Round155.fixedPublic hx) =
        eval H (cc tape' seed Round155.fixedPublic hx))
    {n : Nat} (P : PubData) (acc : AccFn) (C : CampN n) (H : Bytes → State)
    (m0 : Nat) (j : Fin (8 * n)) (hj : j.val / 8 = m0) (t : Fin (8 * n) → RoundSalt2.NZ)
    (s : RoundSalt2.NZ) :
    viewG cc P acc (AspisRR.RoundSalt3.tapeOf (Function.update t j s)) H 0 C Round168.Fixed.initial m0 =
      viewG cc P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C Round168.Fixed.initial m0 :=
  viewG_congr cc hcc P acc _ _ H m0 (fun j' lt =>
    AspisRR.RoundSalt3.tapeOf_update_ne t j s j' (by omega)) C 0 _ rfl

/-- The touch arm of the real fixture, discharged against the view of the real run. -/
theorem real_touch_armG (cc : RTape → Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (hcc : ∀ (tape tape' : RTape) (H : Bytes → State) (seed : Fin 1) (hx : History),
      tape hx.replies.length = tape' hx.replies.length →
      eval H (cc tape seed Round155.fixedPublic hx) =
        eval H (cc tape' seed Round155.fixedPublic hx))
    {n : Nat} (P : PubData) (acc : AccFn) (C : CampN n) (H : Bytes → State)
    (m0 : Nat) (hm : m0 < n) (K : Nat)
    (budget : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (advEntries (viewG cc P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C Round168.Fixed.initial m0)).length ≤ K) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      if ∃ q ∈ advEntries (viewG cc P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C Round168.Fixed.initial m0),
          ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), q = addrR P m0 (AspisRR.RoundSalt3.tapeOf t m0) k f i
      then (1 : ℚ) else 0) ≤ (8 * K : ℚ) / ((2 : ℚ)^256 - 1) := by
  let V : (Fin (8 * n) → RoundSalt2.NZ) → List (Bytes × State) × List VisitTrace.Origin :=
    fun t => viewG cc P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C Round168.Fixed.initial m0
  let qs : List (Bytes × State) × List VisitTrace.Origin → List Bytes :=
    fun v => ((advEntries v).map AspisRR.Round123.seedSuffix).take K
  let J : Fin 8 → Fin (8 * n) := fun k => AspisRR.RoundSalt3.idxF m0 k hm k.isLt
  have pt : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (if ∃ q ∈ advEntries (V t),
          ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), q = addrR P m0 (AspisRR.RoundSalt3.tapeOf t m0) k f i
        then (1 : ℚ) else 0) ≤
        ∑ k : Fin 8, (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) := by
    intro t
    by_cases h : ∃ q ∈ advEntries (V t),
        ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), q = addrR P m0 (AspisRR.RoundSalt3.tapeOf t m0) k f i
    · rw [if_pos h]
      obtain ⟨q, hq, k, f, i, hqe⟩ := h
      have hmem : AspisRR.Round123.seedSuffix q ∈ qs (V t) := by
        simp only [qs]
        rw [List.take_of_length_le (by rw [List.length_map]; exact budget t)]
        exact List.mem_map_of_mem hq
      have hs : bytes (t (J k)).1 = AspisRR.Round123.seedSuffix q := by
        rw [hqe, addrR_suffix]
        congr 1
        exact (AspisRR.RoundSalt3.tapeOf_at t m0 k hm k.isLt).symm
      have hk : (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) = 1 := by
        rw [if_pos ⟨_, hmem, hs⟩]
      have := Finset.single_le_sum
        (f := fun k : Fin 8 => (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ k)
      simp only [hk] at this
      exact this
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have per : ∀ k : Fin 8,
      mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) ≤
        (K : ℚ) / ((2 : ℚ)^256 - 1) := by
    intro k
    exact RoundSalt2.adaptive_seed_guess (J k) V
      (fun t s => view_inv_G cc hcc P acc C H m0 (J k) (by simp only [J, AspisRR.RoundSalt3.idxF]; omega) t s)
      qs K (fun v => by
        simp only [qs]
        exact List.length_take_le _ _)
  calc _ ≤ mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        ∑ k : Fin 8, (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0)) :=
        FS.mean_mono pt
    _ = ∑ k : Fin 8, mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) := by
        simp only [mean, Finset.sum_div]
        rw [Finset.sum_comm]
    _ ≤ ∑ _k : Fin 8, (K : ℚ) / ((2 : ℚ)^256 - 1) := Finset.sum_le_sum (fun k _ => per k)
    _ = (8 * K : ℚ) / ((2 : ℚ)^256 - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring


/-- The touch arm of `genR2`: the exhausted call publishes nothing. -/
theorem real_touch_arm2 {n : Nat} (P : PubData) (acc : AccFn) (C : CampN n) (H : Bytes → State)
    (m0 : Nat) (hm : m0 < n) (K : Nat)
    (budget : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (advEntries (viewG (callCodeR2 P acc) P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C Round168.Fixed.initial m0)).length
        ≤ K) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      if ∃ q ∈ advEntries (viewG (callCodeR2 P acc) P acc (AspisRR.RoundSalt3.tapeOf t) H 0 C
            Round168.Fixed.initial m0),
          ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), q = addrR P m0 (AspisRR.RoundSalt3.tapeOf t m0) k f i
      then (1 : ℚ) else 0) ≤ (8 * K : ℚ) / ((2 : ℚ)^256 - 1) :=
  real_touch_armG (callCodeR2 P acc) (callCodeR2_congr P acc) P acc C H m0 hm K budget

#print axioms view_inv_G
#print axioms real_touch_armG
#print axioms real_touch_arm2
end AspisRR.RoundSalt4
end
