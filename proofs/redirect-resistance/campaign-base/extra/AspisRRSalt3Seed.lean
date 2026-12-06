import AspisRRSalt3View

/-! RR-SALT round 3, item 2 (seed independence, probabilistic part) for the real run `genR`:
the premise `inv` of round 2's `adaptive_seed_guess` is DISCHARGED for the real run, and the
touch arm of the real fixture follows.

The seeds of the `n` calls with eight attempts each are a vector `t : Fin (8 n) -> NZ` of
independent uniform non-zero seeds (round 2); `tapeOf t` is the tape of the real run (seed of
attempt `k` of call `m` is `t (8 m + k)`; out-of-range coordinates are the zero seed, never used
by a campaign of `n` calls).

* `tapeOf_update_ne`, `view_inv_real`: changing ONE coordinate `8 m0 + k` of the seed vector
  (any attempt `k < 8` of call `m0`) does not change the view before call `m0` of the real run
  (`viewR`, a prefix of the real game's log, `view_prefix`): `inv` of `adaptive_seed_guess`.
* `real_touch_arm`: for every oracle `H`, campaign `C` and call `m0 < n`, given a count budget
  `K` on the number of adversary-origin entries of the view before call `m0`, the mass over the
  seed vector of the event "some adversary-origin entry before call `m0` is a real salt address
  (any attempt, any of the three families, any leaf index) of call `m0`" is at most
  `8 K / (2^256 - 1)`: at most eight attempts per call, each guessing its seed with mass
  `K / (2^256 - 1)`; no factor for the three families (they share the attempt's seed).

Scope, exactly. This is a statement for a fixed complete oracle `H` (the tape mean is not
interchanged with the lazily sampled oracle here: that is the round 195 step, not redone). The
budget `K` is a count of adversary entries, not a restriction on which queries the adversary
makes. The event concerns adversary-origin entries before call `m0` only; it is not the whole
Outside event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt3
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The tape of the real run from a vector of `8 n` seeds. -/
def tapeOf {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ) : RTape :=
  fun m k => if h : k < 8 ∧ 8 * m + k < 8 * n then (t ⟨8 * m + k, h.2⟩).1
    else RoundSalt2.zeroSeed

/-- The flat coordinate of attempt `k` of call `m`. -/
def idxF {n : Nat} (m k : Nat) (hm : m < n) (hk : k < 8) : Fin (8 * n) :=
  ⟨8 * m + k, by omega⟩

theorem tapeOf_at {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ) (m k : Nat) (hm : m < n)
    (hk : k < 8) : tapeOf t m k = (t (idxF m k hm hk)).1 := by
  have h : k < 8 ∧ 8 * m + k < 8 * n := ⟨hk, by omega⟩
  simp only [tapeOf, dif_pos h, idxF]

/-- A change of one coordinate of the seed vector changes the tape only on the call that owns
the coordinate. -/
theorem tapeOf_update_ne {n : Nat} (t : Fin (8 * n) → RoundSalt2.NZ) (j : Fin (8 * n))
    (s : RoundSalt2.NZ) (m' : Nat) (hne : j.val / 8 ≠ m') :
    tapeOf (Function.update t j s) m' = tapeOf t m' := by
  funext k
  by_cases h : k < 8 ∧ 8 * m' + k < 8 * n
  · simp only [tapeOf, dif_pos h, Function.update_apply]
    rw [if_neg]
    intro e
    have := congrArg Fin.val e
    simp only at this
    omega
  · simp only [tapeOf, dif_neg h]

/-- `inv` of `adaptive_seed_guess` for the real run: the view before call `m0` does not depend on
any one seed coordinate of call `m0`. -/
theorem view_inv_real {n : Nat} (P : PubData) (acc : AccFn) (C : CampN n) (H : Bytes → State)
    (m0 : Nat) (j : Fin (8 * n)) (hj : j.val / 8 = m0) (t : Fin (8 * n) → RoundSalt2.NZ)
    (s : RoundSalt2.NZ) :
    viewR P acc (tapeOf (Function.update t j s)) H 0 C Round168.Fixed.initial m0 =
      viewR P acc (tapeOf t) H 0 C Round168.Fixed.initial m0 :=
  viewR_congr P acc _ _ H m0 (fun j' lt =>
    tapeOf_update_ne t j s j' (by omega)) C 0 _ rfl

/-- The touch arm of the real fixture, discharged against the view of the real run. -/
theorem real_touch_arm {n : Nat} (P : PubData) (acc : AccFn) (C : CampN n) (H : Bytes → State)
    (m0 : Nat) (hm : m0 < n) (K : Nat)
    (budget : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (advEntries (viewR P acc (tapeOf t) H 0 C Round168.Fixed.initial m0)).length ≤ K) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      if ∃ q ∈ advEntries (viewR P acc (tapeOf t) H 0 C Round168.Fixed.initial m0),
          ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), q = addrR P m0 (tapeOf t m0) k f i
      then (1 : ℚ) else 0) ≤ (8 * K : ℚ) / ((2 : ℚ)^256 - 1) := by
  let V : (Fin (8 * n) → RoundSalt2.NZ) → List (Bytes × State) × List VisitTrace.Origin :=
    fun t => viewR P acc (tapeOf t) H 0 C Round168.Fixed.initial m0
  let qs : List (Bytes × State) × List VisitTrace.Origin → List Bytes :=
    fun v => ((advEntries v).map AspisRR.Round123.seedSuffix).take K
  let J : Fin 8 → Fin (8 * n) := fun k => idxF m0 k hm k.isLt
  have pt : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (if ∃ q ∈ advEntries (V t),
          ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), q = addrR P m0 (tapeOf t m0) k f i
        then (1 : ℚ) else 0) ≤
        ∑ k : Fin 8, (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) := by
    intro t
    by_cases h : ∃ q ∈ advEntries (V t),
        ∃ (k : Fin 8) (f : Fin 3) (i : Fin 262144), q = addrR P m0 (tapeOf t m0) k f i
    · rw [if_pos h]
      obtain ⟨q, hq, k, f, i, hqe⟩ := h
      have hmem : AspisRR.Round123.seedSuffix q ∈ qs (V t) := by
        simp only [qs]
        rw [List.take_of_length_le (by rw [List.length_map]; exact budget t)]
        exact List.mem_map_of_mem hq
      have hs : bytes (t (J k)).1 = AspisRR.Round123.seedSuffix q := by
        rw [hqe, addrR_suffix]
        congr 1
        exact (tapeOf_at t m0 k hm k.isLt).symm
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
      (fun t s => view_inv_real P acc C H m0 (J k) (by simp only [J, idxF]; omega) t s)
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

#print axioms tapeOf_update_ne
#print axioms view_inv_real
#print axioms real_touch_arm
end AspisRR.RoundSalt3
end
