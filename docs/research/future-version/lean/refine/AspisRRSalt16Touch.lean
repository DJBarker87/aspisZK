import AspisRRSalt16Len
import AspisRRSalt15Camp

/-! RR-SALT round 16, item 2: TouchLab for `genR3` itself, both arms at once, in `viewS` form.

`NoTouch D tape m L` says no entry of `L` has a derivation address of call `m` as its key. For
`genR3` the event `not NoTouch` on the view before call `m` is the union of two arms:

* the adversary-origin arm: an entry the adversary queried is a derivation address of call `m`;
* the earlier-calls arm: an honest read of an earlier call (its sampler segment or its code log) is
  a derivation address of call `m`.

Both are handled by the same argument, with every entry charged at its own seed-guess probability.
A derivation address of call `m`, attempt `k`, any family and leaf, ends in the seed of attempt `k`
of call `m` (`addrR_suffix`), so an entry that equals one has its key suffix equal to that seed.
The view of `genR3` before call `m` does not depend on the seeds of call `m`
(`viewR3_congr`, the oracle override below does not read them either), so for each of the eight
seed coordinates of call `m` the mass that the seed lies in the list of the first `Qv` key
suffixes of the view is at most `Qv / (2^256 - 1)` (round 2's `adaptive_seed_guess`). The view
length `Qv` is the budget of the view-length theorem (`Len`); honest reads are charged one
seed-guess term each, `1 / (2^256 - 1)`, never at `capMax`. No `WOK` premise.

The canonG = canonS bridge of round 15's `genR3_touch_arm` (the arm in round 4's `viewG` form,
adversary entries only) is not needed: the argument runs directly on `viewS`, the view that
`R3_experiment_call_nodehit` and `campaign_nodehit_mean` use, and covers all entries.

The oracle seen by the view is the background `ovExc` (the oracle `K` with the answers `w` at the
derivation addresses of all calls but `m`), which is what `ovAll_eq` and `noTouch_ov_iff` reduce the
event to under global address injectivity. `ovExc_tape`: `ovExc` does not read the tape at call
`m`, provided the derivation addresses of the other calls are pairwise distinct (`GuardM`, a
condition on the seeds of the other calls, so it is itself invariant under changing a coordinate of
call `m`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt16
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
open AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6 AspisRR.RoundSalt15
attribute [local instance] Classical.propDecidable

/-- The derivation addresses of the calls other than `m` are pairwise distinct. -/
def GuardM {n : Nat} (D : R3Data) (tape : RTape) (m : Fin n) : Prop :=
  ∀ x y : Fin n × (Fin 24 × Fin 262144), x.1 ≠ m → y.1 ≠ m →
    derivAll D tape x = derivAll D tape y → x = y

theorem derivAll_agree {n : Nat} (D : R3Data) (tape tape' : RTape) (m : Fin n)
    (hag : ∀ j : Nat, j ≠ m.val → tape j = tape' j) (x : Fin n × (Fin 24 × Fin 262144))
    (hx : x.1 ≠ m) : derivAll D tape x = derivAll D tape' x := by
  have : x.1.val ≠ m.val := fun h => hx (Fin.ext h)
  unfold derivAll derivA
  rw [hag x.1.val this]

theorem guardM_congr {n : Nat} (D : R3Data) (tape tape' : RTape) (m : Fin n)
    (hag : ∀ j : Nat, j ≠ m.val → tape j = tape' j) :
    GuardM D tape m ↔ GuardM D tape' m := by
  constructor
  · intro g x y hx hy e
    exact g x y hx hy (by rw [derivAll_agree D tape tape' m hag x hx,
      derivAll_agree D tape tape' m hag y hy]; exact e)
  · intro g x y hx hy e
    exact g x y hx hy (by rw [← derivAll_agree D tape tape' m hag x hx,
      ← derivAll_agree D tape tape' m hag y hy]; exact e)

/-- The background oracle does not read the tape at call `m`, on a tape whose other calls have
distinct derivation addresses. -/
theorem ovExc_tape {n : Nat} (D : R3Data) (tape tape' : RTape) (m : Fin n) (K : Bytes → State)
    (w : Fin n → Fin 24 → Om1) (hg : GuardM D tape m)
    (hag : ∀ j : Nat, j ≠ m.val → tape j = tape' j) :
    ovExc D tape m K w = ovExc D tape' m K w := by
  funext a
  unfold ovExc
  by_cases hex : ∃ x : Fin n × (Fin 24 × Fin 262144), x.1 ≠ m ∧ derivAll D tape x = a
  · have hex' : ∃ x : Fin n × (Fin 24 × Fin 262144), x.1 ≠ m ∧ derivAll D tape' x = a := by
      obtain ⟨x, h1, h2⟩ := hex
      exact ⟨x, h1, by rw [← derivAll_agree D tape tape' m hag x h1]; exact h2⟩
    rw [dif_pos hex, dif_pos hex']
    have s1 := Classical.choose_spec hex
    have s2 := Classical.choose_spec hex'
    have e : Classical.choose hex' = Classical.choose hex := by
      apply hg _ _ s2.1 s1.1
      rw [derivAll_agree D tape tape' m hag _ s2.1, s2.2, s1.2]
    rw [e]
  · have hex' : ¬ ∃ x : Fin n × (Fin 24 × Fin 262144), x.1 ≠ m ∧ derivAll D tape' x = a := by
      rintro ⟨x, h1, h2⟩
      exact hex ⟨x, h1, by rw [derivAll_agree D tape tape' m hag x h1]; exact h2⟩
    rw [dif_neg hex, dif_neg hex']

/-- The seed suffix of every derivation address of call `m` is the seed of its attempt. -/
theorem derivA_suffix (D : R3Data) (tape : RTape) (m : Nat) (ju : Fin 24 × Fin 262144) :
    AspisRR.Round123.seedSuffix (derivA D tape m ju) = bytes (tape m (ju.1.val / 3)) :=
  addrR_suffix D.P m (tape m) (ju.1.val / 3) (fin3 ju.1.val) ju.2

/-- The background view before call `m`, on the seeds `t`, the answers `w` and the oracle `H`
outside the derivation addresses; `[]` when `GuardM` fails. -/
def bgView {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State) (m : Fin n)
    (w : Fin n → Fin 24 → Om1) (t : Fin (8 * n) → RoundSalt2.NZ) : List (Bytes × State) :=
  if GuardM D (tapeOf t) m then
    (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t))
      (ovExc D (tapeOf t) m H w) C m.val).1
  else []

theorem bgView_inv {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State) (m : Fin n)
    (w : Fin n → Fin 24 → Om1) (j : Fin (8 * n)) (hj : j.val / 8 = m.val)
    (t : Fin (8 * n) → RoundSalt2.NZ) (s : RoundSalt2.NZ) :
    bgView D C H m w (Function.update t j s) = bgView D C H m w t := by
  have hag : ∀ j' : Nat, j' ≠ m.val → tapeOf (Function.update t j s) j' = tapeOf t j' :=
    fun j' hne => tapeOf_update_ne t j s j' (by omega)
  have hag' : ∀ j' : Nat, j' ≠ m.val → tapeOf t j' = tapeOf (Function.update t j s) j' :=
    fun j' hne => (hag j' hne).symm
  unfold bgView
  by_cases g : GuardM D (tapeOf t) m
  · have g' : GuardM D (tapeOf (Function.update t j s)) m :=
      (guardM_congr D _ _ m hag').mp g
    rw [if_pos g, if_pos g', ← ovExc_tape D (tapeOf t) (tapeOf (Function.update t j s)) m H w g hag']
    exact congrArg Prod.fst (viewR3_congr D (tapeOf (Function.update t j s)) (tapeOf t)
      (ovExc D (tapeOf t) m H w) C m.val (fun j' lt => hag j' (by omega)))
  · have g' : ¬ GuardM D (tapeOf (Function.update t j s)) m :=
      fun h => g ((guardM_congr D _ _ m hag').mpr h)
    rw [if_neg g, if_neg g']

theorem bgView_length {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State) (m : Fin n)
    (w : Fin n → Fin 24 → Om1) (Qv : Nat)
    (budget : ∀ (K : Bytes → State) (t : Fin (8 * n) → RoundSalt2.NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv)
    (t : Fin (8 * n) → RoundSalt2.NZ) : (bgView D C H m w t).length ≤ Qv := by
  unfold bgView
  split
  · exact budget _ t
  · simp

/-- TouchLab for `genR3`, background form: for fixed answers `w` at the derivation addresses of the
other calls and any fixed oracle `H` elsewhere, over the `8 n` uniform non-zero seeds the mass that
the (guarded) view before call `m` contains a derivation address of call `m` is at most
`8 Qv / (2^256 - 1)`, `Qv` a bound on the view length. -/
theorem touch_bg_mean {n : Nat} (D : R3Data) (C : CampN n) (H : Bytes → State) (m : Fin n)
    (w : Fin n → Fin 24 → Om1) (Qv : Nat)
    (budget : ∀ (K : Bytes → State) (t : Fin (8 * n) → RoundSalt2.NZ),
      (viewS (sampleR D.P D.acc (tapeOf t)) (callCodeR3 D (tapeOf t)) K C m.val).1.length ≤ Qv) :
    mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
      if ∃ e ∈ bgView D C H m w t, ∃ ju, derivA D (tapeOf t) m.val ju = e.1 then (1 : ℚ)
      else 0) ≤ (8 * Qv : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
  let V : (Fin (8 * n) → RoundSalt2.NZ) → List (Bytes × State) := bgView D C H m w
  let qs : List (Bytes × State) → List Bytes :=
    fun v => (v.map (fun e => AspisRR.Round123.seedSuffix e.1)).take Qv
  let J : Fin 8 → Fin (8 * n) := fun k => idxF m.val k.val m.isLt k.isLt
  have pt : ∀ t : Fin (8 * n) → RoundSalt2.NZ,
      (if ∃ e ∈ V t, ∃ ju, derivA D (tapeOf t) m.val ju = e.1 then (1 : ℚ) else 0) ≤
        ∑ k : Fin 8, (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) := by
    intro t
    by_cases h : ∃ e ∈ V t, ∃ ju, derivA D (tapeOf t) m.val ju = e.1
    · rw [if_pos h]
      obtain ⟨e, he, ju, hju⟩ := h
      have hk : ju.1.val / 3 < 8 := by have := ju.1.isLt; omega
      have hmem : AspisRR.Round123.seedSuffix e.1 ∈ qs (V t) := by
        simp only [qs]
        rw [List.take_of_length_le (by rw [List.length_map]; exact bgView_length D C H m w Qv budget t)]
        exact List.mem_map_of_mem (f := fun e : Bytes × State => AspisRR.Round123.seedSuffix e.1) he
      have hs : bytes (t (J ⟨ju.1.val / 3, hk⟩)).1 = AspisRR.Round123.seedSuffix e.1 := by
        rw [← hju, derivA_suffix]
        congr 1
        exact (tapeOf_at t m.val _ m.isLt hk).symm
      have h1 : (if ∃ q ∈ qs (V t), bytes (t (J ⟨ju.1.val / 3, hk⟩)).1 = q then (1 : ℚ) else 0) = 1 := by
        rw [if_pos ⟨_, hmem, hs⟩]
      have := Finset.single_le_sum
        (f := fun k : Fin 8 => (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ ⟨ju.1.val / 3, hk⟩)
      simp only [h1] at this
      exact this
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have per : ∀ k : Fin 8,
      mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) ≤
        (Qv : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
    intro k
    exact RoundSalt2.adaptive_seed_guess (J k) V
      (fun t s => bgView_inv D C H m w (J k) (by simp only [J, idxF]; omega) t s)
      qs Qv (fun v => by simp only [qs]; exact List.length_take_le _ _)
  calc _ ≤ mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        ∑ k : Fin 8, (if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0)) :=
        FS.mean_mono pt
    _ = ∑ k : Fin 8, mean (fun t : Fin (8 * n) → RoundSalt2.NZ =>
        if ∃ q ∈ qs (V t), bytes (t (J k)).1 = q then (1 : ℚ) else 0) := by
        simp only [mean, Finset.sum_div]
        rw [Finset.sum_comm]
    _ ≤ ∑ _k : Fin 8, (Qv : ℚ) / ((2 : ℚ) ^ 256 - 1) := Finset.sum_le_sum (fun k _ => per k)
    _ = (8 * Qv : ℚ) / ((2 : ℚ) ^ 256 - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

#print axioms ovExc_tape
#print axioms bgView_inv
#print axioms touch_bg_mean

end AspisRR.RoundSalt16
end
