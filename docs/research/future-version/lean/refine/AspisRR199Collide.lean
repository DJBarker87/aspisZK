import AspisRR198Phase
import AspisRR196_195End
import AspisRR170Collision
import AspisRR166SaltedAddresses
import AspisRR160Duplicate

/-! Round 199, item 2: the salt-collision branch for `n` calls.

The staged law of round 198 (`average_mass_staged`) has an injective branch (the `n * 262144`
sampled derivation answers are pairwise distinct) and a non-injective branch. This module

* bounds the mass of the non-injective branch standalone by round 160's
  `duplicateEps (n * 262144) = C(n * 262144, 2) / 2^256` (`noninj_vals_mass`), and
* shows that the branch is CONTAINED in the existing compression collision event of the
  same experiment: for every background oracle and every tape-and-salts coordinate with
  distinct seeds and non-injective salts, `Round56.Collision iv Q` holds of the run of `genN`
  on the pre-sampled complete oracle `Ktau H tau`, under the consumer's own first-read
  budget (`salt_noninj_collision`, via round 170's `noninjective_answers_included`; every
  derivation address of every one of the `n` calls is read by its call's sampler,
  `phased_sampler_mem`). `noninj_in_collision_mean` is the mean form: the mass of the
  branch is at most the mass of `Collision` averaged over the tapes with distinct seeds, so the
  branch adds no term to a charging table that already carries the collision term.
* `staged_split`: the staged law with its injectivity case split off; the non-injective
  branch is the collision mass, and the injective branch keeps the statement of round 198.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round199
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.Round198
attribute [local instance] Classical.propDecidable

/-- The salts of `n` calls are pairwise distinct except with mass at most
`C(n * 262144, 2) / card State`: round 166's birthday bound transported through `tauEquiv`. -/
theorem noninj_vals_mass (n : Nat) :
    mean (fun τ : Fin n → Coord =>
      if Function.Injective (tauEquiv n τ).2 then (0 : ℚ) else 1) ≤
      Round160.duplicateEps (n * KK) := by
  have e := mean_equiv (tauEquiv n)
    (fun p : (Fin n → State) × (Fin (n * KK) → State) =>
      if Function.Injective p.2 then (0 : ℚ) else 1)
  rw [e]
  have e2 := mean_prod (fun (t : Fin n → State) (vals : Fin (n * KK) → State) =>
    if Function.Injective vals then (0 : ℚ) else 1)
  rw [e2, mean_const]
  refine le_trans (le_of_eq ?_) (Round166.noninjective_salt_bound (n * KK))
  apply mean_congr
  intro v
  by_cases h : Function.Injective v <;> simp [h]

/-- The sampler of call `a` reads the derivation address of every position. -/
theorem sampler_pair_mem (t : Nat → State) (K : Bytes → State) (a : Nat) (i : Fin KK) :
    (deriveN t a i, K (deriveN t a i)) ∈ (eval K (sampleN t a 0)).1 := by
  rw [sampleN_eval]
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨deriveN t a i, ?_, rfl⟩
  unfold inputsN
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- In the phased log of a campaign of `n` calls from call index `k`, the derivation
address of every position of every call `a` with `k <= a < k + n` is read. -/
theorem phased_sampler_mem (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History) (a : Nat) (i : Fin KK),
      k ≤ a → a < k + n →
      (deriveN tape a i, K (deriveN tape a i)) ∈ phasedLog tape K k C h := by
  intro n C
  induction C with
  | submit P =>
    intro k h a i h1 h2
    omega
  | ask b f ih =>
    intro k h a i h1 h2
    simp only [phasedLog]
    exact List.mem_cons_of_mem _ (ih (K b) k _ a i h1 h2)
  | call f ih =>
    intro k h a i h1 h2
    simp only [phasedLog]
    by_cases hk : a = k
    · subst hk
      apply List.mem_append_left
      exact sampler_pair_mem tape K a i
    · apply List.mem_append_right
      apply List.mem_append_right
      exact ih _ (k + 1) _ a i (by omega) (by omega)

/-- On distinct seeds, non-injective salts put the run of `genN` on the pre-sampled
complete oracle inside round 56's `Collision` event, under the consumer's first-read
budget. -/
theorem salt_noninj_collision {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat) (H : Bytes → State) (τ : Fin n → Coord)
    (hg : GoodTape n (tapeOf τ)) (bad : ¬ Function.Injective (tauEquiv n τ).2)
    (budget : firstReads emptyTable (eval (Ktau H τ) (erase (genN (tapeOf τ) C D))).1 ≤ Q) :
    Round56.Collision iv Q (run (Ktau H τ) (genN (tapeOf τ) C D)) := by
  apply Round170.noninjective_answers_included (genN (tapeOf τ) C D) iv Q (n * KK)
    (Ktau H τ) (addrFin (tapeOf τ)) (addrFin_inj _ hg) _ budget
  · have key : (fun c : Fin (n * KK) => Ktau H τ (addrFin (tapeOf τ) c)) =
        (tauEquiv n τ).2 := by
      funext c
      exact Ktau_at H τ hg (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2
    rw [key]
    exact bad
  · intro c
    obtain ⟨V, hV⟩ := genN_phase_log (tapeOf τ) C D (Ktau H τ)
    rw [hV]
    apply List.mem_append_left
    have := phased_sampler_mem (tapeOf τ) (Ktau H τ) C 0 Round168.Fixed.initial
      (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2 (Nat.zero_le _)
      (by have := (finProdFinEquiv.symm c).1.isLt; omega)
    exact this

/-- Mean form: the mass of "distinct seeds, non-injective salts" is at most the mass of
`Collision`, averaged over the tapes with distinct seeds, of the lazily sampled `n`-call
experiment. -/
theorem noninj_in_collision_mean {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (iv : State) (Q : Nat)
    (budget : ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
      firstReads emptyTable (eval H (erase (genN (extTape t) C D))).1 ≤ Q) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ ¬ Function.Injective (tauEquiv n τ).2 then (1 : ℚ) else 0) ≤
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round56.Collision iv Q) else 0) := by
  rw [average_lazy_eq C D (Round56.Collision iv Q)]
  apply FS.mean_mono
  intro τ
  by_cases h : GoodTape n (tapeOf τ) ∧ ¬ Function.Injective (tauEquiv n τ).2
  · rw [if_pos h]
    obtain ⟨hg, bad⟩ := h
    have bud : ∀ H : Bytes → State,
        firstReads emptyTable (eval (Ktau H τ) (erase (genN (tapeOf τ) C D))).1 ≤ Q :=
      fun H => budget (fun j => (τ j).1) ((goodTape_extTape _).mp hg) (Ktau H τ)
    have step := AspisRR.HonestIdeal.lazy_le_add
      (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ) (fun _ => (1 : ℚ))
      (fun r => if GoodTape n (tapeOf τ) ∧ Round56.Collision iv Q r.2 then 1 else 0)
      (fun r => if Round56.Collision iv Q r.2 then 0 else 1)
      (by
        intro r
        by_cases hc : Round56.Collision iv Q r.2
        · simp [hc, hg]
        · simp [hc])
    have z : lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ)
        (fun r => if Round56.Collision iv Q r.2 then (0 : ℚ) else 1) ≤ 0 := by
      apply Round102.lazyMean_bound
      intro H
      have ce : complete (tabOf τ) H = Ktau H τ := rfl
      rw [ce, Round104.materialize_eval]
      show (if Round56.Collision iv Q (run (Ktau H τ) (genN (tapeOf τ) C D)) then (0 : ℚ)
        else 1) ≤ 0
      rw [if_pos (salt_noninj_collision C D iv Q H τ hg bad (bud H))]
    have c1 : lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ)
        (fun _ => (1 : ℚ)) = 1 := FS.lazyMean_const _ _ _
    linarith
  · rw [if_neg h]
    exact (AspisRR.LazyContext.bounds _ _ _ (fun r => by
      constructor <;> split <;> norm_num)).1

/-- The staged law with its injectivity case split off. For every event `Ev` of the
run, the mass averaged over the tapes with distinct seeds is at most the collision mass
(the non-injective branch) plus the injective branch of round 198's `average_mass_staged`,
which carries `Injective` as a case, not a premise. -/
theorem staged_split {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (Ev : Round56.Observation → Prop) (iv : State) (Q : Nat)
    (budget : ∀ (t : Fin n → State), Function.Injective t → ∀ (H : Bytes → State),
      firstReads emptyTable (eval H (erase (genN (extTape t) C D))).1 ≤ Q) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then Round154.mass (genN (extTape t) C D) Ev else 0) ≤
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then
        Round154.mass (genN (extTape t) C D) (Round56.Collision iv Q) else 0) +
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
            (fun r => if Ev r.2 then (1 : ℚ) else 0))
      else 0) := by
  rw [average_mass_staged C D Ev]
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) then
        (if Function.Injective (tauEquiv n τ).2 then
          mean (fun labels : Fin (Bc n) → State =>
            lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
              (fun r => if Ev r.2 then (1 : ℚ) else 0))
        else lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ)
          (fun r => if Ev r.2 then (1 : ℚ) else 0))
      else 0) ≤
      (if GoodTape n (tapeOf τ) ∧ ¬ Function.Injective (tauEquiv n τ).2 then (1 : ℚ) else 0) +
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
            (fun r => if Ev r.2 then (1 : ℚ) else 0))
      else 0) := by
    intro τ
    have lb : ∀ (tab : Table Bytes State),
        0 ≤ lazyMean (Round104.materialize (genN (tapeOf τ) C D)) tab
          (fun r => if Ev r.2 then (1 : ℚ) else 0) ∧
        lazyMean (Round104.materialize (genN (tapeOf τ) C D)) tab
          (fun r => if Ev r.2 then (1 : ℚ) else 0) ≤ 1 := fun tab =>
      AspisRR.LazyContext.bounds _ _ _ (fun r => by constructor <;> split <;> norm_num)
    by_cases hg : GoodTape n (tapeOf τ)
    · by_cases hi : Function.Injective (tauEquiv n τ).2
      · simp only [hg, hi, true_and, if_true, not_true, and_false, if_false, zero_add]
        exact le_refl _
      · simp only [hg, hi, true_and, if_true, not_false_eq_true, and_false, if_false,
          add_zero]
        exact (lb _).2
    · simp only [hg, false_and, if_false, add_zero, le_refl]
  have nn : ∀ τ : Fin n → Coord, (0 : ℚ) ≤
      (if GoodTape n (tapeOf τ) ∧ ¬ Function.Injective (tauEquiv n τ).2 then (1 : ℚ) else 0) := by
    intro τ
    split <;> norm_num
  calc _ ≤ mean (fun τ : Fin n → Coord =>
          (if GoodTape n (tapeOf τ) ∧ ¬ Function.Injective (tauEquiv n τ).2 then (1 : ℚ)
            else 0) +
          (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
            mean (fun labels : Fin (Bc n) → State =>
              lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
                (fun r => if Ev r.2 then (1 : ℚ) else 0))
          else 0)) := FS.mean_mono pt
    _ = mean (fun τ : Fin n → Coord =>
          (if GoodTape n (tapeOf τ) ∧ ¬ Function.Injective (tauEquiv n τ).2 then (1 : ℚ)
            else 0)) +
        mean (fun τ : Fin n → Coord =>
          (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
            mean (fun labels : Fin (Bc n) → State =>
              lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
                (fun r => if Ev r.2 then (1 : ℚ) else 0))
          else 0)) := mean_add' _ _
    _ ≤ _ := add_le_add (noninj_in_collision_mean C D iv Q budget) (le_refl _)

#print axioms noninj_vals_mass
#print axioms sampler_pair_mem
#print axioms phased_sampler_mem
#print axioms salt_noninj_collision
#print axioms noninj_in_collision_mean
#print axioms staged_split
end AspisRR.Round199
end
