import F2DensityProbe

/-! A single prospective salt loop at any finite history. Availability
may inspect the entire prospective tape. The two continuations share
every terminal branch, including entropy failure. Only a still-running
loop at the observation boundary admits different continuations. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning
open Classical HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open AspisE2E.WitnessHardnessN1
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisV8R15.ExactTowerBase (M31Exact)
open PTOP.T1AssemblyPivot (indicator)

private theorem masked_exhausted (c : Key → Key) (n : Nat)
    (raw : Fin n → Option Key) (ok : Fin n → Bool)
    (h : (firstSaltCandidate c (List.ofFn fun i => if ok i then raw i else none)).1 =
      .exhausted) :
    (firstSaltCandidate c (List.ofFn raw)).1 = .exhausted := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ] at h ⊢
    cases ho : ok 0 <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    cases hr : raw 0 <;> rw [hr] at h
    · cases h
    simp only [firstSaltCandidate] at h ⊢
    split at h
    · next he => simp only [he, ↓reduceIte]; exact ih (fun i => raw i.succ) (fun i => ok i.succ) h
    · cases h

abbrev ProbeTape (n : Nat) := Fin n → Option Key

def probeTapeLaw (n : Nat) := tapeLaw (push (uniformLaw Key) some) n

theorem uniform_exhaustion (c : Key → Key) (n : Nat) :
    (probeTapeLaw n).mass (fun t => (firstSaltCandidate c (List.ofFn t)).1 = .exhausted) =
      ((uniformLaw Key).mass (fun s => c s 7 = 0)) ^ n := by
  rw [probeTapeLaw, prospectiveSalt_exhausted_mass, mass_push, mass_push]
  have he : (fun t : Key => saltTerminalProposal c (some t) = none) =
      (fun t => c t 7 = 0) := by
    funext t
    apply propext
    unfold saltTerminalProposal
    split <;> simp_all
  rw [he]

variable {H V : Type} (n : Nat) (hist : Law H)
    (owner : H → Key) (value : H → Fin (2^30)) (asset : H → M31Exact)
    (ok : H → ProbeTape n → Fin n → Bool)
    (terminal : H → ProbeTape n → SaltSelection × Nat → Law V)

def saltContinuation (pending : H → ProbeTape n → Law V) : Law V :=
  bind hist fun h => bind (probeTapeLaw n) fun t =>
    let r := firstSaltCandidate (R0P.noteCommitment (owner h) (value h).val (asset h))
      (List.ofFn fun i => if ok h t i then t i else none)
    if r.1 = .exhausted then pending h t else terminal h t r

theorem saltContinuation_gap (left right : H → ProbeTape n → Law V) (E : V → Prop) :
    |(saltContinuation n hist owner value asset ok terminal left).mass E -
      (saltContinuation n hist owner value asset ok terminal right).mass E| ≤
    expectation hist (fun h => ((uniformLaw Key).mass (fun s =>
      R0P.noteCommitment (owner h) (value h).val (asset h) s 7 = 0)) ^ n) := by
  rw [mass_expectation, mass_expectation]
  simp only [saltContinuation, expectation_bind]
  rw [← expectation_sub]
  apply expectation_abs_le
  intro h
  let c := R0P.noteCommitment (owner h) (value h).val (asset h)
  change _ ≤ ((uniformLaw Key).mass (fun s => c s 7 = 0)) ^ n
  rw [← uniform_exhaustion, mass_expectation, ← expectation_sub]
  apply expectation_abs_le
  intro t
  split
  · next he =>
      rw [show indicator ((firstSaltCandidate c (List.ofFn t)).1 = .exhausted) = 1 by
        simp [indicator, masked_exhausted c n t (ok h t) he]]
      rw [← mass_expectation, ← mass_expectation]
      have a := AspisRR.RealHidden.mass_nonneg (left h t) E
      have b := AspisRR.RealHidden.mass_nonneg (right h t) E
      have d := AspisRR.RealCoupling.mass_le_one (left h t) E
      have e := AspisRR.RealCoupling.mass_le_one (right h t) E
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [sub_self, abs_zero]
    unfold indicator
    split <;> norm_num

private theorem positive_history_bound (L : Law H) (f : H → ℚ) (q : ℚ)
    (h : ∀ z ∈ L.weights, 0 < z.2 → f z.1 ≤ q) :
    expectation L f ≤ q := by
  have core (xs : List (H × ℚ)) (hn : ∀ z ∈ xs, 0 ≤ z.2)
      (hb : ∀ z ∈ xs, 0 < z.2 → f z.1 ≤ q) :
      listExpect xs f ≤ listExpect xs (fun _ => q) := by
    induction xs with
    | nil => exact le_refl _
    | cons z xs ih =>
      refine add_le_add ?_ (ih (fun w hw => hn w (List.mem_cons_of_mem z hw))
        (fun w hw => hb w (List.mem_cons_of_mem z hw)))
      rcases (hn z List.mem_cons_self).eq_or_lt with he | hp
      · simp only [← he, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hb z List.mem_cons_self hp) hp.le
  exact (core L.weights L.nonnegative h).trans (le_of_eq (expectation_const L q))

theorem saltContinuation_or_collision (left right : H → ProbeTape n → Law V) (E : V → Prop) :
    |(saltContinuation n hist owner value asset ok terminal left).mass E -
      (saltContinuation n hist owner value asset ok terminal right).mass E| ≤
        (1 / 2^12 : ℚ)^n ∨
    ∃ h : H, ∃ w : ℚ, (h,w) ∈ hist.weights ∧ 0 < w ∧ epsP2Coll 6 < (uniformLaw (Key × Key)).mass
      (saltPairCollision (R0P.noteCommitment (owner h) (value h).val (asset h))) := by
  by_cases bad : ∃ h : H, ∃ w : ℚ, (h,w) ∈ hist.weights ∧ 0 < w ∧ ¬ pairProbeCR (owner h) (value h) (asset h)
  · obtain ⟨h, w, hw, hp, hh⟩ := bad
    exact Or.inr ⟨h, w, hw, hp, lt_of_not_ge (fun e => hh ((pairProbeCR_iff _ _ _).mpr e))⟩
  left
  apply (saltContinuation_gap n hist owner value asset ok terminal left right E).trans
  apply positive_history_bound
  rintro ⟨h,w⟩ hw hp
  exact pow_le_pow_left₀ (AspisRR.RealHidden.mass_nonneg _ _)
    (sentinel_density_of_pairProbeCR _ _ _ (by by_contra e; exact bad ⟨h,w,hw,hp,e⟩)) n

#print axioms uniform_exhaustion
#print axioms saltContinuation_gap
#print axioms saltContinuation_or_collision
end AspisE2E.F2Morning
