import SequentialFibre

/-! Authored finite model; no source-refinement claim. Histories are newest-first,
so a chronological prefix is a list suffix. Refused histories are erased only
from the published observation, NOT from a shared-oracle experiment. -/
noncomputable section
open scoped BigOperators
namespace PTOP.EndCertified
open PTOP.SequentialFibre
attribute [local instance] Classical.propDecidable
variable {W R Y : Type*} [Fintype R] [DecidableEq R] [DecidableEq Y]
variable (step : List Y → Step W R Y)

/-- Only prefixes of this complete history need balance, and only when reached.
The support in `step p` is public, even though the feasible set depends on w. -/
def PathCondition (w : W) (h : List Y) : Prop :=
  ∀ p, p.IsSuffix h → p.length < h.length → ∀ f s, step p = .record f s → real step w p ≠ 0 →
    Balanced (consistent step w p) (f w) s

theorem path_mass [Nonempty R] (w : W) (h : List Y)
    (condition : PathCondition step w h) : real step w h = simulator step h := by
  induction h with
  | nil => simp [real, weight, consistent, simulator, Fintype.card_ne_zero]
  | cons y h ih =>
    have ih := ih (fun p hp hl => condition p (hp.trans (List.suffix_cons y h))
      (Nat.lt_trans hl (by simp)))
    cases hs : step h with
    | kernel k => simpa [real, weight, consistent, simulator, hs, mul_assoc, mul_comm,
        mul_left_comm] using congrArg (fun x : ℚ => k y * x) ih
    | retry k =>
      have hr : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [real, weight, consistent, simulator, hs, Finset.card_univ]
      rw [div_mul_cancel₀ _ hr]
      simpa [real, mul_comm, mul_left_comm, mul_assoc] using congrArg (fun x : ℚ => k y * x) ih
    | record f s =>
      by_cases hz : real step w h = 0
      · have hz' : simulator step h = 0 := ih.symm.trans hz
        simp [record_null step w h y f s hs hz, simulator, hs, hz']
      · have hb := condition h (List.suffix_cons y h) (by simp) f s hs hz y
        by_cases hy : y ∈ s
        · simp only [hy, ↓reduceIte] at hb
          have hn : (consistent step w h).card ≠ 0 := by
            intro he; apply hz; simp [real, he]
          have sn : s.card ≠ 0 := by intro he; simp [he] at hb; exact hn hb.symm
          have sq : (s.card : ℚ) ≠ 0 := by exact_mod_cast sn
          have hbq : ((consistent step w h).filter (fun r => f w r = y)).card *
              (s.card : ℚ) = (consistent step w h).card := by exact_mod_cast hb
          simp only [real, weight, consistent, simulator, hs, hy, ↓reduceIte]
          rw [← ih]
          unfold real
          rw [mul_one_div]
          apply (eq_div_iff sq).2
          calc
            _ = weight step w h *
                (((consistent step w h).filter (fun r => f w r = y)).card * (s.card : ℚ)) := by ring
            _ = _ := by rw [hbq]
        · simp only [hy, ↓reduceIte] at hb
          simp [real, weight, consistent, simulator, hs, hy, hb]

/-- Full histories are finite functions, containing both records and public
kernel outputs. No retry step occurs within an attempt. -/
def AttemptKernel [Fintype Y] : Prop := ∀ h,
  match step h with
  | .kernel k => (∀ y, 0 ≤ k y) ∧ ∑ y, k y = 1
  | .record _ _ => True
  | .retry _ => False

section Laws
variable [Fintype Y] [Nonempty R]

theorem transition_sum (lawful : AttemptKernel step) (w : W) (h : List Y) :
    ∑ y, real step w (y :: h) = real step w h := by
  simp_rw [← joint_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  cases hs : step h with
  | kernel k =>
    have hk : ∑ y, k y = 1 := (by simpa [AttemptKernel, hs] using lawful h :
      (∀ y, 0 ≤ k y) ∧ ∑ y, k y = 1).2
    simp_rw [joint_public step w h _ k hs r]
    rw [← Finset.sum_mul, hk, one_mul]
  | record f s =>
    simp_rw [joint_record step w h _ f s hs r]
    simp
  | retry k => have := lawful h; simp [AttemptKernel, hs] at this

theorem total_mass (lawful : AttemptKernel step) (w : W) (n : ℕ) :
    ∑ h : Fin n → Y, real step w (List.ofFn h) = 1 := by
  induction n with
  | zero => simp [real, weight, consistent, Fintype.card_ne_zero]
  | succ n ih =>
    let e : (Fin (n+1) → Y) ≃ Y × (Fin n → Y) :=
      { toFun := fun h => (h 0, fun i => h i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := by intro h; funext i; exact Fin.cases rfl (fun _ => rfl) i
        right_inv := by intro p; rfl }
    calc
      _ = ∑ p : Y × (Fin n → Y), real step w (p.1 :: List.ofFn p.2) :=
        Fintype.sum_equiv e _ _ (by
          intro h
          change real step w (List.ofFn h) =
            real step w (h 0 :: List.ofFn (fun i => h i.succ))
          rw [List.ofFn_succ])
      _ = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [transition_sum step lawful]
        exact ih

/-- The terminal predicate is public. There is deliberately no condition on
prefixes with no passing completion. -/
def EndCondition (n : ℕ) (pass : (Fin n → Y) → Prop) : Prop :=
  ∀ h, pass h → ∀ w, PathCondition step w (List.ofFn h)

/-- `none` is the single refused symbol; `some h` publishes the complete history.
This is the pushforward law, not a law conditioned on success. -/
def observation (n : ℕ) (pass : (Fin n → Y) → Prop) (w : W)
    (o : Option (Fin n → Y)) : ℚ :=
  match o with
  | some h => if pass h then real step w (List.ofFn h) else 0
  | none => ∑ h, if pass h then 0 else real step w (List.ofFn h)

theorem passing_mass (n : ℕ) (pass : (Fin n → Y) → Prop)
    (cert : EndCondition step n pass) (h : Fin n → Y) (hp : pass h) (w : W) :
    real step w (List.ofFn h) = simulator step (List.ofFn h) :=
  path_mass step w _ (cert h hp w)

theorem observation_independent (lawful : AttemptKernel step)
    (n : ℕ) (pass : (Fin n → Y) → Prop) (cert : EndCondition step n pass)
    (w₀ w₁ : W) (o : Option (Fin n → Y)) :
    observation step n pass w₀ o = observation step n pass w₁ o := by
  have hp : ∀ h, (if pass h then real step w₀ (List.ofFn h) else 0) =
      (if pass h then real step w₁ (List.ofFn h) else 0) := by
    intro h
    split_ifs with ph
    · rw [passing_mass step n pass cert h ph, passing_mass step n pass cert h ph]
    · rfl
  cases o with
  | some h => exact hp h
  | none =>
    have partition (w : W) :
        (∑ h, if pass h then real step w (List.ofFn h) else 0) +
        (∑ h, if pass h then 0 else real step w (List.ofFn h)) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert total_mass step lawful w n using 1
      apply Finset.sum_congr rfl
      intro h hh
      split_ifs <;> simp
    have eqpass := Finset.sum_congr (s₁ := Finset.univ) rfl (fun h _ => hp h)
    have p₀ := partition w₀
    have p₁ := partition w₁
    simp only [observation]
    linarith
end Laws

/-- The view retains every refused marker, the successful complete history or
exhaustion, and hence the attempt count. It does not retain refused histories. -/
inductive RetryView (H : Type*) where
  | exhausted
  | accepted (h : H)
  | refused (rest : RetryView H)

def RetryView.attempts {H : Type*} : RetryView H → ℕ
  | .exhausted => 0
  | .accepted _ => 1
  | .refused rest => 1 + rest.attempts

/-- Multiplication explicitly models fresh independent randomness per attempt.
The attempt law may vary with the public attempt index. -/
def retryMass {H : Type*} (law : ℕ → W → Option H → ℚ) (w : W) :
    ℕ → ℕ → RetryView H → ℚ
  | _, 0, .exhausted => 1
  | _, 0, _ => 0
  | _, _+1, .exhausted => 0
  | k, _+1, .accepted h => law k w (some h)
  | k, fuel+1, .refused rest => law k w none * retryMass law w (k+1) fuel rest

theorem retry_independent {H : Type*} (law : ℕ → W → Option H → ℚ)
    (same : ∀ k o, law k w₀ o = law k w₁ o) (k fuel : ℕ) (v : RetryView H) :
    retryMass law w₀ k fuel v = retryMass law w₁ k fuel v := by
  induction fuel generalizing k v with
  | zero => cases v <;> rfl
  | succ fuel ih =>
    cases v with
    | exhausted => rfl
    | accepted h => exact same k (some h)
    | refused rest => simp only [retryMass, same, ih]

theorem bounded_retry_observation [Fintype Y] [Nonempty R]
    (steps : ℕ → List Y → Step W R Y) (n : ℕ)
    (pass : ℕ → (Fin n → Y) → Prop)
    (lawful : ∀ k, AttemptKernel (steps k))
    (cert : ∀ k, EndCondition (steps k) n (pass k))
    (w₀ w₁ : W) (k fuel : ℕ) (v : RetryView (Fin n → Y)) :
    retryMass (fun k => observation (steps k) n (pass k)) w₀ k fuel v =
      retryMass (fun k => observation (steps k) n (pass k)) w₁ k fuel v := by
  apply retry_independent
  intro k o
  exact observation_independent (steps k) (lawful k) n (pass k) (cert k) w₀ w₁ o

section Stack
variable {A B : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
  [Fintype B] [DecidableEq B] {n : ℕ} {D : Fin n → Type*}
  [∀ i, AddCommGroup (D i)]

/-- Full row rank is expressed invariantly as surjectivity onto the product
of public row-direction spaces (over a field this is the full-row-rank test).
Freeze the maps along ONE passing complete history; chronology requires the
j-th block to be determined before its own output/challenge is sampled. -/
def prefixDirection (L : A →+ ((i : Fin n) → D i)) (j : ℕ) : AddSubgroup A where
  carrier := {a | ∀ i, i.val < j → L a i = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i hi; simp [map_add, ha i hi, hb i hi]
  neg_mem' := by intro a ha i hi; simp [ha i hi]

/-- Every initial sub-stack is onto. -/
theorem prefix_onto (L : A →+ ((i : Fin n) → D i)) (full : Function.Surjective L)
    (j : ℕ) (v : (i : Fin n) → D i) : ∃ a, ∀ i, i.val < j → L a i = v i := by
  obtain ⟨a, ha⟩ := full v
  exact ⟨a, fun i _ => congrFun ha i⟩

/-- The next block on the earlier kernel is onto: maximal fresh directions. -/
theorem fresh_onto (L : A →+ ((i : Fin n) → D i)) (full : Function.Surjective L)
    (j : Fin n) (t : D j) :
    ∃ a ∈ prefixDirection L j.val, L a j = t := by
  classical
  obtain ⟨a, ha⟩ := full (Pi.single j t)
  refine ⟨a, ?_, ?_⟩
  · intro i hi
    have hn : i ≠ j := by intro he; subst i; exact (Nat.lt_irrefl _ hi)
    simpa [hn] using congrFun ha i
  · simpa using congrFun ha j

/-- Rank supplies direction coverage, NOT the public affine coset. The source
must still supply the actual slice-coset invariant and the common offset
`ι(Lj(a0 b))+N b ∈ c+image(ι)`. The public map ι embeds each direction space into its
physical record carrier U; its image can be proper. No uniform b-posterior. -/
theorem stacked_block_balanced {U : Type*} [AddCommGroup U] [DecidableEq U]
    (L : A →+ ((i : Fin n) → D i)) (full : Function.Surjective L) (j : Fin n)
    (ι : D j →+ U) (e : Finset (A × B)) (a₀ : B → A) (N : B → U) (c : U)
    (s : Finset U) (publicCoset : ∀ t, t ∈ s ↔ ∃ d : D j, t = c + ι d)
    (cosets : ∀ b, slice e b = ∅ ∨
      ∀ a, a ∈ slice e b ↔ a - a₀ b ∈ prefixDirection L j.val)
    (offsets : ∀ b, (slice e b).Nonempty →
      ∃ d₀ : D j, ι (L (a₀ b) j) + N b = c + ι d₀) :
    Balanced e (fun p => ι (L p.1 j) + N p.2) s := by
  let Lj : A →+ U := ι.comp ((Pi.evalAddMonoidHom D j).comp L)
  apply block_balanced e (prefixDirection L j.val) Lj N s a₀ cosets
  intro b hb
  obtain ⟨d₀, hoff⟩ := offsets b hb
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    apply (publicCoset _).mpr
    refine ⟨d₀ + L (a - a₀ b) j, ?_⟩
    change ι (L a j) + N b = c + ι (d₀ + L (a - a₀ b) j)
    rw [map_add, map_sub, Pi.sub_apply, map_sub]
    have hh : ι (L (a₀ b) j) + N b = c + ι d₀ := hoff
    calc
      _ = (ι (L (a₀ b) j) + N b) +
          (ι (L a j) - ι (L (a₀ b) j)) := by abel
      _ = _ := by rw [hh]; abel
  · intro ht
    obtain ⟨d, hd⟩ := (publicCoset t).mp ht
    obtain ⟨a, ha, he⟩ := fresh_onto L full j (d - d₀)
    have coset := (cosets b).resolve_left (Finset.nonempty_iff_ne_empty.mp hb)
    refine Finset.mem_image.mpr ⟨a₀ b + a, (coset _).mpr ?_, ?_⟩
    · simpa using ha
    · change ι (L (a₀ b + a) j) + N b = t
      rw [map_add, Pi.add_apply, map_add, he, map_sub, hd]
      have hh : ι (L (a₀ b) j) + N b = c + ι d₀ := hoff
      calc
        _ = (ι (L (a₀ b) j) + N b) + (ι d - ι d₀) := by abel
        _ = _ := by rw [hh]; abel

end Stack

#print axioms path_mass
#print axioms total_mass
#print axioms observation_independent
#print axioms bounded_retry_observation
#print axioms prefix_onto
#print axioms fresh_onto
#print axioms stacked_block_balanced
end PTOP.EndCertified
