import AspisRR101RepeatedCoordinates

/-! Symbolic pre-sampling of distinct reserved addresses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round102
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

private theorem put_comm (t : Table I A) (i j : I) (a b : A) (ne : i ≠ j) :
    put (put t i a) j b = put (put t j b) i a := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [put]

/-- Pre-sampling a fresh cell preserves every complete-view test, including
abort paths, cached reads and arbitrary adaptive query order. -/
theorem presample_cell (p : Program I A O) (t : Table I A) (i : I)
    (fresh : t i = none) (score : View I A O → ℚ) :
    lazyMean p t score = mean (fun a => lazyMean p (put t i a) score) := by
  induction p generalizing t score with
  | done o => exact (mean_const _).symm
  | ask j next ih =>
      by_cases ji : j = i
      · subst j
        simp only [lazyMean,fresh]
        apply mean_congr
        intro a
        simp [lazyMean,put]
      · cases cached : t j with
        | some b =>
          simp only [lazyMean,cached]
          have other : ∀ a : A, put t i a j = some b := by
            intro a; simp [put,ji,cached]
          simp only [other]
          exact ih b t fresh _
        | none =>
          simp only [lazyMean,cached]
          have other : ∀ a : A, put t i a j = none := by
            intro a; simp [put,ji,cached]
          simp only [other]
          calc
            _ = mean (fun b => mean (fun a =>
                lazyMean (next b) (put (put t j b) i a)
                  (fun r => score ((j,b)::r.1,r.2)))) := by
              apply mean_congr; intro b
              exact ih b _ (by simp [put,Ne.symm ji,fresh]) _
            _ = _ := by
              rw [mean_comm]
              apply mean_congr; intro a
              apply mean_congr; intro b
              rw [put_comm t j i b a ji]

def install : {n : Nat} → (Fin n → I) → (Fin n → A) → Table I A → Table I A
  | 0, _, _, t => t
  | _+1, address, values, t =>
      install (fun j => address j.succ) (fun j => values j.succ)
        (put t (address 0) (values 0))

theorem mean_fin_succ {n : Nat} (f : (Fin (n+1) → A) → ℚ) :
    mean f = mean (fun a : A => mean (fun v : Fin n → A => f (Fin.cons a v))) := by
  let e : (A × (Fin n → A)) ≃ (Fin (n+1) → A) :=
    { toFun := fun v => Fin.cons v.1 v.2
      invFun := fun v => (v 0,fun j => v j.succ)
      left_inv := fun _ => rfl
      right_inv := fun v => by funext j; exact Fin.cases rfl (fun _ => rfl) j }
  have h := mean_equiv e f
  change mean (fun v : A × (Fin n → A) => f (Fin.cons v.1 v.2)) = mean f at h
  exact h.symm.trans (mean_prod (fun a v => f (Fin.cons a v)))

/-- Product pre-sampling needs pairwise distinct addresses. This is a
structural hypothesis, independent of any protocol premise. -/
theorem presample_distinct {n : Nat} (address : Fin n → I)
    (distinct : Function.Injective address) (p : Program I A O)
    (t : Table I A) (fresh : ∀ b, t (address b) = none)
    (score : View I A O → ℚ) :
    lazyMean p t score = mean (fun values => lazyMean p (install address values t) score) := by
  induction n generalizing t with
  | zero =>
    simp only [install]
    exact (mean_const _).symm
  | succ n ih =>
    rw [presample_cell p t (address 0) (fresh 0) score,mean_fin_succ]
    apply mean_congr; intro a
    have tailDistinct : Function.Injective (fun j : Fin n => address j.succ) :=
      fun _ _ eq => Fin.succ_injective _ (distinct eq)
    have tailFresh : ∀ b : Fin n, put t (address 0) a (address b.succ) = none := by
      intro b
      have ne : address b.succ ≠ address 0 := by
        intro eq
        have := congrArg Fin.val (distinct eq)
        simp only [Fin.val_succ,Fin.val_zero] at this
        omega
      simp [put,ne,fresh]
    exact ih _ tailDistinct _ tailFresh

theorem install_at {n : Nat} (address : Fin n → I)
    (distinct : Function.Injective address) (values : Fin n → A)
    (t : Table I A) (b : Fin n) : install address values t (address b) = some (values b) := by
  induction n generalizing t with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) b
    · simp only [install]
      have absent : ∀ (v : Fin n → A) (u : Table I A),
          install (fun j => address j.succ) v u (address 0) = u (address 0) := by
        intro v u
        have general : ∀ {m : Nat} (f : Fin m → I) (v : Fin m → A)
            (u : Table I A), (∀ j, f j ≠ address 0) →
            install f v u (address 0) = u (address 0) := by
          intro m
          induction m with
          | zero => intros; rfl
          | succ m hm =>
            intro f v u ne
            rw [install,hm _ _ _ (fun j => ne j.succ)]
            simp [put,Ne.symm (ne 0)]
        apply general
        intro j eq
        have := congrArg Fin.val (distinct eq)
        simp only [Fin.val_succ,Fin.val_zero] at this
        omega
      rw [absent]
      simp [put]
    · exact ih _ (fun _ _ eq => Fin.succ_injective _ (distinct eq)) _ _ k

theorem install_outside {n : Nat} (address : Fin n → I) (values : Fin n → A)
    (t : Table I A) (i : I) (outside : ∀ b, address b ≠ i) :
    install address values t i = t i := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [install,ih (fun b => address b.succ) (fun b => values b.succ)
      (put t (address 0) (values 0)) (fun b => outside b.succ)]
    simp [put,Ne.symm (outside 0)]

/-- Every supported complete-oracle evaluation bounds the actual lazy mean.
The background oracle is arbitrary; this is not an independence assumption. -/
theorem lazyMean_bound (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) (c : ℚ)
    (bound : ∀ H, score (eval (complete t H) p) ≤ c) : lazyMean p t score ≤ c := by
  induction p generalizing t score with
  | done o => exact bound (fun _ => Classical.choice inferInstance)
  | ask i next ih =>
    cases hit : t i with
    | some a =>
      simp only [lazyMean,hit]
      apply ih a
      intro H
      simpa only [eval,complete_cached t H i a hit] using bound H
    | none =>
      simp only [lazyMean,hit]
      apply le_trans (FS.mean_mono (fun a => ?_)) (le_of_eq (mean_const c))
      apply ih a
      intro H
      have h := bound (Function.update H i a)
      rw [complete_resample t H i a hit] at h
      simpa only [eval,complete_put_at] using h

theorem eval_entry (H : I → A) (p : Program I A O)
    (av : I × A) (mem : av ∈ (eval H p).1) : av.2 = H av.1 := by
  induction p with
  | done o => cases mem
  | ask i next ih =>
    simp only [eval,List.mem_cons] at mem
    rcases mem with eq | mem
    · cases eq; rfl
    · exact ih _ mem

/-- Extensionality on evaluations supported by the current memoized table. -/
theorem lazyMean_eval_congr (p : Program I A O) (t : Table I A)
    (f g : View I A O → ℚ)
    (same : ∀ H, f (eval (complete t H) p) = g (eval (complete t H) p)) :
    lazyMean p t f = lazyMean p t g := by
  induction p generalizing t f g with
  | done o => exact same (fun _ => Classical.choice inferInstance)
  | ask i next ih =>
    cases hit : t i with
    | some a =>
      simp only [lazyMean,hit]
      apply ih a
      intro H
      simpa only [eval,complete_cached t H i a hit] using same H
    | none =>
      simp only [lazyMean,hit]
      apply mean_congr
      intro a
      apply ih a
      intro H
      have h := same (Function.update H i a)
      rw [complete_resample t H i a hit] at h
      simpa only [eval,complete_put_at] using h

#print axioms lazyMean_eval_congr
/-- A scanner succeeds only if every reserved coordinate was actually read
and the predicate holds on its received answers. Failed/aborted branches
have zero mass; no success or no-collision event is normalized away. -/
def ScannerEvent {n : Nat} (address : Fin n → I) (P : (Fin n → A) → Prop)
    (r : View I A O) : Prop :=
  ∃ values, (∀ b, (address b,values b) ∈ r.1) ∧ P values

theorem lazy_sampling_domination (address : Fin 8 → I)
    (distinct : Round101.DistinctReservedCoordinates address)
    (p : Program I A O) (t : Table I A)
    (fresh : ∀ b, t (address b) = none) (P : (Fin 8 → A) → Prop) :
    lazyMean p t (fun r => if ScannerEvent address P r then 1 else 0) ≤
      mean (fun values => if P values then (1 : ℚ) else 0) := by
  rw [presample_distinct address distinct p t fresh]
  apply FS.mean_mono
  intro values
  apply lazyMean_bound
  intro H
  by_cases h : ScannerEvent address P (eval (complete (install address values t) H) p)
  · obtain ⟨v,reads,ok⟩ := h
    have veq : v = values := by
      funext b
      have entry := eval_entry _ p (address b,v b) (reads b)
      simpa only [complete_cached _ H _ _ (install_at address distinct values t b)] using entry
    subst v
    simp only [if_pos ok]
    split <;> norm_num
  · simp only [if_neg h]
    split <;> norm_num

/-- Deterministic linkage to the pre-sampled vector suffices for any
subevent, without conditioning on that subevent. -/
theorem domination_from_linkage (address : Fin 8 → I)
    (distinct : Round101.DistinctReservedCoordinates address)
    (p : Program I A O) (t : Table I A)
    (fresh : ∀ b, t (address b) = none) (P : (Fin 8 → A) → Prop)
    (event : View I A O → Prop)
    (link : ∀ values H,
      event (eval (complete (install address values t) H) p) → P values) :
    lazyMean p t (fun r => if event r then 1 else 0) ≤
      mean (fun values => if P values then (1 : ℚ) else 0) := by
  rw [presample_distinct address distinct p t fresh]
  apply FS.mean_mono
  intro values
  apply lazyMean_bound
  intro H
  by_cases h : event (eval (complete (install address values t) H) p)
  · simp only [if_pos h,if_pos (link values H h),le_refl]
  · simp only [if_neg h]
    split <;> norm_num

#print axioms lazyMean_eval_congr
#print axioms mean_fin_succ
#print axioms install_at
#print axioms install_outside
#print axioms eval_entry
#print axioms domination_from_linkage
#print axioms presample_cell
#print axioms presample_distinct
#print axioms lazyMean_bound
#print axioms lazy_sampling_domination
end AspisRR.Round102
end
