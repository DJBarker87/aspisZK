import AspisRR151Fragments

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151.Fragments
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Exact actual-event score under retained sampling. No enumeration of the
baseline oracle is used; observer answers cannot affect its one query. -/
theorem cached_score (joint : Bool) (H : I → A) (c : Fin 2 → A) (u : Nat → A) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre (honest joint c) post) =
      if u 0 ≠ target joint (c 1) ∧ u 1 = 0 then (1:ℚ) else 0 := by
  have off : Round146.cachedGame S H u pre (honest joint c) post =
      Round146.freshGame S H u pre (honest joint c) post :=
    Round146.Core.off_bad S H u pre (Round146.emptyCode (honest joint c)) post
      (not_or.mpr ⟨safe joint H c u,no_pre joint H c u⟩)
  rw [off]
  change Round146.score (HiddenEvent S det)
    (([],()),run S H u (honest joint c),
      eval (complete (Round139.freshCache S (run S H u (honest joint c)).1) H)
        (post (run S H u (honest joint c)).2 ())) = _
  by_cases h : u 0 = target joint (c 1) <;>
    simp [Round146.score,Round146.Core.score,HiddenEvent,run_formula,h,post,eval,
      Round139.Hidden,Round139.freshCache,Round139.cache,put,S,det,source,saltSource,leaf,eq_comm]

theorem tape_mass (joint : Bool) (H : I → A) (c : Fin 2 → A) :
    mean (fun u : Fin 3 → A => Round146.score (HiddenEvent S det)
      (Round146.cachedGame S H (Round141.extend 0 u) pre (honest joint c) post)) = 3/16 := by
  simp only [cached_score,Round141.extend]
  rw [mean_vector_succ]
  change mean (fun t : A => mean (fun v : Fin 2 → A =>
    if t ≠ target joint (c 1) ∧ v 0 = 0 then (1:ℚ) else 0)) = 3/16
  have inner (t : A) : mean (fun v : Fin 2 → A =>
      if t ≠ target joint (c 1) ∧ v 0 = 0 then (1:ℚ) else 0) =
      if t = target joint (c 1) then 0 else 1/4 := by
    by_cases ht : t = target joint (c 1)
    · simp [ht,mean_const]
    · simp only [ht,ne_eq,not_false_eq_true,true_and,ite_false]
      rw [coordinate_mean (A := fun _ : Fin 2 => A) 0 (fun a : A => if a = 0 then (1:ℚ) else 0)]
      norm_num [mean]
  simp_rw [inner]
  generalize target joint (c 1) = r
  fin_cases r <;> norm_num [mean,Fin.sum_univ_succ]

theorem actual_mass (joint : Bool) : mean (fun c : Fin 2 → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest joint c) post))) = 3/16 := by
  have one (c : Fin 2 → A) := Round146.retained_sampling S (0:A) 3 pre (honest joint c) post
    (bounded joint c) (valid joint c) (Round146.score (HiddenEvent S det))
  simp only [tape_mass,mean_const] at one
  exact (mean_congr one).trans (mean_const _)

theorem bad_mass (joint : Bool) : Round149.mass (fun x : Round149.Space I A (Fin 2) A 3 =>
    Round146.Bad S x.2.1 (Round141.extend 0 x.2.2) pre (honest joint x.1)) = 0 := by
  have off (x : Round149.Space I A (Fin 2) A 3) :
      ¬Round146.Bad S x.2.1 (Round141.extend 0 x.2.2) pre (honest joint x.1) :=
    not_or.mpr ⟨safe joint _ _ _,no_pre joint _ _ _⟩
  rw [Round149.mass_flat]
  simp only [off,ite_false,mean_const]

/-- Both fixtures satisfy the WHOLE final premise conjunction. Every term
is evaluated on the same coins, baseline and tape law. -/
theorem evaluated (joint : Bool) :
    PathCertificate S (0:A) 3 2 pre (honest joint) post det e Prod.fst
      (g joint) (actual joint) ext coins (slots joint) windows (widths 1 0) ∧
    Round149.Addressing S (0:A) pre (honest joint) emptyAnswers emptyAnswers emptyCoins emptyCoins ∧
    (∀ x u, leftCount (actual joint x u) = 1 ∧ rightCount (actual joint x u) = 1) ∧
    mean (fun c : Fin 2 → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest joint c) post))) = 3/16 ∧
    (1*1/(4-1):ℚ) = 1/3 ∧ (0*1/(4-0):ℚ) = 0 ∧
    (2*(1/3+0):ℚ) = 2/3 ∧ ((0+0)/4:ℚ) = 0 ∧ ((0+0)/4:ℚ) = 0 ∧ (3/16:ℚ) ≤ 2/3 := by
  exact ⟨joint_satisfier joint,addressing joint,sizes joint,actual_mass joint,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms cached_score
#print axioms tape_mass
#print axioms actual_mass
#print axioms bad_mass
#print axioms evaluated
end AspisRR.Round151.Fragments
