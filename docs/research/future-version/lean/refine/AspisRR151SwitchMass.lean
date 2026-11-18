import AspisRR151SwitchPath

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151.Switch
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Exact actual-event score under retained sampling. No enumeration of the
baseline oracle is used; observer answers cannot affect its one query. -/
theorem cached_score (H : I → A) (c : Unit → A) (u : Nat → A) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre (honest c) post) =
      if u 0 ≠ 0 ∧ (if q (u 0) then u 1 else u 2) = 0 then (1:ℚ) else 0 := by
  have off : Round146.cachedGame S H u pre (honest c) post =
      Round146.freshGame S H u pre (honest c) post :=
    Round146.Core.off_bad S H u pre (Round146.emptyCode (honest c)) post
      (not_or.mpr ⟨safe H c u,no_pre H c u⟩)
  rw [off]
  change Round146.score (HiddenEvent S det)
    (([],()),run S H u (honest c),
      eval (complete (Round139.freshCache S (run S H u (honest c)).1) H)
        (post (run S H u (honest c)).2 ())) = _
  by_cases h : u 0 = 0 <;> cases hq : q (u 0) <;>
    simp [Round146.score,Round146.Core.score,HiddenEvent,run_formula,h,hq,post,eval,
      Round139.Hidden,Round139.freshCache,Round139.cache,put,S,det,source,saltSource,leaf,eq_comm]

theorem tape_mass (H : I → A) (c : Unit → A) :
    mean (fun u : Fin 5 → A => Round146.score (HiddenEvent S det)
      (Round146.cachedGame S H (Round141.extend 0 u) pre (honest c) post)) = 3/16 := by
  simp only [cached_score,Round141.extend]
  rw [mean_vector_succ]
  change mean (fun t : A => mean (fun v : Fin 4 → A =>
    if t ≠ 0 ∧ (if q t then v 0 else v 1) = 0 then (1:ℚ) else 0)) = 3/16
  have inner (t : A) : mean (fun v : Fin 4 → A =>
      if t ≠ 0 ∧ (if q t then v 0 else v 1) = 0 then (1:ℚ) else 0) =
      if t = 0 then 0 else 1/4 := by
    by_cases ht : t = 0
    · simp [ht,mean_const]
    · let j : Fin 4 := if q t then 0 else 1
      have eq (v : Fin 4 → A) : (if q t then v 0 else v 1) = v j := by
        cases hq : q t <;> simp [j,hq]
      simp_rw [eq]
      simp only [ht,ne_eq,not_false_eq_true,true_and,ite_false]
      rw [coordinate_mean (A := fun _ : Fin 4 => A) j (fun a : A => if a = 0 then (1:ℚ) else 0)]
      norm_num [mean]
  simp_rw [inner]
  norm_num [mean,Fin.sum_univ_succ]

theorem actual_mass : mean (fun c : Unit → A => mean (fun H : I → A =>
    Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 3/16 := by
  have one (c : Unit → A) := Round146.retained_sampling S (0:A) 5 pre (honest c) post
    (bounded c) (valid c) (Round146.score (HiddenEvent S det))
  simp only [tape_mass,mean_const] at one
  exact (mean_congr one).trans (mean_const _)

/-- Every bound term and exact game mass for fixture (v). The seed is the
upstream carrier of the literal source and salt-source addresses. -/
theorem evaluated :
    PathCertificate S (0:A) 5 2 pre honest post det e (fun x => x)
      g actual ext coins slots windows (widths 1 0) ∧
    Round149.Addressing S (0:A) pre honest emptyAnswers emptyAnswers emptyCoins emptyCoins ∧
    (∀ x u, leftCount (actual x u) = 1 ∧ rightCount (actual x u) = 1) ∧
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 3/16 ∧
    (1*1/(4-1):ℚ) = 1/3 ∧ (0*1/(4-0):ℚ) = 0 ∧
    (2*(1/3+0):ℚ) = 2/3 ∧ ((0+0)/4:ℚ) = 0 ∧ ((0+0)/4:ℚ) = 0 ∧
    (3/16:ℚ) ≤ 2/3 := by
  exact ⟨joint_satisfier,addressing,actual_sizes,actual_mass,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms cached_score
#print axioms tape_mass
#print axioms actual_mass
#print axioms evaluated
end AspisRR.Round151.Switch
