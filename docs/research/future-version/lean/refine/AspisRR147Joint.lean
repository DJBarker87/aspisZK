import AspisRR147Fixture
import AspisRR147Bounds

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round147.Fixture
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
-- Match the generic product theorem's classical index equality.
local instance unitEquality : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

abbrev Rest := (I → A) × (Fin 9 → A)
/-- All nine slots, including shared/hit discarded slots, are retained in
Rest. Only the seed coin is in the block. This is a permutation, not a conditioned distribution. -/
def packing : (Rest × (Fin 1 → A)) ≃ ((Unit → A) × ((I → A) × (Fin 9 → A))) where
  toFun x := (fun _ => x.2 0,x.1.1,x.1.2)
  invFun x := ((x.2.1,x.2.2),fun _ => x.1 ())
  left_inv x := by
    apply Prod.ext
    · rfl
    · funext j; fin_cases j; rfl
  right_inv x := by
    apply Prod.ext
    · funext j; cases j; rfl
    · rfl

theorem sampling_law (f : ((Unit → A) × ((I → A) × (Fin 9 → A))) → ℚ) :
    mean (fun x : Rest => mean (fun v : Fin 1 → A => f (packing (x,v)))) =
      mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A => f (c,h,u)))) :=
  placement_law (I := I) (A := A) (C := Unit) (K := A) (V := Rest) (T := Fin 1 → A) 9 packing f

theorem bound_instance :
    mean (fun c : Unit → A => mean (fun h : I → A =>
      Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) ≤
      1/7 + mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
        Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) := by
  have b := actual_hidden_bound (I := I) (A := A) (C := Unit) (K := A) (V := Rest) shared (0:A) 9 1 1 pre honest post det
    (fun c => bounded (c ())) (fun c => valid (c ())) (fun c h => coverage h (c ()))
    packing (fun x : Rest => x.1) (by intros; rfl) coins slots
    (fun x v w => rest_product x.2 v w) (fun x => address_only x.1) windows
    (fun x v => window_map x.1 x.2 v) (fun x v => budget x.1 (v 0) (tape x.2 v)) (by norm_num)
  norm_num at b ⊢
  exact b

theorem actual_score (h : I → A) (s : A) :
    Round146.score (HiddenEvent shared det)
      (Round146.actual h pre (honest (fun _ => s)) post) = if s = 0 then 1 else 0 := by
  by_cases hm : h (source 0 s) = 0 <;>
    simp [Round146.score,Round146.Core.score,HiddenEvent,Round146.actual_plain,Round143.actual,
      Round146.erase,honest,tail,lastMode,hm,pre,post,eval,Round139.Hidden,
      shared,det,Round139.freshCache,Round139.cache,put,source,leaf,parent,eq_comm]

theorem actual_mass : mean (fun c : Unit → A => mean (fun h : I → A =>
    Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) = 1/8 := by
  have point (c : Unit → A) (h : I → A) :
      Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post) =
        if c () = 0 then 1 else 0 := by
    exact actual_score h (c ())
  simp_rw [point,mean_const]
  rw [resample_cell ()]
  simp only [Function.update_self,mean_const]
  norm_num [mean]

theorem bad_formula (h : I → A) (s : A) (u : Fin 9 → A) :
    Round146.Bad shared h (Round141.extend 0 u) pre (honest (fun _ => s)) ↔
      u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) := by
  by_cases hz : u 1 = 0 <;>
    simp [hz,Round146.Bad,Round146.Alias,Round146.PreAny,Round146.Core.Alias,
      Round146.Core.PreAny,Round146.Core.event,Round146.lower,pre,eval,honest,tail,lastMode,
      shared,Round139.cache,put,source,leaf,parent,Round141.extend]
  all_goals aesop

private theorem bad_two (c : A) :
    mean (fun a : A => mean (fun b : A =>
      if a = b ∨ a = c ∨ b = c then (1:ℚ) else 0)) = 11/32 := by
  simp only [mean,Fin.sum_univ_succ]
  fin_cases c <;> norm_num

theorem bad_mass : mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
    Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) = 11/32 := by
  have point (c : Unit → A) (h : I → A) (u : Fin 9 → A) :
      Round146.Bad shared h (Round141.extend 0 u) pre (honest c) ↔
        u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) := bad_formula h (c ()) u
  simp only [Round146.score,Round146.Core.score,point]
  have inner (h : I → A) : mean (fun u : Fin 9 → A =>
      if u 1 = u 2 ∨ u 1 = h (.inl 1) ∨ u 2 = h (.inl 1) then (1:ℚ) else 0) = 11/32 := by
    rw [AspisGeneric.mean_vector_succ]
    change mean (fun _ : A => mean (fun v : Fin 8 → A =>
      if v 0 = v 1 ∨ v 0 = h (.inl 1) ∨ v 1 = h (.inl 1) then (1:ℚ) else 0)) = 11/32
    rw [mean_const,AspisGeneric.mean_vector_succ]
    change mean (fun a : A => mean (fun v : Fin 7 → A =>
      if a = v 0 ∨ a = h (.inl 1) ∨ v 0 = h (.inl 1) then (1:ℚ) else 0)) = 11/32
    conv_lhs => arg 1; ext a; rw [AspisGeneric.mean_vector_succ]
    change mean (fun a : A => mean (fun b : A => mean (fun _ : Fin 6 → A =>
      if a = b ∨ a = h (.inl 1) ∨ b = h (.inl 1) then (1:ℚ) else 0))) = 11/32
    simp only [mean_const]
    exact bad_two _
  simp only [inner,mean_const]

/-- All premise families on ONE seeded, shared-prefix, adaptive-mode MEMO
fixture, followed by the FINAL theorem instance and exact actual/bad masses. -/
theorem joint_satisfier :
    (∀ s, Round146.Valid (honest (fun _ => s)) (fun _ => False)) ∧
    (∀ s, Round146.Bounded 9 (honest (fun _ => s))) ∧
    (∀ h s, Coverage shared det (honest (fun _ => s)) h) ∧
    (∀ h, AddressOnly coins slots shared h honest) ∧
    (∀ rest v w, Round141.SameRest coins slots (fun _ : Unit => v 0) (fun _ => w 0)
      (tape rest v) (tape rest w)) ∧
    (∀ h rest v i, Round139.Hidden shared det
      (run shared h (tape rest v) (honest (fun _ => v 0))).2
      (Round139.freshCache shared (run shared h (tape rest v) (honest (fun _ => v 0))).1) i →
      ∃ k, v k ∈ windows i) ∧
    (∀ h s u, ((eval (Round139.programmed det (run shared h u (honest (fun _ => s))).2 h)
      (post (run shared h u (honest (fun _ => s))).2 (eval h pre).2)).1.flatMap
        (fun r => windows r.1)).length ≤ 1) ∧
    (1 < Fintype.card A) ∧
    mean (fun c : Unit → A => mean (fun h : I → A => Round146.score (HiddenEvent shared det)
      (Round146.actual h pre (honest c) post))) = 1/8 ∧
    mean (fun c : Unit → A => mean (fun h : I → A => mean (fun u : Fin 9 → A =>
      Round146.score (fun _ : Unit => Round146.Bad shared h (Round141.extend 0 u) pre (honest c)) ()))) = 11/32 ∧
    mean (fun c : Unit → A => mean (fun h : I → A => Round146.score (HiddenEvent shared det)
      (Round146.actual h pre (honest c) post))) ≤ 1/7+11/32 ∧
    (0:ℚ) < 1/8 ∧ (1/8:ℚ) ≤ 109/224 := by
  refine ⟨valid,bounded,coverage,address_only,rest_product,window_map,budget,by norm_num,
    actual_mass,bad_mass,?_,by norm_num,by norm_num⟩
  simpa only [bad_mass] using bound_instance

/-- The operations of the accepted round146 fixture are retained. Source
addresses now carry the seed. The publication is explicitly richer so that
no CACHE-hit answer is treated as an independent discarded-slot carrier. -/
theorem fixture_shape (h : I → A) (s : A) (u : Nat → A) :
    (eval h pre).1.head? = some (.inl 0,h (.inl 0)) ∧
    (run shared h u (honest (fun _ => s))).1.head? = some (.inl 0,h (.inl 0)) ∧
    (run shared h u (honest (fun _ => s))).1.drop 7 = [(source 2 s,u 7),(source 2 s,u 7)] ∧
    lastMode 0 = .cache ∧ lastMode 1 = .memo := by
  simp [pre,eval,run_formula,lastMode]

#print axioms fixture_shape
#print axioms sampling_law
#print axioms bound_instance
#print axioms actual_score
#print axioms actual_mass
#print axioms bad_formula
#print axioms bad_mass
#print axioms joint_satisfier
end AspisRR.Round147.Fixture
