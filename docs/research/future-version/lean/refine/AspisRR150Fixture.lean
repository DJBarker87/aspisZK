import AspisRR150Path
import Mathlib.Tactic.FinCases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150.FragmentOne
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 AspisGeneric
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
abbrev A := Fin 8
abbrev I := A ⊕ (A × A)
abbrev X := Fin 2 → A
def source (seed : A) : I := .inl seed
def frame (t payload : A) : I := .inr (t,payload)
def S (_ : I) : Prop := False
def H (_ : X) (_ : I) : A := 0
def honest (c : Fin 2 → A) : Round146.Code I A Bool :=
  .ask .renew (source (c 0)) (fun t => if t = 0 then .done false else
    .ask .renew (frame t (c 1)) (fun _ => .done true))
def ci (x : X) (v : Fin 2 → A) : Fin 2 → A := ![v 0,x 0]
def ti (x : X) (v : Fin 2 → A) (j : Nat) : A := if j = 0 then v 1 else x 1
def g (_ : X) (v : Fin 2 → A) : Bool := decide (v 1 = 0)
def coins (_ : X) (_ : Bool) : Set (Fin 2) := {0}
def slots (_ : X) (_ : Bool) : Set Nat := {0}
def det (_ : Option Bool) (_ : I) : Option A := none
def post (x : X) (pi : Option Bool) : Program I A Unit :=
  if pi = some true then .ask (frame 1 (x 0)) (fun _ => .done ()) else .done ()
def windows : I → List A
  | .inl s => [s]
  | .inr (t,_) => [t]

theorem run_formula (x : X) (v : Fin 2 → A) :
    run S (H x) (ti x v) (honest (ci x v)) =
      if v 1 = 0 then ([(source (v 0),v 1)],some false) else
        ([(source (v 0),v 1),(frame (v 1) (x 0),x 1)],some true) := by
  by_cases h : v 1 = 0 <;>
    simp [run,Round146.direct_fresh,Round146.run,honest,ci,ti,S,h]

theorem safe (x : X) (v : Fin 2 → A) :
    ¬Round146.Alias S (H x) (ti x v) (honest (ci x v)) := by
  by_cases h : v 1 = 0 <;>
    simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,
      Round146.lower,honest,ci,ti,S,source,frame,put,h]

theorem count (x : X) : (classes (g x)).card ≤ 2 := by
  exact (Finset.card_le_univ _).trans (by decide)

theorem rest (x : X) (v w : Fin 2 → A) :
    Round141.SameRest (coins x (g x v)) (slots x (g x v))
      (ci x v) (ci x w) (ti x v) (ti x w) := by
  constructor
  · intro j hj; fin_cases j
    · simp [coins] at hj
    · rfl
  · intro j hj
    have ne : j ≠ 0 := by simpa [slots] using hj
    simp [ti,ne]

theorem address_only : AddressOnlyWithin coins slots ci ti g S H honest := by
  constructor
  · intro x v w eq _ _ _
    have guard : (v 1 = 0 ↔ w 1 = 0) := by simpa [g] using eq
    by_cases hv : v 1 = 0
    · have hw := guard.mp hv
      refine ⟨by simp [run_formula,hv,hw],?_,?_,?_⟩
      · simp only [pathShape,run_formula]
        simp [hv,hw,trace,honest,ci,ti,S]
      · simp [run_formula,hv,hw,S] <;> first | rfl | exact ⟨rfl,rfl⟩
      · intro j hj
        cases j with
        | zero => simp [slots] at hj
        | succ j => simp [run_formula,hv,hw]
    · have hw : w 1 ≠ 0 := fun h => hv (guard.mpr h)
      refine ⟨by simp [run_formula,hv,hw],?_,?_,?_⟩
      · simp only [pathShape,run_formula]
        simp [hv,hw,trace,honest,ci,ti,S,source,frame,put]
      · simp [run_formula,hv,hw,S] <;> first | rfl | exact ⟨rfl,rfl⟩
      · intro j hj
        match j with
        | 0 => simp [slots] at hj
        | 1 => simp [run_formula,hv,hw]
        | n+2 => simp [run_formula,hv,hw]
  · intro x v j hj
    have eq : j = 0 := by simpa [slots] using hj
    subst j
    simp [trace,honest,ci,S]

theorem valid (c : Fin 2 → A) : Round146.Valid (honest c) (fun _ => False) := by
  simp [Round146.Valid,Round146.Core.Valid,Round146.lower,honest]
  intro a; split_ifs <;> simp [Round146.lower,Round146.Core.Valid]
theorem bounded (c : Fin 2 → A) : Round146.Bounded 2 (honest c) := by
  simp [Round146.Bounded,Round146.Core.Bounded,Round146.lower,honest]
  intro a; split_ifs <;> simp [Round146.lower,Round146.Core.Bounded]
theorem coverage (x : X) (c : Fin 2 → A) : Coverage S det (honest c) (H x) := by
  intro u
  simp [det]

theorem window_map (x : X) (v : Fin 2 → A) (i : I)
    (hi : Round139.Hidden S det (run S (H x) (ti x v) (honest (ci x v))).2
      (Round139.freshCache S (run S (H x) (ti x v) (honest (ci x v))).1) i) :
    ∃ k, v k ∈ windows i := by
  have read : ∃ a, (i,a) ∈ (run S (H x) (ti x v) (honest (ci x v))).1 := by
    apply (cache_domain _ i).mp
    simpa [Round139.freshCache,S] using hi.2.1
  obtain ⟨a,read⟩ := read
  by_cases h : v 1 = 0 <;> simp only [run_formula,h,ite_true,ite_false,
    List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at read
  · obtain ⟨rfl,_⟩ := read
    exact ⟨0,by simp [windows,source]⟩
  · rcases read with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨0,by simp [windows,source]⟩
    · exact ⟨1,by simp [windows,frame]⟩

theorem budget (x : X) (v : Fin 2 → A) :
    ((eval (Round139.programmed det (run S (H x) (ti x v) (honest (ci x v))).2 (H x))
      (post x (run S (H x) (ti x v) (honest (ci x v))).2)).1.flatMap
        (fun r => windows r.1)).length ≤ 1 := by
  by_cases h : v 1 = 0 <;> simp [run_formula,h,post,eval,windows,frame]

def score (x : X) (v : Fin 2 → A) : ℚ :=
  if ¬Round146.Alias S (H x) (ti x v) (honest (ci x v)) ∧
    Hit S det (H x) (run S (H x) (ti x v) (honest (ci x v)))
      (post x (run S (H x) (ti x v) (honest (ci x v))).2) then 1 else 0

theorem score_formula (x : X) (v : Fin 2 → A) :
    score x v = if v 1 = 1 then 1 else 0 := by
  by_cases h : v 1 = 0 <;>
    simp [score,safe,Hit,run_formula,h,post,Round139.touched,Round139.Hidden,
      Round139.freshCache,Round139.cache,put,S,det,source,frame,eq_comm]

theorem exact_mass (x : X) : mean (score x) = 1/8 := by
  rw [show score x = (fun v => if v 1 = 1 then (1:ℚ) else 0) from funext (score_formula x)]
  rw [mean_vector_succ]
  change mean (fun _ : A => mean (fun w : Fin 1 → A => if w 0 = 1 then (1:ℚ) else 0)) = _
  rw [mean_const,mean_vector_succ]
  simp only [Fin.cons_zero,mean_const]
  norm_num [mean,Fin.sum_univ_succ]

theorem bound_instance : mean (fun x : X => mean (score x)) ≤ 4/7 := by
  let weight := fun _ : X => (1:ℚ)/(Fintype.card X:ℚ)
  have b := fresh_hit_bound weight (by intro x; norm_num [weight])
    (by simp [weight]) 2 1 2 coins slots ci ti g count
    (fun x v w _ => rest x v w) S H honest address_only det post windows window_map budget (by norm_num)
  have law : (∑ x, weight x * mean (score x)) = mean (fun x => mean (score x)) := by
    conv_rhs => unfold mean
    dsimp only [weight]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _; ring
  change (∑ x, weight x * mean (score x)) ≤ _ at b
  rw [law] at b
  norm_num at b ⊢
  exact b

/-- Exact product reindexing; payload, leaf answer, seed and t are four
independent coordinates, each sampled once. The source is a0(seed). -/
def packing : (X × (Fin 2 → A)) ≃ ((Fin 2 → A) × (Fin 2 → A)) where
  toFun q := (ci q.1 q.2,![q.2 1,q.1 1])
  invFun q := (![q.1 1,q.2 1],![q.1 0,q.2 0])
  left_inv q := by
    apply Prod.ext <;> funext j <;> fin_cases j <;> rfl
  right_inv q := by
    apply Prod.ext <;> funext j <;> fin_cases j <;> rfl

theorem sampling_law (test : (Fin 2 → A) → View I A (Option Bool) → ℚ) :
    mean (fun x : X => mean (fun v : Fin 2 → A =>
      test (ci x v) (run S (H x) (ti x v) (honest (ci x v))))) =
      mean (fun c : Fin 2 → A => mean (fun u : Fin 2 → A =>
        test c (run S (fun _ => 0) (Round141.extend 0 u) (honest c)))) := by
  rw [← mean_prod,← mean_prod]
  have eq (x : X) (v : Fin 2 → A) :
      run S (H x) (ti x v) (honest (ci x v)) =
        run S (fun _ => 0) (Round141.extend 0 (![v 1,x 1] : Fin 2 → A)) (honest (ci x v)) := by
    by_cases h : v 1 = 0 <;>
      simp [run,Round146.direct_fresh,Round146.run,honest,ci,ti,S,H,h,Round141.extend]
  convert mean_equiv packing (fun q =>
    test q.1 (run S (fun _ => 0) (Round141.extend 0 q.2) (honest q.1))) using 1
  apply mean_congr; intro q
  exact congrArg (test (ci q.1 q.2)) (eq q.1 q.2)

theorem two_paths (x : X) :
    g x (fun _ => 0) = true ∧ g x (fun _ => 1) = false ∧
    pathShape S (H x) (ti x (fun _ => 0)) (honest (ci x (fun _ => 0))) = (1,[.renew]) ∧
    pathShape S (H x) (ti x (fun _ => 1)) (honest (ci x (fun _ => 1))) = (2,[.renew,.renew]) := by
  simp only [pathShape,run_formula]
  norm_num [g,trace,honest,ci,ti,S]

/-- All proof premises for this same program, including consumption, whole
Hidden inventory and the exact nonzero hit mass. The first source is seeded
so it too has a carrier; no public constant Hidden source is omitted. -/
theorem joint_satisfier :
    AddressOnlyWithin coins slots ci ti g S H honest ∧
    (∀ x, (classes (g x)).card ≤ 2) ∧
    (∀ x v w, Round141.SameRest (coins x (g x v)) (slots x (g x v))
      (ci x v) (ci x w) (ti x v) (ti x w)) ∧
    (∀ c, Round146.Valid (honest c) (fun _ => False)) ∧
    (∀ c, Round146.Bounded 2 (honest c)) ∧
    (∀ x c, Coverage S det (honest c) (H x)) ∧
    (∀ x v i, Round139.Hidden S det (run S (H x) (ti x v) (honest (ci x v))).2
      (Round139.freshCache S (run S (H x) (ti x v) (honest (ci x v))).1) i → ∃ k, v k ∈ windows i) ∧
    (∀ x v, ((eval (Round139.programmed det (run S (H x) (ti x v) (honest (ci x v))).2 (H x))
      (post x (run S (H x) (ti x v) (honest (ci x v))).2)).1.flatMap (fun r => windows r.1)).length ≤ 1) ∧
    (1 < Fintype.card A) ∧
    mean (fun x : X => mean (score x)) = 1/8 ∧
    mean (fun x : X => mean (score x)) ≤ 4/7 ∧ (1/8:ℚ) ≤ 4/7 :=
  ⟨address_only,count,rest,valid,bounded,coverage,window_map,budget,by norm_num,
    by simp only [exact_mass,mean_const],bound_instance,by norm_num⟩

#print axioms sampling_law
#print axioms two_paths
#print axioms run_formula
#print axioms safe
#print axioms count
#print axioms rest
#print axioms address_only
#print axioms valid
#print axioms bounded
#print axioms coverage
#print axioms window_map
#print axioms budget
#print axioms score_formula
#print axioms exact_mass
#print axioms bound_instance
#print axioms joint_satisfier
end AspisRR.Round150.FragmentOne
