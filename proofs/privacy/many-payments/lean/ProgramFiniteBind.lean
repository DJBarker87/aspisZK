import ProgramFiniteLaw
import V1FiniteLaw

noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.FiniteLaw
open HonestCall PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
set_option autoImplicit false
attribute [local irreducible] Finset.univ

def listExpect {T : Type} (xs : List (T × ℚ)) (test : T → ℚ) : ℚ :=
  (xs.map (fun z => z.2 * test z.1)).sum

def expectation {T : Type} (law : Law T) (test : T → ℚ) : ℚ := listExpect law.weights test

theorem listExpect_scale {T : Type} (xs : List (T × ℚ)) (a : ℚ) (test : T → ℚ) :
    listExpect (xs.map (fun z => (z.1,a*z.2))) test = a * listExpect xs test := by
  induction xs with
  | nil => simp only [listExpect,List.map_nil,List.sum_nil,mul_zero]
  | cons z xs ih =>
    simp only [List.map_cons,listExpect,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem listExpect_append {T : Type} (xs ys : List (T × ℚ)) (test : T → ℚ) :
    listExpect (xs ++ ys) test = listExpect xs test + listExpect ys test := by
  simp only [listExpect,List.map_append,List.sum_append]

def bindWeights {T Z : Type} (xs : List (T × ℚ)) (f : T → List (Z × ℚ)) : List (Z × ℚ) :=
  xs.flatMap (fun z => (f z.1).map (fun y => (y.1,z.2*y.2)))

theorem listExpect_bind {T Z : Type} (xs : List (T × ℚ)) (f : T → List (Z × ℚ))
    (test : Z → ℚ) :
    listExpect (bindWeights xs f) test = listExpect xs (fun t => listExpect (f t) test) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change listExpect ((f z.1).map (fun y => (y.1,z.2*y.2)) ++ bindWeights xs f) test = _
    rw [listExpect_append,listExpect_scale,ih]
    rfl

theorem expectation_const {T : Type} (law : Law T) (q : ℚ) :
    expectation law (fun _ => q) = q := by
  have scale : ∀ xs : List (T × ℚ), listExpect xs (fun _ => q) = (xs.map Prod.snd).sum * q := by
    intro xs
    induction xs with
    | nil => simp only [listExpect,List.map_nil,List.sum_nil,zero_mul]
    | cons z xs ih =>
      simp only [listExpect,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      ring
  rw [expectation,scale,law.normalized,one_mul]

def bind {T Z : Type} (law : Law T) (f : T → Law Z) : Law Z where
  weights := bindWeights law.weights (fun t => (f t).weights)
  nonnegative := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (law.nonnegative x hx) ((f x.1).nonnegative y hy)
  normalized := by
    have h := listExpect_bind law.weights (fun t => (f t).weights) (fun _ => 1)
    change listExpect (bindWeights law.weights (fun t => (f t).weights)) (fun _ => 1) =
      expectation law (fun t => expectation (f t) (fun _ => 1)) at h
    simp only [expectation_const] at h
    simpa only [listExpect,mul_one] using h

theorem expectation_bind {T Z : Type} (law : Law T) (f : T → Law Z) (test : Z → ℚ) :
    expectation (bind law f) test = expectation law (fun t => expectation (f t) test) :=
  listExpect_bind law.weights (fun t => (f t).weights) test

theorem expectation_push {T Z : Type} (law : Law T) (f : T → Z) (test : Z → ℚ) :
    expectation (push law f) test = expectation law (fun t => test (f t)) := by
  simp only [expectation,listExpect,push,List.map_map,Function.comp_def]

def point {T : Type} (t : T) : Law T where
  weights := [(t,1)]
  nonnegative := by
    intro z hz
    have h := List.mem_singleton.mp hz
    subst z
    exact zero_le_one
  normalized := by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem expectation_point {T : Type} (t : T) (test : T → ℚ) :
    expectation (point t) test = test t := by
  simp only [expectation,listExpect,point,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    one_mul,add_zero]

def uniformLaw (T : Type) [Fintype T] [Nonempty T] : Law T :=
  ofWeights uniform uniform_nonneg (by
    have h := expect_uniform (fun _ : T => (1 : ℚ))
    rw [average_const] at h
    simpa only [expect,mul_one] using h)

theorem expectation_uniform {T : Type} [Fintype T] [Nonempty T] (test : T → ℚ) :
    expectation (uniformLaw T) test = average test := by
  simp only [expectation,listExpect,uniformLaw,ofWeights,List.map_map,
    Function.comp_def,Finset.sum_map_toList]
  exact expect_uniform test

theorem mass_expectation {T : Type} (law : Law T) (event : T → Prop) :
    law.mass event = expectation law (fun t => indicator (event t)) := by
  unfold Law.mass expectation listExpect
  congr 1
  apply List.map_congr_left
  intro z hz
  by_cases h : event z.1 <;> simp only [indicator,h,ite_true,ite_false,mul_one,mul_zero]

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.expectation_bind
#print axioms ManySpend.FiniteLaw.expectation_uniform
#print axioms ManySpend.FiniteLaw.mass_expectation
