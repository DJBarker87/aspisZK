import P6.Endpoints
import P6.Residues

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

variable (s : Statement) (a : BaseTrace) (z : F × F) {f : Edge → Endpoint}

def term (i : Link) (f : Edge → Endpoint) :=
  if enabled s i then (z.2 - (pattern a i (f (edge i))).eval z.1)⁻¹ else 0

def share (r : ℕ) (f : Edge → Endpoint) (j : ℕ) :=
  ∑ i : Link, if (f (edge i)).r = r ∧ (f (edge i)).slot = j then term s a z i f else 0

attribute [local irreducible] pattern edge enabled Links.guard

theorem slotLaw (h : ((links s a).guard z.1).eval z.2 ≠ 0)
    (side : Side f) (r j : ℕ) :
    (slots s a r f j z).1 ≠ 0 ∧
    (slots s a r f j z).2 = share s a z r f j * (slots s a r f j z).1 := by
  let keys := univ.filter fun i : Link => (f (edge i)).r = r ∧ (f (edge i)).slot = j
  have good := safe _ _ h
  have eq : share s a z r f j = ∑ i ∈ keys, term s a z i f := (sum_filter _ _).symm
  rw [eq]
  unfold slots
  change z.2 - (∑ i ∈ keys, _) ≠ 0 ∧ (∑ i ∈ keys, _) =
    _ * (z.2 - (∑ i ∈ keys, _))
  by_cases ne : keys.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have one : keys = {i} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hi,fun k hk => ?_⟩
      obtain ⟨e,b⟩ := (mem_filter.mp hk).2
      obtain ⟨c,d⟩ := (mem_filter.mp hi).2
      exact unique side (e.trans c.symm) (b.trans d.symm)
    have nz : z.2 - (pattern a i (f (edge i))).eval z.1 ≠ 0 := by
      rcases side with rfl|rfl
      · exact (good.2 i).1
      · exact (good.2 i).2
    simp only [one,sum_singleton,term]
    refine ⟨nz,?_⟩
    split
    · exact (inv_mul_cancel₀ nz).symm
    · exact (zero_mul _).symm
  · simp only [not_nonempty_iff_eq_empty.mp ne,sum_empty,zero_mul,sub_zero,good.1,ne_eq,
      not_false_eq_true,and_self]

theorem cleared {K : Type} [Field K] {u v x y : K × K} {a b c d h : K}
    (hu : u.1 ≠ 0 ∧ u.2 = a*u.1) (hv : v.1 ≠ 0 ∧ v.2 = b*v.1)
    (hx : x.1 ≠ 0 ∧ x.2 = c*x.1) (hy : y.1 ≠ 0 ∧ y.2 = d*y.1)
    (e : u.1*v.1*(x.1*y.1)*(u.1*v.1*(h*(x.1*y.1)+(x.2*y.1+y.2*x.1))-
      x.1*y.1*(u.2*v.1+v.2*u.1)) = 0) : h = a+b-(c+d) := by
  have nz := mul_ne_zero (mul_ne_zero hu.1 hv.1) (mul_ne_zero hx.1 hy.1)
  have t := (mul_eq_zero.mp e).resolve_left nz
  rw [hu.2,hv.2,hx.2,hy.2] at t
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left nz
  linear_combination t

#print axioms slotLaw
#print axioms cleared
end V2.Sound.IOP.Payment
