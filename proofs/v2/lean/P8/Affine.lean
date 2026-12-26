import P8.Total

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

variable (s : Statement) (z : Challenges F) (θ : F) (y : Point) (μ : F) (x : Point) (a : Opening)

def scaleAt (q : F × F) :=
  let d := (atSlot s x a Edge.src 0 q).1 * (atSlot s x a Edge.src 1 q).1
  let c := (atSlot s x a Edge.dst 0 q).1 * (atSlot s x a Edge.dst 1 q).1
  activeAt x * (d*c)^2

def laneChange (j : Fin 33) : F × F →ₗ[F] F :=
  if j.val < 31 then 0 else if j.val = 31 then
    scaleAt s x a z.1 • LinearMap.fst F F F else
    scaleAt s x a z.2 • LinearMap.snd F F F

def changeAt : F × F →ₗ[F] F :=
  (∏ i, ((1-y i)*(1-x i)+y i*x i)) •
    (∑ j : Fin 33, (θ^j.val) • laneChange s z x a j) +
  (μ + μ^2*(1-activeAt x)) • (LinearMap.fst F F F + (μ^2) • LinearMap.snd F F F)

variable {a} {b : Opening}
def fixedBase (a b : Opening) := ∀ i j, b i (baseCol j) = a i (baseCol j)
def diff (a b : Opening) := (b 0 27 - a 0 27,b 0 28 - a 0 28)

theorem helperChange (h : fixedBase a b) (q : F × F) (u v : F) :
    helperAt s x b q v = helperAt s x a q u + scaleAt s x a q * (v-u) := by
  have eq (f : Edge → Endpoint) (j : ℕ) : atSlot s x b f j q = atSlot s x a f j q := by
    simp only [atSlot,h _ _]
  simp only [helperAt,eq,scaleAt]
  ring

theorem laneDiff (h : fixedBase a b) (j : Fin 33) :
    atPoint s z x b j = atPoint s z x a j + laneChange s z x a j (diff a b) := by
  by_cases hj : j.val < 31
  · simp only [atPoint,h _ _,if_pos hj,laneChange,LinearMap.zero_apply,add_zero]
  simp only [atPoint,if_neg hj,if_neg (show ¬j.val < 7 by omega),laneChange]
  split <;> exact helperChange s x h _ _ _

theorem terminalDiff (h : fixedBase a b) (η : F) :
    terminalAt s z θ y μ η x b = terminalAt s z θ y μ η x a +
      (b 3 29-a 3 29) + η * changeAt s z θ y μ x a (diff a b) := by
  have eq : (ofFn 33 (atPoint s z x b)).eval θ = (ofFn 33 (atPoint s z x a)).eval θ +
      (∑ j : Fin 33, (θ^j.val) • laneChange s z x a j) (diff a b) := by
    simp only [ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,laneDiff s z x h,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  simp only [terminalAt,eq,changeAt,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul,diff]
  ring

#print axioms helperChange
#print axioms laneDiff
#print axioms terminalDiff
end V2.Sound.IOP.Payment
