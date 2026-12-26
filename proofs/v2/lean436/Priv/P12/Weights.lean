import Priv.P10.Tests

noncomputable section
namespace V2.ZK.Packed.Eval
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

local notation "ι" => algebraMap M F

/-- The kernel evaluates a product in increasing index order. -/
def product (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n+1 => product f n * f n

theorem product_eq (f : ℕ → M) (n : ℕ) :
    product f n = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product,ih,Finset.prod_range_succ]

def iterate (x : M) : ℕ → M
  | 0 => x
  | n+1 => 2*(iterate x n)^2-1

def basisAt (x : M) (j b : ℕ) :=
  product (fun k => if j.testBit k then iterate x k else 1) b

theorem basis_eq (x : M) (j b : ℕ) : basisAt x j b = line x j b := by
  have eq (k : ℕ) : iterate x k = (fun y : M => 2*y^2-1)^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate,ih,Function.iterate_succ_apply']
  simp only [basisAt,product_eq,eq,line]

theorem mapped (x : M) (j b : ℕ) : ι (basisAt x j b) = line (ι x) j b := by
  have eq (k : ℕ) : ι (iterate x k) = (fun y : F => 2*y^2-1)^[k] (ι x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate,map_sub,map_mul,map_ofNat,map_pow,map_one,ih,Function.iterate_succ_apply']
  rw [basisAt,product_eq,map_prod,line]
  apply Finset.prod_congr rfl
  intro k _
  split
  · exact eq k
  · exact map_one _

def x (k : ℕ) : M := 17 + (k : M)^2
def shift (r k : ℕ) : M :=
  let u := x k
  let v := product (fun j => if k < j then x j else 1) 10
  if r = 0 then u else if r = 1 then u+v-2*u*v
  else if k = 6 ∨ k = 7 then 1-u else u

def early (r j : ℕ) :=
  product (fun i => if (Concrete.row j).testBit (9-i) then shift r i else 1-shift r i) 10

/-- A common specialisation for the two fold tests. -/
def Fixed (a : Points) : Prop :=
  (∀ i, a.x i = ι (x i)) ∧ (∀ i, a.t i = ι (7 + (i.val : M))) ∧ a.node = fixedNodes

theorem testFixed : Fixed (artificial test) := by
  refine ⟨fun i => ?_,fun i => ?_,rfl⟩
  · simp only [artificial,test,if_neg (show ¬i.val+3 < 3 by omega),
      if_pos (show i.val+3 < 13 by omega),Nat.add_sub_cancel,x,map_add,map_ofNat,map_pow,map_natCast]
  · simp only [artificial,test,if_pos i.isLt,map_add,map_ofNat,map_natCast]

variable {a : Points} (h : Fixed a)
include h
theorem shift_eq (r : ℕ) (i : Fin 10) : ι (shift r i) = shifted a r i := by
  simp only [shift,product_eq,← Fin.prod_univ_eq_prod_range,shifted,h.1]
  simp only [apply_ite ι,map_prod,map_one,map_add,map_sub,map_mul,map_ofNat,Fin.lt_def]

theorem early_eq (r j : ℕ) (lt : r < 3) : ι (early r j) = weights a r j := by
  simp only [early,product_eq,← Fin.prod_univ_eq_prod_range,map_prod,weights,if_pos lt,
    apply_ite ι,shift_eq h,map_sub,map_one]

def late (r j : ℕ) : M :=
  let t := 7 + (((r-4)%3 : ℕ) : M)
  let u := (1-t^2)/(1+t^2)
  let v := 2*t/(1+t^2)
  basisAt u (j/2) 9 * (if j%2 = 0 then 1 else v)

theorem late_eq (r j : ℕ) (lo : 4 ≤ r) : ι (late r j) = weights a r j := by
  simp only [late,map_mul,mapped,apply_ite ι,map_one,map_div₀,map_sub,map_add,map_pow,
    map_ofNat,map_natCast,weights,if_neg (by omega : ¬r < 3),if_neg (by omega : r ≠ 3),h.2.1]

def channel (r j : ℕ) : M :=
  if j%4 = r%4 then basisAt (101 + (((r/4)%21 : ℕ) : M)) (j/4) 8 else 0

def front (i j : ℕ) : M :=
  if i = 0 then (if inactive j then 1 else 0)
  else if i < 4 then early (i-1) j else if i = 4 then 0
  else if i < 8 then late (i-1) j else channel (i-8) j

theorem front_eq (i j : ℕ) (hz : i = 4 → W a 4 j = 0) :
    W a i j = ι (front i j) := by
  by_cases u : i = 4
  · rw [u,hz u]
    simp [front]
  simp only [front,apply_ite ι,map_one,map_zero,W,if_neg u]
  split
  · rfl
  split
  · split
    · rw [early_eq h _ _ (by omega)]
    · rw [late_eq h _ _ (by omega)]
  · rw [if_neg (by omega : ¬ i < 4)]
    simp only [leaf,channel,h.2.2,fixedNodes,basis_eq,apply_ite ι,map_zero]

#print axioms product_eq
#print axioms basis_eq
#print axioms mapped
#print axioms testFixed
#print axioms shift_eq
#print axioms early_eq
#print axioms late_eq
#print axioms front_eq
end V2.ZK.Packed.Eval
