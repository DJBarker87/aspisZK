import Sound.Decision

noncomputable section
namespace V2.Sound.IOP.Sequential
open Polynomial
open scoped Classical

variable {K : Type} [Field K] {d n : ℕ}

/-- The payload has d coefficients in increasing order, skipping degree one. -/
def skip (a : Fin (d+1) → K) : Short K (d+1) :=
  ⟨ofFn (d+2) (fun j => if j.val = 1 then 0 else a ⟨j.val - 1,by omega⟩),
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)⟩

def restore (raw : Short K (d+1)) (b : K) : Short K (d+1) :=
  ⟨raw.val + C (b - boundary raw.val) * X, natDegree_add_le _ _ |>.trans
    (max_le raw.property (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; omega)))⟩

theorem uniqueLinear (raw : Short K (d+1)) (b x : K) :
    boundary (raw.val + C x * X) = b ↔ x = b - boundary raw.val := by
  simp only [boundary,eval_add,eval_mul,eval_C,eval_X,mul_zero,mul_one,add_zero]
  rw [← add_assoc,add_comm (_ + _),eq_sub_iff_add_eq]

theorem restored (raw : Short K (d+1)) (b : K) :
    boundary (restore raw b).val = b :=
  (uniqueLinear raw b _).mpr rfl

theorem uniqueFourth (h : (4 : K) ≠ 0) (b a x : K) :
    4 * (a+x) = b ↔ x = b/4-a := by
  rw [eq_sub_iff_add_eq,eq_div_iff h,add_comm x,mul_comm]

def running (raw : Fin n → Short K (d+1)) (r : Fin n → K) (start : K) : ℕ → K
  | 0 => start
  | i+1 => if h : i < n then
      (restore (raw ⟨i,h⟩) (running raw r start i)).val.eval (r ⟨i,h⟩)
    else 0

def sent (raw : Fin n → Short K (d+1)) (r : Fin n → K) (start : K) (i : Fin n) :=
  restore (raw i) (running raw r start i.val)

theorem causal {a b : Fin n → Short K (d+1)} {r s : Fin n → K} {u v : K}
    (i : Fin n) (init : u = v) (payload : ∀ j ≤ i, a j = b j)
    (prev : ∀ j < i, r j = s j) :
    sent a r u i = sent b s v i := by
  have same (k : ℕ) (hk : k ≤ i.val) : running a r u k = running b s v k := by
    induction k with
    | zero => exact init
    | succ k ih =>
      have lt : k < n := by omega
      have e : (⟨k,lt⟩ : Fin n) < i := hk
      rw [running,running,dif_pos lt,dif_pos lt,ih (by omega),payload _ e.le,prev _ e]
  rw [sent,sent,same i.val le_rfl,payload i le_rfl]

theorem boundaries (a : Fin (n+1) → Short K (d+1)) (r : Fin (n+1) → K) (u : K) :
    Chain (fun j => (sent a r u j).val) r u (running a r u (n+1)) := by
  constructor
  · exact restored _ _
  · intro i
    rw [sent,restored,Fin.val_succ,running,dif_pos (show i.val < n+1 by omega)]
    rfl
  · rw [running,dif_pos (Nat.lt_succ_self _)]
    rfl

#print axioms uniqueLinear
#print axioms uniqueFourth
#print axioms causal
#print axioms boundaries
end V2.Sound.IOP.Sequential
