import Sound.Product

noncomputable section
namespace V2.Sound.IOP.Cube
open Polynomial Finset
variable {K : Type} [Field K] {n : ℕ}

abbrev Vector (K : Type) (n : ℕ) := Fin (2^n) → K

/-- Consecutive entries differ in the bit eliminated first. -/
def sectionAt (u : Vector K (n+1)) (j : Fin (2^n)) : K[X] :=
  let a := u (finProdFinEquiv (j,(0 : Fin 2)))
  let b := u (finProdFinEquiv (j,(1 : Fin 2)))
  C a + C (b-a) * X

def lower (u : Vector K (n+1)) (r : K) : Vector K n :=
  fun j => (sectionAt u j).eval r

def evaluate : (n : ℕ) → Vector K n → (Fin n → K) → K
  | 0,u,_ => u 0
  | n+1,u,r => evaluate n (lower u (r 0)) (Fin.tail r)

theorem linear (a b : K) : (C a + C b * X).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_C]; exact Nat.zero_le _
  · apply natDegree_mul_le.trans
    rw [natDegree_C,natDegree_X,zero_add]

def round (u v : Vector K (n+1)) : Short K 2 :=
  ⟨∑ j : Fin (2^n), sectionAt u j * sectionAt v j, by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (Nat.add_le_add (linear _ _) (linear _ _))⟩

theorem start (u v : Vector K (n+1)) :
    boundary (round u v).val = dot u v := by
  unfold boundary round dot
  let e : Fin (2^n) × Fin 2 ≃ Fin (2^(n+1)) := finProdFinEquiv
  rw [← Equiv.sum_comp e (fun i => u i * v i),
    Fintype.sum_prod_type,eval_finsetSum,eval_finsetSum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [e,sectionAt,eval_mul,eval_add,eval_C,eval_X,mul_zero,add_zero,mul_one,
    add_sub_cancel,Fin.sum_univ_two]
  ring_nf
  rfl

theorem advance (u v : Vector K (n+1)) (x : K) :
    (round u v).val.eval x = dot (lower u x) (lower v x) := by
  simp only [round,eval_finsetSum,eval_mul,dot,lower]

def steps : (n : ℕ) → Vector K (n+1) → Vector K (n+1) → (Fin (n+1) → K) →
    Fin (n+1) → Short K 2
  | 0,u,v,_ => fun _ => round u v
  | n+1,u,v,r => Fin.cons (round u v)
      (steps n (lower u (r 0)) (lower v (r 0)) (Fin.tail r))

theorem causal (n : ℕ) (u v : Vector K (n+1)) (r s : Fin (n+1) → K) (i : Fin (n+1))
    (h : ∀ j < i, r j = s j) : steps n u v r i = steps n u v s i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps,steps]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero,Fin.cons_zero]
    | succ i =>
      rw [Fin.cons_succ,Fin.cons_succ,h 0 (Fin.succ_pos i)]
      exact ih _ _ _ _ i fun j lt => h j.succ (Fin.succ_lt_succ_iff.mpr lt)

theorem chain (n : ℕ) (u v : Vector K (n+1)) (r : Fin (n+1) → K) :
    Chain (fun i => (steps n u v r i).val) r (dot u v)
      (evaluate (n+1) u r * evaluate (n+1) v r) := by
  induction n with
  | zero =>
    rw [steps]
    refine ⟨start u v,fun i => Fin.elim0 i,?_⟩
    letI : Unique (Fin (2^0)) := inferInstanceAs (Unique (Fin 1))
    rw [advance,dot,Fintype.sum_unique]
    rfl
  | succ n ih =>
    have h := ih (lower u (r 0)) (lower v (r 0)) (Fin.tail r)
    rw [steps]
    constructor
    · rw [Fin.cons_zero,start]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,advance]
        exact h.first
      | succ i =>
        rw [Fin.cons_succ,Fin.castSucc_succ,Fin.cons_succ]
        exact h.step i
    · rw [← Fin.succ_last,Fin.cons_succ]
      exact h.last

#print axioms linear
#print axioms start
#print axioms advance
#print axioms causal
#print axioms chain
end V2.Sound.IOP.Cube
