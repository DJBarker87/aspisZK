import Priv.P10.Projection

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def step (x : Poly) := C 2*x^2 - 1
def basis (i : Fin 21) (j bits : ℕ) : Poly :=
  ∏ k ∈ Finset.range bits, if j.testBit k then step^[k] (X i) else 1

theorem power (i : Fin 21) (k : ℕ) : (step^[k] (X i)).totalDegree ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',step,pow_succ (2:ℕ) k]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      apply (totalDegree_pow _ _).trans
      omega
    · rw [totalDegree_one]; omega

theorem degree (i : Fin 21) (j n : ℕ) : (basis i j n).totalDegree < 2^n := by
  induction n with
  | zero => simp [basis]
  | succ n ih =>
    rw [basis,Finset.prod_range_succ,pow_succ]
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    unfold basis at ih
    split
    · have := power i n
      omega
    · rw [totalDegree_one]; omega

theorem value (x : Nodes) (i : Fin 21) (j : ℕ) : eval x (basis i j 8) = line (x i) j 8 := by
  rw [basis,map_prod,line]
  apply Finset.prod_congr rfl
  intro k _
  split
  · have eq (n) : eval x (step^[n] (X i)) = (fun y : M => 2*y^2-1)^[n] (x i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step,map_sub,
          map_mul,eval_C,map_pow,ih,map_one]
    exact eq k
  · exact map_one _

def atNodes (p : Points) (x : Nodes) : Points := { p with node := x }

theorem basisEntry (i : Fin 21) (j : ℕ) :
    Entry (fun x => line (x i) j 8) :=
  ⟨1,basis i j 8,Nat.le_of_lt_succ (degree i j 8),fun x => by rw [value,smul_eq_mul,mul_one]⟩

variable (p : Points)

theorem leafEntry (r j : ℕ) : Entry (fun x => leaf (atNodes p x) r j) := by
  unfold leaf
  by_cases h : j%4 = r%4
  · simp only [if_pos h]
    exact basisEntry _ _
  · simp only [if_neg h]; exact constant _

theorem embedded {f : Nodes → M} (h : Entry f) :
    Entry (fun x => algebraMap M F (f x)) := by
  obtain ⟨z,g,hg,h⟩ := h
  exact ⟨algebraMap M F z,g,hg,fun x => by dsimp only; rw [h,smul_eq_mul,map_mul,Algebra.smul_def]⟩

theorem lifted {f : Nodes → F} (h : Entry f) :
    Entry (fun x => algebraMap F G (f x)) := by
  obtain ⟨z,g,hg,h⟩ := h
  refine ⟨algebraMap F G z,g,hg,fun x => ?_⟩
  dsimp only
  rw [h,Algebra.smul_def,map_mul,Algebra.smul_def,← IsScalarTower.algebraMap_apply M F G]

theorem weightEntry (r j : ℕ) : Entry (fun x => W (atNodes p x) r j) := by
  by_cases h : r < 8
  · simp only [W,if_pos h,weights,shifted,atNodes]
    exact constant _
  · simp only [W,if_neg h,if_neg (show r ≠ 0 by omega)]
    exact embedded (leafEntry p _ _)

theorem dualSame (x : Nodes) (j : ℕ) : dualWeight (atNodes p x) j = dualWeight p j := by
  unfold dualWeight
  apply congrArg (algebraMap F G)
  apply Finset.sum_congr rfl
  intro k hk
  simp only [W,if_pos (Finset.mem_range.mp hk),weights,shifted,atNodes]

theorem foldedEntry (r j : ℕ) : Entry (fun x => L (atNodes p x) r j) := by
  by_cases a : r < 64
  · simp only [L,if_pos a,atNodes]
    exact constant _
  by_cases b : r < 148
  · simp only [L,if_neg a,if_pos b]
    by_cases h : j/4%4 = (r-64)%4
    · simp only [if_pos h]
      obtain ⟨z,g,hg,hz⟩ := lifted (embedded (basisEntry ⟨((r-64)/4)%21,by omega⟩ (4*(j/16))))
      refine ⟨p.alpha^(j%4)*z,g,hg,fun x => ?_⟩
      simp only [atNodes,hz,mul_smul_comm]
    · simp only [if_neg h]; exact constant _
  · simp only [L,if_neg a,if_neg b,dual,dualSame]
    simp only [atNodes]
    exact constant _

attribute [local irreducible] column spareIndex
theorem trace (i : Fin 119) (j : Fin 221) :
    Entry (fun x => traceMatrix (atNodes p x) i j) := by
  by_cases a : i.val < 35
  · simp only [traceMatrix,baseEntry,if_pos a,weights,shifted,atNodes]
    exact constant _
  simp only [traceMatrix,baseEntry,if_neg a]
  obtain ⟨z,g,d,h⟩ := leafEntry p (i.val-35) (column common j.val)
  obtain ⟨w,f,e,k⟩ := leafEntry p (i.val-35) 1023
  let t := if inactive (column common j.val) then f * C w else 0
  have dt : t.totalDegree ≤ 255 := by
    unfold t
    split
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,add_zero]; exact e)
    · simp
  refine ⟨1,g * C z - t,(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
    (by rw [totalDegree_C,add_zero]; exact d)) dt),fun x => ?_⟩
  unfold t
  split <;> simp only [h,k,smul_eq_mul,map_sub,map_mul,eval_C,map_zero,mul_one]

theorem helper (i : Fin 254) (j : Fin 817) :
    Entry (fun x => helperMatrix (atNodes p x) i j) := by
  by_cases a : i.val < 92
  · simp only [helperMatrix,if_pos a]
    exact lifted (weightEntry p _ _)
  · simp only [helperMatrix,if_neg a]
    exact foldedEntry p _ _

theorem mask (i : Fin 92) (j : Fin 744) :
    Entry (fun x => maskW (atNodes p x) i j) := weightEntry p _ _

#print axioms degree
#print axioms value
#print axioms trace
#print axioms helper
#print axioms mask
end V2.ZK.Concrete.Fibre
