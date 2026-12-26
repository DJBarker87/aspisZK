import P7.Validation

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

abbrev small := (algebraMap M F).range

theorem unpack (f : State) (g : ℕ)
    (baseField : ∀ i : Fin 4, f (4*g+i.val) ∈ small)
    (zero : pack f g = 0) (j : Fin 4) : f (4*g+j.val) = 0 := by
  choose v hv using (show ∀ i : Fin 4, ∃ x : M, algebraMap M F x = f (4*g+i.val) from baseField)
  let b := AdjoinRoot.powerBasis quintic_irreducible.ne_zero
  have dim : b.dim = 5 := (AdjoinRoot.powerBasis_dim _).trans degree_f
  let idx := fun i : Fin 4 => (⟨i.val,by omega⟩ : Fin b.dim)
  have inj : Function.Injective idx := fun _ _ h => Fin.ext (congrArg (@Fin.val b.dim) h)
  have eq : ∑ i, v i • b.basis (idx i) = 0 := by
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) zero
    rw [b.basis_eq_pow,Algebra.smul_def,hv,mul_comm]
    rfl
  have h := congrArg (fun x => b.basis.repr x (idx j)) eq
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Module.Basis.repr_self,
    Finsupp.smul_apply,smul_eq_mul,map_zero,Finsupp.zero_apply] at h
  rw [sum_eq_single j] at h
  · rw [Finsupp.single_eq_same,mul_one] at h
    rw [← hv,h,map_zero]
  · intro k _ ne
    rw [Finsupp.single_eq_of_ne (inj.ne (Ne.symm ne)),mul_zero]
  · simp

theorem binaryRange (v : State) (h : ∀ i < 30, bits v i = 0) :
    ∃ n : ℕ, n < 2^30 ∧ binaryValue v = n := by
  have bit (i : Fin 30) : v i.val = 0 ∨ v i.val = 1 := by
    have e := h i i.isLt
    rw [bits,if_pos i.isLt,sq,← mul_sub_one] at e
    exact (mul_eq_zero.mp e).imp_right sub_eq_zero.mp
  let d (i : Fin 30) : ℕ := if v i.val = 0 then 0 else 1
  refine ⟨∑ i, 2^i.val*d i,?_,?_⟩
  · have le : ∑ i, 2^i.val*d i ≤ ∑ i : Fin 30, (2:ℕ)^i.val := by
      apply sum_le_sum
      intro i _
      unfold d
      split <;> simp
    have eq : (∑ i : Fin 30, (2:ℕ)^i.val) < 2^30 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (2:ℕ)^i)]
      have geo (k : ℕ) : (∑ i ∈ range k, (2:ℕ)^i)+1 = 2^k := by
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ,pow_succ]; omega
      exact Nat.lt_of_succ_le (geo _).le
    exact le.trans_lt eq
  · simp only [binaryValue,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply sum_congr rfl
    intro i _
    rcases bit i with hv | hv <;> simp [d,hv]

theorem coefficient (a : BaseTrace) (i : Link) (e : Endpoint) (k : ℕ) (hk : k < e.width) :
    (pattern a i e).coeff (k+1) = cell a e.r (e.start+k) := by
  rw [pattern,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,finsetSum_coeff,sum_eq_single k]
  · rw [coeff_C_mul_X_pow]; simp
  · intro j _ ne
    rw [coeff_C_mul_X_pow]; simp [Ne.symm ne]
  · exact fun hn => (hn (mem_range.mpr hk)).elim

theorem connected (s : Statement) (a : BaseTrace) (i : Link)
    (h : difference s a i = 0) (on : enabled s i = true)
    (k : ℕ) (hs : k < (edge i).src.width) (hd : k < (edge i).dst.width) :
    cell a (edge i).src.r ((edge i).src.start+k) =
    cell a (edge i).dst.r ((edge i).dst.start+k) := by
  simp only [difference,links,mem_filter,mem_univ,true_and,on,if_true,sub_eq_zero] at h
  rw [← coefficient a i _ k hs,← coefficient a i _ k hd,h]

#print axioms unpack
#print axioms binaryRange
#print axioms coefficient
#print axioms connected
end V2.Sound.IOP.Payment
