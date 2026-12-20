import P8.Coefficients

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

def mono (i : Fin 10) (n : ℕ) (x : Point) := (x i)^n

variable (r : Point)

theorem constantSamples {f : Point → F} (j : Fin 270) (c : F)
    (hc : ∀ k, samples r (roundAt j) f k = c) : coefficients r f j = 0 := by
  have eq : C c = (Lagrange.interpolate univ node28) (samples r (roundAt j) f) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ distinct28.injOn
    · apply degree_le_natDegree.trans_lt
      simp
    · intro k _
      rw [hc,eval_C]
  change ((Lagrange.interpolate univ node28) _).coeff _ = _
  rw [← eq,coeff_C,if_neg (by omega)]

theorem otherRound (i : Fin 10) (n : ℕ) (j : Fin 270) (h : i ≠ roundAt j) :
    coefficients r (mono i n) j = 0 := by
  apply constantSamples r j (samples r (roundAt j) (mono i n) 0)
  intro k
  change remainingSum (mono i n) _ _ = remainingSum (mono i n) _ _
  simp only [remainingSum,mono,splice,Function.update_of_ne h]

theorem thisRound (j : Fin 270) (n : ℕ) (h : n < 28) :
    coefficients r (mono (roundAt j) n) j =
      if n = j.val%27+1 then 2^(9-j.val/27) else 0 := by
  let i := roundAt j
  let c := (2:F)^(9-i.val)
  have eq : monomial n c = (Lagrange.interpolate univ node28) (samples r i (mono i n)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ distinct28.injOn
    · apply degree_le_natDegree.trans_lt
      rw [card_univ,Fintype.card_fin]
      exact_mod_cast lt_of_le_of_lt (natDegree_monomial_le c) h
    intro k _
    rw [eval_monomial]
    change _ = remainingSum (mono i n) (i.val+1) (Function.update r i (node28 k))
    simp only [remainingSum,mono,splice,if_pos (Nat.lt_succ_self _),Function.update_self,
      sum_const,card_univ,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    have two : (2:F) ≠ 0 := by simpa using characteristic 2 (by decide) (by decide)
    rw [eq_div_iff (pow_ne_zero _ two),mul_right_comm,show c*2^(i.val+1) = 2^10 by
      rw [show c = (2:F)^(9-i.val) from rfl,← pow_add,show 9-i.val+(i.val+1) = 10 by omega]]
  change ((Lagrange.interpolate univ node28) (samples r i (mono i n))).coeff _ = _
  rw [← eq,coeff_monomial]
  rfl

def maskFunction (u : Fin 280 → F) : Point → F :=
  (fun _ => ∑ i : Fin 10, u ⟨270+i.val,by omega⟩) +
  ∑ j : Fin 270, u ⟨j.val,by omega⟩ • mono (roundAt j) (j.val%27+1)

theorem maskResponse (u : Fin 280 → F) :
    coefficients r (maskFunction u) = V2.ZK.Honest.positive u := by
  funext j
  have cz (a : F) : coefficients r (fun _ => a) j = 0 := by
    apply constantSamples r j (samples r (roundAt j) (fun _ => a) 0)
    intro k
    rfl
  simp only [maskFunction,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,cz,zero_add]
  rw [sum_eq_single j]
  · rw [thisRound _ _ _ (by omega),if_pos rfl,smul_eq_mul,mul_comm]
    rfl
  · intro k _ ne
    by_cases same : roundAt k = roundAt j
    · have nv : k.val%27+1 ≠ j.val%27+1 := by
        have he : k.val/27 = j.val/27 := congrArg Fin.val same
        omega
      rw [same,thisRound _ _ _ (by omega),if_neg nv,smul_zero]
    · rw [otherRound _ _ _ _ same,smul_zero]
  · simp

#print axioms maskResponse
end V2.Sound.IOP.Payment
