import AspisFinalSumcheckModel

/-! Symbolic high-bit extension used by the emitted equality-table algorithm.
These are model algebra lemmas; execution is proved in a separate module. -/
namespace AspisRefine
open AspisFuture.StageD
open scoped BigOperators

variable {K E : Type} [Field K] [Field E]

theorem final_eqw_append (e : K →+* E) (rs ss : List K) (j : Nat) :
    eqw e (rs ++ ss) j = eqw e rs j * eqw e ss (j / 2^rs.length) := by
  induction rs generalizing j with
  | nil => simp [eqw]
  | cons r rs ih =>
    simp only [List.cons_append,eqw,ih,List.length_cons,pow_succ']
    rw [Nat.div_div_eq_div_mul]
    ring

theorem final_eqw_periodic (e : K →+* E) (rs : List K) (j : Nat) :
    eqw e rs (j % 2^rs.length) = eqw e rs j := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons,pow_succ',eqw]
    have hmod : j % (2*2^rs.length) % 2 = j % 2 := by
      rw [Nat.mod_mod_of_dvd j (by omega : 2 ∣ 2*2^rs.length)]
    have hdiv : j % (2*2^rs.length) / 2 = (j/2) % 2^rs.length := by
      exact Nat.mod_mul_right_div_self _ _ _
    rw [hmod,hdiv,ih]

theorem final_eqw_low (e : K →+* E) (rs : List K) (r : K) (j : Nat)
    (hj : j < 2^rs.length) :
    eqw e (rs ++ [r]) j = eqw e rs j - eqw e rs j * e r := by
  rw [final_eqw_append,Nat.div_eq_of_lt hj]
  simp only [eqw,Nat.zero_mod,Nat.zero_div,zero_ne_one,ite_false,mul_one]
  ring

theorem final_eqw_high (e : K →+* E) (rs : List K) (r : K) (j : Nat)
    (hj : j < 2^rs.length) :
    eqw e (rs ++ [r]) (j+2^rs.length) = eqw e rs j * e r := by
  rw [final_eqw_append]
  have hn : 0 < 2^rs.length := pow_pos (by decide) _
  have hd : (j+2^rs.length)/2^rs.length = 1 := by rw [Nat.add_div_right _ hn, Nat.div_eq_of_lt hj]
  have hm : (j+2^rs.length)%2^rs.length = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [hd,← final_eqw_periodic e rs (j+2^rs.length),hm]
  simp [eqw]

#print axioms final_eqw_append
#print axioms final_eqw_periodic
#print axioms final_eqw_low
#print axioms final_eqw_high
end AspisRefine
