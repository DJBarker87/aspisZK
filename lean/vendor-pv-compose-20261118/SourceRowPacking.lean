import SourceRowMath

namespace PVSim.SourceGuard

/-- Mathematical prefix of the five-digit permutation, independent of machine words. -/
def rowDigit (j d : Nat) : Nat :=
  (j/4^d%4) * 4^(PVSim.Guard.tau ⟨d%5,Nat.mod_lt _ (by omega)⟩)

def rowPrefix (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => rowPrefix j k ||| rowDigit j k

theorem tau_bound (d : Fin 5) : PVSim.Guard.tau d ≤ 4 := by
  fin_cases d <;> decide

theorem rowDigit_bound (j d : Nat) : rowDigit j d < 1024 := by
  have hp : 4^(PVSim.Guard.tau ⟨d%5,Nat.mod_lt _ (by omega)⟩) ≤ 256 :=
    Nat.pow_le_pow_of_le (a := 4) (m := 4) (by omega) (tau_bound _)
  have hm : j/4^d%4 < 4 := Nat.mod_lt _ (by omega)
  unfold rowDigit
  calc
    _ ≤ (j/4^d%4)*256 := Nat.mul_le_mul_left _ hp
    _ < 1024 := by omega

theorem rowPrefix_bound (j k : Nat) : rowPrefix j k < 1024 := by
  induction k with
  | zero => simp [rowPrefix]
  | succ k ih => exact Nat.or_lt_two_pow (n := 10) ih (rowDigit_bound j k)

/-- Disjoint base-four digit placement; no exhaustive row evaluation. -/
theorem pack_five_digits (a b c d e : Nat)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (he : e < 4) :
    (((64*a ||| 256*b) ||| 16*c) ||| d) ||| 4*e =
      64*a+256*b+16*c+d+4*e := by
  have h2 : 4*e ||| d = 4*e+d :=
    (Nat.two_pow_add_eq_or_of_lt (i := 2) (by omega) e).symm
  have h4 : 16*c ||| (4*e+d) = 16*c+(4*e+d) :=
    (Nat.two_pow_add_eq_or_of_lt (i := 4) (by omega) c).symm
  have h6 : 64*a ||| (16*c+(4*e+d)) = 64*a+(16*c+(4*e+d)) :=
    (Nat.two_pow_add_eq_or_of_lt (i := 6) (by omega) a).symm
  have h8 : 256*b ||| (64*a+(16*c+(4*e+d))) = 256*b+(64*a+(16*c+(4*e+d))) :=
    (Nat.two_pow_add_eq_or_of_lt (i := 8) (by omega) b).symm
  calc
    _ = 256*b ||| (64*a ||| (16*c ||| (4*e ||| d))) := by ac_rfl
    _ = 256*b+(64*a+(16*c+(4*e+d))) := by rw [h2,h4,h6,h8]
    _ = _ := by omega

theorem rowPrefix_final (j : Nat) : rowPrefix j 5 = rowPerm j := by
  have h := pack_five_digits (j%4) (j/4%4) (j/16%4) (j/64%4) (j/256%4)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  simpa [rowPrefix,rowDigit,PVSim.Guard.tau,rowPerm,Nat.mul_comm] using h

#print axioms tau_bound
#print axioms rowDigit_bound
#print axioms rowPrefix_bound
#print axioms pack_five_digits
#print axioms rowPrefix_final
end PVSim.SourceGuard
