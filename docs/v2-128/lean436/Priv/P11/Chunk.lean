import Priv.P11.Certificate

namespace V2.ZK.Packed
set_option autoImplicit false

def band (n : ℕ) (a b : Table) (start len : ℕ) :=
  every (fun j => let i := start+j
                  small n (a i) && small n (b i) && row n a b i) len

theorem plus (n : ℕ) (a b : Table) (l k : ℕ)
    (h : band n a b 0 l = true) (g : band n a b l k = true) :
    band n a b 0 (l+k) = true := by
  have all (m : ℕ) (f : ℕ → Bool) (t : ∀ j : Fin m, f j.val = true) : every f m = true := by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact Bool.and_eq_true_iff.mpr ⟨t (Fin.last m),ih (fun j => t j.castSucc)⟩
  apply all
  intro j
  by_cases hj : j.val < l
  · exact each h ⟨_,hj⟩
  · have eq := each g ⟨j.val-l,by omega⟩
    simpa only [Nat.add_sub_of_le (not_lt.mp hj),Nat.zero_add] using eq

theorem endBand (n : ℕ) (a b : Table) (h : band n a b 0 n = true) : valid n a b = true := by
  simpa only [band,Nat.zero_add,valid] using h

#print axioms plus
#print axioms endBand
end V2.ZK.Packed
