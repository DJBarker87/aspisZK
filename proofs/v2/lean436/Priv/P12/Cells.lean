import Priv.P12.Weights
import Priv.P11.Certificate

namespace V2.ZK.Packed.Eval
open Sound Concrete
set_option autoImplicit false

def check (n : ℕ) (a : Table) (v : ℕ → ℕ → M) (start len : ℕ) :=
  every (fun k => let i := start+k
                  every (fun j => (v i j).val == digit (a i) j) n) len

theorem append (n : ℕ) (a : Table) (v : ℕ → ℕ → M) (r s : ℕ)
    (h : check n a v 0 r = true) (g : check n a v r s = true) :
    check n a v 0 (r+s) = true := by
  have all (m : ℕ) (f : ℕ → Bool) (t : ∀ j : Fin m, f j.val = true) : every f m = true := by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact Bool.and_eq_true_iff.mpr ⟨t (Fin.last m),ih (fun j => t j.castSucc)⟩
  apply all
  intro j
  by_cases hj : j.val < r
  · exact each h ⟨_,hj⟩
  · have eq := each g ⟨j.val-r,by omega⟩
    simpa only [Nat.add_sub_of_le (not_lt.mp hj),Nat.zero_add] using eq

theorem cells {n : ℕ} {a : Table} {v : ℕ → ℕ → M} (h : check n a v 0 n = true)
    (i j : Fin n) : v i j = matrix n a i j := by
  have eq := eq_of_beq (each (each h i) j)
  change (v (0+i.val) j.val).val = digit (a (0+i.val)) j.val at eq
  rw [Nat.zero_add] at eq
  change _ = (digit (a i.val) j.val : M)
  rw [← eq,ZMod.natCast_zmod_val]

#print axioms append
#print axioms cells
end V2.ZK.Packed.Eval
