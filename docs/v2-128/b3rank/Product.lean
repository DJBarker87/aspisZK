import Rank5.Priv.P11.Chunk

namespace V2.ZK5.Packed
open V2.Sound
set_option autoImplicit false

/-- The generator stores the columns of the inverse in reverse digit order. -/
def inverseTable (n : ℕ) (b : Table) : Matrix (Fin n) (Fin n) M :=
  fun i j => digit (b j.val) (n - 1 - i.val)

theorem product (n : ℕ) (a b : Table) (nz : 0 < n) (hn : n ≤ 319)
    (ok : valid n a b = true) : matrix n a * inverseTable n b = 1 := by
  have h (i : Fin n) : (small n (a i.val) = true ∧ small n (b i.val) = true) ∧
      row n a b i.val = true := by
    simpa only [Bool.and_eq_true] using (each ok i)
  ext i j
  have e : cell n (a i.val) (b j.val) = (if i.val = j.val then 1 else 0) :=
    eq_of_beq (each (h i).2 j)
  rw [Matrix.mul_apply,Matrix.one_apply]
  refine (central nz hn (h i).1.1 (h j).1.2).symm.trans ?_
  simp only [e,Fin.val_inj]
  split <;> simp

#print axioms product
end V2.ZK5.Packed
