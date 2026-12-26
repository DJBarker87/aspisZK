import UniversalSeed

noncomputable section
namespace V2.Coupling.Universal
open ZK3.Hybrid.Lazy.PrivateDraws
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Any choice of low words can occur in the abstract digest pairs. -/
def pairs (u : ℕ → Fin (2^31)) (j : Fin 21345) : Pair :=
  unpack.symm ((fun k => u (16*j.val + k.val)),0)

def read16 (u : ℕ → Fin (2^31)) (offset : ℕ) :=
  first (ZK3.draw baseEquiv) 16 (fun k => u (offset+k.val))

theorem fixedWindow (u : ℕ → Fin (2^31)) (j : Fin 21345) :
    baseWord (pairs u j) = read16 u (16*j.val) := by
  rw [baseWord,pairs,Equiv.apply_symm_apply]
  rfl

/-- Positions 1 through 16 are invalid. The first draw succeeds at 0.
The next consecutive draw fails, although every aligned window succeeds. -/
theorem shift :
    ∃ u : ℕ → Fin (2^31), (∀ j, (baseWord (pairs u j)).isSome) ∧
      (ZK3.draw baseEquiv (u 0)).isSome ∧ read16 u 1 = none := by
  let bad : Fin (2^31) := ⟨2147483647,by decide⟩
  let u := fun n : ℕ => if 1 ≤ n ∧ n ≤ 16 then bad else 0
  have good : (ZK3.draw baseEquiv (0 : Fin (2^31))).isSome = true := by
    unfold ZK3.draw; rw [ite_eq_left (by decide)]; rfl
  have miss : ZK3.draw baseEquiv bad = none := by
    unfold ZK3.draw; rw [ite_eq_right (by decide)]
  refine ⟨u,?_,good,?_⟩
  · intro j
    rw [fixedWindow,read16,first]
    by_cases h : j.val = 1
    · rw [h]
      have h0 : u (16 * 1 + (0 : Fin 16).val) = bad := rfl
      rw [h0,miss,ite_eq_right (by decide),first]
      have h1 : Fin.tail (fun k : Fin 16 => u (16*1 + k.val)) 0 = 0 := rfl
      rw [h1,ite_eq_left good]; exact good
    · have a : u (16*j.val + (0 : Fin 16).val) = 0 := ite_eq_right (by simp only [Fin.val_zero]; omega)
      rw [a,ite_eq_left good]
      exact good
  · have m : (fun k : Fin 16 => u (1+k.val)) = fun _ => bad := by
      funext k
      exact ite_eq_left (by omega)
    have allBad (n : ℕ) : first (ZK3.draw baseEquiv) n (fun _ => bad) = none := by
      induction n with
      | zero => rfl
      | succ n ih => rw [first,miss,ite_eq_right (by decide)]; exact ih
    rw [read16,m,allBad]

#print axioms fixedWindow
#print axioms shift
end V2.Coupling.Universal
