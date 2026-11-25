import EarlyRows
noncomputable section
namespace I3
open PTOP.EarlyRows Polynomial
set_option maxHeartbeats 500000

/-- An indexed family of bounded suffix polynomials supplies Degree27.
This is a generic induction over the round count, with no terminal expansion. -/
theorem degree27_of_suffix42 {F : Type*} [Field F] (n : Nat) (a : Nat → F) (O : List F → F)
    (rounds : ∀ k, k < n → ∃ p : Polynomial F, p.natDegree < 28 ∧
      ∀ x, p.eval x = cube (n-1-k) (fun s => O (List.ofFn (fun i : Fin k => a i.val) ++ x :: s))) :
    Degree27 n (fun i => a i.val) O := by
  induction n generalizing a O with
  | zero => trivial
  | succ n ih =>
    constructor
    · obtain ⟨p,hp,he⟩ := rounds 0 (by omega)
      refine ⟨p,hp,?_⟩
      intro x
      simpa only [Nat.add_sub_cancel, Nat.sub_zero, List.ofFn_zero, List.nil_append] using he x
    · apply ih (fun k => a (k+1)) (fun s => O (a 0 :: s))
      intro k hk
      obtain ⟨p,hp,he⟩ := rounds (k+1) (by omega)
      refine ⟨p,hp,?_⟩
      intro x
      have hn : n+1-1-(k+1) = n-1-k := by omega
      rw [hn] at he
      simpa only [List.ofFn_succ, List.cons_append, Fin.val_succ, Fin.val_zero] using he x

#print axioms degree27_of_suffix42
end I3
