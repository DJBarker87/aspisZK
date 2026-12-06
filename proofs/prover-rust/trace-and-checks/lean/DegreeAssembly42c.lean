import DegreeAssembly42a
noncomputable section
namespace I3
open PTOP.EarlyRows Polynomial
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem degree27_of_fin42 {F : Type*} [Field F] (n : Nat) (alpha : Fin n → F) (O : List F → F)
    (rounds : ∀ r : Fin n, ∃ p : Polynomial F, p.natDegree < 28 ∧ ∀ x,
      p.eval x = cube (n-1-r.val) (fun s => O
        (List.ofFn (fun i : Fin r.val => alpha ⟨i.val,Nat.lt_trans i.isLt r.isLt⟩) ++ x :: s))) :
    Degree27 n alpha O := by
  let a := fun k => if hk : k < n then alpha ⟨k,hk⟩ else 0
  have ha : (fun i : Fin n => a i.val) = alpha := by
    funext i
    exact dif_pos i.isLt
  rw [← ha]
  apply degree27_of_suffix42 n a O
  intro k hk
  obtain ⟨p,hp,he⟩ := rounds ⟨k,hk⟩
  refine ⟨p,hp,?_⟩
  have hb : (List.ofFn (fun i : Fin k => alpha ⟨i.val,Nat.lt_trans i.isLt hk⟩)) =
      List.ofFn (fun i : Fin k => a i.val) := by
    apply congrArg List.ofFn
    funext i
    simp only [a, dif_pos (Nat.lt_trans i.isLt hk)]
  intro x
  exact (he x).trans (congrArg (fun pre => cube (n-1-k) (fun s => O (pre ++ x :: s))) hb)

#print axioms degree27_of_fin42
end I3
