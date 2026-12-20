import Priv.P9.First

noncomputable section
namespace V2.ZK.Honest.Trial.Lines
open V2.Sound V2.Sound.RO Finset
open scoped Classical
set_option autoImplicit false

variable {I : Type} [Fintype I] [Inhabited I]

theorem next (big : 20 < (Fintype.card I : ℚ)) (n k : ℕ) (s : Finset I)
    (size : s.card+k ≤ 21) (enough : k ≤ n) (j : Fin k) (g : (Fin n → I) → I)
    (blind : ∀ u v, (∀ i > j, pick n k s u i = pick n k s v i) → g u = g v) :
    prob (event fun x => g x = pick n k s x j) ≤ 1/((Fintype.card I : ℚ)-20) := by
  induction n generalizing k s with
  | zero => have hj := j.isLt; omega
  | succ n ih =>
    cases k with
    | zero => exact Fin.elim0 j
    | succ k =>
      cases j using Fin.lastCases with
      | last =>
        let z := g (fun _ => default)
        apply le_trans _ (first big k s (by omega) z _ enough)
        apply prob_mono
        intro x hx
        rw [occurs] at hx ⊢
        exact hx.symm.trans (blind _ _ (fun i hi => False.elim ((Fin.le_last i).not_gt hi)))
      | cast j =>
        let t := (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm.trans (Equiv.prodComm _ _)
        let D := fun a => event fun y : Fin n → I =>
          g (Fin.cons a y) = pick (n+1) (k+1) s (Fin.cons a y) j.castSucc
        suffices bound : ∀ a, prob (D a) ≤ 1/((Fintype.card I : ℚ)-20) by
          apply le_trans _ (V2.Sound.sections t D bound)
          apply prob_mono
          intro x hx
          rw [occurs] at hx ⊢
          change Fin.tail x ∈ D (x 0)
          unfold D
          rw [occurs,Fin.cons_self_tail]
          exact hx
        intro a
        unfold D
        simp only [pick,Fin.cons_zero,Fin.tail_cons]
        by_cases h : n ≠ k ∧ a ∈ s
        · simp only [if_pos h]
          apply ih (k+1) s size (by omega) j.castSucc (fun y => g (Fin.cons a y))
          intro u v eq
          apply blind
          intro i hi
          simp only [pick,Fin.cons_zero,Fin.tail_cons,if_pos h,eq i hi]
        · simp only [if_neg h,Fin.snoc_castSucc]
          have sz := card_insert_le a s
          apply ih k (insert a s) (by omega) (by omega) j (fun y => g (Fin.cons a y))
          intro u v eq
          apply blind
          intro i hi
          simp only [pick,Fin.cons_zero,Fin.tail_cons,if_neg h]
          cases i using Fin.lastCases with
          | last => rw [Fin.snoc_last,Fin.snoc_last]
          | cast i =>
            rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
            exact eq _ (Fin.castSucc_lt_castSucc_iff.mp hi)

#print axioms next
end V2.ZK.Honest.Trial.Lines
