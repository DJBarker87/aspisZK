import AspisWeightsProductRows
import AspisWeightsPointShape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
attribute [local irreducible] absQM31
noncomputable section

/-- Descending coordinate decrement, proved without a platform-width hypothesis. -/
theorem weights_decrement (i : Usize) (n : Nat) (hi : i.val = n+1) (hn : n < 10) :
    (Usize.wrapping_sub i 1#usize).val = n := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  rw [Usize.wrapping_sub_val_eq]
  simp only [show (1#usize).val = 1 from by scalar_tac,hi]
  rw [show n+1+(UScalar.size .Usize-1) = n+UScalar.size .Usize from by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- The descending source carry loop computes every successor coordinate.
The suffix invariant is discharged by the public initial-state theorem. -/
theorem weights_successor_loop_refines
    (p : Array aspis_core.field.QM31 10#usize)
    (hp : ∀ j, CanonQM31 (arrayAt p j))
    (n : Nat) (hn : n ≤ 10) (i : Usize) (hi : i.val = n)
    (s : Array aspis_core.field.QM31 10#usize)
    (hs : ∀ j, CanonQM31 (arrayAt s j))
    (carry : aspis_core.field.QM31) (hc : CanonQM31 carry)
    (ec : absQM31 carry = R0P.SemSource.succCarry (fun j => absQM31 (arrayAt p j)) (10-n))
    (es : ∀ j : Fin 10, n ≤ j.val → absQM31 (arrayAt s j) =
      R0P.SemSource.successorPoint (fun j => absQM31 (arrayAt p j)) j) :
    ∃ out, aspis_core.state_only_prefix.state_only_statement_points_loop p s carry i = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j) =
        R0P.SemSource.successorPoint (fun j => absQM31 (arrayAt p j)) j := by
  induction n generalizing i s carry with
  | zero =>
    have hz : i = 0#usize := UScalar.val_eq_imp _ _ (by simpa using hi)
    subst i
    refine ⟨s,?_,hs,fun j => es j (by omega)⟩
    unfold aspis_core.state_only_prefix.state_only_statement_points_loop
    rw [loop]
    simp [aspis_core.state_only_prefix.state_only_statement_points_loop.body]
  | succ n ih =>
    have hn10 : n < 10 := by omega
    have hdec := weights_decrement i n hi hn10
    let j : Fin 10 := ⟨n,hn10⟩
    obtain ⟨bc,hbc,cbc,ebc⟩ := qm31_mul_refines (arrayAt p j) carry (hp j) hc
    obtain ⟨a,ha,ca,ea⟩ := qm31_add_refines (arrayAt p j) carry (hp j) hc
    obtain ⟨b,hb,cb,eb⟩ := qm31_add_refines bc bc cbc cbc
    obtain ⟨v,hv,cv,ev⟩ := qm31_sub_refines a b ca cb
    let s1 := Aeneas.Std.Array.set s (Usize.wrapping_sub i 1#usize) v
    have cs1 : ∀ k, CanonQM31 (arrayAt s1 k) := by
      intro k
      dsimp [s1]
      rw [arrayAt_set]
      split <;> first | exact cv | exact hs k
    have ec1 : absQM31 bc = R0P.SemSource.succCarry
        (fun j => absQM31 (arrayAt p j)) (10-n) := by
      rw [ebc,ec,show 10-n = (10-(n+1))+1 from by omega,R0P.SemSource.succCarry]
      simp only [dif_pos (by omega : 10-(n+1) < 10)]
      congr 3
      apply Fin.ext
      dsimp [j]
      omega
    have ev1 : absQM31 v = R0P.SemSource.successorPoint
        (fun j => absQM31 (arrayAt p j)) j := by
      rw [ev,ea,eb,ebc,ec]
      unfold R0P.SemSource.successorPoint
      dsimp [j]
      rw [show 10-(n+1) = 9-n from by omega]
    have es1 : ∀ k : Fin 10, n ≤ k.val → absQM31 (arrayAt s1 k) =
        R0P.SemSource.successorPoint (fun j => absQM31 (arrayAt p j)) k := by
      intro k hk
      dsimp [s1]
      rw [arrayAt_set,hdec]
      split
      next h =>
        have hkj : k = j := Fin.ext h
        subst k
        exact ev1
      next h => exact es k (by omega)
    obtain ⟨out,hout,cout,eout⟩ := ih (by omega) (Usize.wrapping_sub i 1#usize) hdec s1 cs1 bc cbc ec1 es1
    refine ⟨out,?_,cout,eout⟩
    have hip : i > 0#usize := by scalar_tac
    have hread := array_index_at p (Usize.wrapping_sub i 1#usize) (by rw [hdec]; scalar_tac)
    have heq : (⟨(Usize.wrapping_sub i 1#usize).val,by rw [hdec]; scalar_tac⟩ : Fin (10#usize).val) = j :=
      Fin.ext hdec
    rw [heq] at hread
    unfold aspis_core.state_only_prefix.state_only_statement_points_loop at hout ⊢
    rw [loop]
    simpa only [aspis_core.state_only_prefix.state_only_statement_points_loop.body,hip,ite_true,
      bind_lift,hread,bind_ok,hbc,ha,hb,hv,weights_array_update s _ (by rw [hdec]; scalar_tac) v]
      using hout

/-- Initial descending loop: only canonical input coordinates are required. -/
theorem weights_successor_refines
    (p : Array aspis_core.field.QM31 10#usize)
    (hp : ∀ j, CanonQM31 (arrayAt p j)) :
    ∃ out, aspis_core.state_only_prefix.state_only_statement_points_loop p p aspis_core.field.QM31.ONE 10#usize = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j) =
        R0P.SemSource.successorPoint (fun j => absQM31 (arrayAt p j)) j := by
  apply weights_successor_loop_refines p hp 10 (by omega) 10#usize (by scalar_tac) p hp
    aspis_core.field.QM31.ONE qm31_one_canon
  · simp [absQM31_one,R0P.SemSource.succCarry]
  · intro j hj
    omega

#print axioms weights_decrement
#print axioms weights_successor_loop_refines
#print axioms weights_successor_refines
end
end AspisRefine
