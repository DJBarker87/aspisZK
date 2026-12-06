import GuardSufficiencyRoundUpper

/-! The physical21-tail splits as first7, round0 seven, round1 seven.
This is a checked coordinate equivalence, not an added dimension premise. -/
noncomputable section
namespace PTOP.GuardSufficiencyTailCoordinates
open PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyRoundUpper Module
variable {E : Type*} [Field E]

def splitTail (v : Fin 21 → E) : Tail E :=
  ((fun j => v ⟨j.val,by omega⟩),
   (fun j => v ⟨7+j.val,by omega⟩),
   (fun j => v ⟨14+j.val,by omega⟩))

def joinTail (v : Tail E) : Fin 21 → E := fun j =>
  if h : j.val < 7 then v.1 ⟨j.val,h⟩
  else if h' : j.val < 14 then v.2.1 ⟨j.val-7,by omega⟩
  else v.2.2 ⟨j.val-14,by omega⟩

theorem join_split (v : Fin 21 → E) : joinTail (splitTail v) = v := by
  funext j
  dsimp [joinTail,splitTail]
  split_ifs with h7 h14
  · rfl
  · exact congrArg v (Fin.ext (by dsimp; omega))
  · exact congrArg v (Fin.ext (by dsimp; omega))

theorem split_join (v : Tail E) : splitTail (joinTail v) = v := by
  apply Prod.ext
  · funext j
    dsimp [splitTail,joinTail]
    rw [dif_pos j.isLt]
  · apply Prod.ext
    · funext j
      dsimp [splitTail,joinTail]
      rw [dif_neg (by omega),dif_pos (by omega)]
      exact congrArg v.2.1 (Fin.ext (by dsimp; omega))
    · funext j
      dsimp [splitTail,joinTail]
      rw [dif_neg (by omega),dif_neg (by omega)]
      exact congrArg v.2.2 (Fin.ext (by dsimp; omega))

def tailCoordinates : (Fin 21 → E) ≃ₗ[E] Tail E where
  toFun := splitTail
  invFun := joinTail
  left_inv := join_split
  right_inv := split_join
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transported whole-map upper bound from the exact three round identities. -/
theorem physical_upper214 {Z : Type*} [AddCommGroup Z] [Module E Z]
    [FiniteDimensional E Z]
    (L : Z →ₗ[E] Output E) (T : Z →ₗ[E] (Fin 21 → E))
    (initial : Round E →ₗ[E] E) (finalDot : Output E →ₗ[E] E) (a0 a1 : E)
    (AddedRoundIdentities : (roundResidual initial finalDot a0 a1).comp
      (L.prod (tailCoordinates.toLinearMap.comp T)) = 0) :
    finrank E (L.prod T).range ≤ 214 := by
  let M := L.prod (tailCoordinates.toLinearMap.comp T)
  have hk : M.ker = (L.prod T).ker := by
    ext z
    simp [M, LinearEquiv.map_eq_zero_iff]
  have hM := M.finrank_range_add_finrank_ker
  have hL := (L.prod T).finrank_range_add_finrank_ker
  have hu := round_identities_upper214 M initial finalDot a0 a1 AddedRoundIdentities
  rw [hk] at hM
  have heq : finrank E (L.prod T).range = finrank E M.range := by omega
  rw [heq]
  exact hu

#print axioms join_split
#print axioms split_join
#print axioms physical_upper214
end PTOP.GuardSufficiencyTailCoordinates
