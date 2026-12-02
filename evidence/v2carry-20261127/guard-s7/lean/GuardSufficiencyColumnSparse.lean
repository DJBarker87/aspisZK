import GuardSufficiencyPQSource

/-! Sparse coefficient-column identities. No concrete1024 sum is evaluated. -/
noncomputable section
namespace PTOP.GuardSufficiencyColumnSparse
open PTOP.ProtocolRecords PTOP.FoldCoset
open scoped BigOperators
variable {E : Type*} [Field E]

theorem wire_eq_iff {n : ℕ} (d e : Fin n) (a b : Fin 4) :
    wire d a=wire e b ↔ d=e ∧ a=b := by
  constructor
  · intro h
    have hv : 4*d.val+a.val=4*e.val+b.val := congrArg Fin.val h
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem dot_single {n : ℕ} (raw : Fin n → E) (j : Fin n) (z : E) :
    (∑ i, (Pi.single j z : Fin n → E) i*raw i)=z*raw j := by
  classical
  simp [Pi.single_apply]

theorem fold_single {n : ℕ} (alpha : E) (d : Fin n) (a : Fin 4) (z : E) :
    fold alpha (Pi.single (wire d a) z)=Pi.single d (alpha^a.val*z) := by
  classical
  funext e
  by_cases he : e=d
  · subst e
    simp [fold,Pi.single_apply,wire_eq_iff]
  · simp [fold,Pi.single_apply,wire_eq_iff,he,Ne.symm he]

theorem line_single {n : ℕ} (j : Fin n) (z x : E) :
    lineEval (Pi.single j z) x=z*lineBasis j.val x := by
  exact dot_single _ j z

/-- Exact tail_column round polynomial for one source coefficient. -/
theorem round_single {n : ℕ} (weights : Vec E (4*n))
    (d : Fin n) (a : Fin 4) (z : E) (k : Fin 7) :
    ProtocolRecords.round weights (Pi.single (wire d a) z) k =
      (4:E)⁻¹*z * ∑ t : Fin 4,
        if a.val+perm t=k.val then weights (wire d t) else 0 := by
  classical
  have inner (e : Fin n) (s : Fin 4) :
      (∑ t : Fin 4, if s.val+perm t=k.val then
        (Pi.single (wire d a) z : Fin (4*n) → E) (wire e s)*weights (wire e t) else 0) =
      if e=d ∧ s=a then z*∑ t : Fin 4,
        if a.val+perm t=k.val then weights (wire d t) else 0 else 0 := by
    by_cases he : e=d
    · subst e
      by_cases hs : s=a
      · subst s
        simp [Pi.single_apply,wire_eq_iff,Finset.mul_sum,mul_ite]
      · simp [Pi.single_apply,wire_eq_iff,hs,Ne.symm hs]
    · simp [Pi.single_apply,wire_eq_iff,he,Ne.symm he]
  unfold ProtocolRecords.round
  simp_rw [inner]
  simp [ite_and]
  <;> ring

#print axioms wire_eq_iff
#print axioms dot_single
#print axioms fold_single
#print axioms line_single
#print axioms round_single
end PTOP.GuardSufficiencyColumnSparse
