import GuardSufficiencyNativePQColumn

/-! Length-independent native-layout column identity, following the16-column
minimal-carrier preflight. Raw/field/basis/Boolean native bindings stay open. -/
noncomputable section
namespace PTOP.GuardSufficiencyNativePQSource
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencyPQBlock PTOP.GuardSufficiencyColumnSparse
open PTOP.GuardSufficiencyNativePQColumn
open scoped BigOperators
variable {E : Type*} [Field E]
attribute [local instance] Classical.propDecidable Classical.decEq

theorem native_PQ_column {n nq : ℕ} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E) (d : Fin n) (b a : Fin 4) :
    NativePQColumnEquation (n:=n) a0 a1 w raw cx lx d b a := by
  intro z
  unfold coefficientPQ nativeColumn
  apply Prod.ext
  · apply Prod.ext
    · rw [fold_single,fold_single]
      funext e
      by_cases he : d=e <;> simp [Pi.single_apply,he,smul_eq_mul] <;> ring
    · apply Prod.ext
      · funext ch i
        dsimp only [Prod.fst,Prod.snd]
        rw [line_channel_single]
        split_ifs <;> simp_all [smul_eq_mul,Nat.add_comm] <;> ring
      · funext ch i
        dsimp only [Prod.fst,Prod.snd]
        rw [fold_single,line_channel_single]
        split_ifs <;> simp_all [smul_eq_mul,Nat.add_comm] <;> ring
  · funext k
    dsimp only [Prod.fst,Prod.snd,Pi.smul_apply,smul_eq_mul]
    split_ifs
    · rw [dot_single]
      simp_all [smul_eq_mul]
    · rw [round_single]
      simp_all [columnRound,smul_eq_mul]
      <;> ring
    · rw [fold_single,round_single]
      simp_all [columnRound,smul_eq_mul]
      <;> ring

#print axioms native_PQ_column
end PTOP.GuardSufficiencyNativePQSource
