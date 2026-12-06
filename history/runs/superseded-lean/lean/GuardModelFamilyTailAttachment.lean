import GuardModelFamilyTailCore

/-! Transport the already checked sparse-family equations through exact column
entries at an abstract field, before any concrete-field specialization. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyPQCoefficientMap
variable {E : Type*} [Field E]
set_option maxRecDepth 2048

theorem family0_tail_from_columns (a0 a1 : E) (w : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E) (col : Fin 1024 → Fin 21 → E)
    (ColumnEntries : ∀ j, col j = (flatColumn (n:=64) a0 a1 w raw cx lx j).2)
    (ch : Fin 3) (d : Fin 256) :
    tail a0 a1 w raw cx lx (familyDirection0 a0 a1 ch (innerUnpack (n:=64) (Pi.single d 1))) =
      fun k => col (wire d ⟨ch.val+1,by omega⟩) k - a0^(ch.val+1) * col (wire d 0) k := by
  have h := family0_tail_sparse a0 a1 w raw cx lx ch d
  rw [←ColumnEntries,←ColumnEntries] at h
  exact h

theorem family1_tail_from_columns (a0 a1 : E) (w : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E) (col : Fin 1024 → Fin 21 → E)
    (ColumnEntries : ∀ j, col j = (flatColumn (n:=64) a0 a1 w raw cx lx j).2)
    (ch : Fin 3) (d : Fin 64) :
    tail a0 a1 w raw cx lx (familyDirection1 a0 a1 ch (Pi.single d 1)) =
      fun k => col (wire (wire d ⟨ch.val+1,by omega⟩) 0) k -
        a1^(ch.val+1) * col (wire (wire d 0) 0) k := by
  have h := family1_tail_sparse a0 a1 w raw cx lx ch d
  rw [←ColumnEntries,←ColumnEntries] at h
  exact h

#print axioms family0_tail_from_columns
#print axioms family1_tail_from_columns
end PTOP.GuardModel
