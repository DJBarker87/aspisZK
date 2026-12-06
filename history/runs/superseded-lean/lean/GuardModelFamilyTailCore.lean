import GuardModelTailSparse
import GuardModelFamilyPacking

/-! Generic sparse-family tail equations, checked before specializing the
public record's concrete field tower. No packing equation premise remains. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyCoefficientSource PTOP.GuardSufficiencyPQCoefficientMap
variable {E : Type*} [Field E]
set_option maxRecDepth 2048

theorem family0_tail_sparse (a0 a1 : E) (w : Vec E 1024) (raw : Fin 7 → Vec E 1024)
    (cx lx : Fin 22 → E) (ch : Fin 3) (d : Fin 256) :
    tail a0 a1 w raw cx lx
      (familyDirection0 a0 a1 ch (innerUnpack (n:=64) (Pi.single d 1))) =
      (flatColumn (n:=64) a0 a1 w raw cx lx (wire d ⟨ch.val+1,by omega⟩)).2 -
        a0^(ch.val+1) • (flatColumn (n:=64) a0 a1 w raw cx lx (wire d 0)).2 :=
  tail_sparse a0 a1 w raw cx lx _ _ _ _ (family0_packing a0 a1 ch d)

theorem family1_tail_sparse (a0 a1 : E) (w : Vec E 1024) (raw : Fin 7 → Vec E 1024)
    (cx lx : Fin 22 → E) (ch : Fin 3) (d : Fin 64) :
    tail a0 a1 w raw cx lx (familyDirection1 a0 a1 ch (Pi.single d 1)) =
      (flatColumn (n:=64) a0 a1 w raw cx lx (wire (wire d ⟨ch.val+1,by omega⟩) 0)).2 -
        a1^(ch.val+1) • (flatColumn (n:=64) a0 a1 w raw cx lx (wire (wire d 0) 0)).2 :=
  tail_sparse a0 a1 w raw cx lx _ _ _ _ (family1_packing a0 a1 ch d)

#print axioms family0_tail_sparse
#print axioms family1_tail_sparse
end PTOP.GuardModel
