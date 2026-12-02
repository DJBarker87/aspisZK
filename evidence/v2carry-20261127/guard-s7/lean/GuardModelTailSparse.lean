import GuardSufficiencyCoefficientSource

/-! Exact tail of a two-entry coefficient vector. This is a symbolic sparse
calculation, independent of the public field, weights and searched charts. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyCoefficientSource PTOP.GuardSufficiencyPQCoefficientMap
variable {E : Type*} [Field E]

theorem tail_sparse (a0 a1 : E) (w : Vec E 1024) (raw : Fin 7 → Vec E 1024)
    (cx lx : Fin 22 → E) (x : Source E) (j k : Fin 1024) (s : E)
    (PackingEntries : packing x = Pi.single j 1 - s • Pi.single k 1) :
    tail a0 a1 w raw cx lx x =
      (flatColumn (n:=64) a0 a1 w raw cx lx j).2 -
        s • (flatColumn (n:=64) a0 a1 w raw cx lx k).2 := by
  change (coefficientMap (n:=64) a0 a1 w raw cx lx (packing x)).2 = _
  rw [PackingEntries,map_sub,map_smul,coefficientMap_single (n:=64),
    coefficientMap_single (n:=64)]
  simp only [one_smul,Prod.snd_sub,Prod.smul_snd]

#print axioms tail_sparse
end PTOP.GuardModel
