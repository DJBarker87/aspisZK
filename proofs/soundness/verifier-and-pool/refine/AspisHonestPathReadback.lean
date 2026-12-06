import AspisHonestPathTrace

/-! Symbolic readback of all path rows; no finite trace or hash evaluation. -/
set_option autoImplicit false
namespace AspisRefine.HonestPathReadback
open R0P
variable {K : Type} [Field K]

theorem level_base (i : Fin 24) : HonestPathTrace.level (pathBaseRow i) = i := by
  apply Fin.ext
  dsimp [HonestPathTrace.level, pathBaseRow]
  omega

theorem direction (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) :
    HonestPathTrace.fill A cur path 0 (pathBaseRow i) = if (path i).1 then 1 else 0 := by
  have hb := pathBaseRow_mem i
  have hh := hb
  unfold PathRow at hh
  have hm : (pathBaseRow i).val%4 = 1 := by dsimp [pathBaseRow]; omega
  simp only [HonestPathTrace.fill, ite_eq_left (And.intro hh.1 hh.2.1), ite_eq_left hm,
    Fin.val_zero, ite_true, level_base]

theorem current (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) (j : Fin 8) :
    HonestPathTrace.fill A cur path ⟨1+j.val, by omega⟩ (pathBaseRow i) = cur i j := by
  have hh := pathBaseRow_mem i
  unfold PathRow at hh
  have hm : (pathBaseRow i).val%4 = 1 := by dsimp [pathBaseRow]; omega
  simp only [HonestPathTrace.fill, ite_eq_left (And.intro hh.1 hh.2.1), ite_eq_left hm,
    Fin.val_mk, ite_eq_right (show 1+j.val ≠ 0 by omega),
    dite_eq_left (show 1+j.val ≤ 8 by omega), level_base]
  congr 1
  apply Fin.ext
  change 1+j.val-1 = j.val
  omega

theorem sides (A : Trace K) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) (j : Fin 16) :
    HonestPathTrace.fill A cur path (j.castAdd 13) (succRow (pathBaseRow i)) =
      if h : j.val < 8 then
        (if (path i).1 then (path i).2 ⟨j.val,h⟩ else cur i ⟨j.val,h⟩)
      else (if (path i).1 then cur i ⟨j.val-8, by omega⟩ else (path i).2 ⟨j.val-8, by omega⟩) := by
  have hh := pathBaseRow_mem i
  have hl := HonestPathTrace.level_succ (pathBaseRow i) hh
  have hs : 57 ≤ (succRow (pathBaseRow i)).val/16 ∧ (succRow (pathBaseRow i)).val/16 < 63 := by
    dsimp [succRow, pathBaseRow]
    omega
  have hm : (succRow (pathBaseRow i)).val%4 = 2 := by
    dsimp [succRow, pathBaseRow]
    omega
  simp only [HonestPathTrace.fill, ite_eq_left hs,
    ite_eq_right (show (succRow (pathBaseRow i)).val%4 ≠ 1 by omega), ite_eq_left hm,
    Fin.val_castAdd, dite_eq_left j.isLt, hl, level_base]

#print axioms level_base
#print axioms direction
#print axioms current
#print axioms sides
end AspisRefine.HonestPathReadback
