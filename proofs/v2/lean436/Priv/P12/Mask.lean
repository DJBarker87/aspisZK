import Priv.P12.Cells
import Priv.P11.Mask

noncomputable section
namespace V2.ZK.Packed.Eval
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def idx (j : ℕ) : Fin 744 := Fin.ofNat 744 (Mask.columns.getD j 0)
def maskCell (i j : ℕ) := front ((Mask.rows.getD i 0)%92) (spareIndex (idx j))

theorem checkedMask : check 91 Mask.lhs maskCell 0 91 = true := by decide +kernel

def maskRow (i : Fin 91) := Fin.ofNat 92 (Mask.rows.getD i.val 0)

attribute [local irreducible] maskW maskCell idx maskRow in
theorem maskEntries (i j : Fin 91) :
    maskW (artificial test) (maskRow i) (idx j) = algebraMap M F (matrix 91 Mask.lhs i j) := by
  rw [← cells checkedMask i j]
  unfold maskW maskCell maskRow
  exact front_eq testFixed _ _ (fun _ => zeroWeight _ _)

theorem maskMinor : Dependence.Minor (maskW (artificial test)) 91 := by
  refine ⟨maskRow,fun j => idx j.val,?_⟩
  have eq : (maskW (artificial test)).submatrix maskRow (fun j : Fin 91 => idx j.val) =
      (algebraMap M F).mapMatrix (matrix 91 Mask.lhs) := Matrix.ext maskEntries
  rw [eq,← RingHom.map_det]
  exact (map_ne_zero _).mpr Mask.nonzero

#print axioms checkedMask
#print axioms maskEntries
#print axioms maskMinor
end V2.ZK.Packed.Eval
