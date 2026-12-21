import Rank5.Rows
import P8.MaskResponse

noncomputable section
namespace V2.Sound.IOP.Payment.B3Copy
open scoped Classical V2.Sound.Concrete

theorem maskAt (i : Fin 1024) :
    inactive i.val = V2.ZK5.Concrete.inactive i.val := rfl

def difference (s : Statement) (a : BaseTrace) (i : Link5) :=
  if enabledB3 s i then patternB3 a i (edgeB3 i).src - patternB3 a i (edgeB3 i).dst else 0

theorem differences {s : Statement} {D : Geometry M F G} {w : Witness M}
    (v : Valid (baseB3 s D) w) (i : Link5) : difference s (ordered D w) i = 0 := by
  unfold difference
  split
  · exact sub_eq_zero.mpr (((V2Model.B3.exactAir _ _ _).mpr v).2 i (by assumption))
  · rfl

#print axioms differences
end V2.Sound.IOP.Payment.B3Copy
