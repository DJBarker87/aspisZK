import model.Bridge.Copy
import model.Bridge.Total
import model.Bridge.Extract
import Priv3.Pin3.Layout
import P8.MaskResponse

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

theorem sameEdges : V2.ZK3.Pin3.links = edges := rfl

/-- Compare row masks before the permutation into coefficient order. -/
theorem maskAt (i : Fin 1024) :
    inactive i.val = V2.ZK3.Concrete.inactive i.val := by
  have h : ∀ b : Fin 64, ∀ j : Fin 16,
      ((!((V2.ZK.Concrete.active[b.val]?.getD 0).testBit j.val) ||
          16*b.val+j.val == 1018 || 16*b.val+j.val == 1019) &&
        !(16*b.val+j.val == 427 || 16*b.val+j.val == 444 ||
          16*b.val+j.val == 464 || 16*b.val+j.val == 475 ||
          16*b.val+j.val == 492 || 16*b.val+j.val == 512 ||
          16*b.val+j.val == 523)) =
      !((V2.ZK3.Concrete.active[b.val]?.getD 0).testBit j.val) := by decide +kernel
  let r := (swapDigits i).val
  have hr : r < 1024 := (swapDigits i).isLt
  have eq := h ⟨r/16,by omega⟩ ⟨r%16,by omega⟩
  dsimp only at eq
  rw [show 16*(r/16)+r%16 = r by omega] at eq
  exact eq

theorem activeCount :
    ((List.range 1024).filter fun j => !V2.ZK3.Concrete.inactive j).length = 213 := by
  have h := V2.ZK3.Concrete.activeSize
  exact h

theorem liveSamples :
    1023 + 2 * (((List.range 1024).filter V2.ZK3.Concrete.inactive).length - 1) = 2643 := by
  rw [V2.ZK3.Concrete.inactiveSize]

theorem differences {s : Statement} {D : Geometry M F G} {w : Witness M}
    (v : Valid (relation s D) w) (i : Link3) : difference s (ordered D w) i = 0 := by
  unfold difference
  split
  · exact sub_eq_zero.mpr (linkEquations v i (by assumption))
  · rfl

#print axioms sameEdges
#print axioms maskAt
#print axioms activeCount
#print axioms liveSamples
#print axioms differences
end V2.Sound.IOP.Payment.Pin3
