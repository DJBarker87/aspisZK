import Rank5.Copy.Copy
import Rank5.Copy.Total
import b3model.Paths

noncomputable section
namespace V2.Sound.IOP.Payment.B3Copy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable (s : Statement) (D : Geometry M F G)

/-- On an honest trace the signed reciprocal sum vanishes. The helper
equations then equate the total with the inactive sum, lane by lane. -/
theorem balanced (a : Witness M) (ok : V2Model.B3.Air D s a) (z : F × F)
    (pole : ((links s (ordered D a)).guard z.1).eval z.2 ≠ 0)
    (u : Row → F) (residual : ∀ i, inactive (number i) = false →
      copyLane s (ordered D a) (readRow i) z (u i) = 0) :
    (∑ i, u i) = ∑ i, if inactive (number i) then u i else 0 := by
  apply sub_eq_zero.mp
  rw [activeSum,summed s _ z pole u residual]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  have eq : (links s (ordered D a)).src i = (links s (ordered D a)).dst i :=
    ok.2 i (Finset.mem_filter.mp hi).2
  rw [eq]

local notation "m" => Record.excluded

/-- The witness is in coefficient order. Only the copy loss event is needed
here, since the listed codeword and vanishing row equations are inputs. -/
structure Checked (a : Witness M) where
  codes : Codes D
  messages : Messages M F G
  coins : Coins D m
  strategy : Strategy (Game D m)
  tuple : Tuple F
  same : liftTrace D a = trace D tuple
  read : (msg D m coins strategy .copy : Copies F) = copies s D codes messages.base
  outside : ¬ lost m D.e D.nodes .copy (msg D m coins strategy .copy) (coins .copy)
  member : listed D messages tuple
  code : InCode D tuple
  rows : ValidRows D (completeAir s D) m coins tuple

theorem toAir {a : Witness M} (c : Checked s D a) :
    V2Model.B3.Air D s (unpermute perm a) := by
  let A := completeAir s D
  have test : CopyTests5 D A m c.messages c.coins c.strategy (links s) :=
    copyTests s D A c.coins c.codes c.messages c.strategy c.read
  have valid : ValidRows D A m c.coins c.tuple := c.rows
  have h (i j) := V2.Sound.IOP.unpack (valid.1 i) j
  apply (V2Model.B3.exactAir _ _ _).mpr
  have lay : RowLayout D A perm (baseB3 s D) := layout s D A
  constructor
  · intro i j
    rw [lay.rows (c.coins .copy) (data D c.tuple) a
      (fun k r => (congrFun (congrFun c.same k) r).symm) i j]
    exact h _ _
  · rw [lay.copies, c.same]
    exact copy_links5 D A m c.messages c.coins c.strategy test c.outside c.member c.code valid

#print axioms balanced
#print axioms toAir
end V2.Sound.IOP.Payment.B3Copy
