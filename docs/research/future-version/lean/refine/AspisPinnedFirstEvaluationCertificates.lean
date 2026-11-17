import AspisPinnedFirstCells
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open AspisV5FriConcreteEncoderCommutation

theorem first_neg_base (y ny : Nat)
    (h : ((-(y:ℤ):ℤ):ZMod AspisCircleGroupOrder.P) = ny) :
    -(word y 0 0 0 0 0 0 0) = word ny 0 0 0 0 0 0 0 := by
  have hn : -(y:ZMod AspisCircleGroupOrder.P) = ny := by simpa only [Int.cast_neg,Int.cast_natCast] using h
  change -(algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (y:ZMod AspisCircleGroupOrder.P)) =
    algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (ny:ZMod AspisCircleGroupOrder.P)
  rw [← map_neg,hn]

theorem first_evaluate_coordinates (i : Fin 262144) (x y ny a b c d : WideExact)
    (hx : AspisWide.FinalEncoder.exactCircleX i = x)
    (hy : AspisWide.FinalEncoder.exactCircleY i = y) (hny : -y = ny) :
    FirstFold.fibreEvaluate i ![a,b,c,d] =
      ![(a+x*c)+y*(b+x*d),(a+x*c)-y*(b+x*d),
        (a-x*c)+ny*(b-x*d),(a-x*c)-ny*(b-x*d)] := by
  unfold FirstFold.fibreEvaluate
  rw [hx,hy,hny,radix4_evaluate_normalized]

#print axioms first_neg_base
#print axioms first_evaluate_coordinates
end AspisRefine.PinnedArithmetic
