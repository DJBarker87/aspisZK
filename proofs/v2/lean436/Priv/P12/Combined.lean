import Priv.P12.Batch

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.RO Honest Concrete Concrete.Fibre
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (p : Points)
def batchRest (v : V F 3072) : V G 1024 :=
  ∑ k : Fin 3072, v k • p.g (groupOf k) • Pi.single (withinCol k) 1

theorem compressed (v : V F 3072) :
    collapse p ((jointMatrix p).mulVecLin v) = (unrestricted p).mulVecLin (batchRest p v) := by
  have dec : (jointMatrix p).mulVecLin v = ∑ k, v k • (jointMatrix p).col k := by
    funext i
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.col_apply,mul_comm]
  rw [dec,batchRest,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,collapsed,← smul_assoc]
  rw [← smul_assoc,map_smul,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]

theorem columns (u : (Concrete.blocks p).balanced balance) (a : V F 414) :
    (Concrete.blocks p).openings balance u + (Concrete.blocks p).active a =
    (jointMatrix p).mulVecLin (together p u a) := by
  rw [together,map_add,map_add,scattered,scattered,scattered]
  simp only [Blocks.openings,Blocks.random,LinearMap.domRestrict_apply,LinearMap.coprod_apply]
  rfl

theorem batched (u : (Concrete.blocks p).balanced balance) (a : V F 414)
    (t : IOP.Witness M) (g : Fin 27 → G) (h : ∀ c, weighted p t c 0 = 0) :
    restore p (combine g (Concrete.full p t))
        ((Concrete.blocks p).openings balance u + displacement p (batchBase g t) a) =
    (unrestricted p).mulVecLin (batchRest p (together p u a) + batchBase g t) := by
  rw [reference p t g h,displacement,add_comm (baseDelta _ _),← add_assoc,columns]
  exact addBack p _ _ _ (compressed p _)

#print axioms compressed
#print axioms columns
#print axioms batched
end V2.ZK.Campaign.Seeded.Online.Wire
