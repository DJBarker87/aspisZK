import MaskRoute

noncomputable section
namespace V2.MultiRho3
open ZK3.Hybrid.Lazy Forest
set_option autoImplicit false
set_option maxRecDepth 4096

def aligned : Equiv.Perm Observer.Expansion :=
  tapes.trans ((Equiv.prodCongr (Coupling.Route.perm 21345)
    (Equiv.prodCongr (rolling 8246) (Equiv.refl _))).trans tapes.symm)

theorem alignedLaw (x : Observer.Expansion) :
    collect 8246 (tapes (aligned x)).2.1 =
      Stopping3.rustRunningTape 8246 (8246*2) (by decide) (flattenPairs 8246 (tapes x).2.1) := by
  simp only [aligned,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply]
  exact running _ _ _ _

theorem maskLaw (x : Observer.Expansion) :
    Coupling.Route.consecutive 21345 (Coupling.Route.flatten (tapes x).1) =
      collect 21345 (tapes (aligned x)).1 := by
  simp only [aligned,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply]
  exact Coupling.Route.pointwise _ _

#print axioms alignedLaw
#print axioms maskLaw
#print axioms reorderedLaw
end V2.MultiRho3
