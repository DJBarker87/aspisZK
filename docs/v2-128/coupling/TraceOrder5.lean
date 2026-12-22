import MonitorFor
import TraceNoiseFull

noncomputable section
namespace V2.Coupling
open Sound.RO ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online MultiRho3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

structure Order where
  perm : Equiv.Perm Observer.Expansion
  safe : ∀ (e : Fin orderF ≃ Sound.F) x, usable e (perm x) → usable e (traceOrder x)

def sequential : Order := ⟨traceOrder,fun _ _ h => h⟩

def scatter (σ : Equiv.Perm (Fin 8246)) : Equiv.Perm Observer.Expansion :=
  Forest.tapes.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
    (Equiv.arrowCongr σ (Equiv.refl _)) (Equiv.refl _))).trans Forest.tapes.symm)

theorem scatterOk (σ : Equiv.Perm (Fin 8246)) (e : Fin orderF ≃ Sound.F)
    (x : Observer.Expansion) : usable e (scatter σ x) ↔ usable e x := by
  simp only [usable,scatter,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply,Equiv.arrowCongr_apply,Function.comp_apply]
  exact and_congr_right fun _ => and_congr_left fun _ => (σ.symm.surjective.forall (p := fun j => (PrivateDraws.baseWord ((Forest.tapes x).2.1 j)).isSome = true)).symm

def coefficient : Order :=
  ⟨traceOrder.trans (scatter ProverRefine3.rustToModelOrder),
    fun e x => (scatterOk ProverRefine3.rustToModelOrder e (traceOrder x)).mp⟩

theorem good (o : Order) (e : Fin orderF ≃ Sound.F) (p : Forest.Derivation.Public)
    (d : Digest) (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (h : (permSeed o.perm e p d H s).ok i = true) :
    (permSeed traceOrder e p d H s).ok i = true := by
  simp only [permSeed] at h ⊢
  split at h
  next ok => exact ite_eq_left ⟨ok.1,ok.2.1,ok.2.2.1,o.safe e _ ok.2.2.2⟩
  next => contradiction

#print axioms scatterOk
#print axioms good
end V2.Coupling
