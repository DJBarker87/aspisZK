import Priv.P12.FoldValue
import Priv.P12.Degree

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Honest Trial.Domain Concrete Concrete.Dependence Hybrid.Lazy.Forest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

def foldedSite (q : Sound.Sample) (u : Leaf) :=
  if h : ∃ i, (IOP.order q i).val.1.val = u.val then h.choose else (0 : Fin 21)

def asLeaf (j : Line₁) : Leaf := ⟨j.1.val,j.1.isLt.trans (by decide)⟩

def atSibling (q : Sound.Sample) (u : Leaf) (y : Y) (s : Fin 4) :=
  evalFold (foldedSite q u) y (nextX (factored (4*u.val+s.val)).1)

theorem opensFold (q : Sound.Sample) (p : Points) (h : ∀ i, p.node i = node (IOP.order q i).val)
    (j : Line₁) (hj : j ∈ q.val) (z : V G 1024) (s : Fin 4) (f : G →ₗ[M] M) :
    f (atSibling q (asLeaf j) ((unrestricted p).mulVecLin z) s) =
    foldedAt (asLeaf j) (fun k => f (reduced p z k)) s := by
  let i := foldedSite q (asLeaf j)
  have site : (IOP.order q i).val.1.val = j.1.val := by
    have ht : ∃ k, (IOP.order q k).val.1.val = (asLeaf j).val := by
      obtain ⟨k,hk⟩ := (IOP.order q).surjective ⟨j,hj⟩
      exact ⟨k,by rw [hk]; rfl⟩
    rw [show i = ht.choose from dif_pos ht]
    exact ht.choose_spec
  have lineEq : (Exchange.line (j.1,s)).val = 4*(asLeaf j).val+s.val := by
    simp [Exchange.line,finProdFinEquiv,asLeaf]; omega
  have eq : nextX (nextX (nextX (factored (4*(asLeaf j).val+s.val)).1)) =
      nextX (nextX (p.node i)) := by
    rw [← lineEq,h]
    exact (fourth (j.1,s)).trans (by rw [fourth,site])
  rw [atSibling,evaluation p i _ eq,foldedAt,if_pos (show (asLeaf j).val < N/4 from j.1.isLt)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]; rfl

def limb (n : ℕ) : G →ₗ[M] M :=
  (Fibre.Base.proj ⟨n%5,by omega⟩).comp ((Fibre.Four.component (n/5%2)).restrictScalars M)

def restore (p : Points) (w : V G 92) (y : V F 600) :=
  collapse p y + (unrestricted p).mulVecLin (sectionW p w)

theorem addBack (p : Points) (v : V F 600) (b q : V G 1024)
    (h : collapse p v = (unrestricted p).mulVecLin b) :
    restore p (outputW p q) (v + baseDelta p q) = (unrestricted p).mulVecLin (b+q) := by
  have r : collapse p (baseDelta p q) = (unrestricted p).mulVecLin (Concrete.residual p q) :=
    congrArg Prod.fst (deltaValue p q)
  rw [restore,map_add,h,r,Concrete.residual,map_sub,map_add]
  abel

#print axioms opensFold
#print axioms limb
#print axioms addBack
end V2.ZK.Campaign.Seeded.Online.Wire
