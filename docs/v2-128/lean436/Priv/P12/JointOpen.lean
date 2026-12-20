import Priv.P12.BaseOpen
import Priv.P10.Base

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.IOP.Payment Sound.RO Hybrid Hybrid.Lazy Forest Honest
open Concrete Concrete.Fibre
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "ι" => algebraMap M F

def jointPos (b : Fin 3) (i : Fin 21) (s : Fin 4) : Fin 600 :=
  ⟨92*b.val+8+4*i.val+s.val,by omega⟩

def atCol (b : Fin 3) (j : Fin 1024) : Fin 3072 := ⟨1024*b.val+j.val,by omega⟩
def face (v : V F 3072) (b : Fin 3) (k : Fin 5) : IOP.Witness M :=
  fun _ r => Base.proj k (v (atCol b (Payment.number r)))

theorem sub (p : Points) (i : Fin 21) (s : Fin 4) (b d : Fin 3) (j : Fin 1024) :
    jointMatrix p (jointPos b i s) (atCol d j) =
    if b = d then ι (baseEntry p (position i s) j) else 0 := by
  have a : (jointPos b i s).val < 276 := by unfold jointPos; simp only; omega
  have r : (jointPos b i s).val%92 = 8+4*i.val+s.val := by unfold jointPos; simp only; omega
  have t : (jointPos b i s).val/92 = b.val := by unfold jointPos; simp only; omega
  simp only [jointMatrix,if_pos a,t,r,atCol,show (1024*d.val+j.val)/1024 = d.val by omega,
    show (1024*d.val+j.val)%1024 = j.val by omega,Fin.val_inj,W,baseEntry,position,
    if_neg (by omega : 8+4*i.val+s.val ≠ 0),if_neg (by omega : ¬8+4*i.val+s.val < 8),
    if_neg (by omega : ¬35+4*i.val+s.val < 35),show 8+4*i.val+s.val-8 = 4*i.val+s.val by omega,
    show 35+4*i.val+s.val-35 = 4*i.val+s.val by omega]

theorem low (p : Points) (i : Fin 21) (s : Fin 4) (b : Fin 3) (k : Fin 5) (v : V F 3072) :
    Base.proj k ((jointMatrix p).mulVecLin v (jointPos b i s)) =
      Concrete.full p (face v b k) 0 (position i s) := by
  have eq (d : Fin 3) (j : Fin 1024) : finProdFinEquiv (d,j) = atCol d j := by
    apply Fin.ext; simp [atCol,finProdFinEquiv]; omega
  rw [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 1024)),Fintype.sum_prod_type,
    Finset.sum_eq_single b]
  · simp only [eq,sub,if_true,← Algebra.smul_def,map_sum,map_smul,
      Concrete.full,Concrete.observe,LinearMap.pi_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,LinearMap.sum_apply,LinearMap.smul_apply,face,Equiv.apply_symm_apply]
  · intro d _ ne
    simp only [eq,sub,if_neg (Ne.symm ne),zero_mul,Finset.sum_const_zero]
  · simp

def scatter {n : ℕ} (f : Fin n → Fin 3072) (v : V F n) : V F 3072 :=
  ∑ j, v j • Pi.single (f j) 1

theorem scattered (p : Points) {n : ℕ} (f : Fin n → Fin 3072) (v : V F n) :
    (jointMatrix p).mulVecLin (scatter f v) = (restrictCols p f).mulVecLin v := by
  funext i
  simp only [scatter,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one,Matrix.col_apply,smul_eq_mul]
  change _ = ∑ j, jointMatrix p i (f j) * v j
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

variable (p : Points)
def together (u : (Concrete.blocks p).balanced balance) (a : V F 414) :=
  scatter spareCol u.val.1 + scatter maskCol u.val.2 + scatter activeCol a

theorem agreement (u : (Concrete.blocks p).balanced balance) (a : V F 414) (q : V G 1024)
    (i : Fin 21) (s : Fin 4) (b : Fin 3) (k : Fin 5) :
    Base.proj k (((Concrete.blocks p).openings balance u + displacement p q a) (jointPos b i s)) =
      Concrete.full p (face (together p u a) b k) 0 (position i s) := by
  rw [← low,together,map_add,map_add,scattered,scattered,scattered]
  have lt : (jointPos b i s).val < 276 := by unfold jointPos; simp only; omega
  simp only [Blocks.openings,Blocks.random,LinearMap.domRestrict_apply,LinearMap.coprod_apply,displacement,Pi.add_apply,baseDelta,dif_pos lt,zero_add]
  simp only [Concrete.blocks]

#print axioms sub
#print axioms low
#print axioms scattered
#print axioms agreement
end V2.ZK.Campaign.Seeded.Online.Wire
