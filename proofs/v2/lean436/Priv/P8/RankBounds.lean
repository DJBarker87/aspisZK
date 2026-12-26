import Priv.P8.Compression

noncomputable section
namespace V2.ZK.Concrete
open Sound LinearMap Module
open scoped Classical V2.Sound.Concrete
variable (p : Points)
attribute [local irreducible] column W L

def maskW : Matrix (Fin 92) (Fin 744) F := fun i j => W p i (spareIndex j)

theorem thirdCol (k : Fin 3072) (i : Fin 92) :
    third ((jointMatrix p).col k) i =
      if 2048 ≤ k.val then W p i (k.val%1024) else 0 := by
  change jointMatrix p ⟨184+i.val,by omega⟩ k = _
  simp only [jointMatrix,if_pos (show 184+i.val < 276 by omega),
    show (184+i.val)/92 = 2 by omega,show (184+i.val)%92 = i.val by omega,
    show 2 = k.val/1024 ↔ 2048 ≤ k.val by omega]

def S := range (blocks p).spare
def projectD := third.domRestrict (S p)
def projectH := (collapse p).comp ((S p).subtype.comp (ker (projectD p)).subtype)

theorem spareEntry (j : Fin 2378) : (jointMatrix p).col (spareCol j) ∈ S p := by
  refine ⟨Pi.single j 1,?_⟩
  change (restrictCols p spareCol).mulVecLin _ = _
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

theorem dImage : range (maskW p).mulVecLin ≤ range (projectD p) := by
  rw [Matrix.range_mulVecLin,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  let k : Fin 2378 := ⟨1634+i.val,by omega⟩
  have ek : (spareCol k).val = 2048 + (spareIndex i).val := by
    simp only [k,spareCol,dif_neg (show ¬1634+i.val < 1634 by omega),Nat.add_sub_cancel_left]
  refine ⟨⟨_,spareEntry p k⟩,?_⟩
  funext r
  change third ((jointMatrix p).col (spareCol k)) r = W p r (spareIndex i)
  rw [thirdCol,ek,if_pos (by omega),show (2048+(spareIndex i).val)%1024 = (spareIndex i).val by omega]

theorem hCol (j : Fin 817) (b : Fin 3) (h : b.val < 2) :
    p.g b • (helperMatrix p).col j ∈ range (projectH p) := by
  let k : Fin 2378 := ⟨817*b.val+j.val,by omega⟩
  have ek : (spareCol k).val = 1024*b.val + column inactive j := by
    simp only [k,spareCol,dif_pos (show 817*b.val+j.val < 1634 by omega),
      show (817*b.val+j.val)%817 = j.val by omega,show (817*b.val+j.val)/817 = b.val by omega]
  have bound := (column_spec inactive j).1
  let y : S p := ⟨_,spareEntry p k⟩
  have hy : projectD p y = 0 := by
    funext r
    change third ((jointMatrix p).col (spareCol k)) r = 0
    rw [thirdCol,if_neg (by omega)]
  refine ⟨⟨y,hy⟩,?_⟩
  change collapse p ((jointMatrix p).col (spareCol k)) = _
  rw [collapsed,show groupOf (spareCol k) = b from Fin.ext (by simp only [groupOf,ek]; omega)]
  apply congrArg (p.g b • ·)
  funext i
  simp only [Matrix.col_apply,unrestricted,withinCol,ek,
    show (1024*b.val+column inactive j)%1024 = column inactive j by omega,helperMatrix]

theorem hImage (onto : Function.Surjective (basisPair p)) :
    (range (helperMatrix p).mulVecLin).restrictScalars F ≤ range (projectH p) := by
  intro y hy
  change y ∈ range (helperMatrix p).mulVecLin at hy
  rw [Matrix.range_mulVecLin] at hy
  let R := range (projectH p)
  suffices ∀ a : G, a • y ∈ R by simpa only [one_smul] using this 1
  induction hy using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    intro a
    obtain ⟨⟨x,y⟩,rfl⟩ := onto a
    change (x • p.g 0 + y • p.g 1) • _ ∈ R
    rw [add_smul,smul_assoc,smul_assoc]
    exact R.add_mem (R.smul_mem x (hCol p j 0 (by decide))) (R.smul_mem y (hCol p j 1 (by decide)))
  | zero => simp
  | add u v _ _ a b => intro z; rw [smul_add]; exact R.add_mem (a z) (b z)
  | smul r u _ h => intro z; rw [← mul_smul]; exact h _

theorem spareLower (onto : Function.Surjective (basisPair p)) :
    2 * (helperMatrix p).rank + (maskW p).rank ≤ finrank F (S p) := by
  have h := (Submodule.finrank_mono (hImage p onto)).trans (finrank_range_le (projectH p))
  change finrank F (range (helperMatrix p).mulVecLin) ≤ _ at h
  rw [← finrank_mul_finrank F G,extension] at h
  rw [← finrank_range_add_finrank_ker (projectD p),add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono (dImage p)) h

#print axioms hImage
#print axioms dImage
#print axioms spareLower
end V2.ZK.Concrete
