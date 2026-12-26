import Priv.P8.RankBounds

noncomputable section
namespace V2.ZK.Concrete
open Sound LinearMap Module
open scoped Classical V2.Sound.Concrete
variable (p : Points)

def U := range (unrestricted p).mulVecLin
def J := range (jointMatrix p).mulVecLin

theorem inFull (y : J p) : collapse p y.val ∈ U p := by
  have sub : (J p).map (collapse p) ≤ (U p).restrictScalars F := by
    rw [J,Matrix.range_mulVecLin,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    rw [collapsed]
    change p.g (groupOf k) • (unrestricted p).col (withinCol k) ∈ U p
    apply Submodule.smul_mem
    rw [U,Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨_,rfl⟩
  exact sub ⟨y.val,y.property,rfl⟩

def compressed : J p →ₗ[F] U p × V F 92 :=
  (((collapse p).domRestrict (J p)).codRestrict (U p |>.restrictScalars F)
    (inFull p)).prod (third.domRestrict (J p))

theorem jointUpper (onto : Function.Surjective (basisPair p)) :
    (jointMatrix p).rank ≤ 2 * (unrestricted p).rank + 92 := by
  have inj : Function.Injective (compressed p) := by
    intro x y h
    exact Subtype.ext (faithful p onto (congrArg
      (fun t : U p × V F 92 => (t.1.val,t.2)) h))
  have dim := Submodule.finrank_le (range (compressed p))
  rw [finrank_range_of_inj inj,Module.finrank_prod,← finrank_mul_finrank F G (U p),extension,
    show finrank F (V F 92) = 92 by simp [V]] at dim
  exact dim

theorem rankInterval (onto : Function.Surjective (basisPair p))
    (h : 209 ≤ (helperMatrix p).rank) (d : 91 ≤ (maskW p).rank)
    (u : (unrestricted p).rank ≤ 209) :
    509 ≤ finrank F (range (blocks p).spare) ∧ (jointMatrix p).rank ≤ 510 ∧
    (blocks p).Pass := by
  have lo : 509 ≤ finrank F (S p) := le_trans (by omega) (spareLower p onto)
  have hi := (jointUpper p onto).trans (show 2 * (unrestricted p).rank + 92 ≤ 510 by omega)
  exact ⟨lo,hi,joint_pass p lo hi⟩

#print axioms inFull
#print axioms jointUpper
#print axioms rankInterval
end V2.ZK.Concrete
