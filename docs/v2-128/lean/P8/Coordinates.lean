import P7.Pencil

noncomputable section
namespace V2.ZK.Concrete
open Sound Sound.RO LinearMap Module Honest
open scoped Classical V2.Sound.Concrete

def pb := AdjoinRoot.powerBasis field_tower.1.ne_zero
theorem dimTwo : pb.dim = 2 := by
  rw [pb,AdjoinRoot.powerBasis_dim,quadratic,Polynomial.natDegree_sub_C,Polynomial.natDegree_X_pow]

theorem extension : finrank F G = 2 := pb.finrank.trans dimTwo

def pair (a b : G) : F × F →ₗ[F] G :=
  (LinearMap.fst F F F).smulRight a + (LinearMap.snd F F F).smulRight b

def unpack := pair 1 (AdjoinRoot.root (quadratic F))

theorem recover (z : G) :
    unpack (coord field_tower.1.ne_zero z 0,coord field_tower.1.ne_zero z 1) = z := by
  have t := pb.basis.sum_repr z
  rw [← Equiv.sum_comp (finCongr dimTwo.symm),Fin.sum_univ_two] at t
  simp only [PowerBasis.basis_eq_pow,finCongr_apply,Fin.val_cast,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one] at t
  change (if h : 0 < pb.dim then pb.basis.repr z ⟨0,h⟩ else 0) • (1:G) +
    (if h : 1 < pb.dim then pb.basis.repr z ⟨1,h⟩ else 0) • pb.gen = z
  rw [dif_pos (by rw [dimTwo]; decide),dif_pos (by rw [dimTwo]; decide)]
  exact t

theorem pairInj {u : F × F →ₗ[F] G} (h : Function.Surjective u) : Function.Injective u :=
  (injective_iff_surjective_of_finrank_eq_finrank (by simp [extension])).mpr h

theorem unpackInj : Function.Injective unpack := pairInj fun z => ⟨_,recover z⟩

def basisPair (p : Points) := pair (p.g 0) (p.g 1)

theorem helperPairOnto (e : Fin orderF ≃ F) (node : Line₁ → M) (i : Trial.Pool)
    (ok : ¬Helpers.singular (PMF.uniformOfFintype Trial.Pool) (Trial.helpers e) i) :
    Function.Surjective (basisPair (Trial.pointsOf e node (Trial.remaining i))) := by
  intro z
  have ok2 : ¬Helpers.singular (PMF.uniformOfFintype (Draws 22))
      (pairDraws e Trial.helperIndex) i.2 := by
    simpa only [Helpers.singular,Trial.helpers,pairDraws] using ok
  obtain ⟨u,v,h,k⟩ := represent e Trial.helperIndex i.2 ok2
    (coord field_tower.1.ne_zero z 0) (coord field_tower.1.ne_zero z 1)
  refine ⟨(u,v),?_⟩
  let f := fun j => value e (Trial.helperIndex j) i.2
  let Y : G := AdjoinRoot.root (quadratic F)
  change u • (algebraMap F G (f 0) + Y * algebraMap F G (f 1)) +
    v • (algebraMap F G (f 2) + Y * algebraMap F G (f 3)) = z
  apply Eq.trans _ (recover z)
  change _ = coord field_tower.1.ne_zero z 0 • (1:G) + coord field_tower.1.ne_zero z 1 • Y
  rw [← h,← k]
  simp only [Algebra.smul_def,map_add,map_mul,f]
  ring

#print axioms extension
#print axioms recover
#print axioms helperPairOnto
end V2.ZK.Concrete
