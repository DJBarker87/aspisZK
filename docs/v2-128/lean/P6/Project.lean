import P5.Matrices

open scoped V2.Sound.Concrete
noncomputable section
namespace V2.Dense.Metered
open Sound Sound.IOP V2.ZK.Concrete

theorem baseCoord {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    (pos : 0 < f.natDegree) (x : K) :
    coord h (algebraMap K (AdjoinRoot f) x) 0 = x := by
  let b := AdjoinRoot.powerBasis h
  have hp : 0 < b.dim := (AdjoinRoot.powerBasis_dim h).symm ▸ pos
  let i : Fin b.dim := ⟨0,hp⟩
  have e : b.basis i = 1 := by rw [b.basis_eq_pow]; exact pow_zero _
  have a : algebraMap K (AdjoinRoot f) x = x • b.basis i := by
    rw [e,Algebra.smul_def,mul_one]
  rw [coord,dif_pos hp,a]
  change b.basis.repr (x • b.basis i) i = x
  rw [map_smul,Module.Basis.repr_self,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

def project (z : G) : M := coord quintic_irreducible.ne_zero
  (coord field_tower.1.ne_zero z 0) 0

theorem projected (D : Geometry M F G) (x : M) : project (D.e (D.b x)) = x := by
  have h : D.e.comp D.b = (algebraMap F G).comp (algebraMap M F) := by
    apply RingHom.ext
    intro a
    conv => lhs; rw [← ZMod.natCast_zmod_val a,map_natCast]
    conv => rhs; rw [← ZMod.natCast_zmod_val a,map_natCast]
  rw [← RingHom.comp_apply,h,RingHom.comp_apply,project]
  rw [baseCoord _ (by rw [quadratic,Polynomial.natDegree_sub_C,Polynomial.natDegree_X_pow]; decide),
    baseCoord _ (by rw [degree_f]; decide)]

#print axioms baseCoord
#print axioms projected
end V2.Dense.Metered
