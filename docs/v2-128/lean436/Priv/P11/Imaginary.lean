import Priv.P11.Projection

noncomputable section
namespace V2.ZK.Concrete.DOnly
open Sound LinearMap Module Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "ι" => algebraMap F G

def pairEquiv := LinearEquiv.ofBijective unpack
  ⟨unpackInj,fun z => ⟨_,recover z⟩⟩
def im : G →ₗ[F] F := (LinearMap.snd F F F).comp pairEquiv.symm.toLinearMap

theorem imPair (a b : F) : im (unpack (a,b)) = b := by
  change (pairEquiv.symm (pairEquiv (a,b))).2 = _
  rw [LinearEquiv.symm_apply_apply]

theorem imZero (a : F) : im (ι a) = 0 := by
  simpa only [unpack,pair,LinearMap.add_apply,smulRight_apply,fst_apply,snd_apply,zero_smul,
    add_zero,Algebra.algebraMap_eq_smul_one] using imPair a 0

variable (p : Points)

def front : Y →ₗ[F] V F 92 :=
  LinearMap.pi fun k : Fin 92 => im.comp ((read k.val).restrictScalars F)

def tail : Y →ₗ[F] V F 6 :=
  LinearMap.pi fun k => im.comp ((read (keep p (ix k).val)).restrictScalars F)

def ambient := (U p).restrictScalars F
def observe := (front.prod (tail p)).domRestrict (ambient p)

theorem recoverFront (j : Fin 1024) :
    front (unpack (0,1) • (unrestricted p).col j) = fun i => W p i.val j.val := by
  funext i
  change im (read i.val (unpack (0,1) • (unrestricted p).col j)) = _
  rw [map_smul,low _ _ _ i.isLt,smul_eq_mul,mul_comm,← Algebra.smul_def,← map_smul]
  simpa only [Prod.smul_mk,smul_zero,smul_eq_mul,mul_zero,mul_one] using imPair 0 (W p i.val j.val)

def wAll : Matrix (Fin 92) (Fin 1024) F := fun i j => W p i j

attribute [local irreducible] W column
theorem frontOnto (h : 91 ≤ (maskW p).rank) : (ambient p).map front = ⊤ := by
  have m : range (wAll p).mulVecLin ≤ (ambient p).map front := by
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    refine ⟨_,?_,recoverFront p j⟩
    apply (U p).smul_mem
    rw [U,Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  have rise : range (maskW p).mulVecLin < range (wAll p).mulVecLin := by
    have zero : range (maskW p).mulVecLin ≤ ker (proj (4 : Fin 92) : V F 92 →ₗ[F] F) := by
      rw [Matrix.range_mulVecLin,Submodule.span_le]
      rintro _ ⟨k,rfl⟩
      exact zeroWeight p k
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply lt_of_le_not_ge
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨spareIndex j,rfl⟩
    · intro le
      rw [Matrix.range_mulVecLin] at zero
      have bad : W p 4 (maskIndex 0 0) = 0 :=
        zero (le (Submodule.subset_span ⟨(64 : Fin 1024),rfl⟩))
      have bad := (onMask p 0 0).symm.trans bad
      rw [Fin.val_zero,pow_zero] at bad
      exact one_ne_zero bad
  apply top_unique
  apply le_trans _ m
  refine (Submodule.eq_of_le_of_finrank_le le_top ?_).symm.le
  have := Submodule.finrank_lt_finrank_of_lt rise
  change 91 ≤ finrank F (range (maskW p).mulVecLin) at h
  simpa [V] using Nat.succ_le_of_lt (lt_of_le_of_lt h this)

theorem surj (h : 209 ≤ (helperMatrix p).rank) (d : 91 ≤ (maskW p).rank) :
    Function.Surjective (observe p) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx,rfl⟩ := (show a ∈ (ambient p).map front by rw [frontOnto p d]; trivial)
  obtain ⟨z,hz,hv⟩ := extra h (fun i => unpack (0,(b-tail p x) i))
  refine ⟨⟨x+z.val,(ambient p).add_mem hx z.property⟩,Prod.ext ?_ ?_⟩
  · change front (x+z.val) = front x
    rw [map_add]
    have eq : front z.val = 0 := by
      funext i
      change im (read i.val z.val) = 0
      rw [hz,map_zero]
    rw [eq,add_zero]
  · change tail p (x+z.val) = b
    rw [map_add]
    have eq : tail p z.val = b - tail p x := by
      funext i
      change im (project p z (ix i)) = _
      rw [hv,imPair]
    rw [eq,add_sub_cancel]

#print axioms imPair
#print axioms imZero
#print axioms frontOnto
#print axioms surj
end V2.ZK.Concrete.DOnly
