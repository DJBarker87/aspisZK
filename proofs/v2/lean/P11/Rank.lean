import P5.Directions

noncomputable section
namespace V2.ZK.StrictRank
open LinearMap Module Honest
set_option autoImplicit false
variable {K : Type} [Field K] (O : Blocks K)

/-- The first two runs of 817 spare coordinates belong to H1 and H2. -/
def helpers : V K 2378 →ₗ[K] V K 1634 :=
  LinearMap.pi fun i => LinearMap.proj ⟨i.val,by omega⟩

def spareD := range (O.spare.domRestrict (ker helpers))
def allD := spareD O ⊔ range O.selected

def four : Prop :=
  finrank K (allD O) = finrank K (spareD O) + 1 ∧
  finrank K (range O.whole) = finrank K (range O.random)

theorem sub : spareD O ≤ range O.spare := by
  rintro _ ⟨x,rfl⟩
  exact mem_range_self _ x.val

theorem joint (test : four O)
    (rise : finrank K (range O.spare) < finrank K (range O.random)) : O.Pass := by
  have both : range O.spare ⊔ allD O = range O.random := by
    rw [Blocks.random,range_coprod,allD,← sup_assoc,sup_eq_left.mpr (sub O)]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (range O.spare) (allD O)
  rw [both,test.1] at dim
  have overlap := Submodule.finrank_mono
    (show spareD O ≤ range O.spare ⊓ allD O from le_inf (sub O) le_sup_left)
  exact ⟨by omega,test.2⟩

variable (B : V K 600 →ₗ[K] V K 3) (T : V K 600 →ₗ[K] K)
def keep : O.balanced B →ₗ[K] V K 1634 :=
  helpers.comp ((LinearMap.fst K (V K 2378) (V K 280)).comp (O.balanced B).subtype)

theorem sectionD (two : (2 : K) ≠ 0) (test : four O)
    (vanish : range O.spare ≤ ker T)
    (constant : ∃ z, positive z = 0 ∧ T (O.selected z) = 1) :
    ∃ D : V K 270 →ₗ[K] O.balanced B, (∀ u, O.openings B (D u) = 0) ∧
      (∀ u, keep O B (D u) = 0) ∧ (maskPart O B).comp D = LinearMap.id := by
  obtain ⟨z,hz,one⟩ := constant
  have mem (x) : O.selected x ∈ allD O := Submodule.mem_sup_right (mem_range_self _ x)
  have image := cancel (spareD O) (allD O) T le_sup_left ((sub O).trans vanish)
    ⟨_,mem z,one.trans_ne one_ne_zero⟩ test.1.le
  let N := ker (O.openings B) ⊓ ker (keep O B)
  let f := (maskPart O B).comp N.subtype
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨v,hv⟩ := positive_onto two u
    let x := v - T (O.selected v) • z
    have hx : positive x = u := by simp [x,hz,hv]
    have ht : T (O.selected x) = 0 := by simp [x,one]
    have hs : O.selected x ∈ spareD O := by
      rw [← image]; exact ⟨mem x,ht⟩
    obtain ⟨y,hy⟩ := hs
    change O.spare y.val = O.selected x at hy
    have clear : O.random (-y.val,x) = 0 := by simp [Blocks.random,hy]
    let b : O.balanced B := ⟨(-y.val,x),by
      change B (O.random (-y.val,x)) = 0
      rw [clear,map_zero]⟩
    have same : keep O B b = 0 := by
      change helpers (-y.val) = 0
      rw [map_neg,show helpers y.val = 0 from y.property,neg_zero]
    exact ⟨⟨b,clear,same⟩,hx⟩
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  exact ⟨N.subtype.comp s,fun u => (s u).property.1,fun u => (s u).property.2,hs⟩

#print axioms sub
#print axioms joint
#print axioms sectionD
end V2.ZK.StrictRank
