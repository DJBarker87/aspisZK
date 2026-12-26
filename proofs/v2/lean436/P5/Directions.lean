import P4.Honest

noncomputable section
namespace V2.ZK.Honest
open LinearMap Module V2.Sound.IOP
open scoped Classical

variable {K : Type} [Field K]

/-- Store the positive coefficients first in round order, followed by
the ten constants. This ordering differs by a permutation from the wire. -/
def positive : V K 280 →ₗ[K] V K 270 :=
  LinearMap.pi fun j : Fin 270 =>
    ((2:K)^(9-j.val/27)) • (LinearMap.proj (⟨j.val,by omega⟩ : Fin 280) :
      V K 280 →ₗ[K] K)

theorem positive_onto (two : (2 : K) ≠ 0) :
    Function.Surjective (positive (K := K)) := by
  intro v
  refine ⟨fun j => if h : j.val < 270 then v ⟨_,h⟩ / 2^(9-j.val/27) else 0,?_⟩
  funext j
  simp [positive,j.isLt,mul_div_cancel₀, pow_ne_zero _ two]

variable (O : Blocks K) (B : V K 600 →ₗ[K] V K 3) (T : V K 600 →ₗ[K] K)

def maskPart : O.balanced B →ₗ[K] V K 270 :=
  positive.comp ((LinearMap.snd K (V K 2378) (V K 280)).comp (O.balanced B).subtype)

/-- Correct the terminal value with a constant, then cancel all
remaining observations on spare entries. Split the resulting surjection
linearly, so the directions work simultaneously for every target. -/
theorem variation (two : (2 : K) ≠ 0) (pass : O.Pass)
    (vanish : range O.spare ≤ ker T)
    (constant : ∃ z, positive z = 0 ∧ T (O.selected z) = 1) :
    ∃ D : V K 270 →ₗ[K] O.balanced B, (∀ u, O.openings B (D u) = 0) ∧
      (maskPart O B).comp D = LinearMap.id := by
  obtain ⟨z,hz,one⟩ := constant
  have mem (x) : O.selected x ∈ range O.random :=
    ⟨(0,x),by simp [Blocks.random]⟩
  have image := (O.cancellations pass T vanish ⟨_,mem z,one.trans_ne one_ne_zero⟩).2
  let N := ker (O.openings B)
  let f := (maskPart O B).comp N.subtype
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨v,hv⟩ := positive_onto two u
    let x := v - T (O.selected v) • z
    have hx : positive x = u := by simp [x,hz,hv]
    have ht : T (O.selected x) = 0 := by simp [x,one]
    have hs : O.selected x ∈ range O.spare := by
      rw [← image]; exact ⟨mem x,ht⟩
    obtain ⟨y,hy⟩ := hs
    have clear : O.random (-y,x) = 0 := by simp [Blocks.random,hy]
    let b : O.balanced B := ⟨(-y,x),by
      change B (O.random (-y,x)) = 0
      rw [clear,map_zero]⟩
    exact ⟨⟨b,clear⟩,hx⟩
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  exact ⟨N.subtype.comp s,fun u => (s u).property,hs⟩

variable {M A : Type} [Field M] {m : Finset K} (draw : A → Tape M K m)
  (air : Relation M K) (c : Computation draw air) (w : ValidTrace air)
  (i : A) (x : V M 8250)

/-- At fixed non-eta data V records the linear perturbation from
helper padding. No invertibility hypothesis on the semantic pencil. -/
theorem directions (two : (2 : K) ≠ 0) (pass : (draw i).joint.Pass)
    (vanish : range (draw i).joint.spare ≤ ker T)
    (constant : ∃ z, positive z = 0 ∧ T ((draw i).joint.selected z) = 1)
    (rep : c.batch w i x ∈ range (draw i).joint.whole)
    (bal : (draw i).balance (c.batch w i x) = 0)
    (V₁ : (draw i).joint.balanced (draw i).balance →ₗ[K] V K 270) :
    ∃ L, ∀ η : K, c.linear w i x = maskPart (draw i).joint (draw i).balance + η • V₁ →
      Directions draw air c w i x η L := by
  obtain ⟨D,hD,hI⟩ := variation (draw i).joint (draw i).balance T two pass vanish constant
  refine ⟨V₁.comp D,fun η he => ⟨rep,bal,D,hD,?_⟩⟩
  rw [he,add_comp,smul_comp,hI,add_comm]

#print axioms positive_onto
#print axioms variation
#print axioms directions
end V2.ZK.Honest
