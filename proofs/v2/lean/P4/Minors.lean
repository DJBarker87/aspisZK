import P4.Honest

noncomputable section
namespace V2.ZK.Honest
open PMF LinearMap Module

variable {M F G : Type} [Field M] [Field F] [Field G] [Algebra F G]
  [FiniteDimensional F G] {m : Finset F} (t : Tape M F m)

/-- A sufficient condition at a single draw. The projection reads the
91 independent W coordinates of D with T fixed. The embedding records
the helper outputs and these coordinates together in the joint image. -/
structure Minors (G : Type) [Field G] [Algebra F G] where
  degree : finrank F G = 2
  circle : t.circle ≠ none
  scan : t.scan ≠ none
  A : Fin 27 → V M 221 →ₗ[M] V M 119
  traceRank : ∀ i, finrank M (range (A i)) = 119
  common : ∀ x : Fin 27 → V M 221, (fun i => A i (x i)) ∈ range t.pub.trace
  H : V G 817 →ₗ[G] V G 254
  allowed : Submodule G (V G 254)
  equations : range H ≤ allowed
  helperRank : finrank G (range H) = 209
  constraints : finrank G allowed ≤ 209
  D : V F 744 →ₗ[F] V F 416
  allD : V F 1024 →ₗ[F] V F 416
  T : V F 416 →ₗ[F] F
  sub : range D ≤ range allD
  zero : range D ≤ ker T
  unit : ∃ y ∈ range allD, T y ≠ 0
  spareRank : finrank F (range D) = 319
  fullBound : finrank F (range allD) ≤ 320
  W : V F 416 →ₗ[F] V F 91
  project : ∀ y, ∃ v ∈ range allD ⊓ ker T, W v = y
  embed : (allowed × V F 91) →ₗ[F] V F 600
  inj : Function.Injective embed
  lift : ∀ h d (z : allowed), H h = z.val → embed (z, W (D d)) ∈ range t.joint.spare
  total : V F 600 →ₗ[F] F
  vanishes : range t.joint.spare ≤ ker total
  selected : ∃ y ∈ range t.joint.random, total y ≠ 0
  upper : finrank F (range t.joint.whole) ≤ 510

theorem jointRanks (r : Minors t G) : t.joint.Pass := by
  have he := helper r.H r.allowed r.equations r.helperRank r.constraints
  have de := spareD r.D r.allD r.T r.sub r.zero r.unit r.spareRank r.fullBound
  have sub : range r.embed ≤ range t.joint.spare := by
    rintro _ ⟨⟨z,y⟩, rfl⟩
    obtain ⟨v,hv,rfl⟩ := r.project y
    rw [de] at hv
    obtain ⟨d,rfl⟩ := hv
    obtain ⟨h,hh⟩ := (show z.val ∈ range r.H by rw [he]; exact z.property)
    exact r.lift h d z hh
  have low := Submodule.finrank_mono sub
  letI : Module.Finite F r.allowed := Module.Finite.trans G r.allowed
  have dim : finrank G r.allowed = 209 := he ▸ r.helperRank
  rw [finrank_range_of_inj r.inj, Module.finrank_prod, ← Module.finrank_mul_finrank F G,
    r.degree,dim,show finrank F (V F 91) = 91 by simp [V]] at low
  obtain ⟨y,hy,hn⟩ := r.selected
  have strict : range t.joint.spare < range t.joint.random := by
    apply lt_of_le_not_ge
    · rw [Blocks.random, range_coprod]; exact le_sup_left
    · exact fun h => hn (r.vanishes (h hy))
  have rise := Submodule.finrank_lt_finrank_of_lt strict
  have more := Submodule.finrank_mono (show range t.joint.random ≤ range t.joint.whole by
    rw [Blocks.whole,range_coprod]; exact le_sup_left)
  have up := r.upper
  exact t.joint.pass_of_ranks (by omega) (by omega) (by omega)

theorem ready_of_minors [Fintype M] (r : Minors t G) : t.ready := by
  refine ⟨r.circle,r.scan,?_,jointRanks t r⟩
  have top : range t.pub.trace = ⊤ := by
    apply top_unique
    intro y _
    have h := PMF.mem_support_uniformOfFintype y
    rw [← traces r.A r.traceRank 0, PMF.support_map] at h
    obtain ⟨x,_,rfl⟩ := h
    simpa using r.common x
  have sub : range t.pub.trace ≤ range t.full := fun _ ⟨x,hx⟩ => ⟨t.free x,hx⟩
  rw [top] at sub
  rw [top,top_unique sub]

#print axioms jointRanks
#print axioms ready_of_minors
end V2.ZK.Honest
