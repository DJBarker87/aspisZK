import F2AverageProjection

/-! The private trigger tag is unavailable to the campaign. Lift the
original support, independence, comparison and collision premises. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2Keyed F2WitnessIdeal WitnessHardnessN1
open UtxoConservation (epsP2Coll)

variable {I : Type} {D : I → Type} (Phi : Law (Record I)) (L : ∀ i, Law (D i))
abbrev privateDraw := baseLaw Phi (fun i => L i.1)
abbrev originalDraw := Law.sigmaD (push Phi Prod.fst) L

theorem untag_support (a : Σ i : Record I, D i.1)
    (ha : a ∈ (privateDraw Phi L).weights.map Prod.fst) :
    untag (D := D) a ∈ (originalDraw Phi L).weights.map Prod.fst := by
  obtain ⟨hi,hd⟩ := mem_sigmaD_support Phi (fun i => L i.1) a ha
  obtain ⟨⟨i,x⟩,hx,ei⟩ := List.mem_map.mp hi
  obtain ⟨⟨d,y⟩,hy,ed⟩ := List.mem_map.mp hd
  change i = a.1 at ei
  subst i
  change d = a.2 at ed
  subst d
  have hm : (a.1.1,x) ∈ (push Phi Prod.fst).weights :=
    List.mem_map.mpr ⟨(a.1,x),hx,rfl⟩
  refine List.mem_map.mpr ⟨(untag a,x*y),?_,rfl⟩
  exact List.mem_flatMap.mpr ⟨(a.1.1,x),hm,List.mem_map.mpr ⟨(a.2,y),hy,rfl⟩⟩

theorem untag_unif {A : Type} (key : (Σ i, D i) → Key) (aux : (Σ i, D i) → A) :
    KeyUniformIndep (privateDraw Phi L) (fun a => key (untag a)) (fun a => aux (untag a)) ↔
      KeyUniformIndep (originalDraw Phi L) key aux := by
  unfold KeyUniformIndep
  refine forall_congr' fun k => forall_congr' fun E => ?_
  rw [untag_mass Phi L (fun a => key a = k ∧ E (aux a)),untag_mass Phi L (fun a => E (aux a))]

theorem untag_rom {A : Type} (key : (Σ i, D i) → Key) (aux : (Σ i, D i) → A) (alg : QAlg A) :
    KDFRandomOracle (privateDraw Phi L) (fun a => key (untag a)) (fun a => aux (untag a)) alg ↔
      KDFRandomOracle (originalDraw Phi L) key aux alg := by
  unfold KDFRandomOracle
  rw [untag_unif,untag_mass Phi L (fun a => (alg.toAlg.output (key a) (aux a)).1 = key a)]

theorem untag_collision (F : (Σ i, D i) → Prop) (N : Nat)
    (h : Poseidon2CR4Bound (originalDraw Phi L).mass N epsP2Coll F) :
    Poseidon2CR4Bound (privateDraw Phi L).mass N epsP2Coll (fun a => F (untag a)) := by
  refine ⟨fun _ _ he => AspisRR.RealDelivered.mass_mono_support _ _ _ (fun a _ => he a),
    fun a => h.2.1 (untag a), ?_⟩
  rw [untag_mass Phi L F]
  exact h.2.2

#print axioms untag_support
#print axioms untag_unif
#print axioms untag_rom
#print axioms untag_collision
end AspisE2E.F2Average
