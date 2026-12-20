import F2AverageSource

/-! Extend only the outer tape by private reduction coins. The conditional
run, the full public history and every original event keep their law. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open F2Keyed F2WitnessIdeal WitnessHardnessN1
open PTOP.T1AssemblyPivot (indicator)

variable {I X : Type} {D : I → Type} (Phi : Law I) (L : ∀ i, Law (D i)) (U : Law X)

theorem tagged_expectation (g : (Σ i, D i) → ℚ) :
    expectation (Law.sigmaD Phi L) g =
      expectation Phi (fun i => expectation (L i) (fun d => g ⟨i,d⟩)) := by
  unfold expectation Law.sigmaD sigmaDWeights
  dsimp only
  induction Phi.weights with
  | nil => rfl
  | cons z xs ih =>
    rw [List.flatMap_cons,listExpect_append,ih]
    change _ + _ = z.2 * _ + _
    congr 1
    unfold listExpect
    rw [List.map_map]
    simp only [Function.comp_def,mul_assoc]
    induction (L z.1).weights with
    | nil => simp
    | cons y ys hy => simp only [List.map_cons,List.sum_cons,hy,mul_add]

abbrev Tagged (D : I → Type) (X : Type) := Σ p : (Σ _ : I, X), D p.1

def erase (z : Tagged D X) : Σ i, D i := ⟨z.1.1,z.2⟩

def freshLaw : Law (Tagged D X) :=
  Law.sigmaD (Law.sigmaD Phi (fun _ => U)) (fun p => L p.1)

theorem fresh_expectation (g : (Σ i, D i) → X → ℚ) :
    expectation (freshLaw Phi L U) (fun z => g (erase z) z.1.2) =
      expectation (Law.sigmaD Phi L) (fun a => expectation U (g a)) := by
  unfold freshLaw
  rw [tagged_expectation,tagged_expectation,tagged_expectation]
  apply congrArg (expectation Phi)
  funext i
  exact expectation_comm U (L i) (fun x d => g ⟨i,d⟩ x)

theorem fresh_mass (E : (Σ i, D i) → X → Prop) :
    (freshLaw Phi L U).mass (fun z => E (erase z) z.1.2) =
      expectation (Law.sigmaD Phi L) (fun a => U.mass (E a)) := by
  simp only [mass_expectation]
  exact fresh_expectation Phi L U (fun a x => indicator (E a x))

theorem erase_mass (E : (Σ i, D i) → Prop) :
    (freshLaw Phi L U).mass (fun z => E (erase z)) = (Law.sigmaD Phi L).mass E := by
  rw [mass_expectation, fresh_expectation Phi L U (fun a _ => indicator (E a))]
  simp only [expectation_const,mass_expectation]

theorem erase_support (z : Tagged D X) (hz : z ∈ (freshLaw Phi L U).weights.map Prod.fst) :
    erase z ∈ (Law.sigmaD Phi L).weights.map Prod.fst := by
  obtain ⟨hp,hd⟩ := mem_sigmaD_support (Law.sigmaD Phi (fun _ => U)) (fun p => L p.1) z hz
  obtain ⟨hi,_⟩ := mem_sigmaD_support Phi (fun _ => U) z.1 hp
  obtain ⟨⟨i,a⟩,ha,ei⟩ := List.mem_map.mp hi
  obtain ⟨⟨d,b⟩,hb,ed⟩ := List.mem_map.mp hd
  change i = z.1.1 at ei
  subst i
  change d = z.2 at ed
  subst d
  refine List.mem_map.mpr ⟨(erase z,a*b),?_,rfl⟩
  exact List.mem_flatMap.mpr ⟨(z.1.1,a),ha,List.mem_map.mpr ⟨(z.2,b),hb,rfl⟩⟩

theorem erase_unif_iff {A : Type} (key : (Σ i, D i) → Key) (aux : (Σ i, D i) → A) :
    KeyUniformIndep (freshLaw Phi L U) (fun z => key (erase z)) (fun z => aux (erase z)) ↔
      KeyUniformIndep (Law.sigmaD Phi L) key aux := by
  unfold KeyUniformIndep
  apply forall_congr'
  intro k
  apply forall_congr'
  intro E
  rw [erase_mass Phi L U (fun a => key a = k ∧ E (aux a)),erase_mass Phi L U (fun a => E (aux a))]

theorem erase_rom_iff {A : Type} (key : (Σ i, D i) → Key) (aux : (Σ i, D i) → A) (alg : QAlg A) :
    KDFRandomOracle (freshLaw Phi L U) (fun z => key (erase z)) (fun z => aux (erase z)) alg ↔
      KDFRandomOracle (Law.sigmaD Phi L) key aux alg := by
  unfold KDFRandomOracle
  rw [erase_unif_iff,erase_mass Phi L U (fun a => (alg.toAlg.output (key a) (aux a)).1 = key a)]

#print axioms tagged_expectation
#print axioms fresh_expectation
#print axioms fresh_mass
#print axioms erase_mass
#print axioms erase_support
#print axioms erase_unif_iff
#print axioms erase_rom_iff
end AspisE2E.F2Average
