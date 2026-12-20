import F2KeyedWitness

/-! Support-restricted outer law and mass / key-uniformity / KDF-ROM transport. -/

set_option autoImplicit false

noncomputable section
namespace AspisE2E.F2Morning.Probe

open Classical HonestCall
open AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery AspisE2E.WitnessHardnessN1 AspisE2E.F2Keyed

private theorem list_attach_map {α β : Type} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (f a :: ·) ih

private def restrictWeights {I : Type} (Phi : Law I) :
    List ({ i : I // i ∈ Phi.weights.map Prod.fst } × ℚ) :=
  Phi.weights.attach.map fun ⟨x, hx⟩ => (⟨x.1, List.mem_map.mpr ⟨x, hx, rfl⟩⟩, x.2)

private theorem restrictWeights_map_snd {I : Type} (Phi : Law I) :
    (restrictWeights Phi).map Prod.snd = Phi.weights.map Prod.snd := by
  unfold restrictWeights
  rw [List.map_map]
  exact list_attach_map Phi.weights Prod.snd

def restrictLaw {I : Type} (Phi : Law I) : Law { i : I // i ∈ Phi.weights.map Prod.fst } where
  weights := restrictWeights Phi
  nonnegative := by
    intro z hz
    unfold restrictWeights at hz
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hz
    exact Phi.nonnegative x hx
  normalized := by
    rw [restrictWeights_map_snd]
    exact Phi.normalized

theorem restrictLaw_mass {I : Type} (Phi : Law I) (P : I → Prop) :
    (restrictLaw Phi).mass (fun x => P x.1) = Phi.mass P := by
  unfold Law.mass restrictLaw restrictWeights
  dsimp only
  rw [List.map_map]
  exact congrArg List.sum (list_attach_map Phi.weights (fun x => if P x.1 then x.2 else 0))

theorem restrictLaw_sigmaD_mass {I : Type} {D : I → Type} (Phi : Law I) (L : ∀ i, Law (D i))
    (P : (Σ i, D i) → Prop) :
    (Law.sigmaD (restrictLaw Phi) (fun x => L x.1)).mass (fun z => P ⟨z.1.1, z.2⟩) =
      (Law.sigmaD Phi L).mass P := by
  unfold Law.mass Law.sigmaD sigmaDWeights restrictLaw restrictWeights
  dsimp only
  have hflat : ∀ (ws : List (I × ℚ)) (hws : ∀ x ∈ ws, x.1 ∈ Phi.weights.map Prod.fst),
      ((ws.attach.map fun ⟨x, hx⟩ => ((⟨x.1, hws x hx⟩ : { i : I // i ∈ Phi.weights.map Prod.fst }), x.2)).flatMap fun a =>
        (L a.1.1).weights.map fun b =>
          ((⟨a.1, b.1⟩ : Σ x : { i : I // i ∈ Phi.weights.map Prod.fst }, D x.1), a.2 * b.2)).map
            (fun x => if P ⟨x.1.1.1, x.1.2⟩ then x.2 else 0) =
      (ws.flatMap fun a =>
        (L a.1).weights.map fun b => ((⟨a.1, b.1⟩ : Σ i, D i), a.2 * b.2)).map
          (fun x => if P x.1 then x.2 else 0) := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons w ws ih =>
      intro hws
      simp only [List.attach_cons, List.map_cons, List.flatMap_cons, List.map_append]
      congr 1
      · simp only [List.map_map]; rfl
      · rw [List.map_map]
        exact ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
  exact congrArg List.sum (hflat Phi.weights (fun x hx => List.mem_map_of_mem hx))

theorem restrictLaw_keyUniformIndep {I Aux : Type} (Phi : Law I) (key : I → Key) (aux : I → Aux)
    (h : KeyUniformIndep Phi key aux) :
    KeyUniformIndep (restrictLaw Phi) (fun x => key x.1) (fun x => aux x.1) := by
  intro k E
  rw [restrictLaw_mass Phi (fun i => key i = k ∧ E (aux i)),
    restrictLaw_mass Phi (fun i => E (aux i))]
  exact h k E

theorem restrictLaw_kdfRandomOracle {I Common Aux : Type} (Phi : Law I) (common : Law Common)
    (key : I → Key) (aux : I → Aux) (A : QAlg (Aux × Common))
    (h : KDFRandomOracle (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1) (fun z => (aux z.1, z.2)) A) :
    KDFRandomOracle (Law.sigmaD (restrictLaw Phi) (fun _ => common))
      (fun z => key z.1.1) (fun z => (aux z.1.1, z.2)) A := by
  intro hU ε hε
  have hU' : KeyUniformIndep (Law.sigmaD Phi (fun _ => common))
      (fun z => key z.1) (fun z => (aux z.1, z.2)) := by
    intro k E
    have h1 := restrictLaw_sigmaD_mass Phi (fun _ => common)
      (fun z => key z.1 = k ∧ E (aux z.1, z.2))
    have h2 := restrictLaw_sigmaD_mass Phi (fun _ => common)
      (fun z => E (aux z.1, z.2))
    rw [← h1, ← h2]
    exact hU k E
  have hm := restrictLaw_sigmaD_mass Phi (fun _ => common)
    (fun z => (A.toAlg.output (key z.1) (aux z.1, z.2)).1 = key z.1)
  rw [hm]
  exact h hU' ε hε

#print axioms restrictLaw
#print axioms restrictLaw_mass
#print axioms restrictLaw_sigmaD_mass
#print axioms restrictLaw_keyUniformIndep
#print axioms restrictLaw_kdfRandomOracle
end AspisE2E.F2Morning.Probe
