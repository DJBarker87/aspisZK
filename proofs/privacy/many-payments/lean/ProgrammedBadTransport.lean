import HonestCallProgrammedPublicComposition

/-! Finite-law identical-until-bad transport. Bad events are parameters so
this applies to the refined predicates without reverting to old public reuse.
Pointwise off-bad equalities must be proved by the concrete embedding. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace HonestCall.RevPublic
open HonestCall
variable {T Z : Type}

theorem mass_le_add_bad (L : Law T) (e f bad : T → Prop)
    (off : ∀ x, ¬ bad x → (e x ↔ f x)) : L.mass e ≤ L.mass f + L.mass bad := by
  have aux : ∀ l : List (T × ℚ), (∀ z ∈ l, 0 ≤ z.2) →
      (l.map (fun z => if e z.1 then z.2 else 0)).sum ≤
      (l.map (fun z => if f z.1 then z.2 else 0)).sum +
      (l.map (fun z => if bad z.1 then z.2 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons z zs ih =>
      intro hn
      have hz := hn z List.mem_cons_self
      have ht := ih (fun w hw => hn w (List.mem_cons_of_mem _ hw))
      have hp : (if e z.1 then z.2 else 0) ≤ (if f z.1 then z.2 else 0) +
          (if bad z.1 then z.2 else 0) := by
        by_cases hb : bad z.1
        · by_cases he : e z.1 <;> by_cases hf : f z.1 <;> simp [hb,he,hf] <;> linarith
        · rw [if_neg hb, off z.1 hb]; simp
      simp only [List.map_cons, List.sum_cons]
      linarith
  exact aux L.weights L.nonnegative

theorem identical_until_bad (L : Law T) (f g : T → Z) (bad : T → Prop)
    (off : ∀ x, ¬ bad x → f x = g x) (test : Z → Prop) :
    distributionDistance (L.mass (fun x => test (f x)))
      (L.mass (fun x => test (g x))) ≤ L.mass bad := by
  have eq : ∀ x, ¬ bad x → (test (f x) ↔ test (g x)) := by
    intro x hx; rw [off x hx]
  have a := mass_le_add_bad L _ _ bad eq
  have b := mass_le_add_bad L _ _ bad (fun x hx => (eq x hx).symm)
  apply max_le <;> linarith

/-- Transport a selected-call bound through two full-observation embeddings.
There is no conditioning on survivors and no marginal-only observation law. -/
theorem transport_two_sides (L : Law T) (real sim foldedReal foldedSim : T → Z)
    (badReal badSim : T → Prop) (test : Z → Prop) (eps : ℚ)
    (realOff : ∀ x, ¬ badReal x → real x = foldedReal x)
    (simOff : ∀ x, ¬ badSim x → sim x = foldedSim x)
    (one : distributionDistance (L.mass (fun x => test (foldedReal x)))
      (L.mass (fun x => test (foldedSim x))) ≤ eps) :
    distributionDistance (L.mass (fun x => test (real x))) (L.mass (fun x => test (sim x))) ≤
      eps + L.mass badReal + L.mass badSim := by
  have hr := identical_until_bad L real foldedReal badReal realOff test
  have hs := identical_until_bad L foldedSim sim badSim (fun x hx => (simOff x hx).symm) test
  have h1 := distance_triangle (L.mass (fun x => test (real x)))
    (L.mass (fun x => test (foldedReal x))) (L.mass (fun x => test (sim x)))
  have h2 := distance_triangle (L.mass (fun x => test (foldedReal x)))
    (L.mass (fun x => test (foldedSim x))) (L.mass (fun x => test (sim x)))
  linarith

end HonestCall.RevPublic
end
#print axioms HonestCall.RevPublic.mass_le_add_bad
#print axioms HonestCall.RevPublic.identical_until_bad
#print axioms HonestCall.RevPublic.transport_two_sides
