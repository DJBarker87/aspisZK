import P4.Composition
import P4.Minors

open scoped Classical
noncomputable section
namespace V2.ZK.Hybrid
open PMF Honest V2.Sound.IOP

variable {M F A E V₀ P State View : Type} {U n a q : ℕ} [NeZero U]

variable [Fintype V₀] (s : V₀ → Session U n a q P State View)

variable [Field M] [Field F] [Fintype M] [Fintype F] [Fintype A]
  {m : Finset F} (draw : A → Honest.Tape M F m) (air : Relation M F)
  (c : Computation draw air)
  (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F V₀) (error : List Reason → Bool → PMF V₀)

/-- A single draw with the three full minors suffices for liveness.
No minor hypothesis is imposed on the other published draws. -/
theorem from_minors {G : Type} [Field G] [Algebra F G] [FiniteDimensional F G] {f Q : ℕ} [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (hn : n ≤ internal) (budget : a + q ≤ Q+1)
    (decode : Fin f ≃ F)
    (i : A) (hi : i ∈ p.support) (r : Minors (draw i) G)
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x i, (draw i).ready → ¬fail i →
      Directions draw air c v i x (eta i) (L v x (other i)))
    (finish : ValidTrace air → List (Option F) → PMF V₀)
    (uniform : ∀ v, rows ((uniformOfFintype F).map some) (finish v) (8*3072) [] =
      retry p (Honest.guard draw) (actual (publicData draw) (data draw air c v) encode error) 8 [])
    (v : ValidTrace air) (test : View → PMF Bool) :
    Honest.guard draw i = .inr (some i) ∧
    let real := (rows (twice decode U) (finish v) (8*3072) []).bind
      (fun z => experiment (full (s z)))
    let sim := (retry p (Honest.guard draw) (simulated (publicData draw) encode error) 8 []).bind
      (fun z => experiment (programmed (s z)))
    |yes (real.bind test) - yes (sim.bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  have ready := ready_of_minors (draw i) r
  exact ⟨(publishes draw i i).mpr ⟨ready,rfl⟩,
    joint s draw air c p other eta fail encode error hu hf hq hn budget decode
      ⟨i,hi,ready⟩ basis fresh L dirs finish uniform v test⟩

#print axioms from_minors
end V2.ZK.Hybrid
