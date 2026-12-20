import F2AverageReserve

/-! Leave the original collision experiment intact. Only witness wins
missed by both old events on a scarce first trigger incur a residual. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw
open WitnessHardnessN1
open UtxoConservation (epsP2Coll)
open PTOP.T1AssemblyPivot (indicator)

variable {I : Type} {D : I → Type} {d m : Nat} {Phi : Law (Record I)}
  (L : ∀ i, Law (D i)) (W G F : (Σ i, D i) → Prop)

def missed (b : Nat) (a : Σ i : Record I, D i.1) :=
  long a ∧ scarce b (tupleOf a.1) ∧ W (untag a) ∧ ¬ G (untag a) ∧ ¬ F (untag a)

theorem residual_charge (g : Generated (d*512) m Phi)
    (step : ∀ a ∈ (privateDraw Phi L).weights.map Prod.fst, ¬ long a →
      W (untag a) → G (untag a) ∨ F (untag a)) :
    (originalDraw Phi L).mass W ≤ (originalDraw Phi L).mass G +
      (originalDraw Phi L).mass F + m * (16/17:ℚ)^512 +
      (privateDraw Phi L).mass (missed W G F d) := by
  let B := privateDraw Phi L
  let X := fun a : Σ i : Record I, D i.1 => G (untag a) ∨ F (untag a)
  let Y := fun a : Σ i : Record I, D i.1 => regular d a.1
  have hy : B.mass Y ≤ m * (16/17:ℚ)^512 := by
    rw [mass_expectation,tagged_expectation]
    simp only [Y,expectation_const]
    rw [← mass_expectation]
    exact regular_mass g
  have hx : B.mass X ≤ (originalDraw Phi L).mass G + (originalDraw Phi L).mass F := by
    rw [← untag_mass Phi L G,← untag_mass Phi L F]
    exact AspisRR.RealComposition.mass_or_le B _ _
  rw [← untag_mass Phi L W]
  apply le_trans _ ((AspisRR.RealComposition.mass_or_le B (fun a => X a ∨ Y a)
    (missed W G F d)).trans (add_le_add
      ((AspisRR.RealComposition.mass_or_le B X Y).trans (add_le_add hx hy)) le_rfl))
  apply AspisRR.RealDelivered.mass_mono_support
  intro a ha hw
  by_cases hx : X a
  · exact Or.inl (Or.inl hx)
  have hz : long a := Classical.byContradiction fun h => hx (step a ha h hw)
  by_cases hs : scarce d (tupleOf a.1)
  · exact Or.inr ⟨hz,hs,hw,fun e => hx (Or.inl e),fun e => hx (Or.inr e)⟩
  exact Or.inl (Or.inr ⟨hz,hs⟩)

private theorem price (a b c z : ℚ) (h : a + 8/3*b + 1/2^219 ≤ z)
    (r : c ≤ 5/3*b) : a+b+c ≤ z := by linarith only [h,r]

theorem residual_budget (N QP e NH NU : Nat) (heq : N = QP + 8000*e + NH)
    (hp : QP ≤ 2^112) (he : e ≤ 2^20) (hb : NH ≤ 2^112) (hu : NU ≤ 2^32)
    (hn : 3*2^110 ≤ N) (hm : m ≤ 2^21) :
    epsB4 NU N + epsP2Coll N + m * (16/17:ℚ)^512 ≤
      (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  have ht : epsB4 NU N + 8/3 * epsP2Coll N + 1/2^219 ≤
      (((N : ℚ)+1)/2^115 + 3*(N : ℚ)/2^34)/2^100 :=
    component_budget N QP e NH NU heq hp he hb hu
  exact price _ _ _ _ ht (reserve N m hn hm)

#print axioms residual_charge
#print axioms residual_budget
end AspisE2E.F2Average
