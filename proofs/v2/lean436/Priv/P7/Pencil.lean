import Priv.P7.Privacy
import P6.Payment

noncomputable section
namespace V2.ZK.Honest.Trial
open Sound Sound.IOP Sound.RO LinearMap
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (e : Fin orderF ≃ F) (node : Line₁ → M)
local notation "d" => model e node
local notation "μ" => uniformOfFintype Pool

/-- Restrict the inverse to the kernel of the observations. Its choice
depends on the residual draw, which omits eta. -/
theorem right (r : Rest) (pass : (Concrete.blocks (pointsOf e node r)).Pass) :
    let O := Concrete.blocks (pointsOf e node r)
    ∃ D : V F 270 →ₗ[F] O.balanced Concrete.balance,
      (∀ u, O.openings Concrete.balance (D u) = 0) ∧
      (maskPart O Concrete.balance).comp D = LinearMap.id := by
  have two : (2 : F) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using Payment.characteristic 2 (by decide) (by decide)
  exact variation _ _ Concrete.terminal two pass (Concrete.spare_zero _) (Concrete.constant_unit _)

attribute [local irreducible] Concrete.blocks pointsOf remaining
theorem pencils (air : Relation M F) (c : Computation d air) (v : ValidTrace air)
    (slope : V M 8250 → ∀ r : Rest, (Concrete.blocks (pointsOf e node r)).balanced
      Concrete.balance →ₗ[F] V F 270)
    (offset : ∀ x (i : Pool), (d i).ready → ¬Helpers.singular μ (helpers e) i →
      c.batch v i x ∈ range (d i).joint.whole ∧ Concrete.balance (c.batch v i x) = 0)
    (affine : ∀ x (i : Pool), (d i).ready → ¬Helpers.singular μ (helpers e) i →
      c.linear v i x = maskPart (Concrete.blocks (pointsOf e node (remaining i))) Concrete.balance +
        value e 21 i.2 • slope x (remaining i)) :
    ∃ L : V M 8250 → Rest → Module.End F (V F 270),
      ∀ x (i : Pool), (d i).ready → ¬Helpers.singular μ (helpers e) i →
      Directions d air c v i x (value e 21 i.2) (L x (remaining i)) := by
  refine ⟨fun x r => if h : (Concrete.blocks (pointsOf e node r)).Pass then
    (slope x r).comp (right e node r h).choose else 0,?_⟩
  intro x i ready ok
  have pass : (Concrete.blocks (pointsOf e node (remaining i))).Pass := ready.2.2.2
  obtain ⟨clear,unit⟩ := (right e node (remaining i) pass).choose_spec
  obtain ⟨rep,bal⟩ := offset x i ready ok
  refine ⟨rep,bal,(right e node (remaining i) pass).choose,clear,?_⟩
  rw [affine x i ready ok]
  dsimp only
  erw [LinearMap.add_comp,LinearMap.smul_comp,add_comm]
  erw [dif_pos pass,unit]
  rfl

#print axioms right
#print axioms pencils
end V2.ZK.Honest.Trial
