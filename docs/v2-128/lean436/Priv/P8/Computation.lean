import Priv.P8.Batch
import P8.MaskResponse

noncomputable section
namespace V2.ZK.Honest.Trial
open Sound Sound.IOP Sound.IOP.Payment Sound.RO LinearMap
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

/-- Inputs held fixed when varying the inactive helper entries and the mask. -/
structure Fixed where
  batch : V G 1024
  active : V F 414
  t : Trace F
  z : Challenges F
  theta : F
  y : Point
  mu : F

variable (p : Concrete.Points) (s : Statement) (a : Fixed)

def padding (x : Point) (b : Fin 2) : (Concrete.blocks p).balanced Concrete.balance →ₗ[F] F :=
  (∑ j : Fin 817, Concrete.weights (pts x) 0 (Concrete.column Concrete.inactive j) •
    ((LinearMap.proj (⟨817*b.val+j.val,by omega⟩ : Fin 2378) : V F 2378 →ₗ[F] F).comp
      ((LinearMap.fst F (V F 2378) (V F 280)).comp ((Concrete.blocks p).balanced Concrete.balance).subtype)))

def variationAt : (Concrete.blocks p).balanced Concrete.balance →ₗ[F] (Point → F × F) :=
  LinearMap.pi fun x : Point => (padding p x 0).prod (padding p x 1)

def slope : (Concrete.blocks p).balanced Concrete.balance →ₗ[F] V F 270 :=
  (response p.x s a.z a.theta a.y a.mu (openedAt a.t)).comp (variationAt p)

def vary (u : (Concrete.blocks p).balanced Concrete.balance) (x : Point) : Opening := fun i j =>
  openedAt a.t x i j +
    if i = 0 ∧ j = 27 then (variationAt p u x).1
    else if i = 0 ∧ j = 28 then (variationAt p u x).2
    else if i = 3 ∧ j = 29 then maskFunction u.val.2 x else 0

def message (η : F) (u : (Concrete.blocks p).balanced Concrete.balance) :=
  coefficients p.x (fun x => terminalAt s a.z a.theta a.y a.mu η x (vary p a u x))

def fixedPart (η : F) := coefficients p.x (summand s a.t a.z a.theta a.y a.mu η)

theorem messageLaw (η : F) (u : (Concrete.blocks p).balanced Concrete.balance) :
    message p s a η u =
      (maskPart (Concrete.blocks p) Concrete.balance + η • slope p s a) u + fixedPart p s a η := by
  have h (x : Point) : fixedBase (openedAt a.t x) (vary p a u x) := by
    intro i j
    have ne (k : Col) (hk : 27 ≤ k.val) : baseCol j ≠ k :=
      fun he => (show j.val ≠ k.val by omega) (congrArg Fin.val he)
    simp only [vary,ne 27 (by decide),ne 28 (by decide),ne 29 (by decide),and_false,if_false,add_zero]
  have d : (fun x => diff (openedAt a.t x) (vary p a u x)) = variationAt p u := by
    funext x
    simp [diff,vary,show (28 : Col) ≠ 27 by decide]
  have m : (fun x => vary p a u x 3 29 - openedAt a.t x 3 29) = maskFunction u.val.2 := by
    funext x
    simp [vary,show (3 : Fin 4) ≠ 0 by decide]
  rw [message,affineCoefficients _ _ _ _ _ _ _ _ h,m,maskResponse,d,
    LinearMap.add_apply,LinearMap.smul_apply,add_assoc,add_comm]
  rfl

variable (e : Fin orderF ≃ F) (node : Line₁ → M) (D : Geometry M F G)
local notation "d" => model e node
local notation "air" => relation s D
local notation "μ" => uniformOfFintype Pool

abbrev Family := ValidTrace (relation s D) → V M 8250 → Rest → Fixed
variable (f : Family s D)

def payment : Computation (model e node) (relation s D) where
  batch v i x := let a := f v x (remaining i)
    Concrete.displacement (pointsOf e node (remaining i)) a.batch a.active
  linear v i x := let r := remaining i
    maskPart (Concrete.blocks (pointsOf e node r)) Concrete.balance +
      value e 21 i.2 • slope (pointsOf e node r) s (f v x r)
  constant v i x := let r := remaining i
    fixedPart (pointsOf e node r) s (f v x r) (value e 21 i.2)

attribute [local irreducible] Concrete.blocks pointsOf remaining
theorem paymentDirections (v : ValidTrace (relation s D)) :
    ∃ L : V M 8250 → Rest → Module.End F (V F 270),
      ∀ x (i : Pool), (d i).ready → ¬Helpers.singular μ (helpers e) i →
      Directions d air (payment s e node D f) v i x (value e 21 i.2) (L x (remaining i)) := by
  apply pencils e node air _ v (fun x r => slope (pointsOf e node r) s (f v x r))
  · intro x i _ ok
    exact Concrete.offsetLaw _ (Concrete.helperPairOnto e node i ok) _ _
  · intros; rfl

#print axioms messageLaw
#print axioms paymentDirections
end V2.ZK.Honest.Trial
