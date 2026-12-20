import Priv.P11.Rank
import P7.Points

noncomputable section
namespace V2.ZK.StrictRank
open PMF LinearMap Module Honest Sound Sound.RO
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (e : Fin orderF ≃ F) (node : Line₁ → M)
local notation "d" => Trial.model e node
local notation "μ" => uniformOfFintype Trial.Pool

def basis (i : Trial.Pool) : Prop := ¬Helpers.singular μ (Trial.helpers e) i

theorem determinantTest (i : Trial.Pool) :
    basis e i ↔ value e 15 i.2 * value e 18 i.2 ≠ value e 16 i.2 * value e 17 i.2 := by
  rfl

def check (i : Trial.Pool) : Reason ⊕ Option Trial.Pool :=
  let t := d i
  if t.circle = none then .inl .circle
  else if t.scan = none then .inr none
  else if basis e i ∧ four t.joint then
    if finrank M (range t.pub.trace) = finrank M (range t.full) then .inr (some i)
    else .inl .trace
  else .inl .joint

attribute [local irreducible] Concrete.blocks Trial.pointsOf basis four

theorem publishes (i j : Trial.Pool) :
    check e node i = .inr (some j) ↔
      (d i).ready ∧ basis e i ∧ four (d i).joint ∧ i = j := by
  have old (h : four (d i).joint) : (d i).joint.Pass :=
    joint _ h (Concrete.joint_strict (Trial.pointsOf e node (Trial.remaining i)))
  simp only [check,Tape.ready]
  split_ifs <;> simp <;> tauto

#print axioms determinantTest
#print axioms check
#print axioms publishes
end V2.ZK.StrictRank
