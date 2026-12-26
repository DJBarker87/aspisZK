import Gap9
import Visits10

noncomputable section
namespace V2.Coupling.R3.Balanced
open Sound Sound.IOP Sound.RO ZK3 ZK3.Honest ZK3.Campaign.Seeded.Online Wire Wire.Joint
open Lower7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable (e : Fin orderF ≃ F)
local notation "node" => Trial.Domain.node

def test (i : Trial.Pool) : Reason ⊕ Option Trial.Pool :=
  let p := Trial.pointsOf e node (Trial.remaining i)
  if circles e i.1.1 = none then .inl .circle
  else if chooseSet i.1.2 = none then .inr none
  else if StrictRank.basis e i ∧ StrictRank.four (Concrete.blocks p) then
    if passes p then .inr (some i) else .inl .trace
  else .inl .joint

attribute [local irreducible] Trial.pointsOf Concrete.blocks passes StrictRank.four StrictRank.basis
theorem win (i j : Trial.Pool) :
    test e i = .inr (some j) ↔
      circles e i.1.1 ≠ none ∧ chooseSet i.1.2 ≠ none ∧ StrictRank.basis e i ∧
      StrictRank.four (Trial.model e node i).joint ∧
      passes (Trial.pointsOf e node (Trial.remaining i)) ∧ i = j := by
  unfold test
  dsimp only [Trial.model, Concrete.attempt]
  split_ifs <;> simp <;> tauto

theorem normalTrace (D : Geometry M F G) (a : PublicPayment) (u : InputPair)
    (h : R3.Witness.admissible D a u) :
    normal (Attempted.toCoeffTrace (R3.Witness.construct D e a u h).2.1).val :=
  R3.Witness.normalised _

#print axioms win
#print axioms normalTrace
end V2.Coupling.R3.Balanced
