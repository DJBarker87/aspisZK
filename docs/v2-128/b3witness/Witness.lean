import front.Assemble
import d1inst.Audit

noncomputable section
namespace V2Model.B3Witness
open V2Model.D1Route.Concrete V2Model.D1Inst V2Model.Bridge
open V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Concrete withdrawal witness equality: `extractEntry` reads `readRows`
directly from the validated frozen withdrawal trace without choice. -/
theorem withdrawal_readRows :
    validRows W.offer (trace false) ∧
    (extractEntry W.offer (trace false)).wit = readRows W.offer (trace false) ∧
    (extractEntry W.offer (trace false)).pub.kind = .withdrawal := by
  have ok : validRows W.offer (trace false) := ⟨W.structural.2.2.2.1, air false⟩
  refine ⟨ok, chosen W.offer (trace false) ok, ?_⟩
  unfold validRows at ok
  rw [extractEntry, dite_eq_left ok]
  rfl

/-- Concrete transfer witness equality: `extractEntry` reads `readRows`
directly from the validated frozen transfer trace without choice. -/
theorem transfer_readRows :
    validRows T.offer (trace true) ∧
    (extractEntry T.offer (trace true)).wit = readRows T.offer (trace true) ∧
    (extractEntry T.offer (trace true)).pub.kind = .privateTransfer := by
  have ok : validRows T.offer (trace true) := ⟨T.structural.2.2.2.1, air true⟩
  refine ⟨ok, chosen T.offer (trace true) ok, ?_⟩
  unfold validRows at ok
  rw [extractEntry, dite_eq_left ok]
  rfl

#print axioms withdrawal_readRows
#print axioms transfer_readRows
end V2Model.B3Witness
