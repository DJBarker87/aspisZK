import AspisPrivacyCertificate63_69iz
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Exact original rail predecessor as a root or original raw phase.
No execution, source domain or inventory is changed. -/
theorem rail_operand_phase69 (H : Hash) (root : Bytes) (absorb : Nat → State → Bytes)
    (row : Nat) (phase : Fin 3) :
    railOperandAddress69 H root absorb row phase =
      if phase.val = 0 then
        match row with
        | 0 => root
        | n+1 => rawPhase36s H (absorb n (railBefore35 H root absorb n)) ⟨2,by omega⟩
      else rawPhase36s H (absorb row (railBefore35 H root absorb row)) ⟨0,by omega⟩ := by
  by_cases phase_added : phase.val = 0
  · cases row <;> simp only [railOperandAddress69,phase_added,ite_true,rawPhase36s,ite_false,decide_true,phaseInput35,Fin.val_mk,show ¬(2 : Nat) = 0 by omega]
  · simp only [railOperandAddress69,phase_added,ite_false,rawPhase36s,ite_true]

/-- Original semantic designated predecessor site. -/
def semanticOperandSite69 (attempt row : Nat) (phase : Fin 3) : Nat × Site33 :=
  (attempt, if phase.val = 0 then
    match row with | 0 => .semanticStart | n+1 => .semantic n 2
    else .semantic row 0)

/-- Original opening designated predecessor site. -/
def openingOperandSite69 (attempt row : Nat) (phase : Fin 3) : Nat × Site33 :=
  (attempt, if phase.val = 0 then
    match row with | 0 => .openingStart | n+1 => .opening (27+n) 2
    else .opening (27+row) 0)

/-- Consumer semantic labels determine the original designated predecessor. -/
theorem semantic_operand_site_pair69 (a b r t : Nat) (p q : Fin 3)
    (site_added : (a,Site33.semantic r p.val) = (b,Site33.semantic t q.val)) :
    semanticOperandSite69 a r p = semanticOperandSite69 b t q := by
  have attempts_added : a = b := congrArg Prod.fst site_added
  have parts_added := Site33.semantic.inj (congrArg Prod.snd site_added)
  have phases_added : p = q := Fin.ext parts_added.2
  rw [attempts_added,parts_added.1,phases_added]

/-- Consumer opening labels determine the original designated predecessor. -/
theorem opening_operand_site_pair69 (a b r t : Nat) (p q : Fin 3)
    (site_added : (a,Site33.opening (27+r) p.val) = (b,Site33.opening (27+t) q.val)) :
    openingOperandSite69 a r p = openingOperandSite69 b t q := by
  have attempts_added : a = b := congrArg Prod.fst site_added
  have parts_added := Site33.opening.inj (congrArg Prod.snd site_added)
  have rows_added : r = t := by omega
  have phases_added : p = q := Fin.ext parts_added.2
  rw [attempts_added,rows_added,phases_added]
#print axioms rail_operand_phase69
#print axioms semantic_operand_site_pair69
#print axioms opening_operand_site_pair69
end PTOP.AspisPrivacyCertificate62
