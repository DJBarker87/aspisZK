import AspisPrivacyCertificate63_69ih
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every original opening-tail constructor has a coin-free kind. -/
theorem opening_tail_coin_free69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : OpeningTailPoint36s H s store domain) :
    kindCoinRole65 (openingTailKind36s p) = none := by
  cases p with
  | row p => exact raw_coin_free69 _ p.phase (opening_coin_free69 (27+p.row))
  | rho p => exact raw_coin_free69 .open32 p.phase rfl
  | query p => exact query_coin_free69 p
#print axioms opening_tail_coin_free69
end PTOP.AspisPrivacyCertificate62
