import ComposeFinal52cP

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PVSim PVSim.Causal
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

/-- Exact canonical field cardinality, without enumerating the field. -/
theorem canonical_field_card {F : Type} [Field F] [Fintype F]
    (base : Subfield F) (words : CanonicalWords18 base) (tower : TowerBasis base) :
    Fintype.card F = 2147483647^4 := by
  calc Fintype.card F = Fintype.card Q4 :=
      (Fintype.card_congr (canonicalRep22 base words tower)).symm
    _ = 2147483647^4 := by
      simp only [Q4, Fintype.card_fun, Fintype.card_fin]

theorem canonical_field_large {F : Type} [Field F] [Fintype F]
    (base : Subfield F) (words : CanonicalWords18 base) (tower : TowerBasis base) :
    8192 < Fintype.card F := by
  rw [canonical_field_card base words tower]
  norm_num

#print axioms canonical_field_card
#print axioms canonical_field_large
end V1Close
