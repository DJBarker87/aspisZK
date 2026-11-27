import AspisPrivacyCertificate63_69gy
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
/-- Raw squeeze/advance phases preserve absence of a designated coin role.
The ADDED base-kind test is a pure local constructor premise. -/
theorem raw_coin_free69 (kind : Kind35) (phase : Fin 3)
    (free_added : kindCoinRole65 kind = none) :
    kindCoinRole65 (rawPhaseKind36s kind phase) = none := by
  fin_cases phase
  · exact free_added
  · rfl
  · rfl

theorem semantic_coin_free69 (row : Nat) : kindCoinRole65 (semanticKind35 row) = none := by
  unfold semanticKind35
  split_ifs <;> rfl

theorem opening_coin_free69 (row : Nat) : kindCoinRole65 (openingKind35 row) = none := by
  unfold openingKind35
  split_ifs <;> rfl

theorem forest_coin_free69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) :
    kindCoinRole65 (forestPointKind36s p) = none := by
  unfold forestPointKind36s
  split_ifs <;> cases p.source.tree <;> rfl

theorem prefix_coin_free69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : PrefixPoint36s H s store domain) :
    kindCoinRole65 (prefixPointKind36s p) = none := by
  cases p with
  | forest p => exact forest_coin_free69 p
  | start p => rfl
  | row p i bound phase => exact raw_coin_free69 _ phase (semantic_coin_free69 i)

theorem arith_coin_free69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) : kindCoinRole65 (arithPointKind36s p) = none :=
  raw_coin_free69 _ p.phase (semantic_coin_free69 p.z.row)

theorem query_coin_free69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : QueryPoint36s H s store) : kindCoinRole65 (queryPointKind36s p) = none := by
  cases p with
  | root p => rfl
  | pair p i bound advance => cases advance <;> rfl
#print axioms raw_coin_free69
#print axioms semantic_coin_free69
#print axioms opening_coin_free69
#print axioms forest_coin_free69
#print axioms prefix_coin_free69
#print axioms arith_coin_free69
#print axioms query_coin_free69
end PTOP.AspisPrivacyCertificate62
