import AspisPrivacyCertificate63_68by

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- These pure constructor cores expose the shared-statement label without
requiring equal addresses between runs. The ADDED antecedents are local
kind equalities. -/
theorem prelude_statement_kind68 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : PreludePoint36s H s store) (kind_added : preludePointKind36s p = .statement) :
    (preludePointSite36s p).2 = .statement := by
  cases p <;> simp_all [preludePointKind36s,preludePointSite36s]

theorem forest_not_statement68 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) : forestPointKind36s p ≠ .statement := by
  unfold forestPointKind36s
  split_ifs <;> cases p.source.tree <;> decide

theorem raw_not_statement68 (k : Kind35) (phase : Fin 3)
    (kind_added : k ≠ .statement) : rawPhaseKind36s k phase ≠ .statement := by
  unfold rawPhaseKind36s
  split_ifs <;> simp_all

theorem semantic_not_statement68 (r : Nat) : semanticKind35 r ≠ .statement := by
  unfold semanticKind35
  split_ifs <;> decide

theorem opening_not_statement68 (r : Nat) : openingKind35 r ≠ .statement := by
  unfold openingKind35
  split_ifs <;> decide

theorem prefix_not_statement68 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : PrefixPoint36s H s store domain) : prefixPointKind36s p ≠ .statement := by
  cases p with
  | forest p => exact forest_not_statement68 p
  | start p => change Kind35.semanticStart ≠ .statement; decide
  | row p i bound phase => exact raw_not_statement68 _ phase (semantic_not_statement68 i)

theorem arith_not_statement68 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : ArithPoint36s H s store) : arithPointKind36s p ≠ .statement :=
  raw_not_statement68 _ p.phase (semantic_not_statement68 p.z.row)

theorem query_not_statement68 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : QueryPoint36s H s store) : queryPointKind36s p ≠ .statement := by
  cases p with
  | root p => change Kind35.open31 ≠ .statement; decide
  | pair p j bound advance =>
    cases advance <;> change (if _ then Kind35.advance else Kind35.squeeze) ≠ .statement <;> decide

theorem opening_statement_kind68 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : OpeningSlotPoint36s H s store domain)
    (kind_added : openingSlotKind36s p = .statement) : (openingSlotSite36s p).2 = .statement := by
  cases p with
  | start p => cases kind_added
  | salt p => exact prelude_statement_kind68 p kind_added
  | tree p => exact False.elim (forest_not_statement68 p kind_added)
  | tail p =>
    cases p with
    | row p => exact False.elim (raw_not_statement68 _ p.phase (opening_not_statement68 (27+p.row)) kind_added)
    | rho p => exact False.elim (raw_not_statement68 .open32 p.phase (by decide) kind_added)
    | query p => exact False.elim (query_not_statement68 p kind_added)

#print axioms prelude_statement_kind68
#print axioms forest_not_statement68
#print axioms raw_not_statement68
#print axioms semantic_not_statement68
#print axioms opening_not_statement68
#print axioms prefix_not_statement68
#print axioms arith_not_statement68
#print axioms query_not_statement68
#print axioms opening_statement_kind68
end PTOP.AspisPrivacyCertificate62
