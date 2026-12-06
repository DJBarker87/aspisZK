import AspisAbsField
import R1LiteralTranscript

/-! Checked abstraction through the actual pinned Public.public_bytes.
This does not replace the bytes with a model re-encoding or truncate a suffix.
The separate model-parser compatibility obligation is reported in
AspisSemanticPublicFinding. -/
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
abbrev EmittedPublic := aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public
abbrev ModelPublic := AspisR1.LiteralTranscript.Public

/-- Selected one-transaction R1 path opens with variant S2 (tag 2), independent
of whether its statement is a transfer or a withdrawal. -/
def publicOfBytes (bs : Bytes) : Option ModelPublic :=
  if h : 79 + bs.length ≤ AspisR1.SelectedTranscriptParams.L then
    some { pubBytes := bs, initFits := h, tag := 2 }
  else none

/-- Preserve outer abort/divergence; inner serializer error and model frame
length overflow have no abstraction. Successful values retain every byte. -/
def absPublic (p : EmittedPublic) : Result (Option ModelPublic) := do
  let r ← aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes p
  match r with
  | .Err _ => Result.ok none
  | .Ok out => Result.ok (publicOfBytes (out.val.map fun b =>
      (⟨b.val, by have := U8.le_max b; change b.val ≤ 255 at this; omega⟩ : AspisV8R19.DuplexFrames.Byte)))

/-- Compose the same abstraction with the statement's emitted projection. -/
def absStatement
    (s : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1) :
    Result (Option ModelPublic) := do
  let p ← aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public s
  absPublic p

/-- The emitted statement projection is preserved literally in both variants;
no validity precondition is required for this small projection step. -/
theorem absStatement_transfer
    (c : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) :
    absStatement (.PrivateTransfer c p) = absPublic (.Transfer p c.lane_transition) := by
  simp [absStatement,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public]

theorem absStatement_withdrawal
    (c : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) :
    absStatement (.Withdrawal c p) = absPublic (.Withdrawal p c.lane_transition) := by
  simp [absStatement,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public]

/-- Complete frame-domain split; no serializer correctness fact is assumed. -/
theorem publicOfBytes_domain (bs : Bytes) :
    (∃ p, publicOfBytes bs = some p) ↔
      79 + bs.length ≤ AspisR1.SelectedTranscriptParams.L := by
  unfold publicOfBytes
  split <;> simp_all

theorem publicOfBytes_values (bs : Bytes) :
    ∀ p, publicOfBytes bs = some p → p.pubBytes = bs ∧ p.tag = 2 := by
  intro p hp
  unfold publicOfBytes at hp
  split at hp
  · cases hp
    exact ⟨rfl, rfl⟩
  · contradiction

/-- The bounded frame carrier itself is nonempty. This deliberately does not
claim successful serialization of a validated emitted statement, or success
of SemanticPublicWire.parsePublic on the byte string. -/
theorem publicOfBytes_satisfiable : ∃ p, publicOfBytes [] = some p := by
  apply (publicOfBytes_domain []).mpr
  decide

#print axioms absPublic
#print axioms absStatement
#print axioms absStatement_transfer
#print axioms absStatement_withdrawal

#print axioms publicOfBytes_domain
#print axioms publicOfBytes_values
#print axioms publicOfBytes_satisfiable
end AspisRefine.Semantic
