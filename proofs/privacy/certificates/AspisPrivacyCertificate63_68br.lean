import AspisPrivacyCertificate63_68bo

noncomputable section
open Classical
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

open AspisV8R19.OracleProgramOps

open PTOP.ComposeArithmetic24P

/-- The operational scanner input used in the trace layout is exactly the
original closed opening receipt. The folded tree is rewritten by its compiled
evaluation theorem, never normalized. -/
theorem opening_query_receipt68 {C : Type} (H : Hash) (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (st : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2^18)) :
    queryAnswers5 H (openingQuery35 H a m x 2 st attempt ctx seed w word).1
      (openingQuery35 H a m x 2 st attempt ctx seed w word).2 =
      queryReceipt24 a m x H st attempt ctx seed w word := by
  simp only [openingQuery35,foldedQuery35,afterTreeQuery35,foldedTreeCode6_eval,foldedInput35,saltsCode_eval]
  rfl

#print axioms opening_query_receipt68
end PTOP.AspisPrivacyCertificate62
