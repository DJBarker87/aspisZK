import AspisPrivacyCertificate63g13
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


section Native
variable {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target) pub)

attribute [local irreducible] PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
include precheck_added reached_added stage_added

/-- Native scanner phase. ADDED segment premises identify the concrete query receipt. -/
theorem native_query_phase63 (b : Block5) (qr : QueryReceipt5)
    (start_added : stage_added.op.start.length = 1) (first_added : stage_added.op.first.length = 3)
    (salts_added : stage_added.op.saltReads.length = 2*2^18)
    (tree_added : (sreads s.publicInput stage_added.op.tree).length = PModel.offset 18 19)
    (second_added : stage_added.op.second = some b) (query_added : stage_added.op.queries = some qr)
    (n : Nat) (bound_added : n < 17) (length_added : qr.reads.length = 17) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∃ e : Bytes × State, qr.reads[n]? = some e ∧ e.2 = g.answer10 (95+n) ∧
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g
  have bound : n < qr.reads.length := by omega
  obtain ⟨⟨a,v⟩,hit⟩ : ∃ e, qr.reads[n]? = some e := ⟨qr.reads[n], List.getElem?_eq_getElem bound⟩
  have slot := opening_query_slotX H s k target pub stage_added b qr start_added first_added salts_added tree_added second_added query_added n bound
  rw [hit] at slot
  refine ⟨(a,v),hit,?_,native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .opening (Or.inr (Or.inr rfl)) _ _ slot⟩
  rw [query_answer_coordinateX pub _ n bound_added]
  exact (native_slot_value63 H s store precheck_added k target reached_added .opening (Or.inr (Or.inr rfl)) _ _ slot).symm

end Native
#print axioms native_query_phase63
end PTOP.AspisPrivacyCertificate62
end
