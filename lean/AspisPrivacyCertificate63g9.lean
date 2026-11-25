import AspisPrivacyCertificate63g8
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

/-- Native arithmetic row reconstruction; ADDED `seen_added` and `payload_added` are literal source row and published payload equalities. -/
theorem native_arithmetic_reads63 (j : Nat) (row_added : j < 12) (z : Row4)
    (seen_added : (stage_added.sc.rows ++ stage_added.circ.rows)[j]? = some z)
    (payload_added : semanticPayload10 ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩ (15+j) = (z.tag,z.payload)) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    (semanticRow10 g (15+j)).reads s.publicInput = z.reads s.publicInput := by
  intro g
  have row := row_chain_row35 s.publicInput H 15 stage_added.sem.state _ (stage_arithmetic_chainX H s k target pub stage_added) j z seen_added
  have before := native_arithmetic_before63 H s store precheck_added k target reached_added pub stage_added j row_added z seen_added
  have vals : ∀ phase : Fin 3, (rowSlotRead36s s.publicInput z phase).2 = g.answer10 (46+3*j+phase.val) := by
    intro phase
    exact (native_arithmetic_phase63 H s store precheck_added k target reached_added pub stage_added j row_added z seen_added phase).1.symm
  have v0 := vals ⟨0,by omega⟩
  have v1 := vals ⟨1,by omega⟩
  have v2 := vals ⟨2,by omega⟩
  change z.absorbed = g.answer10 (46+3*j+0) at v0
  change z.squeezed = g.answer10 (46+3*j+1) at v1
  change z.advanced = g.answer10 (46+3*j+2) at v2
  change semanticPayload10 g (15+j) = (z.tag,z.payload) at payload_added
  change g.answer10 (45+3*j) = z.before at before
  have e0 : 3*(15+j) = 45+3*j := by omega
  have e1 : 1+3*(15+j) = 46+3*j+0 := by omega
  have e2 : 2+3*(15+j) = 46+3*j+1 := by omega
  have e3 : 3+3*(15+j) = 46+3*j+2 := by omega
  have e1a : 1+(45+3*j) = 46+3*j+0 := by omega
  have e2a : 2+(45+3*j) = 46+3*j+1 := by omega
  have e3a : 3+(45+3*j) = 46+3*j+2 := by omega
  simp only [semanticRow10, payload_added, Prod.fst, Prod.snd, Row4.reads,
    row, e0, e1, e2, e3, e1a, e2a, e3a, before, ← v0, ← v1, ← v2]

/-- Literal native containment of an arithmetic row reconstructed from the publication. -/
theorem native_arithmetic_row63 (j : Nat) (row_added : j < 12) (z : Row4)
    (seen_added : (stage_added.sc.rows ++ stage_added.circ.rows)[j]? = some z)
    (payload_added : semanticPayload10 ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩ (15+j) = (z.tag,z.payload)) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (semanticRow10 g (15+j)).reads s.publicInput,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g e member_added
  rw [native_arithmetic_reads63 H s store precheck_added k target reached_added pub stage_added j row_added z seen_added payload_added] at member_added
  obtain ⟨i,ib,hit⟩ := List.getElem_of_mem member_added
  have hi : i < 3 := by simpa [Row4.reads] using ib
  let phase : Fin 3 := ⟨i,hi⟩
  have read : (z.reads s.publicInput)[phase.val]? = some e := by rw [List.getElem?_eq_getElem ib,hit]
  have eq := Option.some.inj (read.symm.trans (row_slot_read36s s.publicInput z phase))
  rw [eq]
  exact (native_arithmetic_phase63 H s store precheck_added k target reached_added pub stage_added j row_added z seen_added phase).2

end Native
#print axioms native_arithmetic_reads63
#print axioms native_arithmetic_row63
end PTOP.AspisPrivacyCertificate62
end
