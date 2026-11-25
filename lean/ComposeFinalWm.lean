import ComposeFinalWl
import ComposeInstance44P
import CausalFoldedAttach11
/- Pass 36 pivot port of lean/ComposeReadback47.lean (sha256 2a4a42e1fdb2dde8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-second pass: publication readback (ComposeReadback47P).
NEW file; imports ComposeInstance44P only; no existing file edited.
(1) EntersMaterial44 is a THEOREM about the call's publication: an entropy / reservation outcome of attempt 0 is a
    terminal, so a publishing call has environment31 = none at attempt 0; the consumer statement approx_model47 pivot no
    longer takes `balanced` or EntersMaterial44 (case split on EntersMaterial44; the other case is a constant call).
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposePathW
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P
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
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

local infix:25 " ≃ₑ " => _root_.Equiv
local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

open PTOP.ComposeInstance44P

/-- ADDED accepted-prelude hypothesis gives both prefix roles independently of helper success. -/
theorem prefix_rolesW (a : Nat) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) (ready : Ready)
    (accepted_added : r.2.outcome = .Accepted ready) :
    (a, Block33.prefixTranscript, sqPrefix40 0) ∈
      roleSet33 (mark33 a .prefixTranscript (afterPrelude314m d x h helper padding enc mask r) 0) ∧
    (a, Block33.prefixTranscript, sqPrefix40 1) ∈
      roleSet33 (mark33 a .prefixTranscript (afterPrelude314m d x h helper padding enc mask r) 0) := by
  let H : Hash := fun _ => zero44
  have hp := ppath_eval44 H (afterPrelude314m d x h helper padding enc mask r)
  have hlen := prefix_reads_lengthW H d x h helper padding enc mask r ready accepted_added
  have h0 := mark_roles44 a .prefixTranscript hp 0 (A40 + 1) (by omega)
  have h1 := mark_roles44 a .prefixTranscript hp 0 (A40 + 4) (by omega)
  constructor
  · simpa [sqPrefix40] using h0
  · simpa [sqPrefix40] using h1

#print axioms prefix_rolesW
end PTOP.ComposePathW
end
