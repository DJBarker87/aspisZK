import ComposeFinalWm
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
open PTOP.ComposeInstance44P PTOP.ComposeStopV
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

open PTOP.ComposeInstance44P PTOP.ComposeStopV

/-- Entry and public precheck imply static coverage of both early challenges. -/
theorem enter_coverW {C D : Type} (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (enters_added : EntersMaterial44 s store) :
    CovPrefix37 s store := by
  obtain ⟨sec, hsec, hres⟩ := env_none44 _ _ _ enters_added
  let d := attemptData7 (backbone21 s).data 0 store
  obtain ⟨L, result, hp, ready, hready⟩ := prelude_accept_pathW 0
    ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store sec hsec hres
  obtain ⟨trace, hpRec⟩ := record_pathW hp
  let pad := selectPadding14m s.fallbackPadding (padding21 s) result
  have localRoles := prefix_rolesW 0 d s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum (trace, result) ready hready
  have afterRoles : ∀ i : Nat, i < 2 →
      (0, Block33.prefixTranscript, sqPrefix40 i) ∈
      roleSet33 (afterPrelude33 0 d s.publicInput s.history s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 (trace, result)) := by
    intro i hi
    have mem : (0, Block33.prefixTranscript, sqPrefix40 i) ∈
      roleSet33 (mark33 0 .prefixTranscript (afterPrelude314m d s.publicInput s.history s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum (trace, result)) 0) := by
      interval_cases i
      · exact localRoles.1
      · exact localRoles.2
    unfold afterPrelude33
    exact roleSet_bind_left44 _ _ (roleSet_record44 _ mem)
  have attRoles : ∀ i : Nat, i < 2 →
      (0, Block33.prefixTranscript, sqPrefix40 i) ∈ roleSet33 (attempt33 s 0 store) := by
    intro i hi
    unfold attempt33
    refine roleSet_bind_cont44 hpRec _ ?_
    exact roleSet_bind_left44 _ _ (roleSet_record44 _ (afterRoles i hi))
  have guardedRoles : ∀ i : Nat, i < 2 →
      (0, Block33.prefixTranscript, sqPrefix40 i) ∈ roleSet33 (guarded33 s store) := by
    intro i hi
    unfold guarded33
    rw [if_pos precheck_added]
    change (0, Block33.prefixTranscript, sqPrefix40 i) ∈ roleSet33 (call33 s (7+1) 0 store)
    unfold call33
    exact roleSet_bind_left44 _ _ (roleSet_record44 _ (attRoles i hi))
  constructor
  · exact index_mem33 _ _ ((mem_roles33 _ _).mpr (guardedRoles 0 (by omega)))
  · exact index_mem33 _ _ ((mem_roles33 _ _).mpr (guardedRoles 1 (by omega)))

#print axioms enter_coverW
end PTOP.ComposePathW
end
