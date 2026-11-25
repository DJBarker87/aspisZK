import ComposeFinalWk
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

theorem record_pathW {O : Type} {p : Code33 O} {L : Nat} {o : O} (h : PPath p L o) :
    ∃ trace, PPath (record33 p) L (trace, o) := by
  induction h with
  | done o => exact ⟨[], PPath.done _⟩
  | @ask addr k value L result h ih =>
    obtain ⟨trace, ht⟩ := ih
    refine ⟨(addr.2, value) :: trace, ?_⟩
    change PPath (.ask addr (fun v => bind (record33 (k v)) fun r => .done ((addr.2, v) :: r.1, r.2))) (L + 1) _
    apply PPath.ask addr _ value
    simpa using PPath_bind44 (f := fun r => .done ((addr.2, value) :: r.1, r.2)) ht (PPath.done _)

/-- Accepted preludes necessarily read both early challenges, regardless of helper outcome. -/
theorem prefix_reads_lengthW (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (r : List (Bytes × State) × Prelude.Result) (ready : Ready)
    (accepted_added : r.2.outcome = .Accepted ready) :
    A40 + 4 < (eval H (afterPrelude314m d x h helper padding enc mask r)).1.length := by
  have hc : (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).1.length = A40 := by
    rw [c1_full_count36s, height18_count36s, A40_eq]
  let tree := (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2
  let state := lastState3 tree
  obtain ⟨a0, a1, a2, h0, _, _, _⟩ := step_reads40 x H state 0 0 []
  obtain ⟨b0, b1, b2, h1, _, _, _⟩ := step_reads40 x H (eval H (stepCode3 x state 0 0 [])).2.state 1 0 []
  have h0len : (eval H (stepCode3 x state 0 0 [])).1.length = 3 := by rw [h0]; rfl
  have h1len : (eval H (stepCode3 x (eval H (stepCode3 x state 0 0 [])).2.state 1 0 [])).1.length = 3 := by rw [h1]; rfl
  dsimp [state, tree] at h0len h1len
  simp only [afterPrelude314m, accepted_added, eval_bind, semanticCode, List.length_append, hc, h0len, h1len]
  omega

#print axioms record_pathW
#print axioms prefix_reads_lengthW
end PTOP.ComposePathW
end
