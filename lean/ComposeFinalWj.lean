import ComposeFinalWi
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

theorem accepted_bindW {O : Type} {p : Code33 O} {L : Nat} {o : O} (h : PPath p L o)
    (f : O → Code33 Prelude.Result)
    (cont : ∃ n result, PPath (f o) n result ∧ ∃ ready, result.outcome = .Accepted ready) :
    ∃ n result, PPath (bind p f) n result ∧ ∃ ready, result.outcome = .Accepted ready := by
  obtain ⟨n, r, hp, hr⟩ := cont
  exact ⟨L + n, r, PPath_bind44 h hp, hr⟩

/-- A symbolic answer path through both samplers reaches accepted material. -/
theorem material_accept_pathW (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) :
    ∃ L result, PPath (material33 a enc w c s store) L result ∧
      ∃ ready, result.outcome = .Accepted ready := by
  let z : State := zero44
  obtain ⟨om, hm, hmSome, _, _⟩ := stream_path44 false (answerAt [z] 0) 21375 0 z (by norm_num)
  obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.mp hmSome
  obtain ⟨od, hd, hdSome, _, _⟩ := stream_path44 true (answerAt [z] 0) 4096 0 z (by norm_num)
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.mp hdSome
  unfold material33
  apply accepted_bindW (ask_one_path44 a .maskSeed _)
  apply accepted_bindW (PPath_mark44 a .maskStream hm 0)
  simp only [hms]
  have hp : PPath (mark33 a .sourceBinding
      (askAll [(Prelude.sourceFrame c s.root).address, (bindingFrame c).address] Program.done) 0) 2 [z, z] :=
    PPath_mark44 a .sourceBinding (PPath_askAll44 _ Program.done [z, z] rfl (PPath.done [z, z])) 0
  apply accepted_bindW hp
  apply accepted_bindW (ask_one_path44 a .dSeed _)
  apply accepted_bindW (PPath_mark44 a .dStream hd 0)
  simp only [hds]
  apply accepted_bindW (PPath_mark44 a .c1Salts (ppath_eval44 (fun _ => z) _) 0)
  apply accepted_bindW (PPath_mark44 a .c2Salts (ppath_eval44 (fun _ => z) _) 0)
  exact ⟨0, _, PPath.done _, ⟨_, rfl⟩⟩

#print axioms material_accept_pathW
end PTOP.ComposePathW
end
