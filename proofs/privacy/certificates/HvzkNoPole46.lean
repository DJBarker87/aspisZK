import ComposeStopV

/-!
# The stop bound without the pole constant (`HvzkNoPole46`), HVZK pin step 3

With the total helper (`helper23` never returns `.error .activePole`; `helperClear23` is a tautology) the
pole events of the earlier stop analysis are empty:

* `poleTC45_false`, `poleV_false`: the pole events `poleTC45` / `poleV` never hold;
* `exec_stop_is_checked46`: an executed stop of attempt `j` (off the collision event `BadT38`) is a checked
  arithmetic terminal, never a helper refusal (so `PoleCut45` cannot be the cause);
* `stop_bound_exec46_nopole`, `stop_bound_execV_nopole`: the executed stop mass is at most `epsChk`,
  where `ComposeStop46P.stop_bound_exec46` / `ComposeStopV.stop_bound_execV` gave
  `4096 * fibre45 / 2^256 + epsChk` (the pole constant, `8 *` which is about `2^-109`).

`epsChk` itself is proved zero for the real call (`checked_cut_mass_zero`), so the stop slot of the
one-spend game bound is `K * 0`.  These theorems are NEW leaves: the existing headline statements still
carry the older constant (looser, still true); see `HVZK-PIN-STEP3.md`.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.HvzkNoPole46
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeStopV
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
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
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

variable {F : Type} [Field F] [Fintype F] {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)

theorem poleTC45_false (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) :
    ¬ poleTC45 s store rep pre index variant x :=
  fun h => h (helperClear23_true pre index variant _ _)

theorem poleV_false (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) :
    ¬ poleV s store rep pre index variant x :=
  fun h => poleTC45_false s store rep pre index variant x h.2

theorem exec_stop_is_checked46 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ)
    (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClear23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (j : Fin 8) (t : Fin 8 → Slice38 s store) (nb : ¬ BadT38 s store sigma t)
    (hx : ExecStop46 s store sigma publish0 j t) :
    CheckedCut45 s store sigma j.val (t j) := by
  rcases exec_pole_point46 s store sigma publish0 rep pre index variant hhelper guard precheck c2width j t nb hx
    with hp | hc
  · exact absurd hp (poleTC45_false s store rep pre index variant (t j).1)
  · exact hc

theorem stop_bound_exec46_nopole (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ)
    (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClear23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk) :
    StopBoundExec46 s store sigma publish0 epsChk := by
  intro j
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  calc mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t)
      ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => CheckedCut45 s store sigma j.val (t j)) := by
        apply mass_mono _ hw
        intro t ht
        exact exec_stop_is_checked46 s store sigma publish0 rep pre index variant hhelper guard precheck
          c2width j t ht.1 ht.2
    _ = mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) :=
        mass_coord46 (S := Slice38 s store) j (fun x => CheckedCut45 s store sigma j.val x)
    _ ≤ epsChk := hChk j

theorem stop_bound_execV_nopole (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ)
    (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClear23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk) :
    StopBoundExecV s store sigma publish0 rep pre index variant epsChk := by
  intro j
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  calc mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => ¬ BadT38 s store sigma t ∧ ExecStopV s store sigma publish0 rep pre index variant j t)
      ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => CheckedCut45 s store sigma j.val (t j)) := by
        apply mass_mono _ hw
        intro t ht
        rcases ht.2.2 with hs | hp
        · exact exec_stop_is_checked46 s store sigma publish0 rep pre index variant hhelper guard precheck
            c2width j t ht.1 ⟨ht.2.1, hs⟩
        · exact absurd hp (poleV_false s store rep pre index variant (t j).1)
    _ = mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) :=
        mass_coord46 (S := Slice38 s store) j (fun x => CheckedCut45 s store sigma j.val x)
    _ ≤ epsChk := hChk j

#print axioms poleTC45_false
#print axioms poleV_false
#print axioms exec_stop_is_checked46
#print axioms stop_bound_exec46_nopole
#print axioms stop_bound_execV_nopole
end PTOP.HvzkNoPole46
end
