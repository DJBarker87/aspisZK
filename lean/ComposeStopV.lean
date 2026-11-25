import ComposeFinal52bP
import ComposeStaged32V
/- Pass 37: executed stop event enlarged by the pole event.  NEW file, suffix V; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeStopV
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeFinal52P PTOP.CallLaw31V PTOP.ComposeStaged32V PTOP.CausalWitness20V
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

section DefsV
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)

/-- Both prefix squeeze coordinates read by (lambda, chi) are positions of the call (always the case for a call that reaches
the semantic stage of any attempt of a collision-free run: helper_cover52). -/
def CovPrefix37 : Prop :=
  (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) ∧
  (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store)

variable {F : Type} [Field F] [Fintype F]

/-- ADDED: the pole event used for the restriction of validity: the decoded early challenges (lambda, chi) of the TC slice are a
pole of the instance helper (poleTC45 = not helperClear23), AND the prefix coordinates are covered.  The cover conjunct only
makes the guard vacuous in a regime in which no attempt reaches the helper; there the premise below is the old valid20. -/
def poleV (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) : Prop :=
  CovPrefix37 s store ∧ poleTC45 s store rep pre index variant x

/-- The executed stop event, enlarged by the pole event of the attempt's own slice. -/
def ExecStopV (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (j : Fin 8) (t : Fin 8 → Slice38 s store) : Prop :=
  (∀ i : Fin 8, i.val < j.val → retry31 (attemptF38 s store sigma publish0 () i.val (t i))) ∧
    (StopCut43 s store sigma j.val (t j) ∨ poleV s store rep pre index variant (t j).1)

def StopBoundExecV (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (eps : ℚ) : Prop :=
  ∀ j : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
    (fun t => ¬ BadT38 s store sigma t ∧ ExecStopV s store sigma publish0 rep pre index variant j t) ≤ eps

theorem pole_massV (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant) :
    mass (uniform : Slice38 s store → ℚ) (fun x => poleV s store rep pre index variant x.1) ≤
      ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) := by
  by_cases hcov : CovPrefix37 s store
  · have := pole_mass45 s store rep pre index variant hcov.1 hcov.2
    simpa [poleV, hcov] using this
  · have h0 : mass (uniform : Slice38 s store → ℚ) (fun x => poleV s store rep pre index variant x.1) = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro x _
      simp [poleV, hcov]
    rw [h0]
    positivity

theorem stop_bound_execV (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClear23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk) :
    StopBoundExecV s store sigma publish0 rep pre index variant (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) := by
  intro j
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  have hk : mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk := hChk j
  calc mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => ¬ BadT38 s store sigma t ∧ ExecStopV s store sigma publish0 rep pre index variant j t)
      ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => poleV s store rep pre index variant (t j).1 ∨ CheckedCut45 s store sigma j.val (t j)) := by
        apply mass_mono _ hw
        intro t ht
        rcases ht.2.2 with hs | hp
        · rcases stop_split45 s store sigma j.val (t j) hs with hpc | hc
          · have hcov := exec_pole_cover52 s store sigma publish0 guard precheck c2width j t ht.1 ⟨ht.2.1, hs⟩ hpc
            rcases exec_pole_point46 s store sigma publish0 rep pre index variant hhelper guard precheck c2width j t
              ht.1 ⟨ht.2.1, hs⟩ with hp' | hc'
            · exact Or.inl ⟨hcov, hp'⟩
            · exact Or.inr hc'
          · exact Or.inr hc
        · exact Or.inl hp
    _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (fun t => poleV s store rep pre index variant (t j).1) +
        mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (fun t => CheckedCut45 s store sigma j.val (t j)) :=
        mass_union _ hw _ _
    _ = mass (uniform : Slice38 s store → ℚ) (fun x => poleV s store rep pre index variant x.1) +
        mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) := by
        rw [mass_coord46 (S := Slice38 s store) j (fun x => poleV s store rep pre index variant x.1),
          mass_coord46 (S := Slice38 s store) j (fun x => CheckedCut45 s store sigma j.val x)]
    _ ≤ _ := add_le_add (pole_massV s store rep pre index variant) hk

end DefsV

#print axioms pole_massV
#print axioms stop_bound_execV

end PTOP.ComposeStopV
end
