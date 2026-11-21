import AspisRR196_193Owner

/-! Round 193, item 2 (computational part): honest call `k` reads the honest tape
only at coordinate `k`. Every definition of the published code applies the salt
function `σ` only to the call's own base leaf (`indexedLeaf` sets
`salt := σ base position`), so the sampler segment, the code's log and the call
record of call `k` are the same for any two tapes that agree at `k` (and the same
history). This is a statement about the sampler and the published code; it is
not yet the product law of the tape, and it bounds no probability. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

section Congr
variable (σ σ' : Leaf → Nat → State) (b : Leaf) (hσ : ∀ i, σ b i = σ' b i)
include hσ

theorem leaf_congr (p : Nat) (label root : State) :
    Round163Core.indexedLeaf σ b p label root = Round163Core.indexedLeaf σ' b p label root := by
  simp only [Round163Core.indexedLeaf, hσ]

theorem address_congr (i : Nat) :
    Round163Core.indexedAddress σ b i = Round163Core.indexedAddress σ' b i := by
  simp only [Round163Core.indexedAddress, leaf_congr σ σ' b hσ]

theorem value_congr (K : Bytes → State) :
    ∀ n i, Round163Core.indexedValue σ b K n i = Round163Core.indexedValue σ' b K n i := by
  intro n
  induction n with
  | zero => intro i; simp only [Round163Core.indexedValue, address_congr σ σ' b hσ]
  | succ n ih => intro i; simp only [Round163Core.indexedValue, ih]

theorem log_congr (K : Bytes → State) :
    ∀ n i, Round163Core.indexedLog σ b K n i = Round163Core.indexedLog σ' b K n i := by
  intro n
  induction n with
  | zero => intro i; simp only [Round163Core.indexedLog, address_congr σ σ' b hσ]
  | succ n ih => intro i; simp only [Round163Core.indexedLog, ih, value_congr σ σ' b hσ]

theorem build_congr (K : Bytes → State) (root : State) :
    ∀ n i off, Round163Core.indexedBuild σ b K root n i off =
      Round163Core.indexedBuild σ' b K root n i off := by
  intro n
  induction n with
  | zero => intro i off; simp only [Round163Core.indexedBuild, leaf_congr σ σ' b hσ, value_congr σ σ' b hσ]
  | succ n ih => intro i off; simp only [Round163Core.indexedBuild, ih, value_congr σ σ' b hσ]

theorem events_congr (K : Bytes → State) (root : State) :
    ∀ n i off, Round163Core.indexedEvents σ b K root n i off =
      Round163Core.indexedEvents σ' b K root n i off := by
  intro n
  induction n with
  | zero =>
    intro i off
    simp only [Round163Core.indexedEvents, leaf_congr σ σ' b hσ, value_congr σ σ' b hσ]
  | succ n ih =>
    intro i off
    simp only [Round163Core.indexedEvents, ih, build_congr σ σ' b hσ, value_congr σ σ' b hσ]

theorem run_congr (K : Bytes → State) (n : Nat) :
    Round163Core.indexedRun σ b K n = Round163Core.indexedRun σ' b K n := by
  simp only [Round163Core.indexedRun, events_congr σ σ' b hσ, value_congr σ σ' b hσ,
    build_congr σ σ' b hσ]

theorem jointLog_congr (n : Nat) (K : Bytes → State) (x : Public) :
    Round163Core.jointLog σ b n K x = Round163Core.jointLog σ' b n K x := by
  simp only [Round163Core.jointLog, log_congr σ σ' b hσ, value_congr σ σ' b hσ,
    address_congr σ σ' b hσ]

theorem jointRun_congr (n : Nat) (K : Bytes → State) (x : Public) :
    Round163Core.jointRun σ b n K x = Round163Core.jointRun σ' b n K x := by
  simp only [Round163Core.jointRun, run_congr σ σ' b hσ, value_congr σ σ' b hσ,
    address_congr σ σ' b hσ, leaf_congr σ σ' b hσ]
end Congr

theorem deriveN_congr (tape tape' : Nat → State) (a : Nat) (h : tape a = tape' a) (i : Nat) :
    deriveN tape a i = deriveN tape' a i := by
  simp only [deriveN, h]

theorem inputsN_congr (tape tape' : Nat → State) (a : Nat) (h : tape a = tape' a) :
    inputsN tape a = inputsN tape' a := by
  simp only [inputsN, deriveN_congr tape tape' a h]

/-- The sampler of call `a` reads only coordinate `a` of the tape. -/
theorem sampleN_congr (tape tape' : Nat → State) (a : Nat) (h : tape a = tape' a)
    (H : Bytes → State) (s : Fin 1) :
    eval H (sampleN tape a s) = eval H (sampleN tape' a s) := by
  rw [sampleN_eval_any, sampleN_eval_any, inputsN_congr tape tape' a h]

theorem base_attempt (a : Nat) : (baseN a).instanceId.attempt = a := rfl

theorem salts_congr (tape tape' : Nat → State) (a : Nat) (h : tape a = tape' a)
    (hx : History) (i : Nat) :
    saltsN tape hx (baseN a) i = saltsN tape' hx (baseN a) i := by
  simp only [saltsN, base_attempt, deriveN_congr tape tape' a h]

/-- The published code of call `a`, run on a history with `a` earlier replies,
depends on the tape only through coordinate `a`: its log, its call record and
hence its whole evaluation. -/
theorem callCodeN_congr (tape tape' : Nat → State) (H : Bytes → State) (seed : Fin 1)
    (hx : History) (h : tape hx.replies.length = tape' hx.replies.length) :
    eval H (callCodeN tape seed Round155.fixedPublic hx) =
      eval H (callCodeN tape' seed Round155.fixedPublic hx) := by
  have hs : ∀ i, saltsN tape hx (baseN hx.replies.length) i =
      saltsN tape' hx (baseN hx.replies.length) i := salts_congr tape tape' _ h hx
  rw [callN_eval, callN_eval, jointLog_congr _ _ _ hs]
  simp only [callRecN, jointRun_congr _ _ _ hs, value_congr _ _ _ hs, Prod.mk.injEq, true_and]

#print axioms leaf_congr
#print axioms value_congr
#print axioms log_congr
#print axioms build_congr
#print axioms events_congr
#print axioms jointLog_congr
#print axioms jointRun_congr
#print axioms sampleN_congr
#print axioms salts_congr
#print axioms callCodeN_congr
end AspisRR.Round196
end
