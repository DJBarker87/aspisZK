import AspisRRBlitzB2cW2Final

/-! Concrete interface and coupled-journal read transport. A patched answer is
not a raw oracle answer; the exact transport is for unpatched entries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW3
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealKSBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4

/-- Exact read-list equality, for any submission and any oracle, including an
oracle obtained by programming. No acceptance or fixture premise. -/
theorem verifyI_reads (D : Decoder) (i : Input) (K : Bytes → State) :
    (progRun K (verifyI D i)).2 = (eval K (AspisR33.HitMass.verifier D dsep i)).1 := by
  exact congrArg Prod.snd (progRun_toHC K (AspisR33.HitMass.verifier D dsep i))

/-- Equality of read membership for the actual coupling, including root-hit
submissions which are not emitted as fresh plain-verifier submissions. -/
theorem coupled_raw_reads
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (av : Q × A) :
    av ∈ ctable ((coupledOf RP E ctx C d).run E.verify d.oracle) ↔
      av ∈ pfTable (marked (simJournal RP E ctx C d)) := by
  rw [coupled_log]
  have h := cjour_tab (marked (simJournal RP E ctx C d)) [] []
  constructor
  · intro ha
    exact (h.1 av ha).resolve_right (List.not_mem_nil)
  · exact h.2.2 av

/-- A single unpatched verifier entry survives, independently of all other
patched reads of that same verifier. -/
theorem coupled_unpatched_verifier_read
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (j : Nat) (q : Q) (a : A)
    (read : (Entry.read (.verifier j) q a, none) ∈ marked (simJournal RP E ctx C d)) :
    (q,a) ∈ ctable ((coupledOf RP E ctx C d).run E.verify d.oracle) := by
  apply (coupled_raw_reads RP E ctx C d (q,a)).mpr
  exact List.mem_filterMap.mpr ⟨_, read, rfl⟩

/-- Diagnostic: coupling does not transport a patched answer as a raw read.
This is a local journal counterexample, not an accepted-payment attack. -/
theorem patched_only_not_raw
    {Public Request Publication Q A Ctx : Type} (j k : Nat) (q : Q) (a : A) :
    ctable (cjour (emitC (Publication := Publication))
      ([(Entry.read (.verifier j) q a, some k)] :
        List (Entry Public Request Publication Q A Ctx × Option Nat)) [] []).1 = [] := rfl

#check @verifyI_reads
#print axioms verifyI_reads
#check @coupled_raw_reads
#print axioms coupled_raw_reads
#check @coupled_unpatched_verifier_read
#print axioms coupled_unpatched_verifier_read
#check @patched_only_not_raw
#print axioms patched_only_not_raw
end AspisRR.BlitzB2cW3
end
