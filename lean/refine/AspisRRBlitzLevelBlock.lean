import AspisRRBlitzLevelPass
import AspisRRBlitzLevelShape

/-! The existing translator really emits the address-filtered verifier pass.
The patches remain fixed while `external` runs; its hooks update stores only. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevel
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealKSBridge
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8PairedCommitment (Table)
open AspisR1.OraclePortStoredExperimentC4 (Input)

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- A real oracle read is emitted exactly when no installed patch answers it. -/
theorem couple_external_trace [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (verify : Publication → Program Q A Bool) (H : Q → A) (j : Nat) {R : Type}
    (p : Program Q A R) : ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (h : List Nat),
      CProg.run verify H (coupleT stopK (embed (external P (.verifier j) p st ss)) s h) =
        (((progRun (effective s.patches H) p).2.filter
          (fun x => decide (findPatch s.patches x.1 = none))).map
            (fun x => CEntry.read .iv x.1 x.2)) := by
  induction p with
  | done r => intro st ss s h; rfl
  | ask q next ih =>
    intro st ss s h
    cases hp : findPatch s.patches q with
    | none =>
      simp [external, embed, coupleT, hp, progRun, effective, CProg.run, ih,
        segOf, CASeg.toSeg]
    | some patch =>
      simp [external, embed, coupleT, hp, progRun, effective, CProg.run, ih]

/-- Concrete partial block from `coupleT`, not merely an arbitrary filtered list. -/
theorem coupled_block_route
    (P : Provider Secrets Public Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (D : Decoder) (input : Input) (H : Bytes → State) (j : Nat)
    (st : Store) (ss : SimStore) (s : OracleState Bytes State) (h : List Nat)
    (T : Table Bytes State) :
    AspisRR.RoundKSC3.routeWeightDec AspisRR.RoundKSW4.NodeDec T
      ((ctable (CProg.run (verifyI D) H
        (coupleT stopK (embed (external P (.verifier j) (verifyI D input) st ss)) s h))).map
          (fun x => (false,x))) ≤ AspisRowStarts40.verifierCharge40 := by
  classical
  rw [couple_external_trace]
  have he : ∀ xs : List (Bytes × State),
      ctable (xs.map (fun x => (CEntry.read .iv x.1 x.2 : CEntry Input Bytes State))) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ctable, ih]
  rw [he]
  unfold verifyI
  rw [progRun_toHC]
  exact partial_pass_route (fun q => decide (findPatch s.patches q = none)) D input
    (effective s.patches H) T

end AspisRR.BlitzLevel
#check @AspisRR.BlitzLevel.couple_external_trace
#print axioms AspisRR.BlitzLevel.couple_external_trace
#check @AspisRR.BlitzLevel.coupled_block_route
#print axioms AspisRR.BlitzLevel.coupled_block_route
end
