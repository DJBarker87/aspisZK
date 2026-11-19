import AspisRR159Collision
import AspisRR124IdealMass

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round160
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
attribute [local instance] Classical.propDecidable

/-- N is a census bound on saved logical coordinates, not a session budget. -/
def duplicateEps (N : Nat) : ℚ := (Nat.choose N 2 : ℚ) / (Fintype.card State : ℚ)

theorem duplicateEps_formula (N : Nat) :
    duplicateEps N = (Nat.choose N 2 : ℚ) / (256^32 : ℚ) := by
  simp only [duplicateEps, AspisV8R19.UniformStateFirstHit.state_card,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Source attachment requirement. Each completed save is assigned a logical
coordinate and the answer of an actually read reserved salt input. The inputs
are distinct; all are fresh in the END experiment's initial empty table.
Neither a probability bound nor DuplicateHonestLeaf occurs in this Prop. -/
def FreshSaltInventory (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) : Prop :=
  Function.Injective address ∧
  ∀ (H : Bytes → State) (t : Tree) (l : Leaf),
    Round67.HonestSave (run H T).2.2.2 t l → ∃ i,
      Round67.coordinate t l = coord i ∧ l.salt = H (address i) ∧
      (address i, H (address i)) ∈ (run H T).1

/-- Exact pre-sampling on the original instrumented campaign. The remaining
oracle, adaptive reads, cache hits, aborts and terminal verifier are retained. -/
theorem salt_log_law (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (distinct : Function.Injective address) :
    mass T Round67.DuplicateHonestLeaf =
      AspisV8R19.OracleResampling.mean (fun salt : Fin N → State =>
        lazyMean (Round104.materialize T) (Round102.install address salt emptyTable)
          (fun r => if Round67.DuplicateHonestLeaf r.2 then (1:ℚ) else 0)) := by
  exact Round102.presample_distinct address distinct (Round104.materialize T)
    emptyTable (fun _ => rfl) _

/-- The source census turns a duplicate save into a duplicate in the product
salt vector. The law is derived by pre-sampling, not supplied as a premise. -/
theorem salt_vector_domination (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : FreshSaltInventory T N address coord) :
    mass T Round67.DuplicateHonestLeaf ≤
      AspisV8R19.OracleResampling.mean (fun salt : Fin N → State =>
        if ∃ i j, i < j ∧ salt i = salt j then (1:ℚ) else 0) := by
  rw [salt_log_law T N address source.1]
  apply FS.mean_mono
  intro salt
  apply Round102.lazyMean_bound
  intro H
  rw [Round104.materialize_eval]
  let K := complete (Round102.install address salt emptyTable) H
  have atSalt (i : Fin N) : K (address i) = salt i :=
    complete_cached _ H _ _ (Round102.install_at address source.1 salt emptyTable i)
  change (if Round67.DuplicateHonestLeaf (run K T) then (1:ℚ) else 0) ≤ _
  by_cases hit : Round67.DuplicateHonestLeaf (run K T)
  · obtain ⟨t,u,l,m,sl,sm,diff,eq⟩ := hit
    obtain ⟨i,ci,si,_⟩ := source.2 K t l sl
    obtain ⟨j,cj,sj,_⟩ := source.2 K u m sm
    have ne : i ≠ j := by
      intro same
      subst j
      exact diff (ci.trans cj.symm)
    have same : salt i = salt j := by
      rw [← atSalt i, ← atSalt j, ← si, ← sj]
      exact Round124.address_salt l m eq
    have pair : ∃ i j, i < j ∧ salt i = salt j := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨i,j,lt,same⟩
      · exact ⟨j,i,gt,same.symm⟩
    simp only [if_pos pair]
    split <;> norm_num
  · simp only [if_neg hit]
    split <;> norm_num

/-- Corrected conditional target, on exactly the END experiment. -/
theorem duplicate_target (T : Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : FreshSaltInventory T N address coord) :
    DuplicateTarget T (duplicateEps N) := by
  change mass T Round67.DuplicateHonestLeaf ≤ duplicateEps N
  unfold duplicateEps
  apply le_trans (salt_vector_domination T N address coord source)
  convert Round124.birthday_generic (A := State) N using 1
  apply AspisV8R19.OracleResampling.mean_congr
  intro salt
  by_cases h : ∃ i j : Fin N, i < j ∧ salt i = salt j <;> simp [h]

theorem average_duplicate_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool)) (N : Nat)
    (address : Tape → Fin N → Bytes)
    (coord : Tape → Fin N → CommitmentId × Tree × Nat)
    (source : ∀ t, FreshSaltInventory (T t) N (address t) (coord t)) :
    AverageDuplicateTarget T (duplicateEps N) := by
  change AspisV8R19.OracleResampling.mean
    (fun t => mass (T t) Round67.DuplicateHonestLeaf) ≤ duplicateEps N
  exact (LazyContext.mean_mono (fun t =>
    duplicate_target (T t) N (address t) (coord t) (source t))).trans
      (le_of_eq (AspisV8R19.OracleResampling.mean_const _))

#print axioms duplicateEps_formula
#print axioms salt_log_law
#print axioms salt_vector_domination
#print axioms duplicate_target
#print axioms average_duplicate_target
end AspisRR.Round160
end
