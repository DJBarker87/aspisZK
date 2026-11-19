import AspisRR160Duplicate
import AspisRR120AliasDesign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round161
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- Additional caller requirement: each parsed leaf input, for every completed
instance whose root it names, must occur among that instance's honest saves.
This covers rejected submissions too. The client/caller must establish this
inventory linkage; authentication of accepted submissions alone is insufficient.
No probability or Reuse event occurs in this proposition. -/
def ParsedLeafInventory (T : Trace SRun (Outcome × Bool)) : Prop :=
  ∀ (H : Bytes → State) (p : Parsed) (kind k : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree),
    AspisOneTx.parseSummed (run H T).2.1.1.forgery.stored = some p →
    kind < 3 → (run H T).2.2.2[k]? = some v →
    Round56.Instance v id t (committedRoot p kind) →
    ∀ pos, pos < 22 → ∃ u l,
      Round67.HonestSave (run H T).2.2.2 u l ∧
      l.instanceId = id ∧ l.address = leaf p kind pos

/-- The previously missing owner link is used explicitly, rather than inferred
from the selected root or from a salt law. -/
theorem reuse_included_duplicate (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (inventory : ParsedLeafInventory T)
    (H : Bytes → State) (reuse : Round56.Reuse D (run H T)) :
    Round67.DuplicateHonestLeaf (run H T) := by
  obtain ⟨p,q,kind,k,v,id,t,candidate,inst,pos,lt,other⟩ := reuse
  obtain ⟨u,l,save,owner,addr⟩ := inventory H p kind k v id t
    candidate.1 candidate.2.2.1 candidate.2.2.2.1 inst pos lt
  obtain ⟨j,w,e,s,m,atW,readW,different,same,_⟩ := other
  refine ⟨u,s,l,m,save,Round120.leafRead_save _ j w e s m atW readW,?_,addr.trans same.symm⟩
  intro eq
  have ids := congrArg (fun c : CommitmentId × Tree × Nat => c.1) eq
  exact different (ids.symm.trans owner)

/-- Same observation, same chronological lazy oracle, no conditioning. -/
theorem reuse_mass_le_duplicate (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (inventory : ParsedLeafInventory T) :
    Round154.mass T (Round56.Reuse D) ≤ Round154.mass T Round67.DuplicateHonestLeaf := by
  unfold Round154.mass
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  by_cases r : Round56.Reuse D (run H T)
  · simp only [if_pos r,if_pos (reuse_included_duplicate T D inventory H r)]
    exact le_refl _
  · simp only [if_neg r]
    split <;> norm_num

/-- Corrected ReuseTarget on exactly the END experiment. N is a whole-campaign
saved-coordinate census, with no assumed wallet/session conversion. -/
theorem reuse_target (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (salts : Round160.FreshSaltInventory T N address coord)
    (inventory : ParsedLeafInventory T) :
    Round154.ReuseTarget T D (Round160.duplicateEps N) :=
  (reuse_mass_le_duplicate T D inventory).trans (Round160.duplicate_target T N address coord salts)

theorem average_reuse_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder) (N : Nat)
    (address : Tape → Fin N → Bytes) (coord : Tape → Fin N → CommitmentId × Tree × Nat)
    (salts : ∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t))
    (inventory : ∀ t, ParsedLeafInventory (T t)) :
    Round154.AverageReuseTarget T D (Round160.duplicateEps N) := by
  exact (LazyContext.mean_mono (fun t =>
    reuse_target (T t) D N (address t) (coord t) (salts t) (inventory t))).trans
      (le_of_eq (AspisV8R19.OracleResampling.mean_const _))

#print axioms reuse_included_duplicate
#print axioms reuse_mass_le_duplicate
#print axioms reuse_target
#print axioms average_reuse_target
end AspisRR.Round161
end
