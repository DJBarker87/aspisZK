import AspisRR95InstancePerCall
import AspisRR73QueryOccurrences

/-! Instance-local prefix equality. No root equality or coverage is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round96
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

theorem instance_carries (v : Invocation SRun) (id : CommitmentId) (t : Tree) (root : State)
    (inst : Round56.Instance v id t root) : Round95.Carries v.call.privateRun id := by
  obtain ⟨done,height,event,hit⟩ := inst
  exact ⟨.treeBuilt id t height event root,List.mem_of_getElem? hit,by simp [Round95.eventIds]⟩

/-- A visible opening has a structured owner in its own call; only the
instance component is needed here. -/
theorem visible_carries (v : Invocation SRun) (l : Leaf)
    (structured : Round68.RunSavesStructured v.call.privateRun)
    (visible : Round56.Visible v l) : Round95.Carries v.call.privateRun l.instanceId := by
  obtain ⟨t,m,saved,id,_,_⟩ := Round69.visible_save v l structured visible
  rw [← id]
  exact Round95.saved_carries _ _ _ saved

/-- A completed owning call in the prefix excludes all later contributions
for this instance. This proves equality of the actual revealed-position sets. -/
theorem inventory_eq (before after : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (before ++ after))
    (structured : ∀ w ∈ before ++ after, Round68.RunSavesStructured w.call.privateRun)
    (i : Nat) (v : Invocation SRun) (id : CommitmentId)
    (hit : before[i]? = some v) (owner : Round95.Carries v.call.privateRun id) :
    Round69.openedPositions before before.length id =
      Round69.openedPositions (before ++ after) (before ++ after).length id := by
  ext position
  rw [← Round69.available_exact,← Round69.available_exact]
  have hi : i < before.length := (List.getElem?_eq_some_iff.mp hit).1
  have allHit : (before ++ after)[i]? = some v := by
    simpa [List.getElem?_append,hi] using hit
  constructor
  · rintro ⟨j,w,l,bound,read,vis,li,lp⟩
    exact ⟨j,w,l,by simp; omega,by simpa [List.getElem?_append,bound] using read,vis,li,lp⟩
  · rintro ⟨j,w,l,bound,read,vis,li,lp⟩
    have carries : Round95.Carries w.call.privateRun id := by
      rw [← li]
      exact visible_carries w l (structured w (List.mem_of_getElem? read)) vis
    have same : i = j := by
      by_contra different
      exact Round95.same_instance_vacuous _ fresh i j v w id id allHit read owner carries different rfl
    have prior : j < before.length := by omega
    exact ⟨j,w,l,prior,by simpa [List.getElem?_append,prior] using read,vis,li,lp⟩

/-- Exact all-22 transfer, including repeated checked indices and kind 2. -/
theorem prior_available (before after : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (before ++ after))
    (structured : ∀ w ∈ before ++ after, Round68.RunSavesStructured w.call.privateRun)
    (i : Nat) (v : Invocation SRun) (id : CommitmentId)
    (hit : before[i]? = some v) (owner : Round95.Carries v.call.privateRun id)
    (q : Fin 22 → Fin 262144) (kind : Nat)
    (terminal : ∀ pos : Fin 22, Round69.Available' (before ++ after) (before ++ after).length id
      (OraclePortSelectedDraft.index q kind pos.val)) :
    ∀ pos : Fin 22, Round69.Available' before before.length id
      (OraclePortSelectedDraft.index q kind pos.val) := by
  intro pos
  rw [Round69.available_exact,inventory_eq before after fresh structured i v id hit owner]
  exact (Round69.available_exact _ _ _ _).mp (terminal pos)

#print axioms instance_carries
#print axioms visible_carries
#print axioms inventory_eq
#print axioms prior_available
end AspisRR.Round96
end
