import AspisRR328Positions
import AspisRR322Ownership

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

/-- Cross-call allocation forces each recovered public position to belong to
the candidate's own completed call. No root-to-instance uniqueness is assumed. -/
theorem indexed_residual_owner_visibility (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    ∀ pos : Fin 22, ∃ m, Semantics.Visible node v m ∧
      m.instanceId = id ∧ m.position = index q kind pos.val := by
  let calls := (run H (genNK node tape C D (RoundKS14.decision (childrenNode node)))).2.2.2
  have callSplit : calls = pre.flatMap KBlk.vis ++ post.flatMap KBlk.vis := by
    dsimp only [calls]
    rw [(blocks_run node tape C D (RoundKS14.decision (childrenNode node)) H).2.1,split]
    simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
  have extend {a : Nat} {w : Invocation SRun} (hit : (pre.flatMap KBlk.vis)[a]? = some w) :
      calls[a]? = some w := by
    rw [callSplit,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    exact hit
  have owner : Round95.Carries v.call.privateRun id :=
    Round96.instance_carries v id t (committedRoot p kind) built
  have fresh := genNK_instance_per_call node tape C D (RoundKS14.decision (childrenNode node)) H
  intro pos
  obtain ⟨a,w,m,bound,hit,visible,mi,mp⟩ := indexed_residual_all_positions node width head injective
    tape C D H pre post L V inp split iv Q budget clean T coins residual p q kind j v id t candidate built pos
  have wm := submission_call_member node tape C D _ H pre post L V inp true split w
    (List.mem_of_getElem? hit)
  obtain ⟨u,s,saved,si,_,_⟩ := visible_save node w m
    (genNK_visit_structured node width head tape C D _ H w wm) visible
  have carries : Round95.Carries w.call.privateRun id := by
    rw [← si.trans mi]
    exact Round95.saved_carries _ u s saved
  have same : j = a := by
    by_contra different
    exact Round95.same_instance_vacuous calls fresh j a v w id id
      (extend candidate.2.2.2.1) (extend hit) owner carries different rfl
  have equal : w = v := Option.some.inj (hit.symm.trans (same ▸ candidate.2.2.2.1))
  subst w
  exact ⟨m,visible,mi,mp⟩

#print axioms indexed_residual_owner_visibility
end AspisRR.Round328
end
