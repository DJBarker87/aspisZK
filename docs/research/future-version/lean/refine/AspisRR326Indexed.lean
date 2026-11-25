import AspisRR326Reuse
import AspisRR325Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round326
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round323 AspisRR.Round324 AspisRR.Round325
attribute [local instance] Classical.propDecidable

/-- The terminal observation at this submission: only its preceding calls,
the log through its verifier, and the corresponding origin sequence.
The counters record adversary-origin reads and preceding honest calls. -/
def submissionObservation (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) : Round56.Observation :=
  let calls := pre.flatMap KBlk.vis
  let origins := pre.flatMap KBlk.orig ++ List.replicate L.length .adversary ++
    List.replicate V.length .verifier
  (pre.flatMap KBlk.log ++ L ++ V,
    (⟨inp,calls.map Invocation.publicInput,calls.map Invocation.publicInput,
      (origins.filter (fun o => o == .adversary)).length,calls.length⟩,ok),origins,calls)

/-- A displayed canonical block is the counted submission and has its actual verdict. -/
theorem selected_block_data (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post) :
    (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial
      (pre.filter KBlk.isSub).length)).2 = some inp ∧
    (eval H (AspisR33.HitMass.verifier D d inp)).2 = ok := by
  have hk := (blocks_run node tape C D d H).2.2.2
  rw [split,List.filter_append,fs_sub,List.length_append,List.length_cons] at hk
  have hi : (pre.filter KBlk.isSub).length < k := by omega
  obtain ⟨A,inp',ok',tail,entry,_,_,selected,_,verdict⟩ :=
    campaign_entry_prefix node tape C D d inp H _ hi
  have boundary := campaign_entry_blocks node tape C D d inp H _ hi
  rw [entry,split,Round311.blockBoundary_selected] at boundary
  have same := Option.some.inj boundary
  have inputEq : inp' = inp := congrArg (fun r : RunView => r.2.1) same
  have okEq : ok' = ok := congrArg (fun r : RunView => r.2.2) same
  subst inp'
  exact ⟨selected,verdict.symm.trans okEq⟩

/-- Prefix collisions are covered by the same full-log event used by authentication. -/
theorem submission_collision_full (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post)
    (iv : State) (Q : Nat)
    (hit : Semantics.Collision iv Q (submissionObservation pre L V inp ok)) :
    BinCombinedMerkleCollision.Coll iv Q (eval H (erase (genNK node tape C D d))) := by
  change hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
    (pre.flatMap KBlk.log ++ L ++ V) at hit
  change hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
    (eval H (erase (genNK node tape C D d))).1
  rw [← congrArg Prod.fst (run_projection H (genNK node tape C D d)),
    (blocks_run node tape C D d H).1,split]
  simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] using
    (R0C.V3.TraceAppend.hitsBad_of_prefix _ emptyTable
      (pre.flatMap KBlk.log ++ L ++ V) (post.flatMap KBlk.log) hit)

/-- The raw-reuse alternative is discharged at each actual accepted submission,
using only preceding calls for the duplicate-save event. -/
theorem indexed_reuse_charged (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (reuse : Semantics.Reuse node D (submissionObservation pre L V inp true)) :
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
      BinCombinedMerkleCollision.Coll iv Q
        (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) := by
  obtain ⟨selected,accepted⟩ := selected_block_data node tape C D _ H pre post L V inp true split
  apply accepted_reuse_charged node width head injective tape C D H iv Q budget
    _ inp selected accepted (submissionObservation pre L V inp true) rfl _ reuse
  intro v member
  rw [(blocks_run node tape C D (RoundKS14.decision (childrenNode node)) H).2.1,split]
  simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
  exact List.mem_append_left _ member

/-- At item 29 the grammar conditions are discharged, leaving the read budget
and selection of the accepted event being charged. -/
theorem item29_indexed_reuse_charged {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H =
      pre ++ KBlk.sub L inp true V :: post)
    (reuse : Semantics.Reuse item29Node D (submissionObservation pre L V inp true)) :
    Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
      BinCombinedMerkleCollision.Coll iv Q
        (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))) :=
  indexed_reuse_charged item29Node item29_node_length Round321.item29_head item29_children_injective
    tape C D H iv Q budget pre post L V inp split reuse

#print axioms selected_block_data
#print axioms submission_collision_full
#print axioms indexed_reuse_charged
#print axioms item29_indexed_reuse_charged
end AspisRR.Round326
end
