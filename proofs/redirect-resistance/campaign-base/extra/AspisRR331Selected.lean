import AspisRR331Boundary
import AspisRR331Chain

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round331
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round77 AspisRR.Round98
attribute [local instance] Classical.propDecidable

/-- The stable observer at the actual selected observation, with its trace
constructed from the same campaign source. It needs only the proved log
identity because produced replays from the observation's log. -/
theorem selected_submission_own {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    let T := submissionTraceAt sample code nc pc D decision fallback C 0 [] [] 0
      Round168.Fixed.initial (pre.filter KBlk.isSub).length
    Round321.own node T (Semantics.view (submissionObservation pre L V inp ok)) =
      Round329.entryRoots node (submissionObservation pre L V inp ok) := by
  intro T
  have ⟨log,_,_,own⟩ := selected_submission_boundary node sample code nc pc D decision fallback
    C H pre post L V inp ok split
  have logEq : (submissionObservation pre L V inp ok).1 = (eval H (erase T)).1 :=
    log.symm.trans (congrArg Prod.fst (run_projection H T))
  calc
    _ = Round321.own node T (eval H (erase T)) := by
      change (run (OracleProgramReplay.oracleOf (submissionObservation pre L V inp ok).1) T).2.2.2.flatMap _ = _
      rw [logEq]
      rfl
    _ = _ := own

/-- The existing semantic entry-reuse event is exactly the stable reuse
event of this source-selected stopped trace. No new event is introduced. -/
theorem selected_submission_reused_iff {Seed : Type} (node : NodeAddress)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (fallback : Input) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) (coins : HonestIdeal.Coins) :
    let T := submissionTraceAt sample code nc pc D decision fallback C 0 [] [] 0
      Round168.Fixed.initial (pre.filter KBlk.isSub).length
    Round325.reused node T coins (submissionObservation pre L V inp ok) ↔
      Round329.entryReused node coins (submissionObservation pre L V inp ok) := by
  intro T
  have identity : Round321.own node T
      ((submissionObservation pre L V inp ok).1,(submissionObservation pre L V inp ok).2.1) =
      Round329.entryRoots node (submissionObservation pre L V inp ok) :=
    selected_submission_own node sample code nc pc D decision fallback C H pre post L V inp ok split
  unfold Round325.reused Round329.entryReused RootSplit.ReusedAccept RootSplit.Reused
  rw [identity]
  rfl

/-- A new statement cannot take the inside-owning-call branch with the
canonical producer receipts. The conclusion is the existing full-log event;
the new-statement clause is the selected event's clause, not a campaign restriction. -/
theorem selected_inside_collision {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code) (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post)
    (fresh : NewStatement (Semantics.view (submissionObservation pre L V inp ok)))
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (campaign sample code nc pc D decision C) [] [])[i]? = some f)
    (v : Invocation SRun) (owner : v ∈ pre.flatMap KBlk.vis)
    (started : v.history.log.length ≤ i)
    (unfinished : i < v.history.log.length + v.call.log.length)
    (root : State) (payload : Nat → Bytes) (d : Fin 8)
    (recorded : BuildRecorded H (run H (campaign sample code nc pc D decision C)).1
      inp.statement root payload (64+d.val))
    (address : f.address = Fixed.challengeInput (buildState H inp.statement root payload (64+d.val))) :
    BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample code nc pc D decision C))) := by
  have member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2 := by
    rw [(blocksAt_run sample code nc pc D decision H C 0 Round168.Fixed.initial [] [] 0 []).2.1,split]
    simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append]
    exact List.mem_append_left _ owner
  rcases campaign_inside_recorded_binding c sample code provider chained nc pc D decision C H iv Q budget
    i f cut v member started unfinished inp.statement root payload d recorded address with same | collision
  · exfalso
    apply fresh
    change inp.statement ∈ (pre.flatMap KBlk.vis).map Invocation.publicInput
    exact List.mem_map.mpr ⟨v,owner,same.symm⟩
  · exact collision

/-- Fixture instantiation is last. Only definitional specialization is used;
no fixed-public or other property of sampleN is needed. -/
theorem genNK_selected_submission_own (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (fallback : Input) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocks node tape C D decision H = pre ++ .sub L inp ok V :: post) :
    let T := submissionTraceAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D decision fallback C 0 [] [] 0 Round168.Fixed.initial
      (pre.filter KBlk.isSub).length
    (run H T).1 = (submissionObservation pre L V inp ok).1 ∧
    (run H T).2.1.1.forgery = inp ∧ (run H T).2.1.2 = ok ∧
    Round321.own node T (Semantics.view (submissionObservation pre L V inp ok)) =
      Round329.entryRoots node (submissionObservation pre L V inp ok) := by
  have ⟨log,input,verdict,_⟩ := selected_submission_boundary node (Round196.sampleN tape)
    (callCodeN node tape) Round155.tape Round155.tape D decision fallback C H pre post L V inp ok split
  exact ⟨log,input,verdict,selected_submission_own node (Round196.sampleN tape) (callCodeN node tape)
    Round155.tape Round155.tape D decision fallback C H pre post L V inp ok split⟩

#print axioms selected_submission_own
#print axioms selected_submission_reused_iff
#print axioms selected_inside_collision
#print axioms genNK_selected_submission_own
end AspisRR.Round331
end
