import AspisRR335Authentication

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round335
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

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open AspisRR.Round331

open AspisRR.Round334

open AspisRR.Round321 AspisRR.Round323
open Round50 (TreeBuild RecordedInputs)
open AspisR1.BinMerkle32Path

/-- Recorded path evaluation transfers symbolically between consistent oracles. -/
theorem path_transfer (node : NodeAddress) (J H : Bytes → State)
    (log : List (Bytes × State)) (consistent : ∀ av ∈ log, av.2 = H av.1)
    {ss : List (Fin 2)} (path : Path ss) (v : State)
    (recorded : RecordedInputs J log (RoundKS28.trace (childrenNode node) path v J)) :
    RoundKS28.fold (childrenNode node) path v J = RoundKS28.fold (childrenNode node) path v H ∧
    RoundKS28.trace (childrenNode node) path v J = RoundKS28.trace (childrenNode node) path v H := by
  induction path generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | @cons side ss siblings tail ih =>
    let a := childrenNode node (fillChild side siblings v)
    have hit := recorded a List.mem_cons_self
    have equal : J a = H a := consistent _ hit
    obtain ⟨fold,trace⟩ := ih (J a) (fun x member => recorded x (List.mem_cons_of_mem _ member))
    refine ⟨?_,?_⟩
    · change RoundKS28.fold (childrenNode node) tail (J a) J = _
      rw [fold,equal]
      rfl
    · change a :: RoundKS28.trace (childrenNode node) tail (J a) J = _
      rw [trace,equal]
      rfl

/-- The actual accepted candidate supplies a completed instance; the sampler is arbitrary. -/
theorem selected_candidate_instance {n k : Nat} (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocksAt sample (callCodeN item29Node tape) nc pc D
      (RoundKS14.decision RoundKS14.separatedNode) H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (campaign sample (callCodeN item29Node tape)
      nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase (campaign sample
      (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C))))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun)
    (candidate : Semantics.Candidate item29Node D (submissionObservation pre L V inp true) p q kind owner v) :
    ∃ id t, Semantics.Instance v id t (committedRoot p kind) := by
  let z := submissionObservation pre L V inp true
  let J := Semantics.oracle z
  let T := campaign sample (callCodeN item29Node tape) nc pc D (RoundKS14.decision RoundKS14.separatedNode) C
  obtain ⟨P,replayed,inputEq,parsed,query⟩ := selected_candidate_prefix item29Node sample
    (callCodeN item29Node tape) nc pc C D H pre post L V inp split p q kind owner v candidate
  obtain ⟨p',q',parsed',query',paths⟩ := accepted_paths item29Node D P J (by rw [replayed])
  have samep : p' = p := Option.some.inj (parsed'.symm.trans parsed)
  have sameq : q' = q := Option.some.inj (query'.symm.trans query)
  subst p'
  subst q'
  obtain ⟨path,fold,recorded⟩ := paths kind candidate.2.2.1 0 (by omega)
  rw [replayed] at recorded
  have fields := leaf_fields_summed inp.stored p
    (by simpa only [inputEq] using (parsedS _ _ p parsed).1) kind 0 candidate.2.2.1 (by omega)
  rw [fields.1] at fold recorded
  let a := BinMerkle32Leaf.leafInput (tag kind) (OraclePortPackedChoiceC4.payload p kind 0) (salt p kind 0)
  have actual := campaign_submission_consistent item29Node tape sample nc pc C D _ H pre post L V inp true split
  have first := recorded a List.mem_cons_self
  have leafEq : J a = H a := actual _ first
  have transfer := path_transfer item29Node J H z.1 actual path (J a)
    (fun x mem => recorded x (List.mem_cons_of_mem _ mem))
  have traceEq : fullTrace item29Node J path a = fullTrace item29Node H path a := by
    change a :: _ = a :: _
    rw [transfer.2,leafEq]
  have full : (eval H (erase T)).1 = z.1 ++ post.flatMap KBlk.log := by
    rw [← congrArg Prod.fst (run_projection H T),
      (blocksAt_run sample (callCodeN item29Node tape) nc pc D _ H C 0 Round168.Fixed.initial [] [] 0 []).1,split]
    simp only [List.flatMap_append,List.flatMap_cons,KBlk.log,submissionObservation,List.append_assoc,z]
  have recFull : RecordedInputs H (eval H (erase T)).1 (fullTrace item29Node H path a) := by
    intro x mem
    have recJ := recorded x (by rw [traceEq]; exact mem)
    have valueEq : J x = H x := actual _ recJ
    rw [full]
    exact List.mem_append_left _ (by simpa only [valueEq] using recJ)
  have foldH : RoundKS28.fold (childrenNode item29Node) path (H a) H = committedRoot p kind := by
    rw [← leafEq,← transfer.1]
    exact fold
  have member := campaign_submission_call_member item29Node tape sample nc pc C D _ H pre post L V inp true split v
    (List.mem_of_getElem? candidate.2.2.2.1)
  obtain ⟨done,id,t,height,rootEvent,marker⟩ := campaign_received_completed item29Node item29_node_length
    Round321.item29_head item29_children_injective tape sample nc pc C D _ H iv Q budget clean v member
    (committedRoot p kind) candidate.2.2.2.2 (tag kind) (OraclePortPackedChoiceC4.payload p kind 0)
    (salt p kind 0) (index q kind 0) path recFull foldH
  exact ⟨id,t,done,height,rootEvent,marker⟩

#print axioms path_transfer
#print axioms selected_candidate_instance
end AspisRR.Round335
end
