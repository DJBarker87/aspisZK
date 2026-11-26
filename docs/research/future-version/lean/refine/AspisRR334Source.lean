import AspisRR334Tree
import AspisRR322Ownership
import AspisRR228Score

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round334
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

/-- Literal call-block data, including its exact starting history. -/
theorem blocksAt_call_data {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (pre post : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (split : blocksAt sample code nc pc D d H C j h = pre ++ .call S CL v :: post) :
    v.history.log = h.log ++ pre.flatMap KBlk.log ++ S ∧
    ∃ seed, v.call = (eval H (code seed v.publicInput v.history)).2 ∧
      CL = (eval H (code seed v.publicInput v.history)).1 := by
  induction C generalizing j h pre with
  | stop => simp [blocksAt] at split
  | ask a f ih =>
    cases pre with
    | nil => simp [blocksAt] at split
    | cons b pre =>
      simp only [blocksAt,List.cons_append,List.cons.injEq] at split
      have eq := split.1
      subst b
      obtain ⟨history,codeEq⟩ := ih (H a) j _ pre split.2
      exact ⟨by simpa only [List.flatMap_cons,KBlk.log,List.append_assoc] using history,codeEq⟩
  | call f ih =>
    cases pre with
    | nil =>
      simp only [blocksAt,List.nil_append,List.cons.injEq,KBlk.call.injEq] at split
      obtain ⟨⟨s,cl,eq⟩,_⟩ := split
      subst S
      subst CL
      subst v
      exact ⟨by simp only [List.flatMap_nil,List.append_nil],pc j,rfl,rfl⟩
    | cons b pre =>
      simp only [blocksAt,List.cons_append,List.cons.injEq] at split
      have eq := split.1
      subst b
      obtain ⟨history,codeEq⟩ := ih _ (j+1) _ pre split.2
      exact ⟨by simpa only [List.flatMap_cons,KBlk.log,List.append_assoc] using history,codeEq⟩
  | submit P f ih =>
    cases pre with
    | nil => simp [blocksAt] at split
    | cons b pre =>
      simp only [blocksAt,List.cons_append,List.cons.injEq] at split
      have eq := split.1
      subst b
      obtain ⟨history,codeEq⟩ := ih _ j _ pre split.2
      exact ⟨by simpa only [List.flatMap_cons,KBlk.log,List.append_assoc] using history,codeEq⟩

/-- The actual history allocator works with every honest sampler. -/
theorem campaign_instance_per_call (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat} (C : CampNK n k) (H : Bytes → State) :
    Round95.InstancePerCall (run H (campaign sample (callCodeN node tape) nc pc D d C)).2.2.2 := by
  have counted := gameNK_counted H sample (callCodeN node tape) nc pc D d C 0 [] [] 0
    Round168.Fixed.initial [] rfl
  have visits := Round321.gameNK_codeVisits H sample (callCodeN node tape) nc pc D d C 0 [] [] 0
    Round168.Fixed.initial []
  intro i j v w id other hv hw ca cb ne
  have ai := counted_index H _ 0 counted i v hv
  have aj := counted_index H _ 0 counted j w hw
  obtain ⟨si,ci⟩ := Round321.codeVisits_member H _ _ visits v (List.mem_of_getElem? hv)
  obtain ⟨sj,cj⟩ := Round321.codeVisits_member H _ _ visits w (List.mem_of_getElem? hw)
  rw [ci] at ca
  rw [cj] at cb
  rw [callN_ids node tape si v.publicInput v.history H id ca,
    callN_ids node tape sj w.publicInput w.history H other cb,ai,aj]
  simpa only [Nat.zero_add] using ne

/-- Prefix calls inherit the actual allocation theorem, independently of sampler queries. -/
theorem selected_instance_per_call (node : NodeAddress) (tape : Nat → State)
    (sample : Nat → Fin 1 → Program Bytes State Public) (nc pc : Nat → Fin 1)
    (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample (callCodeN node tape) nc pc D d H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    Round95.InstancePerCall (pre.flatMap KBlk.vis) := by
  have fresh := campaign_instance_per_call node tape sample nc pc D d C H
  have calls := (blocksAt_run sample (callCodeN node tape) nc pc D d H C 0
    Round168.Fixed.initial [] [] 0 []).2.1
  rw [split] at calls
  simp only [List.flatMap_append,List.flatMap_cons,KBlk.vis,List.nil_append] at calls
  intro i j v w id other hv hw ca cb ne
  apply fresh i j v w id other
  · rw [calls,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv
  · rw [calls,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1]; exact hw
  · exact ca
  · exact cb
  · exact ne

#print axioms blocksAt_call_data
#print axioms campaign_instance_per_call
#print axioms selected_instance_per_call
end AspisRR.Round334
end
