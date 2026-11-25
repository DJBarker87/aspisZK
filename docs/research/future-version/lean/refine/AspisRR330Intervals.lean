import AspisRR330Clock

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round330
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

/-- A cut's calls are initial calls or actual calls whose completion marker
has been passed. This statement needs no metadata alignment assumption. -/
theorem cut_calls_finished {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T log calls)[i]? = some f)
    (v : Invocation SRun) (prior : v ∈ f.beforeCalls) :
    v ∈ calls ∨ (v ∈ (run H T).2.2.2 ∧ (run H T).1.length ≤ i+v.after.length) := by
  induction T generalizing log calls i with
  | done o => simp [Round72.cuts] at cut
  | ask origin a next ih =>
    cases i with
    | zero =>
      have eq := Option.some.inj cut
      cases eq
      exact Or.inl prior
    | succ i =>
      rcases ih (H a) _ calls i cut prior with initial | ⟨member,completed⟩
      · exact Or.inl initial
      · exact Or.inr ⟨member,by change (run H (next (H a))).1.length+1 ≤ i+1+v.after.length; omega⟩
  | visit x h c next ih =>
    rcases ih log _ i cut prior with initial | ⟨member,completed⟩
    · rcases List.mem_append.mp initial with initial | current
      · exact Or.inl initial
      · have eq := List.mem_singleton.mp current
        subst v
        exact Or.inr ⟨List.mem_cons_self,by change (run H next).1.length ≤ i+(run H next).1.length; omega⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ member,completed⟩

/-- Exact availability test on the actual campaign: completion by i is
equivalent to membership in the cut's completed calls. -/
theorem genNK_owner_at_cut_iff (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2) :
    v ∈ f.beforeCalls ↔ v.history.log.length + v.call.log.length ≤ i := by
  have length := congrArg List.length
    (genNK_visit_decomposition node tape C D decision H v member)
  simp only [List.length_append] at length
  constructor
  · intro prior
    rcases cut_calls_finished H (genNK node tape C D decision) [] [] i f cut v prior with
      impossible | ⟨_,finished⟩
    · cases impossible
    · omega
  · intro completed
    exact completed_at_cut H (genNK node tape C D decision) [] [] i f cut v member (by omega)

/-- The three temporal positions are exhaustive at every real cut. The own-read
branch exposes its exact local log occurrence; it does not charge that branch. -/
theorem genNK_owner_interval (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2) :
    (v.history.log.length + v.call.log.length ≤ i ∧ v ∈ f.beforeCalls) ∨
    (v.history.log.length ≤ i ∧ i < v.history.log.length + v.call.log.length ∧
      v ∉ f.beforeCalls ∧
      v.call.log[i-v.history.log.length]? = some (f.address,f.answer)) ∨
    (i < v.history.log.length ∧ v ∉ f.beforeCalls) := by
  have finished := genNK_owner_at_cut_iff node tape C D decision H i f cut v member
  by_cases completed : v.history.log.length + v.call.log.length ≤ i
  · exact Or.inl ⟨completed,finished.mpr completed⟩
  right
  by_cases started : v.history.log.length ≤ i
  · left
    refine ⟨started,by omega,(fun m => completed (finished.mp m)),?_⟩
    have hit := (Round73.indexed_cut H (genNK node tape C D decision) [] [] i f cut).2.2.1
    rw [genNK_visit_decomposition node tape C D decision H v member,
      List.append_assoc,List.getElem?_append_right started,
      List.getElem?_append_left (by omega : i-v.history.log.length < v.call.log.length)] at hit
    exact hit
  · exact Or.inr ⟨by omega,fun m => completed (finished.mp m)⟩

/-- The accepted candidate's own call, split at round 329's actual earliest
challenge read. No free observer T or new event is introduced. -/
theorem indexed_earliest_owner_interval (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind owner : Nat) (v : Invocation SRun) (id : CommitmentId)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind owner v) :
    ∃ (d : Fin 8) (i : Nat) (f : Round72.QueryCut),
      (Round72.cuts H (genNK node tape C D (RoundKS14.decision (childrenNode node))) [] [])[i]? = some f ∧
      f.address = actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp d.val ∧
      f.beforeLog.length = i ∧
      (∀ block : Fin 8, ∀ j, j < i → ∀ value,
        (submissionObservation pre L V inp true).1[j]? ≠
          some (actualQueryInput D (Semantics.oracle (submissionObservation pre L V inp true)) inp block.val,value)) ∧
      ((v.history.log.length + v.call.log.length ≤ i ∧ v ∈ f.beforeCalls ∧
        committedRoot p kind ∈ f.beforeCalls.flatMap
          (fun w => (Round321.drawn node w.publicInput w.history w.call).roots) ∧
        (Round328.openingInventory v id).card ≤ 66) ∨
       (v.history.log.length ≤ i ∧ i < v.history.log.length + v.call.log.length ∧
         v ∉ f.beforeCalls ∧ v.call.log[i-v.history.log.length]? = some (f.address,f.answer)) ∨
       (i < v.history.log.length ∧ v ∉ f.beforeCalls)) := by
  obtain ⟨d,i,f,cut,addr,len,origin,earliest,program,tail⟩ :=
    Round329.indexed_earliest_cut node tape C D H pre post L V inp split p q kind owner v candidate
  have member := submission_call_member node tape C D _ H pre post L V inp true split v
    (List.mem_of_getElem? candidate.2.2.2.1)
  refine ⟨d,i,f,cut,addr,len,earliest,?_⟩
  rcases genNK_owner_interval node tape C D _ H i f cut v member with
    ⟨completed,prior⟩ | inside | before
  · exact Or.inl ⟨completed,prior,
      List.mem_flatMap.mpr ⟨v,prior,candidate.2.2.2.2⟩,
      Round328.genNK_inventory_cap node tape C D _ H v member _⟩
  · exact Or.inr (Or.inl inside)
  · exact Or.inr (Or.inr before)

#print axioms cut_calls_finished
#print axioms genNK_owner_at_cut_iff
#print axioms genNK_owner_interval
#print axioms indexed_earliest_owner_interval
end AspisRR.Round330
end
