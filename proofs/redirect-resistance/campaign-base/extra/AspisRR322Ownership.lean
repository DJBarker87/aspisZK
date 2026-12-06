import AspisRR322Authentication

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round321
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem indexed_ids (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ (indexedEvents node σ) b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    subst e
    simpa only [Round95.eventIds,List.mem_singleton,Round163Core.indexedLeaf,Round89.uniformLeaf] using carried
  | succ n ih =>
    rcases List.mem_append.mp mem with child | last
    · rcases List.mem_append.mp child with left | right
      · exact ih (2*i) off left
      · exact ih (2*i+1) (off+Round89.cellCount n) right
    · have eq := List.mem_singleton.mp last
      subst e
      simpa only [Round95.eventIds,List.mem_singleton,Round163Core.indexedLeaf,Round89.uniformLeaf] using carried

theorem joint_ids (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries ((jointRun node σ) b n H x) id) :
    id = b.instanceId := by
  obtain ⟨e,mem,carried⟩ := carried
  simp only [jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with tree | ordinary
  · simp only [indexedRun,List.mem_append,List.mem_singleton] at tree
    rcases tree with tree | rfl
    · exact (indexed_ids node σ) b H _ n 0 0 e tree id carried
    · simpa [Round95.eventIds] using carried
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ordinary
    simp [Round95.eventIds] at carried


/-- Publication preserves the event inventory. Keep the height symbolic here. -/
theorem published_ids (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat)
    (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) (id : CommitmentId)
    (carried : Round95.Carries (eval H (publishedCodeAt node σ base n seed x h)).2.privateRun id) :
    id = base.instanceId := by
  simp only [published_eval,Round163Core.publish] at carried
  have old := (Round163.carries_result _ _ id).mp carried
  by_cases pub : Round84.SourcePublic x
  · simp only [codeAt,jointCode,if_pos pub,joint_eval,Round320.replay] at old
    exact joint_ids node σ base H n x id old
  · obtain ⟨e,mem,hit⟩ := old
    simp [codeAt,jointCode,pub,eval,Round320.replay] at mem

/-- Every carried instance of the actual call is allocated by its history length. -/
theorem callN_ids (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) (id : CommitmentId)
    (carried : Round95.Carries (eval H (callCodeN node tape seed x h)).2.privateRun id) :
    id.attempt = h.replies.length := by
  have same := published_ids node (Round196.saltsN tape h) (Round196.baseN h.replies.length)
    18 seed x h H id carried
  rw [same]
  rfl

/-- Structural visit-count invariant, proved below and never assumed by an endpoint. -/
def Counted {Tape O : Type} (H : Bytes → State) : Nat → Trace Tape O → Prop
  | _, .done _ => True
  | j, .ask _ a next => Counted H j (next (H a))
  | j, .visit _ h _ next => h.replies.length = j ∧ Counted H (j+1) next

theorem counted_lift {Tape O R : Type} (H : Bytes → State) (j : Nat)
    (origin : VisitTrace.Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
    (tail : Counted H j (k (eval H P).2)) : Counted H j (seq (lift origin P) k) := by
  induction P with
  | done o => exact tail
  | ask a next ih => exact ih (H a) tail

theorem counted_invoke {Tape O : Type} (H : Bytes → State) (j : Nat)
    (code : Public → History → Program Bytes State (JointCall Tape)) (x : Public) (h : History)
    (hlen : h.replies.length = j) (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, hh.replies.length = j → Counted H (j+1) (k reply hh)) :
    Counted H j (invoke code x h k) := by
  unfold invoke
  apply counted_lift
  rw [track_eval]
  exact ⟨hlen,tail _ _ hlen⟩

theorem counted_subRun {Tape O : Type} (H : Bytes → State) (j : Nat)
    (P : Program Bytes State Input) (h : History) (q : Nat)
    (hlen : h.replies.length = j) (k : Input × History × Nat → Trace Tape O)
    (tail : ∀ inp hh qq, hh.replies.length = j → Counted H j (k (inp,hh,qq))) :
    Counted H j (seq (subRun P h q) k) := by
  induction P generalizing h q with
  | done i => exact tail i h q hlen
  | ask a next ih => exact ih (H a) _ _ hlen

theorem gameNK_counted {Seed Tape : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (acc : List (Input × Bool)) (hlen : h.replies.length = j) :
    Counted H j (gameNKAt sample code nc pc D d C j xs hs q h acc) := by
  induction C generalizing j xs hs q h acc with
  | stop => trivial
  | ask a f ih =>
    exact ih (H a) j xs hs (q+1) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ acc hlen
  | call f ih =>
    apply counted_lift
    rw [track_eval]
    refine counted_invoke H j (code (pc j)) _ _ ?_ _ ?_
    · exact hlen
    · intro reply hh hlen'
      apply ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ acc
      simp only [List.length_append,List.length_singleton,hlen']
  | submit P f ih =>
    apply counted_subRun H j P h q hlen
    intro inp hh qq hlen'
    apply counted_lift
    rw [track_eval]
    exact ih _ j xs hs qq _ _ hlen'

theorem counted_index {Tape O : Type} (H : Bytes → State) (P : Trace Tape O)
    (j : Nat) (good : Counted H j P) (i : Nat) (v : Invocation Tape)
    (hit : (run H P).2.2.2[i]? = some v) : v.history.replies.length = j+i := by
  induction P generalizing j i with
  | done o => simp [run] at hit
  | ask origin a next ih => exact ih (H a) j good i hit
  | visit x h r next ih =>
    cases i with
    | zero =>
      have eq := Option.some.inj hit
      cases eq
      simpa only [Nat.add_zero] using good.1
    | succ i =>
      have hj := ih (j+1) good.2 i hit
      omega

/-- Distinct visit occurrences have distinct allocated attempt components. -/
theorem genNK_instance_per_call (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    Round95.InstancePerCall (run H (genNK node tape C D d)).2.2.2 := by
  have counted := gameNK_counted H (Round196.sampleN tape) (callCodeN node tape)
    Round155.tape Round155.tape D d C 0 [] [] 0 Round168.Fixed.initial [] rfl
  intro i j v w id other hv hw ca cb ne
  have ai := counted_index H _ 0 counted i v hv
  have aj := counted_index H _ 0 counted j w hw
  obtain ⟨si,ci⟩ := genNK_visit_code node tape C D d H v (List.mem_of_getElem? hv)
  obtain ⟨sj,cj⟩ := genNK_visit_code node tape C D d H w (List.mem_of_getElem? hw)
  rw [ci] at ca
  rw [cj] at cb
  rw [callN_ids node tape si v.publicInput v.history H id ca,
    callN_ids node tape sj w.publicInput w.history H other cb,ai,aj]
  simpa only [Nat.zero_add] using ne

/-- The universal honest-code clauses and the actual cross-call allocation clause together. -/
theorem genNK_honest_runs (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    HonestRunsClassified node (callCodeN node tape) ∧
      Round95.InstancePerCall (run H (genNK node tape C D d)).2.2.2 :=
  ⟨callN_classified node width head tape,genNK_instance_per_call node tape C D d H⟩

theorem item29_genNK_honest_runs {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    HonestRunsClassified item29Node (callCodeN item29Node tape) ∧
      Round95.InstancePerCall
        (run H (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))).2.2.2 :=
  genNK_honest_runs item29Node item29_node_length item29_head tape C D
    (RoundKS14.decision RoundKS14.separatedNode) H

#print axioms indexed_ids
#print axioms joint_ids
#print axioms published_ids
#print axioms callN_ids
#print axioms counted_lift
#print axioms counted_invoke
#print axioms counted_subRun
#print axioms gameNK_counted
#print axioms counted_index
#print axioms genNK_instance_per_call
#print axioms genNK_honest_runs
#print axioms item29_genNK_honest_runs
end AspisRR.Round322
end
