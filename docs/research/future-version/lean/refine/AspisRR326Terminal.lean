import AspisRR326Charge

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round326
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortBatchDraft
open OraclePortAllSelectedRecoveryC6 OraclePortSelectedDraft
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round324 AspisRR.Round325
attribute [local instance] Classical.propDecidable

/-- Verifier blocks contain exactly the chosen decision's actual log and verdict. -/
theorem blocksAt_verifiers {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) :
    ∀ b ∈ blocksAt sample code nc pc D d H C j h,
      match b with
      | .sub _ inp ok V => eval H (HitMass.verifier D d inp) = (V,ok)
      | _ => True := by
  induction C generalizing j h with
  | stop => intro b member; cases member
  | ask a f ih =>
    intro b member
    rcases List.mem_cons.mp member with rfl | member
    · trivial
    · exact ih (H a) j _ b member
  | call f ih =>
    intro b member
    rcases List.mem_cons.mp member with rfl | member
    · trivial
    · exact ih _ (j+1) _ b member
  | submit P f ih =>
    intro b member
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · exact ih _ j _ b member

/-- Replay at the indexed cut is the same terminal verifier, even with later
submissions and calls in the complete execution. -/
theorem indexed_terminal_replay (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D d H = pre ++ KBlk.sub L inp true V :: post) :
    (Semantics.terminal D d (submissionObservation pre L V inp true)).1 = V ∧
    (Semantics.terminal D d (submissionObservation pre L V inp true)).2.2 = true := by
  let z := submissionObservation pre L V inp true
  have member : KBlk.sub L inp true V ∈ blocks node tape C D d H := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  have actual : eval H (HitMass.verifier D d inp) = (V,true) :=
    blocksAt_verifiers _ _ _ _ D d H C 0 Round168.Fixed.initial _ member
  have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
    intro av hav
    apply FS.eval_consistent H (erase (genNK node tape C D d)) av
    rw [← congrArg Prod.fst (run_projection H (genNK node tape C D d)),
      (blocks_run node tape C D d H).1,split]
    change av ∈ pre.flatMap KBlk.log ++ L ++ V at hav
    simpa only [List.flatMap_append,List.flatMap_cons,KBlk.log,List.append_assoc] using
      (List.mem_append_left (post.flatMap KBlk.log) hav)
  have replay : eval (Semantics.oracle z) (HitMass.verifier D d inp) = (V,true) := by
    calc
      _ = eval H (HitMass.verifier D d inp) := by
        apply OracleProgramReplay.eval_eq_of_agrees
        intro a ha
        rw [actual] at ha
        apply OracleProgramReplay.oracleOf_eq H z.1 consistent a
        change a ∈ (pre.flatMap KBlk.log ++ L ++ V).map Prod.fst
        rw [List.map_append]
        exact List.mem_append_right _ ha
      _ = _ := actual
  have inputEq : z.2.1.1.forgery = inp := rfl
  change (Semantics.terminal D d z).1 = V ∧ (Semantics.terminal D d z).2.2 = true
  simp only [Semantics.terminal,AspisRR.experiment,eval_bind,eval,List.nil_append,
    List.append_nil,inputEq,replay]
  exact ⟨trivial,trivial⟩

/-- The node-parametric semantic recovery step needed before a scalar residual
estimate: each authenticated leaf is historically known or a terminal preimage.
Acceptance and the replay acceptance are local event antecedents. -/
theorem information_or_terminal (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation) (H : Bytes → State)
    (consistent : ∀ av ∈ z.1, av.2 = H av.1) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (event pos : Nat) (l : Leaf)
    (candidate : Semantics.Candidate node D z p q kind k v)
    (built : Semantics.Instance v id t (committedRoot p kind))
    (accepted : z.2.1.2 = true)
    (replayed : (Semantics.terminal D (RoundKS14.decision (childrenNode node)) z).2.2 = true)
    (bound : pos < 22) (read : Semantics.LeafRead node z v event t l)
    (owner : l.instanceId = id) (root : l.root = committedRoot p kind)
    (address : l.address = leaf p kind pos) :
    Semantics.KnownLabel node z.2.2.2 id l.label ∨
      Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node)) z := by
  by_cases known : Semantics.KnownLabel node z.2.2.2 id l.label
  · exact Or.inl known
  right
  refine ⟨p,q,kind,k,v,id,t,candidate,built,accepted,replayed,pos,event,l,
    bound,read,owner,root,address,?_,?_⟩
  · have original : (eval (Semantics.oracle z)
        (HitMass.original D (RoundKS14.decision (childrenNode node)) (.done z.2.1.1.forgery))).2.2 = true := by
      simpa only [Semantics.terminal,AspisRR.experiment,HitMass.original_eval,
        eval_bind,eval,List.nil_append] using replayed
    obtain ⟨p',q',parsed,_,paths⟩ := Round323.accepted_paths node D (.done z.2.1.1.forgery)
      (Semantics.oracle z) original
    have same : p' = p := Option.some.inj ((parsedS _ _ p' parsed).1.symm.trans candidate.1)
    subst p'
    obtain ⟨path,_,reads⟩ := paths kind candidate.2.2.1 pos bound
    have mem := reads (leaf p kind pos) List.mem_cons_self
    have logged := List.mem_of_getElem? read.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have label : Semantics.oracle z l.address = l.label :=
      (OracleProgramReplay.oracleOf_eq H z.1 consistent l.address
        (List.mem_map.mpr ⟨(l.address,l.label),logged,rfl⟩)).trans (consistent _ logged).symm
    rw [address] at label
    simpa only [Semantics.terminal,AspisRR.experiment,HitMass.original_eval,
      eval_bind,eval,List.nil_append,List.append_nil,label] using mem
  · simpa only [owner] using known

#print axioms blocksAt_verifiers
#print axioms indexed_terminal_replay
#print axioms information_or_terminal
end AspisRR.Round326
end
