import AspisRR160Duplicate
import AspisRR120AliasDesign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round162
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisOneTx OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable


/-- The event the accepted END consumer needs. No condition on submissions. -/
def AcceptedReuse (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) : Prop :=
  z.2.1.2 = true ∧ Round56.Reuse D z

/-- Reuse does not test the verifier decision. This identity alone is not a
claim that an arbitrary observation is an END execution. -/
theorem reuse_ignores_decision (D : LiteralByteProtocol.Decoder)
    (log : List (Bytes × State)) (o : Outcome) (origins : List VisitTrace.Origin)
    (calls : List (Invocation SRun)) (a b : Bool) :
    Round56.Reuse D (log,(o,a),origins,calls) ↔
      Round56.Reuse D (log,(o,b),origins,calls) := Iff.rfl

/-- Binding for the SPECIFIC completed instance named by a candidate, including
all 22 addresses. The honest build and checked path are derived on END; no
parsed-leaf inventory or adversary restriction is a premise. -/
theorem accepted_candidate_linkage (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    Round95.HonestRunsClassified code (run H T).2.2.2 →
    firstReads emptyTable (eval H (erase T)).1 ≤ Q →
    (run H T).2.1.2 = true → ¬ Round56.Collision iv Q (run H T) →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree),
      Round56.Candidate D (run H T) p q kind k v →
      Round56.Instance v id t (committedRoot p kind) →
      ∀ pos, pos < 22 → ∃ l,
        Round67.HonestSave (run H T).2.2.2 t l ∧
        l.instanceId = id ∧ l.address = leaf p kind pos := by
  intro G T honest budget accept noCollision p q kind k v id t candidate inst pos posBound
  have member := List.mem_of_getElem? candidate.2.2.2.1
  have good : Round51.WellFormedVisits H T := by
    apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code
      honest.1.1.1.1.1 nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
      (by intro a v hv; cases hv))
    apply Round51.wellformed_lift
    trivial
  have wf := (Round51.wellformed_member H T good v member).2
  obtain ⟨done,height,rootEvent,marker⟩ := inst
  obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  have included := Round50.operational_shared_log H n c sample runs code provider law nc pc adv
    D AspisR33.dV_aspisR33 v member
  have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  have accepted : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (erase G))).2.2 = true := by
    rw [← projection,← run_projection]
    exact accept
  obtain ⟨p',q',parsed,paths⟩ := Round51.accepted_paths D (erase G) H accepted
  have parsedT : AspisOneTx.parseSummed (run H T).2.1.1.forgery.stored = some p' := by
    rw [congrArg (fun r : AspisRR.Run => r.2.1.forgery.stored) (run_projection H T)]
    simpa only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using parsed
  have same : p' = p := Option.some.inj (parsedT.symm.trans candidate.1)
  subst p'
  obtain ⟨ap,root,reads⟩ := paths kind candidate.2.2.1 pos posBound
  rw [← projection] at reads
  have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos candidate.2.2.1 posBound).1
  have route := Round55.build_alignment iv Q H (eval H (erase T)) (FS.eval_consistent H _)
    budget v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
    b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
    (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
  rw [← leafEq] at route
  have off : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (erase T)) := by
    rw [← Round56.collision_actual iv Q T H]
    exact noCollision
  rcases route with route | bad
  · obtain ⟨_,_,⟨j,l,mem,_,addr⟩,_⟩ := Round55.route_positions
      v.publicInput v.history v.call.privateRun k id t _ b 0 route valid
    obtain ⟨owner,_,fallback,pole,commit,origin,event,_⟩ :=
      Round50.covered_leaf_receipt v.publicInput v.history v.call.privateRun id t _ b 0 j l valid mem
    exact ⟨l,⟨v,member,fallback,pole,commit,origin,List.mem_of_getElem? event⟩,owner,addr⟩
  · exact False.elim (off bad)

/-- Off the collision charge, accepted reuse is already a duplicate. -/
theorem accepted_reuse_included_duplicate (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round95.HonestRunsClassified code (run H T).2.2.2 →
    firstReads emptyTable (eval H (erase T)).1 ≤ Q →
    AcceptedReuse D (run H T) → ¬ Round56.Collision iv Q (run H T) →
    Round67.DuplicateHonestLeaf (run H T) := by
  intro T honest budget ⟨accept,reuse⟩ off
  obtain ⟨p,q,kind,k,v,id,t,candidate,inst,pos,lt,other⟩ := reuse
  obtain ⟨l,save,owner,addr⟩ := accepted_candidate_linkage H iv n c Q sample runs code
    provider law nc pc adv D honest budget accept off p q kind k v id t candidate inst pos lt
  obtain ⟨j,w,e,s,m,atW,readW,different,same,_⟩ := other
  refine ⟨t,s,l,m,save,Round120.leafRead_save _ j w e s m atW readW,?_,addr.trans same.symm⟩
  intro eq
  have ids := congrArg (fun c : CommitmentId × Tree × Nat => c.1) eq
  exact different (ids.symm.trans owner)

#print axioms reuse_ignores_decision
#print axioms accepted_candidate_linkage
#print axioms accepted_reuse_included_duplicate
end AspisRR.Round162
end
