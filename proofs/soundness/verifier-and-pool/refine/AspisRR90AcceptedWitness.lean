import AspisRR90SemanticTransport
import AspisRR90DrawnInvocation

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round90
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable


/-- The parser, decoded challenge vector, invocation and reused-root candidate
are those of Round56 on the actual accepting experiment. The historical build
is obtained from THAT invocation, not a separately located receipt. Every one
of the 22 proof leaf addresses has an authenticated owner and the classification.
This theorem makes no information-or-label-recovery claim. -/
theorem accepted_witness_composition (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      (Round56.Collision iv Q z ∨
        ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
            l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
            Round56.LeafRead z v j t l ∧
            ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos)) ∧
          (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
          (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
  intro G T z budget accepted
  obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
  refine ⟨p,q,kind,k,v,candidate,?_⟩
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
  · exact Or.inl ((Round56.collision_actual iv Q T H).mpr collision)
  right
  have wfCode := honest.1.1.1.1
  have good : Round51.WellFormedVisits H T := by
    apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code wfCode nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply Round51.wellformed_lift; trivial
  obtain ⟨coreP,coreParse,coreResult⟩ := accepted_drawn_invocation H iv n c Q
    sample runs code honest provider law nc pc adv D coins budget accepted
  have sameParse : coreP = p := by
    have out : z.2.1.1 = (eval H (VisitTrace.erase G)).2 := by
      have same := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
      simpa [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using same
    have parsed := candidate.1
    change AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p at parsed
    rw [out] at parsed
    exact Option.some.inj (coreParse.symm.trans parsed)
  subst coreP
  have invoked := List.mem_of_getElem? candidate.2.2.2.1
  have reused : committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) := by
    change _ ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T))
    rw [Round37.produced_at]
    exact List.mem_flatMap.mpr ⟨v,invoked,candidate.2.2.2.2⟩
  have built := (coreResult.resolve_left collision) kind candidate.2.2.1 reused
    v invoked candidate.2.2.2.2
  have wf := (Round51.wellformed_member H T good v invoked).2
  obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  have included := Round50.operational_shared_log H n c sample runs code provider law nc pc adv
    D AspisR33.dV_aspisR33 v invoked
  have consistent : ∀ av ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
      av.2 = H av.1 := fun av mem => FS.eval_consistent H _ av (included.subset mem)
  have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
    rw [← projection]; exact accepted.1
  obtain ⟨p',pathQueries,parsed,paths⟩ := Round51.accepted_paths D (VisitTrace.erase G) H accept
  have out : z.2.1.1 = (eval H (VisitTrace.erase G)).2 := by
    have same := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T)
    simpa [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using same
  have actualParse : AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p := by
    have cp := candidate.1
    change AspisOneTx.parseSummed z.2.1.1.forgery.stored = some p at cp
    rw [← out]
    exact cp
  have parseEq : p' = p := Option.some.inj (parsed.symm.trans actualParse)
  subst p'
  -- Only authenticated leaf addresses are exported here. pathQueries is the
  -- internal accepted-path witness; no equality with decoded q is assumed or
  -- needed for the address-only semantic arms.
  have align (pos : Nat) (posBound : pos < 22) :
      ∃ ap : Path (BinMultiproof.slots 18 (index pathQueries kind pos)),
        Round55.BuildRoute b (BinMultiproof.slots 18 (index pathQueries kind pos)) (leaf p kind pos)
          (inputTrace H ap (H (leaf p kind pos))) := by
    obtain ⟨ap,root,reads⟩ := paths kind candidate.2.2.1 pos posBound
    rw [← projection] at reads
    have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos candidate.2.2.1 posBound).1
    have route := Round55.build_alignment iv Q H (eval H (VisitTrace.erase T)) (FS.eval_consistent H _)
      (budget H) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
      b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
      (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
    rw [← leafEq] at route
    rcases route with route | bad
    · exact ⟨ap,route⟩
    · exact False.elim (collision bad)
  obtain ⟨ap0,route0⟩ := align 0 (by omega)
  have heightEq : height = 18 := by
    simpa only [BinMultiproof.slots_length] using
      (Round55.route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
  subst height
  refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,?_,?_⟩
  · intro pos bound
    obtain ⟨ap,route⟩ := align pos bound
    have aligned := Round55.opening_alignment H v.publicInput v.history v.call.privateRun
      consistent k id t _ b valid (index pathQueries kind pos) (by
        have bound := (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).isLt
        change (if kind = 2 then (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val / 4
          else (pathQueries ⟨pos%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
        split <;> omega) _ _ route
    obtain ⟨j,l,fallback,pole,commit,origin,mem,hi,hr,position,addr,label,event,received,owner⟩ := aligned.1
    have read := actual_leaf_read H x0 n c sample runs code wfCode provider law nc pc adv D k v candidate.2.2.2.1 j t l fallback pole commit origin event
    refine ⟨j,l,hi,hr,addr,mem,read,?_⟩
    simpa only [hi,addr] using leaf_classification H x0 n c sample runs code wfCode provider law nc pc adv D k v candidate.2.2.2.1 j t l read
  · intro pos bound reuse
    exact ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,pos,bound,reuse⟩
  · intro pos bound outside
    exact ⟨p,q,kind,k,v,id,t,candidate,⟨done,18,rootEvent,marker⟩,pos,bound,outside⟩

#print axioms accepted_witness_composition
end AspisRR.Round90
end
