import AspisRR89ReadCore
import AspisRR77ActualCalls

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.UniformStateFirstHit
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round51 Round55 Round84 Round77
open OraclePortAllSelectedRecoveryC6
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortBatchDraft OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

theorem drawn_answer_logged (x : Public) (h : History) (call : JointCall SRun)
    (replayed : call = Round47.replay x h call.privateRun) (root : State)
    (drawn : root ∈ (Round47.drawn x h call).roots) :
    ∃ a, (a,root) ∈ call.log := by
  obtain ⟨pre,f,v,p,c,o,post,split,value⟩ := Round45.received_query x
    ⟨h.table,[],[],[],false⟩ call.privateRun.erase.events root drawn
  have logged := query_logged x h call.privateRun.erase.events pre post f v p c o split
  rw [← value] at logged
  refine ⟨frameAddress x f,?_⟩
  have logs := congrArg (fun c : JointCall SRun => c.log) replayed
  rw [logs]
  exact logged

/-- EVERY accepted reused drawn root, not just the selected witness, has an
actual completed owning build off Coll under fixed source heights. This is a
conditional operational-model result; it does not establish source conformance
or the joint satisfier. Round62's semantic consumer is deliberately separate. -/
theorem accepted_drawn_core (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ p, AspisOneTx.parseSummed (eval H (VisitTrace.erase G)).2.forgery.stored = some p ∧
      (BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)) ∨
        ∀ kind, kind < 3 → committedRoot p kind ∈ Round47.own T (eval H (VisitTrace.erase T)) →
          ∃ v ∈ (VisitTrace.run H T).2.2.2,
            Round54.BuiltRoot v.call.privateRun (committedRoot p kind)) := by
  intro G T budget accepted
  have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  have accept : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
    rw [← projection]; exact accepted.1
  obtain ⟨p,q,parsed,paths⟩ := accepted_paths D (VisitTrace.erase G) H accept
  refine ⟨p,parsed,?_⟩
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
  · exact Or.inl coll
  right
  intro kind bound reused
  change committedRoot p kind ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T)) at reused
  rw [Round37.produced_at] at reused
  obtain ⟨v,invoked,drawn⟩ := List.mem_flatMap.mp reused
  obtain ⟨weight,supported,_⟩ := VisitTrace.operational_visit_support H n sample
    (Round47.simulator runs) code law nc pc adv D AspisR33.dV_aspisR33 v invoked
  have replayed := supported_replay runs v.publicInput v.history v.call weight supported
  obtain ⟨a,logged⟩ := drawn_answer_logged v.publicInput v.history v.call replayed _ drawn
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp logged
  have initialAgree : TableAgrees H emptyTable := by intro a w hit; cases hit
  have executed := executed_experiment H code D AspisR33.dV_aspisR33 G
    (executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ initialAgree)
  obtain ⟨seed,agree,callEq,logEq⟩ := executed_member H code T executed v invoked
  have classified := honest.2 seed v.publicInput v.history H i a (committedRoot p kind)
  dsimp only at classified
  rw [complete_agrees H v.history.table agree,callEq,logEq] at classified
  obtain ⟨k,hk,_⟩ := classified read
  have included := operational_shared_log H n c sample runs code provider law nc pc adv
    D AspisR33.dV_aspisR33 v invoked
  have logMem : (a,committedRoot p kind) ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun := by
    change _ ∈ v.history.log ++ (Round47.replay v.publicInput v.history v.call.privateRun).log
    rw [← replayed]
    exact List.mem_append_right _ logged
  have wfVisits : WellFormedVisits H T := by
    apply wellformed_seq H _ _ (wellformed_game H sample code
      (retained code honest).1.1.1.1 nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩ initialAgree)
    apply wellformed_lift
    trivial
  have good := (wellformed_member H T wfVisits v invoked).2
  obtain ⟨path,root,recorded⟩ := paths kind bound 0 (by omega)
  rw [← projection] at recorded
  have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind 0 bound (by omega)).1
  have sourceReads : RecordedInputs H (eval H (VisitTrace.erase T)).1
      (BinMerkle32Leaf.fullTrace H path
        (BinMerkle32Leaf.leafInput (tag kind) (OraclePortPackedChoiceC4.payload p kind 0) (salt p kind 0))) := by
    rw [← leafEq]; exact recorded
  have result := read_answer_completed iv Q H (eval H (VisitTrace.erase T))
    (FS.eval_consistent H _) (budget H) v.publicInput v.history v.call included good
    v.call.log i a (committedRoot p kind) k hk (included.subset logMem)
    (tag kind) (OraclePortPackedChoiceC4.payload p kind 0) (salt p kind 0)
    (BinMultiproof.slots 18 (index q kind 0)) (BinMultiproof.slots_length _ _) path sourceReads
    (by rw [← leafEq]; exact root)
  exact ⟨v,invoked,result.resolve_right coll⟩

#print axioms drawn_answer_logged
#print axioms accepted_drawn_core
end AspisRR.Round89
end
