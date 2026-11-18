import AspisRR95PrefixRoute
import AspisRR95CandidateWitness

/-! Unmatched-root routing at an actual non-honest root-bearing query cut.
No new security event, probability law, or implementation join is introduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round95
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round57 Round61 Round84
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- Every accepted reused-root candidate and every actual non-honest query
cut carrying that root in an EXISTING parsed-target position. "Unmatched"
means absence from the unchanged drawn observer of every call before f.
The conclusion exposes the exact leaf predicates, instance and opening.
Fresh prediction goes to the existing Coll; no new event is defined here. -/
theorem unmatched_root (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H G [] [], Round80.NonHonest f.origin →
      (∃ target : Fin 5, BinRawByteCollisionTargets.pred target f.address = some (committedRoot p kind)) →
      (∀ w ∈ f.beforeCalls, committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots) →
      (∃ (id : CommitmentId) (t : Tree) (pos : Nat),
        Round56.Instance v id t (committedRoot p kind) ∧ pos < 22 ∧
        (Round80.OutsideAt2 z v id t (leaf p kind pos) ∨ Round56.ReuseAt z id (leaf p kind pos))) ∨
      Round67.DuplicateHonestLeaf z ∨ Round56.Collision iv Q z := by
  intro G T z honest budget accepted p q kind k v candidate f atCut nonHonest target unmatched
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T))
  · exact Or.inr (Or.inr ((Round56.collision_actual iv Q T H).mpr collision))
  obtain ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,_,_⟩ :=
    (candidate_witness_composition H x0 iv n c Q sample runs code honest.1 provider law nc pc adv D coins
      budget accepted p q kind k v candidate).resolve_left
        (fun bad => collision ((Round56.collision_actual iv Q T H).mp bad))
  obtain ⟨j,l,hi,hr,addr,mem,leafRead,_⟩ := leaves 0 (by omega)
  have outside : f.origin ≠ .simulator := by rcases nonHonest with h | h <;> simp [h]
  obtain ⟨before,after,split,prior⟩ := Round73.occurrence_cut H G [] [] f atCut outside
  have unpub : ¬ Published before (committedRoot p kind) := by
    rintro ⟨x,h,call,published,drawn⟩
    have prior' : f.beforeCalls.map invocationData = Round57.calls before := by simpa using prior
    rw [← prior'] at published
    obtain ⟨w,wm,eq⟩ := List.mem_map.mp published
    have wx := congrArg Prod.fst eq
    have wh := congrArg (fun d => d.2.1) eq
    have wc := congrArg (fun d => d.2.2) eq
    exact unmatched w wm (by simpa only [invocationData,wx,wh,wc] using drawn)
  have actual := operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33
  have rawEq : raw (scan H T) = z.1 := actual.2
  have tail : ∃ tail, scan H T = before ++ .outside f.origin f.address f.answer :: tail := by
    simp only [T,VisitTrace.experiment,scan_seq]
    exact ⟨after ++ scan H (VisitTrace.seq (VisitTrace.lift .verifier
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (eval H (VisitTrace.erase G)).2.forgery))
      (fun a => .done ((eval H (VisitTrace.erase G)).2,a))),by rw [split]; simp [scan_seq,List.append_assoc]⟩
  obtain ⟨tail,whole⟩ := tail
  have logSplit : z.1 = raw before ++ (f.address,f.answer) :: raw tail := by
    rw [← rawEq,whole,raw_append]; rfl
  have frameAt : z.1[(raw before).length]? = some (f.address,f.answer) := by
    rw [logSplit]; simp
  have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
    rw [congrArg Prod.fst (run_projection H T)]; exact FS.eval_consistent H _
  have included := operational_shared_log H n c sample runs code provider law nc pc adv
    D AspisR33.dV_aspisR33 v (List.mem_of_getElem? candidate.2.2.2.1)
  have included' : (Round49.sharedLog v.publicInput v.history v.call.privateRun).Sublist z.1 := by
    rw [congrArg Prod.fst (run_projection H T)]; exact included
  have rootRead := Round80.build_recorded H v.publicInput v.history v.call.privateRun z.1 consistent
    included' id t (committedRoot p kind) b 0 valid
  obtain ⟨target,parsedTarget⟩ := target
  have offView : ¬ BinCombinedMerkleCollision.Coll iv Q (z.1,z.2.1) := by
    change ¬ BinCombinedMerkleCollision.Coll iv Q ((run H T).1,(run H T).2.1)
    rw [run_projection H T]; exact collision
  have rootBefore := AllAddressCollisionTrace.parsed_target_after iv BinRawByteCollisionTargets.pred H z.1 Q
    consistent (by rw [congrArg Prod.fst (run_projection H T)]; exact budget H)
    offView
    target (Round80.buildAddress b) f.address
    (List.mem_map.mpr ⟨_,rootRead.1,rfl⟩)
    (List.mem_map.mpr ⟨_,List.mem_of_getElem? frameAt,rfl⟩)
    (by rw [rootRead.2,rootEq]; exact parsedTarget)
  have leafBefore := Round80.leaf_before_root iv Q H (eval H (VisitTrace.erase T))
    (FS.eval_consistent H _) (budget H) collision v.publicInput v.history v.call.privateRun
    included id t (committedRoot p kind) b 0 j l valid mem
  have indexBound : firstIdx l.address z.1 < (raw before).length := by
    have frameBound := firstIdx_le_at z.1 f.address f.answer (raw before).length frameAt
    rcases leafBefore with eq | before
    · rw [eq]; exact lt_of_lt_of_le rootBefore.2 frameBound
    · have before' : Before z.1 l.address (Round80.buildAddress b) := by
        rw [congrArg Prod.fst (run_projection H T)]; exact before
      exact lt_of_lt_of_le (lt_trans before'.2 rootBefore.2) frameBound
  obtain ⟨_,_,fallback,pole,commit,origin,atEvent,_⟩ :=
    covered_leaf_receipt v.publicInput v.history v.call.privateRun id t (committedRoot p kind) b 0 j l valid mem
  have saved : Round49.Saved v.call.privateRun t l :=
    ⟨fallback,pole,commit,origin,List.mem_of_getElem? atEvent⟩
  have width := accepted_leaf_width z.2.1.1.forgery.stored p candidate.1 kind 0 candidate.2.2.1 (by omega) l addr
  have route := prefix_leaf_route H x0 n c sample runs code honest.1 provider law nc pc adv D before after
    f.origin f.address f.answer split k v t (Round58.slotTree kind) j l (committedRoot p kind)
    candidate.2.2.2.1 candidate.2.2.2.2 unpub honest.2 saved width leafRead indexBound
  rcases route with outside | duplicate
  · left
    refine ⟨id,t,0,⟨done,18,rootEvent,marker⟩,by omega,Or.inl ?_⟩
    simpa only [hi,addr] using outside
  · exact Or.inr (Or.inl duplicate)

/-- The same result packaged in the existing semantic events; no new event. -/
theorem unmatched_root_events (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H G [] [], Round80.NonHonest f.origin →
      (∃ target : Fin 5, BinRawByteCollisionTargets.pred target f.address = some (committedRoot p kind)) →
      (∀ w ∈ f.beforeCalls, committedRoot p kind ∉ (Round47.drawn w.publicInput w.history w.call).roots) →
      Round80.Outside2 D z ∨ Round56.Reuse D z ∨
        Round67.DuplicateHonestLeaf z ∨ Round56.Collision iv Q z := by
  intro G T z honest budget accepted p q kind k v candidate f cut origin target unmatched
  rcases unmatched_root H x0 iv n c Q sample runs code provider law nc pc adv D coins honest budget accepted
      p q kind k v candidate f cut origin target unmatched with ⟨id,t,pos,inst,pb,outside | reuse⟩ | duplicate | coll
  · exact Or.inl ⟨p,q,kind,k,v,id,t,candidate,inst,pos,pb,outside⟩
  · exact Or.inr (Or.inl ⟨p,q,kind,k,v,id,t,candidate,inst,pos,pb,reuse⟩)
  · exact Or.inr (Or.inr (Or.inl duplicate))
  · exact Or.inr (Or.inr (Or.inr coll))

#print axioms unmatched_root
#print axioms unmatched_root_events
end AspisRR.Round95
end
