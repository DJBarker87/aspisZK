import AspisRR69AcceptedPositions
import AspisRR90FirstDefinerCases

/-! Accepted decoded path witness, retaining the deterministic decoder link.
This proves no distinct-choice law, folded pullback or counting transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round91
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortAllSelectedRecoveryC6
open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx Round69
attribute [local instance] Classical.propDecidable

/-- Minimal all-opening interface in the complete accepted context. The
selected invocation, build and decoded vector are retained simultaneously.
No new charged event or honest-code clause is introduced. -/
theorem accepted_positions (H : Bytes → State) (iv : State) (n c Q : Nat)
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
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      ∃ (id : CommitmentId) (t : Tree),
        Round56.Instance v id t (committedRoot p kind) ∧ Covered' z q kind id := by
  intro G T z budget accepted noMissing noCollision noDuplicate
  let J := Round56.oracle z
  have sameRun : VisitTrace.run J T = z := Round37.replay_run T H
  have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
    rw [← run_projection J T,← run_projection H T,sameRun]
  have acceptedJ : RootSplit.ReusedAccept (Round47.own T)
      (eval J (VisitTrace.erase T)) coins := by rw [replay]; exact accepted
  have noCollJ : ¬ BinCombinedMerkleCollision.Coll iv Q (eval J (VisitTrace.erase T)) := by
    rw [replay]
    exact fun h => noCollision ((Round56.collision_actual iv Q T H).mpr h)
  obtain ⟨p,q,kind,k,v,candidate⟩ := Round56.accepted_candidate D G H coins accepted
  have candidateJ : Round56.Candidate D (VisitTrace.run J T) p q kind k v := by
    rw [sameRun]; exact candidate
  have good : WellFormedVisits J T := by
    apply wellformed_seq J _ _ (wellformed_game J sample code honest.1.1.1.1 nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply wellformed_lift; trivial
  have structured : StructuredVisits J T := by
    apply structured_seq J _ _ (structured_game J sample code honest.1.1.2 nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply structured_lift; trivial
  have invoked := List.mem_of_getElem? candidateJ.2.2.2.1
  obtain ⟨coreP,coreParse,coreResult⟩ := Round90.accepted_drawn_invocation J iv n c Q
    sample runs code honest provider law nc pc adv D coins budget acceptedJ
  have sameParse : coreP = p := by
    have out : (VisitTrace.run J T).2.1.1 = (eval J (VisitTrace.erase G)).2 := by
      have same := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection J T)
      simpa [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval] using same
    have parsed := candidateJ.1
    change AspisOneTx.parseSummed (VisitTrace.run J T).2.1.1.forgery.stored = some p at parsed
    rw [out] at parsed
    exact Option.some.inj (coreParse.symm.trans parsed)
  subst coreP
  have reused : committedRoot p kind ∈ Round47.own T (eval J (VisitTrace.erase T)) := by
    change _ ∈ Round37.produced T Round47.drawn (eval J (VisitTrace.erase T))
    rw [Round37.produced_at]
    exact List.mem_flatMap.mpr ⟨v,invoked,candidateJ.2.2.2.2⟩
  have built := (coreResult.resolve_left noCollJ) kind candidateJ.2.2.1 reused
    v invoked candidateJ.2.2.2.2
  have wf := (wellformed_member J T good v invoked).2
  obtain ⟨done,id,t,height,rootEvent,marker⟩ := built
  obtain ⟨b,eventEq,rootEq,valid,_⟩ := wf.2.2 done id t height rootEvent _ marker
  have included := operational_shared_log J n c sample runs code provider law nc pc adv
    D AspisR33.dV_aspisR33 v invoked
  have consistent : ∀ av ∈ Round49.sharedLog v.publicInput v.history v.call.privateRun,
      av.2 = J av.1 := fun av mem => FS.eval_consistent J _ av (included.subset mem)
  have projection := VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G
  have accept : (eval J (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true := by
    rw [← projection]; exact acceptedJ.1
  obtain ⟨p',pathQueries,parsed,query,paths⟩ := paths_with_query D (VisitTrace.erase G) J accept
  have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
    have projected := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection J T).symm
    simpa only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval,sameRun] using projected
  have parseEq : p' = p := by
    apply Option.some.inj
    rw [← parsed,out]
    exact candidate.1
  subst p'
  have decoded : Round56.queries D z = some pathQueries := by
    simpa only [Round56.queries,out,J] using query
  have queryEq : pathQueries = q := Option.some.inj (decoded.symm.trans candidate.2.1)
  subst pathQueries
  have align (pos : Nat) (posBound : pos < 22) :
      ∃ ap : Path (BinMultiproof.slots 18 (index q kind pos)),
        Round55.BuildRoute b (BinMultiproof.slots 18 (index q kind pos)) (leaf p kind pos)
          (inputTrace J ap (J (leaf p kind pos))) := by
    obtain ⟨ap,root,reads⟩ := paths kind candidate.2.2.1 pos posBound
    rw [← projection] at reads
    have leafEq := (AspisOneTx.leaf_fields_summed _ p parsed kind pos candidate.2.2.1 posBound).1
    have route := Round55.build_alignment iv Q J (eval J (VisitTrace.erase T)) (FS.eval_consistent J _)
      (budget J) v.publicInput v.history v.call.privateRun included id t (committedRoot p kind)
      b 0 valid (tag kind) (OraclePortPackedChoiceC4.payload p kind pos) (salt p kind pos) ap
      (by rw [← leafEq]; exact reads) (by rw [← leafEq]; exact root.trans rootEq.symm)
    rw [← leafEq] at route
    rcases route with route | bad
    · exact ⟨ap,route⟩
    · exact False.elim (noCollJ bad)
  obtain ⟨ap0,route0⟩ := align 0 (by omega)
  have heightEq : height = 18 := by
    simpa only [BinMultiproof.slots_length] using
      (Round55.route_positions v.publicInput v.history v.call.privateRun k id t _ b 0 route0 valid).1
  subst height
  refine ⟨p,q,kind,k,v,candidate,id,t,⟨done,18,rootEvent,marker⟩,?_⟩
  intro pos
  obtain ⟨ap,route⟩ := align pos.val pos.isLt
  have aligned := Round55.opening_alignment J v.publicInput v.history v.call.privateRun
    consistent k id t _ b valid (index q kind pos.val) (by
      have bound := (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).isLt
      change (if kind = 2 then (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val / 4
        else (q ⟨pos.val%22,Nat.mod_lt _ (by omega)⟩).val) < 2^18
      split <;> omega) _ _ route
  obtain ⟨j,l,fallback,pole,commit,origin,mem,hi,hr,position,addr,label,event,received,owner⟩ := aligned.1
  have readJ := Round90.actual_leaf_read J v.publicInput n c sample runs code honest.1.1.1.1 provider law
    nc pc adv D k v candidateJ.2.2.2.1 j t l fallback pole commit origin event
  have known : Round59.KnownLabel z.2.2.2 id l.label := by
    rcases Round64.information_or_missing2 J G D p q kind k v id t j pos.val l
      candidateJ ⟨done,18,rootEvent,marker⟩ acceptedJ.1 pos.isLt readJ hi hr addr with known | missing
    · have result := (Round59.known_label_exact J T id l.label).mpr known
      rw [sameRun] at result
      exact result
    · rw [sameRun] at missing
      exact False.elim (noMissing missing)
  obtain ⟨a,w,m,bound,hit,visible,mi,ml⟩ := known
  have wmem : w ∈ (VisitTrace.run J T).2.2.2 := by
    rw [sameRun]; exact List.mem_of_getElem? hit
  obtain ⟨u,s,saved,si,sp,sl⟩ := visible_save w m
    (structured_member J T structured w wmem) visible
  have sLogged := (operational_shared_log J n c sample runs code provider law nc pc adv
    D AspisR33.dV_aspisR33 w wmem).subset
    (saved_log _ _ _ (wellformed_member J T good w wmem).2 u s saved)
  have localRead := commit_logged v.publicInput v.history v.call.privateRun j t l
    fallback pole commit origin event
  rw [addr,received,← label] at localRead
  have lLogged : (l.address,l.label) ∈ (eval J (VisitTrace.erase T)).1 :=
    included.subset (by simpa only [addr] using localRead)
  have sValue : s.label = J s.address := FS.eval_consistent J _ _ sLogged
  have lValue : l.label = J l.address := by simpa only [addr] using label
  have equalAddress : s.address = l.address := by
    rcases recorded_equal_or_collision iv Q J (eval J (VisitTrace.erase T))
      (FS.eval_consistent J _) (budget J) s.address l.address
      (by simpa only [sValue] using sLogged)
      (by simpa only [lValue] using lLogged)
      (sValue.symm.trans ((sl.trans ml).trans lValue)) with eq | coll
    · exact eq
    · exact False.elim (noCollJ coll)
  have savedOwner : Round49.Saved v.call.privateRun t l :=
    ⟨fallback,pole,commit,origin,List.mem_of_getElem? event⟩
  have coordinates := Round67.saved_coordinates z u t s l noDuplicate
    ⟨w,List.mem_of_getElem? hit,saved⟩
    ⟨v,List.mem_of_getElem? candidate.2.2.2.1,savedOwner⟩ equalAddress
  have samePosition : s.position = l.position :=
    congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) coordinates
  exact ⟨a,w,m,bound,hit,visible,mi,sp.symm.trans (samePosition.trans position)⟩

#print axioms accepted_positions
end AspisRR.Round91
end
