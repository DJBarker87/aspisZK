import AspisRR163Selected
import AspisRR163Masses

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] sample inputs readAll callCode campaign

/-- Each returned call has a genuine complete height-18 saved tree. -/
theorem call_nonempty (H : Bytes → State) (h : History) (agree : TableAgrees H h.table) :
    ∃ (l : Leaf) (e : Nat) (root : State),
      Round49.Saved (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun .C1 l ∧
      l.instanceId.attempt = h.replies.length ∧
      (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun.eventAt (Round89.cellCount 18) =
        some (.treeBuilt l.instanceId .C1 18 e root) ∧
      (Round71.openings (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun).length = 2 := by
  let b := base h.replies.length
  let root := Round163Core.indexedValue (salts h) b H 18 0
  let l := Round163Core.indexedLeaf (salts h) b 0 (H (Round163Core.indexedAddress (salts h) b 0)) root
  have shaped := Round163Core.source_shape (salts h) b 18 H Round155.fixedPublic
    Round155.fixed_public_source h agree
  refine ⟨l,(Round163Core.indexedBuild (salts h) b H root 18 0 0).event,root,?_,rfl,?_,?_⟩
  · simpa only [callCode,Round163Core.publishedCode] using shaped.2.2.1
  · simpa only [callCode,Round163Core.publishedCode,l,Round163Core.indexedLeaf,Round89.uniformLeaf,b,root] using shaped.2.1
  · have len := congrArg List.length shaped.2.2.2.1
    simpa only [callCode,Round163Core.publishedCode,b,List.length_cons,List.length_nil] using len

theorem two_source_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ (v w : Invocation SRun) (l m : Leaf) (e d : Nat) (root other : State),
      (run H (campaign f D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1 ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt l.instanceId .C1 18 e root) ∧
      w.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt m.instanceId .C1 18 d other) ∧
      (Round71.openings v.call.privateRun).length = 2 ∧
      (Round71.openings w.call.privateRun).length = 2 := by
  obtain ⟨l,e,root,sl,il,cl,ol⟩ := call_nonempty H (firstHistory H) (histories_agree H).1
  obtain ⟨m,d,other,sm,im,cm,om⟩ := call_nonempty H (nextHistory H) (histories_agree H).2
  rw [(ledger_lengths H).1] at il
  rw [(ledger_lengths H).2] at im
  refine ⟨_,_,l,m,e,d,root,other,(actual f D H).2.2,?_,?_,il,im,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [firstTrack,track_eval] using sl
    | simpa only [secondTrack,track_eval] using sm
    | simpa only [firstTrack,track_eval] using cl
    | simpa only [secondTrack,track_eval] using cm
    | simpa only [firstTrack,track_eval] using ol
    | simpa only [secondTrack,track_eval] using om

/-- The same campaign meets the new salt premise, has two saved source calls,
an actual selected verifier cut, and positive new-statement acceptance. -/
theorem real_shaped_satisfier (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    Round160.FreshSaltInventory (T D) N address coord ∧
    (∀ H, ∃ (v w : Invocation SRun) (l m : Leaf),
      (run H (T D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1) ∧
    (∃ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T D) [] [])[j]? = some cut ∧ cut.origin = .verifier ∧
      Round110.selector (Round105.prefixOfCut cut) = some s ∧
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 = 1) ∧
    0 < mass (T D) (fun z => z.2.1.2 = true) ∧ 0 < mass (T D) (reused (T D) coins) := by
  refine ⟨fresh_inventory (Round158.acceptedInput D) D,?_,?_,
    lt_of_lt_of_le delta_positive (positive_acceptance D coins).1,
    lt_of_lt_of_le delta_positive (positive_acceptance D coins).2⟩
  · intro H
    obtain ⟨v,w,l,m,e,d,root,other,calls,sl,sm,il,im,_⟩ := two_source_calls (Round158.acceptedInput D) D H
    exact ⟨v,w,l,m,calls,sl,sm,il,im⟩
  · obtain ⟨H,j,cut,s,hit,origin,_,chosen,k,_⟩ := selected_cut (Round158.acceptedInput D) D
    exact ⟨H,j,cut,s,hit,origin,chosen,k⟩

#print axioms call_nonempty
#print axioms two_source_calls
#print axioms real_shaped_satisfier
end AspisRR.Round163
end
