import AspisRR168Operational
import AspisRR168End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] sample inputs readAll callCode campaign

/-- Each returned call has a genuine complete height-18 saved tree. -/
theorem call_nonempty (seedTape : Nat → State) (H : Bytes → State) (h : History) (agree : TableAgrees H h.table) :
    ∃ (l : Leaf) (e : Nat) (root : State),
      Round49.Saved (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun .C1 l ∧
      l.instanceId.attempt = h.replies.length ∧
      (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun.eventAt (Round89.cellCount 18) =
        some (.treeBuilt l.instanceId .C1 18 e root) ∧
      (Round71.openings (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun).length = 2 := by
  let b := base h.replies.length
  let root := Round163Core.indexedValue ((salts seedTape) h) b H 18 0
  let l := Round163Core.indexedLeaf ((salts seedTape) h) b 0 (H (Round163Core.indexedAddress ((salts seedTape) h) b 0)) root
  have shaped := Round163Core.source_shape ((salts seedTape) h) b 18 H Round155.fixedPublic
    Round155.fixed_public_source h agree
  refine ⟨l,(Round163Core.indexedBuild ((salts seedTape) h) b H root 18 0 0).event,root,?_,rfl,?_,?_⟩
  · simpa only [callCode,Round163Core.publishedCode] using shaped.2.2.1
  · simpa only [callCode,Round163Core.publishedCode,l,Round163Core.indexedLeaf,Round89.uniformLeaf,b,root] using shaped.2.1
  · have len := congrArg List.length shaped.2.2.2.1
    simpa only [callCode,Round163Core.publishedCode,b,List.length_cons,List.length_nil] using len

theorem two_source_calls (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ (v w : Invocation SRun) (l m : Leaf) (e d : Nat) (root other : State),
      (run H ((campaign seedTape) f D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1 ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt l.instanceId .C1 18 e root) ∧
      w.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt m.instanceId .C1 18 d other) ∧
      (Round71.openings v.call.privateRun).length = 2 ∧
      (Round71.openings w.call.privateRun).length = 2 := by
  obtain ⟨l,e,root,sl,il,cl,ol⟩ := (call_nonempty seedTape) H ((firstHistory seedTape) H) ((histories_agree seedTape) H).1
  obtain ⟨m,d,other,sm,im,cm,om⟩ := (call_nonempty seedTape) H ((nextHistory seedTape) H) ((histories_agree seedTape) H).2
  rw [((ledger_lengths seedTape) H).1] at il
  rw [((ledger_lengths seedTape) H).2] at im
  refine ⟨_,_,l,m,e,d,root,other,((actual seedTape) f D H).2.2,?_,?_,il,im,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [firstTrack,track_eval] using sl
    | simpa only [secondTrack,track_eval] using sm
    | simpa only [firstTrack,track_eval] using cl
    | simpa only [secondTrack,track_eval] using cm
    | simpa only [firstTrack,track_eval] using ol
    | simpa only [secondTrack,track_eval] using om

#print axioms call_nonempty
#print axioms two_source_calls
end AspisRR.Round168.Fixed

namespace AspisRR.Round168
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable

theorem positive_acceptance (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) :
    Fixed.delta ≤ mass (T coins D) (fun z => z.2.1.2 = true) ∧
    Fixed.delta ≤ mass (T coins D) (reused (T coins D) extractorCoins) := by
  simpa only [T,campaign_eq,Fixed.T] using
    Fixed.positive_acceptance (expand (decodeCoins coins)) D extractorCoins

theorem average_positive_acceptance (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) :
    0 < averageMass (fun coins => T coins D) (fun _ z => z.2.1.2 = true) ∧
    0 < averageMass (fun coins => T coins D) (fun coins => reused (T coins D) extractorCoins) := by
  have accept := mean_mono (fun coins => (positive_acceptance coins D extractorCoins).1)
  have reuse := mean_mono (fun coins => (positive_acceptance coins D extractorCoins).2)
  rw [mean_const] at accept reuse
  exact ⟨Fixed.delta_positive.trans_le accept,Fixed.delta_positive.trans_le reuse⟩

/-- The secret-tape campaign retains two complete height-18 calls and two
openings in each call, as well as positive new-statement acceptance. -/
theorem source_calls (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ (v w : Invocation SRun) (l m : Leaf) (e d : Nat) (root other : State),
      (run H (T coins D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1 ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt l.instanceId .C1 18 e root) ∧
      w.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt m.instanceId .C1 18 d other) ∧
      (Round71.openings v.call.privateRun).length = 2 ∧
      (Round71.openings w.call.privateRun).length = 2 := by
  rw [T,campaign_eq]
  exact Fixed.two_source_calls (expand (decodeCoins coins)) _ D H

#print axioms positive_acceptance
#print axioms average_positive_acceptance
#print axioms source_calls
end AspisRR.Round168
end
