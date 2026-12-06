import AspisRR307Entry

/-! A structural length criterion for the selected campaign boundary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round308
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round297

/-- Two prefixes of the same list with equal lengths are equal. -/
theorem prefix_eq_of_length {α : Type} (a b x y : List α)
    (h : a ++ x = b ++ y) (hlen : a.length = b.length) : a = b := by
  have ht := congrArg (List.take a.length) h
  simpa [List.take_append, hlen] using ht

/-- Once the boundary lengths agree, the selected entry has exactly the block prefix. -/
theorem campaign_selected_boundary {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (hs : (run H (genNK tape C D)).2.1.subs =
      (pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec)
    (hl : (run H (genNK tape C D)).1 =
      (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.log)
    (hi : (pre.filter KBlk.isSub).length < k)
    (hlen : ∀ log tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[(pre.filter KBlk.isSub).length]? = some (log, (inp, ok)) →
      (run H (genNK tape C D)).1 = log ++ tail →
      log.length = (pre.flatMap KBlk.log ++ L ++ V).length) :
    (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
      k [] [])).2[(pre.filter KBlk.isSub).length]? =
        some (pre.flatMap KBlk.log ++ L ++ V, (inp, ok)) := by
  obtain ⟨log, tail, hc, hp⟩ := Round307.campaign_selected_record
    tape C D fallback H pre post L V inp ok hs hi
  have hflat : (run H (genNK tape C D)).1 =
      (pre.flatMap KBlk.log ++ L ++ V) ++ post.flatMap KBlk.log := by
    simpa [List.flatMap_append, KBlk.log, List.append_assoc] using hl
  have he := prefix_eq_of_length log (pre.flatMap KBlk.log ++ L ++ V) tail
    (post.flatMap KBlk.log) (hp.symm.trans hflat) (hlen log tail hc hp)
  simpa [he] using hc

#print axioms prefix_eq_of_length
#print axioms campaign_selected_boundary
end AspisRR.Round308
end
