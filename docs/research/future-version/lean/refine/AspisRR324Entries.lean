import AspisRR324Reuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round324
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round311
attribute [local instance] Classical.propDecidable

/-- Per-submission cumulative views paired with the visits preceding that submission. -/
def entries (pre : List KBlk) : List KBlk → List (List (Invocation SRun) × RunView)
  | [] => []
  | b :: bs => match b with
    | .sub L inp ok V =>
        (pre.flatMap KBlk.vis,(pre.flatMap KBlk.log ++ L ++ V,(inp,ok))) :: entries (pre ++ [b]) bs
    | _ => entries (pre ++ [b]) bs

theorem entries_length (pre bs : List KBlk) :
    (entries pre bs).length = (bs.filter KBlk.isSub).length := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [entries,ih,fs_adv,fs_call,fs_sub,List.length_cons]

/-- Projecting a contextual entry recovers exactly the counted block boundary. -/
theorem entries_get_view (pre bs : List KBlk) (i : Nat) :
    ((entries pre bs).map Prod.snd)[i]? =
      (blockBoundary bs i).map (fun r => (pre.flatMap KBlk.log ++ r.1,r.2)) := by
  induction bs generalizing pre i with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | adv A =>
        simp only [entries,ih,blockBoundary,Option.map_map]
        congr 1
        funext r
        simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,KBlk.log,
          List.append_nil,List.append_assoc,Function.comp_apply]
    | call S A v =>
        simp only [entries,ih,blockBoundary,Option.map_map]
        congr 1
        funext r
        simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,KBlk.log,
          List.append_nil,List.append_assoc,Function.comp_apply]
    | sub L inp ok V =>
        cases i with
        | zero => simp only [entries,List.map_cons,List.getElem?_cons_zero,blockBoundary,Option.map_some,List.append_assoc]
        | succ i =>
            simp only [entries,List.map_cons,List.getElem?_cons_succ,ih,blockBoundary,Option.map_map]
            congr 1
            funext r
            simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,KBlk.log,
              List.append_nil,List.append_assoc,Function.comp_apply]

/-- At an indexed selected block, both the view and prior visits are exact. -/
theorem entries_selected (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    (entries [] (pre ++ KBlk.sub L inp ok V :: post))[(pre.filter KBlk.isSub).length]? =
      some (pre.flatMap KBlk.vis,(pre.flatMap KBlk.log ++ L ++ V,(inp,ok))) := by
  have general : ∀ (acc : List KBlk),
      (entries acc (pre ++ KBlk.sub L inp ok V :: post))[(pre.filter KBlk.isSub).length]? =
        some ((acc ++ pre).flatMap KBlk.vis,
          ((acc ++ pre).flatMap KBlk.log ++ L ++ V,(inp,ok))) := by
    induction pre with
    | nil => intro acc; simp only [List.nil_append,List.filter_nil,List.length_nil,entries,
        List.getElem?_cons_zero,List.append_nil]
    | cons b pre ih =>
        intro acc
        cases b <;> simp only [List.cons_append,entries,fs_adv,fs_call,fs_sub,List.length_cons,
          List.getElem?_cons_succ,ih,List.append_assoc,List.cons_append,List.nil_append]
  simpa only [List.nil_append] using general []

/-- All campaign views, in order, equal the canonical per-submission views. -/
theorem campaign_entries (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) :
    (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 =
      (entries [] (blocks node tape C D d H)).map Prod.snd := by
  have hk := (blocks_run node tape C D d H).2.2.2
  have hlen := RoundKS2.camp_length D d (prodNK node tape C D d fallback) H k [] []
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · rw [campaign_entry_blocks node tape C D d fallback H i hi,entries_get_view]
    simp only [List.flatMap_nil,List.nil_append]
    change _ = (blockBoundary (blocks node tape C D d H) i).map id
    simp only [Option.map_id,id_eq]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none]
    simp only [List.length_map,entries_length,hk]
    omega

#print axioms entries_length
#print axioms entries_get_view
#print axioms entries_selected
#print axioms campaign_entries
end AspisRR.Round324
end
