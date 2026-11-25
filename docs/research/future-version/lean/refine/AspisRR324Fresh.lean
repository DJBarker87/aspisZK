import AspisRR324Entries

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

/-- Selected-block failure at an explicit observer and extractor event. -/
def blockFresh {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (pre : List KBlk) (b : KBlk) (coins : Coins) : Prop :=
  match b with
  | .sub L inp ok V => freshEntry roots fails (pre.flatMap KBlk.vis)
      (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) coins
  | _ => False

def blockFreshScore {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (bs : List KBlk) (coins : Coins) : Nat :=
  Round273.prefixScore (fun pre b => if blockFresh roots fails pre b coins then 1 else 0) [] bs

/-- The generic score specialises to the retained score without changing its event. -/
theorem blockFreshScore_raw (bs : List KBlk) (coins : HonestIdeal.Coins) :
    blockFreshScore Round47.drawn rawFails bs coins = Round281.selectedFreshScore bs coins := by
  have he : (fun pre b => if blockFresh Round47.drawn rawFails pre b coins then 1 else 0) =
      (fun pre b => if Round281.selectedFresh pre b coins then 1 else 0) := by
    funext pre b
    cases b with
    | adv L => rfl
    | call S L v => rfl
    | sub L inp ok V =>
        exact if_congr (selectedFresh_iff_entry pre L V inp ok coins).symm rfl rfl
  exact congrArg (fun f => Round273.prefixScore f [] bs) he

/-- Each in-range submission has the same freshness event at the actual campaign entry. -/
theorem campaign_indexed_fresh {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (i : Nat) (hi : i < k) (coins : Coins) :
    ∃ pre post L V inp ok,
      blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post ∧
      (pre.filter KBlk.isSub).length = i ∧
      (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[i]? =
        some (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) ∧
      (blockFresh roots fails pre (KBlk.sub L inp ok V) coins ↔
        freshEntry roots fails (pre.flatMap KBlk.vis)
          (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) coins) := by
  obtain ⟨log,inp,ok,tail,hc,_,_,hp,hL,hok⟩ :=
    Round323.campaign_entry_prefix node tape C D d fallback H i hi
  have hb := campaign_entry_blocks node tape C D d fallback H i hi
  rw [hc] at hb
  obtain ⟨pre,post,L,V,he,hidx,hlog⟩ := blockBoundary_sound _ i log inp ok hb.symm
  exact ⟨pre,post,L,V,inp,ok,he,hidx,by rw [hlog]; exact hc,Iff.rfl⟩

/-- The unchanged selectedFresh event is transported, including its raw extractor. -/
theorem campaign_indexed_selectedFresh (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (i : Nat) (hi : i < k) (coins : HonestIdeal.Coins) :
    ∃ pre post L V inp ok,
      blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post ∧
      (pre.filter KBlk.isSub).length = i ∧
      (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[i]? =
        some (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) ∧
      (Round281.selectedFresh pre (KBlk.sub L inp ok V) coins ↔
        freshEntry Round47.drawn rawFails (pre.flatMap KBlk.vis)
          (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) coins) := by
  obtain ⟨pre,post,L,V,inp,ok,he,hidx,hc,_⟩ :=
    campaign_indexed_fresh Round47.drawn rawFails node tape C D d fallback H i hi coins
  exact ⟨pre,post,L,V,inp,ok,he,hidx,hc,selectedFresh_iff_entry pre L V inp ok coins⟩

#print axioms blockFreshScore_raw
#print axioms campaign_indexed_fresh
#print axioms campaign_indexed_selectedFresh
end AspisRR.Round324
end
