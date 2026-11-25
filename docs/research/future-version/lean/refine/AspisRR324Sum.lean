import AspisRR324Fresh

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
attribute [local instance] Classical.propDecidable

/-- Count fresh failures on campaign views using their indexed prior-visit contexts. -/
def campaignFreshCount {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (contexts : List (List (Invocation SRun)))
    (runs : List RunView) (coins : Coins) : Nat :=
  ((contexts.zip runs).map (fun e => if freshEntry roots fails e.1 e.2 coins then 1 else 0)).sum

/-- Summing the exact event over contextual entries is prefixScore. -/
theorem prefixScore_entries {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (pre bs : List KBlk) (coins : Coins) :
    Round273.prefixScore (fun pre b => if blockFresh roots fails pre b coins then 1 else 0) pre bs =
      ((entries pre bs).map (fun e => if freshEntry roots fails e.1 e.2 coins then 1 else 0)).sum := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp only [Round273.prefixScore,entries,KBlk.isSub,blockFresh,
        Bool.false_eq_true,Bool.true_eq_true,ite_false,ite_true,Nat.zero_add,List.map_cons,List.sum_cons,ih]

/-- The two projections retain every indexed entry, including duplicates. -/
theorem zip_entry_projections (es : List (List (Invocation SRun) × RunView)) :
    (es.map Prod.fst).zip (es.map Prod.snd) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,List.zip_cons_cons,ih]; rfl

/-- The summed comparison is an equality for any explicit extractor event and observer. -/
theorem blockFreshScore_campaign {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : Coins) :
    blockFreshScore roots fails (blocks node tape C D d H) coins =
      campaignFreshCount roots fails ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins := by
  rw [campaign_entries]
  unfold blockFreshScore campaignFreshCount
  rw [zip_entry_projections]
  exact prefixScore_entries roots fails [] _ coins

/-- The unchanged selectedFreshScore, including its cut, equals its campaign failure count. -/
theorem selectedFreshScore_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    Round281.selectedFreshScore (Round272.cut (blocks node tape C D d H)) coins =
      campaignFreshCount Round47.drawn rawFails ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins := by
  rw [Round281.selectedFreshScore_cut,← blockFreshScore_raw]
  exact blockFreshScore_campaign Round47.drawn rawFails node tape C D d fallback H coins

/-- In particular, the requested summed inequality holds with no adversary-content premise. -/
theorem selectedFreshScore_le_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    Round281.selectedFreshScore (Round272.cut (blocks node tape C D d H)) coins ≤
      campaignFreshCount Round47.drawn rawFails ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins :=
  le_of_eq (selectedFreshScore_campaign node tape C D d fallback H coins)

#print axioms prefixScore_entries
#print axioms zip_entry_projections
#print axioms blockFreshScore_campaign
#print axioms selectedFreshScore_campaign
#print axioms selectedFreshScore_le_campaign
end AspisRR.Round324
end
