import AspisRR324Blocks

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
open AspisRR.Round323 AspisRR.Round311
attribute [local instance] Classical.propDecidable

/-- The block boundary is exactly the counted prefix and its verifier pass. -/
theorem blocksAt_boundary {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (inp : Input)
    (hi : (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    blockBoundary (blocksAt sample code nc pc D d H C j h) i =
      some ((eval H (countedSegmentAt sample code nc pc D d C j h i)).1 ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1,
        (inp,(eval H (AspisR33.HitMass.verifier D d inp)).2)) := by
  induction C generalizing j h i with
  | stop => simp [countedSegmentAt,eval] at hi
  | ask a f ih =>
      simp only [countedSegmentAt,eval] at hi ⊢
      simp only [blocksAt,blockBoundary,ih (H a) _ _ _ hi,Option.map_some]
      simp only [List.singleton_append,List.cons_append]
  | call f ih =>
      simp only [countedSegmentAt,eval_bind,track_eval] at hi ⊢
      simp only [blocksAt,blockBoundary,ih _ _ _ _ hi,Option.map_some]
      simp only [List.append_assoc]
  | submit P f ih =>
      cases i with
      | zero =>
          simp only [countedSegmentAt,eval_bind,track_eval,eval,List.append_nil,
            Option.some.injEq] at hi ⊢
          subst inp
          rfl
      | succ i =>
          simp only [countedSegmentAt,eval_bind,track_eval] at hi ⊢
          simp only [blocksAt,blockBoundary,ih _ _ _ _ hi,Option.map_some]
          simp only [List.append_assoc]

/-- The actual campaign entry is the selected canonical block boundary. -/
theorem campaign_entry_blocks (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (i : Nat) (hi : i < k) :
    (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[i]? =
      blockBoundary (blocks node tape C D d H) i := by
  obtain ⟨L,inp,ok,tail,hc,_,_,hp,hL,hok⟩ :=
    campaign_entry_prefix node tape C D d fallback H i hi
  rw [hc]
  change some (L,(inp,ok)) = blockBoundary (blocksAt _ _ _ _ D d H C 0 _) i
  rw [blocksAt_boundary _ _ _ _ D d H C 0 _ i inp hp,hL,hok]

#print axioms blocksAt_boundary
#print axioms campaign_entry_blocks
end AspisRR.Round324
end
