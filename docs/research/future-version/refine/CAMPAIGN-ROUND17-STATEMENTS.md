# Round 17 boundary statements and axioms

Final successful compiler stdout follows verbatim. This is not an admitted InputImage counterexample.

```text
AspisCampaign.CollisionFinding.conflicting_openings : AspisR1.OraclePortSelectedDraft.opening
      AspisCampaign.CollisionFinding.conflicting 0 =
    List.replicate 832 0 ∧
  AspisR1.OraclePortSelectedDraft.opening AspisCampaign.CollisionFinding.conflicting 1 =
    List.replicate 672 0 ++ 1 :: List.replicate 159 0
'AspisCampaign.CollisionFinding.conflicting_openings' depends on axioms: [propext, Quot.sound]
AspisCampaign.CollisionFinding.conflicting_payloads : AspisR1.OraclePortCompactDraft.slice
    (AspisR1.OraclePortSelectedDraft.opening AspisCampaign.CollisionFinding.conflicting 0) 672 128 ≠
  AspisR1.OraclePortCompactDraft.slice
    (AspisR1.OraclePortSelectedDraft.opening AspisCampaign.CollisionFinding.conflicting 1) 672 128
'AspisCampaign.CollisionFinding.conflicting_payloads' depends on axioms: [propext, Quot.sound]
AspisCampaign.CollisionFinding.pair_budget : ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  FS.firstReads FS.emptyTable (AspisV8R19.MemoizedProgramLaw.eval H AspisCampaign.CollisionFinding.pairProgram).1 ≤ 2
'AspisCampaign.CollisionFinding.pair_budget' depends on axioms: [propext, Quot.sound]
AspisCampaign.CollisionFinding.pair_clean_exists : ∃ H,
  ¬AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv 2
      (AspisV8R19.MemoizedProgramLaw.eval H AspisCampaign.CollisionFinding.pairProgram)
'AspisCampaign.CollisionFinding.pair_clean_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisCampaign.CollisionFinding.inconsistent_pair_without_charged_collision : Function.Injective
    AspisRefine.secondSiblingQueries ∧
  AspisR1.OraclePortSelectedDraft.index AspisRefine.secondSiblingQueries 2 0 =
      AspisR1.OraclePortSelectedDraft.index AspisRefine.secondSiblingQueries 2 1 ∧
    AspisR1.OraclePortCompactDraft.slice
          (AspisR1.OraclePortSelectedDraft.opening AspisCampaign.CollisionFinding.conflicting 0) 672 128 ≠
        AspisR1.OraclePortCompactDraft.slice
          (AspisR1.OraclePortSelectedDraft.opening AspisCampaign.CollisionFinding.conflicting 1) 672 128 ∧
      ∃ H,
        FS2.Duplex.Read (AspisV8R19.MemoizedProgramLaw.eval H AspisCampaign.CollisionFinding.pairProgram).1
            (AspisR1.OraclePortSelectedDraft.leaf AspisCampaign.CollisionFinding.conflicting 2 0) ∧
          FS2.Duplex.Read (AspisV8R19.MemoizedProgramLaw.eval H AspisCampaign.CollisionFinding.pairProgram).1
              (AspisR1.OraclePortSelectedDraft.leaf AspisCampaign.CollisionFinding.conflicting 2 1) ∧
            ¬AspisR1.BinCombinedMerkleCollision.Coll AspisR1.SelectedTranscriptParams.params.iv 2
                (AspisV8R19.MemoizedProgramLaw.eval H AspisCampaign.CollisionFinding.pairProgram)
'AspisCampaign.CollisionFinding.inconsistent_pair_without_charged_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
