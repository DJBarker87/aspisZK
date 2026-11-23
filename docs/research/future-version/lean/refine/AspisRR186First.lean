import AspisRR186Reorder

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round186
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.twoCallProgram Round174.honestPair Round174.pairLog
  Round174.stagedTable Round181.actualRoots phaseProgram mean Round163Core.indexedLog
  Round163Core.indexedValue Round168.Fixed.saltAt Round180.blocksProgram Round180.blocksFresh
  Round178.pairTreeLog perfect program

/-- The honest-pair lazy law of the marked view reference, with the two trees
run first and the public prefix after them. The suffix, the budgets and the
reference stay as in round 185; nothing is normalized. -/
theorem trees_first {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O) (Q W : Nat) :
    lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
      (Round174.stagedTable coins salt labels)
      (Round185.markedViewReference coins salt labels post Q W) =
    lazyMean (treeProg salt) (Round174.stagedTable coins salt labels) (fun r =>
      if PartialFresh (Round174.stagedTable coins salt labels) (Round174.stagedTable coins salt labels) r.1
      then lazyMean (Round182.publicProgram (Round182.rootsOf r.2.1 r.2.2))
        (Round167.cacheWrites r.1 (Round174.stagedTable coins salt labels))
        (fun w => refParts coins salt labels post Q W r w.1)
      else 0) := by
  rw [Round179.cached_eval_transport _ (treeFirst salt) _ _
    (firstScore coins salt labels post Q W)
    (fun H => honest_score_eq coins salt labels good post Q W H)]
  unfold treeFirst
  rw [lazy_bind, Round183.capture_lazy]
  refine congrArg (lazyMean (treeProg salt) _) (funext fun r => ?_)
  rw [lazy_bind]
  by_cases hF : PartialFresh (Round174.stagedTable coins salt labels)
      (Round174.stagedTable coins salt labels) r.1
  · simp only [hF, if_true]
    apply congrArg (lazyMean (Round182.publicProgram (Round182.rootsOf r.2.1 r.2.2)) _)
    funext w
    simp [lazyMean, firstScore, markedParts, hF]
  · simp only [hF, if_false]
    have z : ∀ c : Table Bytes State, lazyMean (Round182.publicProgram (Round182.rootsOf r.2.1 r.2.2)) c
        (fun _ => (0:ℚ)) = 0 := fun c => FS.lazyMean_const _ _ _
    rw [← z (Round167.cacheWrites r.1 (Round174.stagedTable coins salt labels))]
    apply congrArg (lazyMean (Round182.publicProgram (Round182.rootsOf r.2.1 r.2.2)) _)
    funext w
    simp [lazyMean, firstScore, markedParts, hF]

/-- The view of the two-tree program determined by a pair of tree samples. -/
def sampleView (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State)
    (s : PartialTree.Samples (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0) ×
      PartialTree.Samples (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0)) :
    View Bytes State (State × State) :=
  (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0) s.1 ++
    PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0) s.2,
   (PartialTree.root (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0) s.1,
    PartialTree.root (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0) s.2))

/-- Trees first, then the public prefix from the empty table: the marked
honest-pair law is the product mean over the two tree samples, on the
partial-fresh branch, of the public run with the two sampled roots as its
only parameters. -/
theorem trees_first_samples {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O) (Q W : Nat) :
    lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
      (Round174.stagedTable coins salt labels)
      (Round185.markedViewReference coins salt labels post Q W) =
    mean (fun s : PartialTree.Samples (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0) ×
        PartialTree.Samples (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0) =>
      if PartialFresh (Round174.stagedTable coins salt labels) (Round174.stagedTable coins salt labels)
        (sampleView coins salt labels s).1
      then lazyMean (Round182.publicProgram (Round182.rootsOf (sampleView coins salt labels s).2.1
          (sampleView coins salt labels s).2.2)) emptyTable
        (fun w => refParts coins salt labels post Q W (sampleView coins salt labels s) w.1)
      else 0) := by
  rw [trees_first coins salt labels good post Q W]
  refine (Round178.fixed_pair_product coins salt labels (fun r =>
    lazyMean (Round182.publicProgram (Round182.rootsOf r.2.1 r.2.2))
      (Round167.cacheWrites r.1 (Round174.stagedTable coins salt labels))
      (fun w => refParts coins salt labels post Q W r w.1))).trans (mean_congr fun s => ?_)
  by_cases hF : PartialFresh (Round174.stagedTable coins salt labels)
      (Round174.stagedTable coins salt labels) (sampleView coins salt labels s).1
  · simp only [sampleView] at hF ⊢
    simp only [hF, if_true]
    exact Round182.arbitrary_trees_public_cache_law coins salt labels _ (perfect 18 0) (perfect 18 0)
      s.1 s.2 _
  · simp only [sampleView] at hF ⊢
    simp only [hF, if_false]

#print axioms trees_first
#print axioms trees_first_samples
end AspisRR.Round186
end
