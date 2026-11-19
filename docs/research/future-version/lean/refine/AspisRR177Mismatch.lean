import AspisRR177Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round177
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round163Core.indexedValue Round163Core.indexedLog
  Round168.campaign Round168.Fixed.campaign Round104.materialize
  Round168.Fixed.indexedAddress Round168.Fixed.saltAt

/-- The eligible pre-sampling table deliberately contains leaf position 2
of the first call. Thus the all-reads-fresh tree law has an empty subbranch
at this stage; it cannot replace the law of logical first writes. -/
theorem staged_tree_not_fresh (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    ¬ Round171.FreshLog base (Round163Core.indexedLog
      (Round168.Fixed.saltAt tape K (Round156.base 0)) (Round156.base 0) K 18 0) := by
  intro base K tape fresh
  let j : Fin Round174.B := 0
  let input := Round168.Fixed.indexedAddress tape (Round156.base 0) K 2
  have address : input = Round174.hiddenAddress salt j := by
    have law := Round174.actual_hidden_address coins salt labels good H j
    dsimp only at law
    have coord : (Round174.hiddenCoord j).val = 2 := by
      norm_num [j,Round174.hiddenCoord,Round174.perCall]
    rw [coord,show 2 / Round168.Fixed.L = 0 from rfl,
      show 2 % Round168.Fixed.L = 2 from rfl] at law
    exact law
  have cached : base input ≠ none := by
    rw [address]
    have hit : base (Round174.hiddenAddress salt j) = some (labels j) :=
      Round102.install_at (Round174.hiddenAddress salt) (Round174.hiddenAddress_injective salt good)
        labels (Round102.install (Round168.address coins) salt emptyTable) j
    rw [hit]
    exact Option.some_ne_none _
  have issued : (input,K input) ∈ Round163Core.indexedLog
      (Round168.Fixed.saltAt tape K (Round156.base 0)) (Round156.base 0) K 18 0 := by
    have mem := Round170.indexed_leaf_issued (Round168.Fixed.saltAt tape K (Round156.base 0))
      (Round156.base 0) K 18 0 2 (by decide)
    simpa only [input,Round168.Fixed.indexedAddress,Nat.mul_zero,Nat.zero_add] using mem
  exact Round171.fresh_log_no_repeat _ _ fresh input cached (List.mem_map.mpr ⟨_,issued,rfl⟩)

/-- The corrected logical-cell freshness statement holds on the entire
materialized campaign, including the sampler, semantic phases and replays. -/
theorem staged_logical_reads_fresh (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) :
    Round171.FreshLog (Round174.stagedTable coins salt labels)
      (eval H (Round172.logicalReads (Round174.stagedTable coins salt labels)
        (Round104.materialize (Round168.campaign coins f D)))).1 :=
  Round172.logical_reads_fresh _ _ H

/-- The END first-read budget does not by itself bound the issued-log
length used by the reference kernels. Repeated tests must be deduplicated
or an already proved total-query budget must be supplied. -/
theorem repeated_query_budget_mismatch (H : Bytes → State) :
    let p : Program Bytes State Unit := .ask [] fun _ => .ask [] fun _ => .done ()
    firstReads emptyTable (eval H p).1 = 1 ∧ (eval H p).1.length = 2 := by
  simp [eval,firstReads,emptyTable,put]

#print axioms staged_tree_not_fresh
#print axioms staged_logical_reads_fresh
#print axioms repeated_query_budget_mismatch
end AspisRR.Round177
end
