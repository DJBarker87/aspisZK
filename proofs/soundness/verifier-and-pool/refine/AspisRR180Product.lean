import AspisRR180Join

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round180
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179
attribute [local instance] Classical.propDecidable
attribute [local irreducible] perfect program Round174.stagedTable fixedLeaf mean

/-- The original chronological program, including its arbitrary suffix,
has the in-place two-tree product law on the clean-window submass. -/
theorem clean_original_product {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (iv : State) (Q : Nat)
    (post : Reply → Reply → Program Bytes State O)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) :
    lazyMean (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
      (fun l r => Round87.capture (post l r))) (Round174.stagedTable coins salt labels)
      (cleanSuffixScore labels iv Q) =
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z)) := by
  rw [staged_phase_law coins salt labels good]
  rw [clean_phase_join O iv Q coins salt labels good post budget]
  exact staged_interleaved_product coins salt labels _ _

/-- The same equality for the entire product of honest coins, salts and
eligible labels. The noninjective branch remains zero, with no normalization. -/
theorem clean_average_product {O : Type} (iv : State) (Q : Nat)
    (post : Reply → Reply → Program Bytes State O)
    (budget : ∀ coins H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) :
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
            (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q))
        else 0)) =
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          productMean coins salt labels (fun l r => Round87.capture (post l r))
            (fun p l m r z => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z)))
        else 0)) := by
  apply mean_congr
  intro coins
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    apply mean_congr
    intro labels
    rw [clean_phase_join O iv Q coins salt labels good post (budget coins)]
    exact staged_interleaved_product coins salt labels _ _
  · simp only [if_neg good]

#print axioms clean_original_product
#print axioms clean_average_product
end AspisRR.Round180
end
