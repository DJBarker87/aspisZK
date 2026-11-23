import AspisAllKinds41
import AspisDepositRelativeWitness23
import AspisGenesisWitness29
import AspisRolloverOwnedWhole34
import AspisGenesisSysCreate40
import AspisGenesisSysWitness40T
import AspisGenesisSysWitness40A
import AspisRolloverCreate40
import AspisRolloverWitness40T
import AspisRolloverWitness40A
import AspisWithdrawJointWitness25
import AspisV2Witness37

/-! Round 41. One existence statement per kind of `Tx41`, assembled from the witness theorems of
the earlier rounds WITHOUT restating them: each conjunct below is, by `type_of%`, the unchanged
statement of the cited theorem, and the proof of each conjunct is that theorem itself.

  existingSamePage      relative_whole_and_consistent23   (round 23; Antecedent16, TokenFrame17m)
  genesisProgramOwned   genesis_witness29                 (round 29; Antecedent29, CpiFrames26)
  rolloverProgramOwned  rollover_owned_witness34          (round 34; Antecedent34, CpiFrames26)
  genesisSystemCreated  genesis_system_witness40c / 40t / 40a   (round 40; Antecedent40, CpiFrames26,
                        SystemBodies26 on the create_account, transfer+allocate+assign and
                        allocate+assign branches)
  rolloverSystemCreated rollover_system_witness40rc / 40rt / 40ra   (round 40, same)
  withdrawal            relative_whole_and_consistent25 (round 25, V1 registry branch) and
                        withdraw_v2_witness35 (round 35/37, V2 registry branch); both conclude the
                        Layer 1 conclusion of `withdraw_layer1_25`, from the witness's own antecedent.

These are witnesses of the Layer 1 antecedents of each kind (a tuple, the emitted observations at the
tuple's own arguments, and the antecedent from them). They do not construct the transaction-level
data `t`, `rss` of `TxFacts41`; see the record. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix41

def KindWitnesses41 : Prop :=
  (type_of% @AspisRefine.BorrowFix23.relative_whole_and_consistent23) ∧
  (type_of% @AspisRefine.BorrowFix29.genesis_witness29) ∧
  (type_of% @AspisRefine.BorrowFix34.rollover_owned_witness34) ∧
  ((type_of% @AspisRefine.BorrowFix40G.genesis_system_witness40c) ∧
   (type_of% @AspisRefine.BorrowFix40G.genesis_system_witness40t) ∧
   (type_of% @AspisRefine.BorrowFix40G.genesis_system_witness40a)) ∧
  ((type_of% @AspisRefine.BorrowFix40R.rollover_system_witness40rc) ∧
   (type_of% @AspisRefine.BorrowFix40R.rollover_system_witness40rt) ∧
   (type_of% @AspisRefine.BorrowFix40R.rollover_system_witness40ra)) ∧
  ((type_of% @AspisRefine.BorrowFix25.relative_whole_and_consistent25) ∧
   (type_of% @AspisRefine.BorrowFix37.withdraw_v2_witness35))

theorem kind_witnesses41 : KindWitnesses41 :=
  ⟨@AspisRefine.BorrowFix23.relative_whole_and_consistent23,
   @AspisRefine.BorrowFix29.genesis_witness29,
   @AspisRefine.BorrowFix34.rollover_owned_witness34,
   ⟨@AspisRefine.BorrowFix40G.genesis_system_witness40c,
    @AspisRefine.BorrowFix40G.genesis_system_witness40t,
    @AspisRefine.BorrowFix40G.genesis_system_witness40a⟩,
   ⟨@AspisRefine.BorrowFix40R.rollover_system_witness40rc,
    @AspisRefine.BorrowFix40R.rollover_system_witness40rt,
    @AspisRefine.BorrowFix40R.rollover_system_witness40ra⟩,
   ⟨@AspisRefine.BorrowFix25.relative_whole_and_consistent25,
    @AspisRefine.BorrowFix37.withdraw_v2_witness35⟩⟩

#print axioms kind_witnesses41
end AspisRefine.BorrowFix41
end
