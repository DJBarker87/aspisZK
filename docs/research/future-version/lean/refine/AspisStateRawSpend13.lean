import AspisStateRawFinal12

/-! Every ASQ8 terminal variant: emitted `.PrivateTransfer` (brief: Transfer)
and `.Withdrawal`. The enum has exactly these two constructors. Classification
completeness from raw success is reserved for round 14. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
def Spend1 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1) : Prop :=
  match root with
  | .call ix accounts _ _ _ true _ =>
    ix.program_id = pool ∧ ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8] ∧
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1) (a : solana_account_info.AccountInfo),
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal
        inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok a ∧ a.key = key
  | _ => False

def MarkerSafety13 (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) : Prop :=
  (∀ t ∈ ts, ∀ root ∈ t.1.instructions, ∀ key nf,
    Spend1 pool root key nf → Recorded1 pool root.post key nf) ∧
  (ts.flatMap (fun t => t.1.instructions)).Pairwise (fun earlier later =>
    ∀ key first second, Spend1 pool earlier key first →
      Spend1 pool later key second → False)

def Target13 (pool token key : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : PhysicalAccountState) : Prop :=
  MarkerSafety13 pool ts ∧ Solvency1 pool token key observations before after

#print Spend1
#print MarkerSafety13
#print Target13
end AspisRefine.State.RawSpend13
end
