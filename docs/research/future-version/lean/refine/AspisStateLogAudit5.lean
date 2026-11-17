import AspisStateScope5

/-! Status: target not yet established. Returned computed logs, not physical
marker preservation. No marker property is a premise of these source results. -/
namespace AspisRefine.State.Log5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
noncomputable section

theorem initialize_success_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (before after : R)
    (success : pair_forest.process_pair_forest_initialize_with_runtime_v1
      inst program accounts data rent before = .ok (.Ok (),after)) :
    ∃ log, initializeTrace inst program accounts data rent before [] = .ok ((.Ok (),after),log) := by
  have hp := initializeTrace_simulation inst program accounts data rent before []
  unfold Projects at hp
  rw [success] at hp
  obtain ⟨⟨answer,log⟩,hc,he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

theorem checkpoint_success_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (before after : R)
    (success : pair_forest.process_pair_forest_checkpoint_with_runtime_v1
      inst program accounts data rent before = .ok (.Ok (),after)) :
    ∃ log, checkpointTrace inst program accounts data rent before [] = .ok ((.Ok (),after),log) := by
  have hp := checkpointTrace_simulation inst program accounts data rent before []
  unfold Projects at hp
  rw [success] at hp
  obtain ⟨⟨answer,log⟩,hc,he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

theorem deposit_success_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (before after : R)
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1
      inst program accounts data rent before = .ok (.Ok (),after)) :
    ∃ log, depositTrace inst program accounts data rent before [] = .ok ((.Ok (),after),log) := by
  have hp := depositTrace_simulation inst program accounts data rent before []
  unfold Projects at hp
  rw [success] at hp
  obtain ⟨⟨answer,log⟩,hc,he⟩ := bind_ok_inv _ _ _ hp
  have ha := Result.ok_injective he
  exact ⟨log, by simpa only [← ha] using hc⟩

/-- Every successful initialize write stage appends exactly its nine actual
WRITE occurrences, in source order; no CPI is hidden in this suffix. -/
theorem initialize_writes_log {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (created : pair_forest.InitializeCreatedV1)
    (master : Array U8 384#usize) (lanes : Slice (Array U8 768#usize))
    (initial out : List (Entry R))
    (success : initializeWrites accounts created master lanes initial = .ok (.Ok (),out)) :
    ∃ writes, out = initial ++ writes ∧ writes.length = 9 ∧ writes.all Entry.isWrite = true := by
  unfold initializeWrites write emit at success
  trace_steps success
  all_goals
    have he := Result.ok_injective success
    cases he
    try simp only [List.append_assoc]
    refine ⟨?_,?_,?_,?_⟩
    rotate_left
    · apply congrArg (List.append initial)
      rfl
    · rfl
    · rfl

theorem checkpoint_writes_log {R : Type}
    (checkpoint master : solana_account_info.AccountInfo) (size : Usize)
    (checkpointImage : Array U8 192#usize) (masterImage : Array U8 384#usize)
    (initial out : List (Entry R))
    (success : checkpointWrites checkpoint master size checkpointImage masterImage initial = .ok (.Ok (),out)) :
    ∃ writes, out = initial ++ writes ∧ writes.length = 2 ∧ writes.all Entry.isWrite = true := by
  unfold checkpointWrites write emit at success
  trace_steps success
  all_goals
    have he := Result.ok_injective success
    cases he
    try simp only [List.append_assoc]
    refine ⟨?_,?_,?_,?_⟩
    rotate_left
    · apply congrArg (List.append initial)
      rfl
    · rfl
    · rfl

set_option pp.fullNames true in
#check @initialize_success_logged
set_option pp.fullNames true in
#check @checkpoint_success_logged
set_option pp.fullNames true in
#check @deposit_success_logged
set_option pp.fullNames true in
#check @initialize_writes_log
set_option pp.fullNames true in
#check @checkpoint_writes_log
#print axioms initialize_success_logged
#print axioms checkpoint_success_logged
#print axioms deposit_success_logged
#print axioms initialize_writes_log
#print axioms checkpoint_writes_log
end
end AspisRefine.State.Log5
