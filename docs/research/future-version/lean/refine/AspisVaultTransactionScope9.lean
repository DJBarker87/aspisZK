import AspisVaultTerminalConfig8

/-! Round 9 interface audit. These are carrier/source-classification results,
not an implementation configuration invariant. In particular, arbitrary
transaction roots are not covered by the Pool endpoint contract. -/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Scope9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool Logged28 Combined30 Faithful31
open AspisRefine.State.Log5 Primitive3
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Source classification of the actual dispatcher, including all four routes. -/
theorem dispatcher_source9
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : dispatchTrace5 program accounts data [] = .ok (.Ok (.Ok ()),log)) :
    ∃ kind, Write6.SourceLog solana program accounts kind log := by
  unfold dispatchTrace5 at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    first
    | exact ⟨.initialize,.initialize _ _ _ _ _ (by assumption)⟩
    | exact ⟨.checkpoint,.checkpoint _ _ _ _ _ (by assumption)⟩
    | exact ⟨.deposit,.deposit _ _ _ _ _ (by assumption)⟩
    | exact ⟨.terminal,.terminal _ _ _ _ _ _ (by assumption)⟩

/-- Every successful processor log belongs to one of the four actual emitted
handler computations. No configuration assertion or externally chosen safe log
is a premise. This is source coverage, not account-fold preservation. -/
theorem processor_source9
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : processTrace5 program accounts data [] = .ok (.Ok (),log)) :
    ∃ kind, Write6.SourceLog solana program accounts kind log := by
  unfold processTrace5 at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    exact dispatcher_source9 program accounts data log (by assumption)

/-- A genuinely arbitrary successful root is permitted by the carrier to change
configuration. Its BEFORE image can be ANY supplied deployment-checked image.
This is not a validator execution or a claim that such a root satisfies the
adopted custody/source-realisation clauses. -/
def changedState9 (before : PhysicalAccountState) (key owner : solana_pubkey.Pubkey) :
    PhysicalAccountState := by
  classical
  exact fun k =>
  if k = key then { before k with copied_owner := owner } else before k

/-- Arbitrary nonempty successful prefixes can be retained exactly. This
helper appends a root to a threaded prefix without changing any prefix root,
its source evidence, primitive interpretations or endpoint contract. -/
theorem append_root_thread9 (roots : List Execution21) (before middle final : PhysicalAccountState)
    (thread : Thread21 roots before middle) (root : Execution21)
    (entry : root.pre = middle) (exit : root.post = final) :
    Thread21 (roots ++ [root]) before final := by
  induction thread with
  | nil st =>
    exact .cons root [] st final entry (by rw [exit]; exact .nil final)
  | cons e es b a head tail ih =>
    exact .cons e (es ++ [root]) b final head (ih entry)

/-- Literal ANY-root transaction composition is not a consequence of the Pool
endpoint rows. Even with BEFORE=ENTRY, every root successful and the whole list
threaded, append one unconstrained root and change the configuration. Every
previous Pool root is retained verbatim, so all its RuntimeFaithfulPool6,
EntryOwner, source and primitive facts remain available. The base is arbitrary;
in particular it may be a post-AS8I deployment-checked clean vault image.
This is an interface countermodel, not an on-chain counterexample. -/
theorem arbitrary_roots_gap9
    (roots : List Execution21) (before middle : PhysicalAccountState)
    (thread : Thread21 roots before middle)
    (success : ∀ e ∈ roots, e.RootSuccess)
    (key owner : solana_pubkey.Pubkey)
    (different : owner ≠ (before key).copied_owner)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) :
    ∃ transaction : Transaction21,
      transaction.before = before ∧ transaction.entry = before ∧
      transaction.committed = true ∧
      Thread21 transaction.instructions transaction.entry transaction.tentative ∧
      (∀ e ∈ transaction.instructions, e.RootSuccess) ∧
      (∀ e ∈ roots, e ∈ transaction.instructions) ∧
      AspisContracts.RuntimeAtomic6 transaction ∧
      configurationBytes (transaction.after key) ≠ configurationBytes (transaction.before key) := by
  let final := changedState9 middle key owner
  let last : Execution21 := .call ix accounts signers middle final true (.atom middle final)
  let transaction : Transaction21 :=
    { instructions := roots ++ [last], before := before, entry := before,
      tentative := final, rolledBack := before, committed := true }
  refine ⟨transaction,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact append_root_thread9 roots before middle final thread last rfl rfl
  · intro e member
    rcases List.mem_append.mp member with old | lastMember
    · exact success e old
    · obtain rfl := List.mem_singleton.mp lastMember
      rfl
  · intro e member
    exact List.mem_append_left _ member
  · intro failed
    cases failed
  · intro same
    have owners := congrArg Prod.fst same
    change (changedState9 middle key owner key).copied_owner = (before key).copied_owner at owners
    simp only [changedState9,ite_true] at owners
    exact different owners

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @dispatcher_source9
#check @processor_source9
#check @append_root_thread9
#check @arbitrary_roots_gap9
#print axioms dispatcher_source9
#print axioms processor_source9
#print axioms append_root_thread9
#print axioms arbitrary_roots_gap9
end AspisRefine.Pool.VaultConfig.Scope9
end
