import AspisVaultClosePrefix10
import AspisVaultAmountClassification4

/-! Round 11 interface audit. These are structural countermodels to an
endpoint-to-call-tree inference, NOT counterexamples to deployed execution.
No new runtime contract, exclusion premise, or security theorem is installed.
The requested custody exclusion remains unproved. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Gap11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open Trace6 Owner8

/-- Root13 observes endpoints, source computations and the supplied Step11
list. It does not relate a Pool source log to the raw body's call occurrences.
Keep even the root instruction, infos, signer list and outcome unchanged. -/
theorem root13_body_unconstrained11
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (success : Bool) (old replacement : Execution21) (events : List Step11)
    (source : Root13 pool token mint pda key initial
      (.call ix infos signers b a success old) events) :
    Root13 pool token mint pda key initial
      (.call ix infos signers b a success replacement) events := by
  cases source with
  | terminal => apply Root13.terminal <;> assumption
  | handler => apply Root13.handler <;> assumption
  | nonPool => apply Root13.nonPool <;> assumption

/-- Append an arbitrary successful identity-endpoint call. This operation
preserves all physical root endpoints; it changes the committed call list. -/
def insert11 (rootIx extraIx : solana_instruction.Instruction)
    (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
    (rootSigners extraSigners : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21) : Execution21 :=
  .call rootIx rootInfos rootSigners b a true
    (.seq body (.call extraIx extraInfos extraSigners a a true (.atom a a)))

/-- In particular the inserted call is an actual successful occurrence in
the unchanged round-6 positional traversal, with the exact Pool ancestry. -/
theorem inserted_occurrence11
    (rootIx extraIx : solana_instruction.Instruction)
    (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
    (rootSigners extraSigners : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21) :
    (extraIx,[rootIx.program_id]) ∈
      allReceipts10 [] (insert11 rootIx extraIx rootInfos extraInfos
        rootSigners extraSigners b a body) := by
  simp [insert11,allReceipts10]

/-- The SAME Root13 evidence survives that insertion; neither the actual
source equation nor its SDK/primitive hypotheses are changed. This includes
the Pool terminal and other-handler source-shape evidence inside Root13. -/
theorem root13_insertion11
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (rootIx extraIx : solana_instruction.Instruction)
    (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
    (rootSigners extraSigners : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21) (events : List Step11)
    (source : Root13 pool token mint pda key initial
      (.call rootIx rootInfos rootSigners b a true body) events) :
    Root13 pool token mint pda key initial
      (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) events :=
  root13_body_unconstrained11 pool token mint pda key initial rootIx rootInfos rootSigners
    b a true body _ events source

/-- Raw6 checks the instruction interpretation and recursive threading, not
source-log provenance. If that interpretation allows the identity call, raw
validity is also retained. This is a structural test, not a validator instance.
The identity-write input is explicit and is never assumed for arbitrary writes. -/
theorem raw_insertion11 (writes : Writes6) (exec : Exec6)
    (rootIx extraIx : solana_instruction.Instruction)
    (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
    (rootSigners extraSigners : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21)
    (raw : Raw6 writes exec (.call rootIx rootInfos rootSigners b a true body))
    (extra : exec extraIx a = some a) (identityWrite : writes a a) :
    Raw6 writes exec
      (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) := by
  obtain ⟨inv,valid,first,last⟩ := raw
  exact ⟨inv,⟨valid,⟨extra,identityWrite,rfl,rfl⟩,last⟩,first,rfl⟩

/-- Round 10's per-mutation rules see no owner/data mutation in the appended
identity atom. No pending owner-change fact is used to license a mutation. -/
theorem runtime_insertion11
    (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
    (program : solana_pubkey.Pubkey)
    (rootIx extraIx : solana_instruction.Instruction)
    (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
    (rootSigners extraSigners : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21)
    (runtime : Runtime8 writable program
      (.call rootIx rootInfos rootSigners b a true body)) :
    Runtime8 writable program
      (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) := by
  exact ⟨runtime,⟨fun _ _ => rfl,fun _ changed => False.elim (changed rfl)⟩⟩

/-- The direct Token no-CPI/owner-change projection also accepts this
identity body. The enclosing root is foreign, as an actual Pool root is. -/
theorem token_source_insertion11
    (token : solana_pubkey.Pubkey)
    (rootIx extraIx : solana_instruction.Instruction)
    (rootInfos extraInfos : Slice solana_account_info.AccountInfo)
    (rootSigners extraSigners : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21)
    (foreign : rootIx.program_id ≠ token)
    (source : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token
      (.call rootIx rootInfos rootSigners b a true body)) :
    AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token
      (insert11 rootIx extraIx rootInfos extraInfos rootSigners extraSigners b a body) := by
  refine ⟨fun eq => False.elim (foreign eq),source.2,?_,True.intro⟩
  intro _ key changed
  exact False.elim (changed rfl)

/-- A zero Burn is numerically invisible to round 4, while still being a
Burn occurrence forbidden by the requested round-11 statement. Ordinary
owner validation is still required for zero Burn by the external processor.
This is about the existing RawEffect3 formula only, not Token success. -/
theorem zero_burn_effect11 (key : solana_pubkey.Pubkey)
    (a : account_write.AccountCopyV1) (n : Nat)
    (amount : vaultAmount1 a = some n) (bound : n < 2^64) :
    RawEffect3 (.burn key 0) key a a := by
  exact ⟨n,amount,bound,n,amount,bound,by simp [movement3],fun _ => rfl⟩

/-- The unfiltered complete receipt list really contains the inserted
instruction even if a later ledger gives it numeric zero. -/
theorem inserted_burn11
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (rootIx burnIx : solana_instruction.Instruction)
    (rootInfos burnInfos : Slice solana_account_info.AccountInfo)
    (rootSigners burnSigners : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (body : Execution21) (events : List Step11)
    (source : Root13 pool token mint pda key initial
      (.call rootIx rootInfos rootSigners b a true body) events)
    (decoded : instructionOp3 (burnIx,[rootIx.program_id]) = some (.burn key 0)) :
    ∃ e, Root13 pool token mint pda key initial e events ∧ e.RootSuccess ∧
      e.pre = b ∧ e.post = a ∧
      ∃ r ∈ allReceipts10 [] e, instructionOp3 r = some (.burn key 0) := by
  exact ⟨insert11 rootIx burnIx rootInfos burnInfos rootSigners burnSigners b a body,
    root13_insertion11 pool token mint pda key initial rootIx burnIx rootInfos burnInfos
      rootSigners burnSigners b a body events source,rfl,rfl,rfl,
    (burnIx,[rootIx.program_id]),inserted_occurrence11 _ _ _ _ _ _ _ _ _,decoded⟩

/-- Change only each root's internal body. All transaction fields except
its instruction list remain literal projections of the original observation. -/
def changeBody11 (f : Execution21 → Execution21) : Execution21 → Execution21
  | .call ix infos signers b a success body => .call ix infos signers b a success (f body)
  | other => other

def changeTransaction11 (f : Execution21 → Execution21) (t : ObservedTransaction13) :
    ObservedTransaction13 :=
  let roots := t.2.map (fun r => (changeBody11 f r.1,r.2))
  ({t.1 with instructions := roots.map Prod.fst}, roots)

theorem changed_pre11 (f : Execution21 → Execution21) (e : Execution21) :
    (changeBody11 f e).pre = e.pre := by cases e <;> rfl

theorem changed_post11 (f : Execution21 → Execution21) (e : Execution21) :
    (changeBody11 f e).post = e.post := by cases e <;> rfl

theorem changed_thread11 (f : Execution21 → Execution21) (es : List Execution21)
    (b a : PhysicalAccountState) (thread : Thread21 es b a) :
    Thread21 (es.map (changeBody11 f)) b a := by
  induction thread with
  | nil => exact .nil _
  | cons e es b a first tail ih =>
    exact .cons _ _ _ _ ((changed_pre11 f e).trans first)
      (by rw [changed_post11]; exact ih)

/-- The complete existing CommittedTrace13 package is insensitive to these
body changes. Raw validator/source linkage is NOT a conclusion of this lemma.
In particular this is not an assertion that the changed tree is physical. -/
theorem committed_trace_body_unconstrained11
    (f : Execution21 → Execution21)
    (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (t : ObservedTransaction13)
    (source : CommittedTrace13 pool system token mint pda key initial t) :
    CommittedTrace13 pool system token mint pda key initial (changeTransaction11 f t) := by
  obtain ⟨committed,roots,thread,evidence,preprocess⟩ := source
  refine ⟨committed,rfl,?_,?_,preprocess⟩
  · have mapped := changed_thread11 f _ _ _ thread
    rw [roots] at mapped
    simpa [changeTransaction11,List.map_map,Function.comp_def] using mapped
  · intro r mem
    obtain ⟨old,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨src,success⟩ := evidence old member
    rcases old with ⟨e,events⟩
    cases e with
    | atom => exact False.elim success
    | seq => exact False.elim success
    | call ix infos signers b a outcome body =>
      exact ⟨root13_body_unconstrained11 pool token mint pda key initial
        ix infos signers b a outcome body (f body) events src,success⟩

/-- Physical transaction threading, including the empty sequence, also
survives. This is exactly Transactions13, not a weakened sequence carrier. -/
theorem transactions_body_unconstrained11 (f : Execution21 → Execution21)
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (thread : Transactions13 ts before after) :
    Transactions13 (ts.map (changeTransaction11 f)) before after := by
  induction ts generalizing before with
  | nil => exact thread
  | cons t ts ih => exact ⟨thread.1,ih _ thread.2⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @root13_body_unconstrained11
#check @root13_insertion11
#check @raw_insertion11
#check @runtime_insertion11
#check @token_source_insertion11
#check @inserted_burn11
#print axioms root13_body_unconstrained11
#print axioms inserted_occurrence11
#print axioms root13_insertion11
#print axioms raw_insertion11
#print axioms runtime_insertion11
#print axioms token_source_insertion11
#print axioms zero_burn_effect11
#print axioms inserted_burn11
#check @committed_trace_body_unconstrained11
#check @transactions_body_unconstrained11
#print axioms changed_pre11
#print axioms changed_post11
#print axioms changed_thread11
#print axioms committed_trace_body_unconstrained11
#print axioms transactions_body_unconstrained11
end AspisRefine.Pool.VaultCons.Gap11
end
