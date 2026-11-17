import AspisStateRuntime6

/-! G2 statement audit. The adopted endpoint rows cannot determine instruction
occurrences. This is a countermodel of that implication, not a validator trace
or a claim that the real runtime permits the synthetic bodies below. No adopted
row, model, source or primitive interpretation is changed. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.ReceiptGap5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool Logged28 Faithful31
open AspisRefine.State.Runtime6

/-- The shared endpoint proposition ignores the complete child tree. This
applies to RuntimeFaithfulPool6 directly and to RuntimeFaithful31 through the
unchanged terminal_instance_eq31 theorem. -/
theorem body_irrelevant {R : Type} (logs : List (Combined30.Entry R) → Prop)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (a b : Execution21) :
    FaithfulLogs6 logs u s v w (.call ix infos signers before after true a) ↔
    FaithfulLogs6 logs u s v w (.call ix infos signers before after true b) := Iff.rfl

/-- Two successful child occurrences with a threaded intermediate state.
Their instructions and intermediate amount are arbitrary DATA. In particular,
the intermediate vault amount can differ while the root endpoint is fixed. -/
def twoChildren (first second : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (before middle after : PhysicalAccountState) : Execution21 :=
  .seq (.call first infos [] before middle true (.atom before middle))
    (.call second infos [] middle after true (.atom middle after))

/-- Even the number of successful immediate children is undetermined by the
adopted endpoint formula. Every body has the same root endpoints and success.
No successful-run or runtime hypothesis is needed for this equivalence. -/
theorem zero_or_two {R : Type} (logs : List (Combined30.Entry R) → Prop)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ix first second : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (before middle after : PhysicalAccountState) :
    let empty := Execution21.call ix infos [] before after true (.atom before after)
    let two := Execution21.call ix infos [] before after true
      (twoChildren first second infos before middle after)
    (FaithfulLogs6 logs u s v w empty ↔ FaithfulLogs6 logs u s v w two) ∧
    (rootChildren empty).length = 0 ∧ (rootChildren two).length = 2 ∧
    two.pre = before ∧ two.post = after ∧
    (twoChildren first second infos before middle after).pre = before ∧
    (twoChildren first second infos before middle after).post = after := by
  exact ⟨Iff.rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- For an actual supplied successful processor log the ambiguity is inhabited,
not merely an equivalence between potentially false endpoint predicates.
Uses the other lead's row and satisfier unchanged; no synthetic source log. -/
theorem pool_log_all_bodies (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (before : PhysicalAccountState)
    (log : List (Combined30.Entry processor.SolanaPoolCpiRuntimeV1))
    (ix : solana_instruction.Instruction) (body : Execution21)
    (computed : AspisRefine.State.Log5.processTrace5 program accounts data [] = .ok (.Ok (),log)) :
    AspisContracts.RuntimeFaithfulPool6 program accounts data u s v w
      (.call ix accounts [] before (fold u s v w before log) true body) := by
  exact pool_satisfier program accounts data u s v w before log ix [] computed

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @body_irrelevant
#check @zero_or_two
#check @pool_log_all_bodies
#print axioms body_irrelevant
#print axioms zero_or_two
#print axioms pool_log_all_bodies
end AspisRefine.Pool.VaultCons.ReceiptGap5
end
