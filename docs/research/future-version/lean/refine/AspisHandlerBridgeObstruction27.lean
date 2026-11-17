import AspisOccurrenceBoundary26
import AspisValidatorAttributionGap24

/-!
Round 27: obstruction to deriving the supplied validator tree from the
CURRENT formal occurrence25 hypothesis and SourceCall21. This is a model
counterexample, not a counterexample to actual Solana execution. In particular
it does not identify the synthetic enteringStep with the pinned evaluator.
The intended operational source-evaluation bridge remains to be specified
and proved; neither an empty operational domain nor a failed invocation is
needed for the obstruction below.
-/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2 AspisRefine.Occurrence25

/-- A total, successful primitive observation can have a nonempty operational
sequence while the independently supplied root body has no immediate child.
The sequence is constructed here, not assumed as an attribution premise. -/
theorem successful_observation_erased_body27
    (read : Reads) (caller : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (s : Occurrence25.State) :
    AspisContracts.RuntimeCpi.occurrence25 (fun _ _ _ _ => True) read (enteringStep read) ∧
    ∃ outs endCursor after,
      Sequence (enteringStep read) [0] 0 s
        [.invoke ⟨caller,ix,infos,.invoke⟩] outs endCursor after ∧
      (attempts outs).length = 1 ∧
      (directCalls22 (.atom s.accounts s.accounts)).length = 0 := by
  refine ⟨entering_step_satisfier read, ?_⟩
  let op : Operation := .invoke ⟨caller,ix,infos,.invoke⟩
  let out := enteringObservation read [0] 0 op s
  refine ⟨[out],out.cursor,out.after,?_,rfl,rfl⟩
  exact .next 0 s op out [] [] out.cursor out.after rfl rfl (.nil _ _)

/-- For EVERY successful source root already supplied, the current occurrence
clause coexists with exactly the erased committed realisation of round 24.
No new source behavior, SDK behavior, or successful input is postulated.
This conditional countermodel also preserves HandlerSuccess19 explicitly. -/
theorem occurrence25_with_erased_committed_source27
    (read : Reads) (r : PaymentRun19)
    (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b a s : PhysicalAccountState)
    (body : Execution21)
    (source : SourceCall21 r (.call ix accounts signers b a true body)) :
    AspisContracts.RuntimeCpi.occurrence25 (fun _ _ _ _ => True) read (enteringStep read) ∧
    HandlerSuccess19 r ∧
    TransactionRealisation21 (fun _ _ => True) (fun _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ => True) r (erasedTransaction24 ix accounts signers s) ∧
    (erasedTransaction24 ix accounts signers s).committed = true ∧
    ∀ (ri ci : Nat) (cpi : Execution21), ¬ ∃ rootIx rootAccounts rootSigners rb ra childBody,
      (erasedTransaction24 ix accounts signers s).instructions[ri]? =
        some (Execution21.call rootIx rootAccounts rootSigners rb ra true childBody) ∧
      (directCalls22 childBody)[ci]? = some cpi := by
  obtain ⟨realised,committed,noChild⟩ :=
    realised_without_cpi24 r ix accounts signers b a s body source
  exact ⟨entering_step_satisfier read,
    committed_source_success21 _ _ _ r _ realised committed,
    realised,committed,noChild⟩

/-- Erased transactions satisfy no indexed settlement event, independently of
statement, vault, indices, amount or destination. Together with the preceding
theorem this blocks a universal transport using only the current premises. -/
theorem erased_transaction_no_settlement27
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
      PhysicalAccountState → Prop)
    (r : PaymentRun19) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (s : PhysicalAccountState)
    (statement : AspisR1.LiteralTranscript.Public) (vault : solana_pubkey.Pubkey)
    (ri ci : Nat)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (x : AspisR1.LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address) :
    ¬ settlementPayout22 atom invoke rollback (fun _ => r)
      (fun _ => erasedTransaction24 ix accounts signers s)
      (fun _ => statement) (fun _ => vault) ri ci H x amount destination := by
  intro paid
  obtain ⟨_,_,_,rootIx,rootAccounts,rootSigners,rb,ra,childBody,
    p,infos,seeds,cpiSigners,cb,ca,child,hroot,_,hcpi,_⟩ := paid
  cases ri with
  | zero =>
    simp only [erasedTransaction24, erasedRoot24, List.getElem?_cons_zero,
      Option.some.injEq, Execution21.call.injEq] at hroot
    obtain ⟨_,_,_,_,_,_,hbody⟩ := hroot
    subst childBody
    simpa [directCalls22] using hcpi
  | succ n => simp [erasedTransaction24] at hroot

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @successful_observation_erased_body27
#print axioms successful_observation_erased_body27
#check @occurrence25_with_erased_committed_source27
#print axioms occurrence25_with_erased_committed_source27
#check @erased_transaction_no_settlement27
#print axioms erased_transaction_no_settlement27
end AspisRefine.Payment
end
