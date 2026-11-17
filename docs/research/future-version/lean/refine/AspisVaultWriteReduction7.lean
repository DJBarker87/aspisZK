import AspisVaultTraceComplete6
import AspisVaultAmountWitness3

/-! Round 7 statement audit. These are local reduction/obstruction results,
not a receipt-only endpoint theorem or a physical Token interpreter.

RUNTIME-CUSTODY21, verbatim (AspisVaultFreezeGap10):
For every instruction and nested invocation in the transaction, account data
writes are permitted only to the account's owning program and through runtime
writable privileges. CPI privileges cannot be escalated.

The necessary owner-only DATA-write condition below is used only to test the
proposed implication. It does not model owner assignment, writable privileges,
or the full SPL processor. No new contract is installed. The synthetic
interpreter explicitly is NOT a real Token implementation: it demonstrates
information omitted by amountEffect3, not a counterexample to adopted full
SPL semantics. Existing contracts and theorem statements are unchanged. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Write7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Trace6
open AspisRefine.Pool.VaultConfig.Split11
attribute [local instance] Classical.propDecidable

/-- Combined raw WRITE/child effects in one successful Token scope have the
same endpoints as that scope's G1 effect. No claim about individual writes
having the entire instruction delta is made. -/
theorem combined_token_writes7 (writes : Writes6) (exec : Exec6)
    (token key : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers ancestors : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21)
    (raw : Raw6 writes exec (.call ix infos signers before after true body))
    (program : ix.program_id = token) (domain : NonNative3 token (before key)) :
    EffectFold6 writes body before after ∧
    ∃ op, instructionOp3 (ix,ancestors) = some op ∧
      RawEffect3 op key (before key) (after key) := by
  have folded := endpoint_fold6 writes exec body raw.2.1
  rw [raw.2.2.1,raw.2.2.2] at folded
  exact ⟨folded,spl (ix,ancestors) before after key program domain raw.1⟩

/-- Necessary local consequence of the adopted owner-only DATA-write rule.
Here program is the immediate executing program, not an ancestor or root. -/
def OwnerOnlyData7 (program : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) : Prop :=
  ∀ key, program ≠ (before key).copied_owner →
    (after key).copied_data = (before key).copied_data

/-- Thread the immediate executing program through the raw syntax. Failed
bodies are included in this diagnostic condition; rollback still uses post. -/
def OwnerTrace7 (program : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom b a => OwnerOnlyData7 program b a
  | .seq a b => OwnerTrace7 program a ∧ OwnerTrace7 program b
  | .call ix _ _ _ _ _ body => OwnerTrace7 ix.program_id body

/-- The local owner-only implication is valid WHEN ownership is known at
this exact raw WRITE. Root-boundary ownership is a different proposition. -/
theorem foreign_write_amount7 (program token key : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (rule : OwnerOnlyData7 program before after)
    (owner : (before key).copied_owner = token) (foreign : program ≠ token) :
    vaultAmount1 (after key) = vaultAmount1 (before key) := by
  have same := rule key (by rw [owner]; exact foreign)
  simp only [vaultAmount1,same]

/-- Replace ONLY program owners. All amount/configuration data bytes remain
unchanged. This is abstract data, not a permitted runtime owner assignment. -/
def ownerImage7 (owner : solana_pubkey.Pubkey) (state : PhysicalAccountState) : PhysicalAccountState :=
  fun key => { state key with copied_owner := owner }

/-- AmountToUiAmount's G1 projection cannot distinguish its real read-only
execution from this synthetic wholesale owner replacement. Non-Token calls
are unconstrained by G1, and return the supplied endpoint. -/
def ownerExec7 (token replacement : solana_pubkey.Pubkey)
    (endpoint : PhysicalAccountState) : Exec6 := fun ix before =>
  if ix.program_id = token then
    if ix.data.slice.val.head? = some (23#u8) ∧ ix.data.slice.val.length = 9
    then some (ownerImage7 replacement before) else none
  else some endpoint

/-- FULL quantified amountEffect3 satisfier, not merely one selected effect.
This proves that G1 contains no post-owner restriction. -/
theorem ownerExec_amountEffect7 (token replacement : solana_pubkey.Pubkey)
    (endpoint : PhysicalAccountState) :
    AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (ownerExec7 token replacement endpoint) token := by
  intro r before after key program domain success
  simp only [ownerExec7,program,ite_true] at success
  split at success
  next guard =>
    cases Option.some.inj success
    obtain ⟨a,observed,bound⟩ := observed_bound3 (before key) domain.2.1
    refine ⟨.unchanged,readOnly_op3 r guard.1 guard.2,a,observed,bound,
      a,?_,bound,?_,?_⟩
    · exact observed
    · simp [movement3]
    · intro; rfl
  next => contradiction

/-- Root boundary ownership can be identical while the raw WRITE predecessor
has a different owner. The middle image is produced by the G1 satisfier above. -/
theorem boundary_owner_not_prefix7 (token foreign key : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState)
    (distinct : foreign ≠ token)
    (entry : (before key).copied_owner = token)
    (exit : (after key).copied_owner = token) :
    (before key).copied_owner = (after key).copied_owner ∧
    (ownerImage7 foreign before key).copied_owner ≠ token := by
  exact ⟨entry.trans exit.symm,distinct⟩

/-- One Token child, followed by a direct raw write in the foreign caller.
The Token child changes owners only. The caller's raw WRITE may change amount.
No assertion that this tree is real validator execution is made. -/
def ownershipGap7 (tokenIx foreignIx : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (foreign : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) : Execution21 :=
  .call foreignIx infos [] before after true
    (.seq (.call tokenIx infos [] before (ownerImage7 foreign before) true
      (.atom before (ownerImage7 foreign before)))
      (.atom (ownerImage7 foreign before) after))

/-- Even the complete raw-tree relation plus the owner-only DATA-write rule
and the full quantified G1 contract permit the synthetic tree. The omitted
full SPL owner-transition semantics, not new trust, must exclude it. -/
theorem ownership_gap_valid7 (token foreign : solana_pubkey.Pubkey)
    (tokenIx foreignIx : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
    (tokenProgram : tokenIx.program_id = token)
    (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
    (tag : tokenIx.data.slice.val.head? = some (23#u8))
    (length : tokenIx.data.slice.val.length = 9) :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 (fun _ _ => True)
      (ownerExec7 token foreign after)
      (ownershipGap7 tokenIx foreignIx infos foreign before after)
      (ownershipGap7 tokenIx foreignIx infos foreign before after) ∧
    OwnerTrace7 foreign (ownershipGap7 tokenIx foreignIx infos foreign before after) := by
  constructor
  · refine ⟨rfl,?_,?_,rfl,rfl⟩
    · simp [Invoke6,ownerExec7,foreignProgram,distinct]
    · refine ⟨?_,True.intro,rfl⟩
      exact ⟨by simp [Invoke6,ownerExec7,tokenProgram,tag,length],True.intro,rfl,rfl⟩
  · constructor
    · intro key _; rfl
    · intro key impossible
      exact False.elim (impossible (foreignProgram.trans rfl))

/-- G1's existing Initialized/non-native domain is met by the ONLY Token
scope whenever it is met at entry. No Frozen coverage is asserted. -/
theorem ownership_gap_domain7 (token foreign key : solana_pubkey.Pubkey)
    (tokenIx foreignIx : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
    (tokenProgram : tokenIx.program_id = token)
    (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
    (domain : NonNative3 token (before key)) :
    AmountDomain6 token key (ownershipGap7 tokenIx foreignIx infos foreign before after) := by
  simp [ownershipGap7,AmountDomain6,tokenProgram,foreignProgram,distinct,domain]

/-- Raw amount projection is blind to arbitrary post-owner replacement for
EVERY opcode, not just the read-only satisfier. -/
theorem rawEffect_owner_blind7 (op : AmountOp3) (key owner : solana_pubkey.Pubkey)
    (before after : account_write.AccountCopyV1) :
    RawEffect3 op key before { after with copied_owner := owner } ↔
      RawEffect3 op key before after := by
  rfl

/-- A receipt-only G1 step, with no raw WRITE alternative. Non-Token
receipts contribute identity; Token receipts contribute their decoded effect.
This is a relational fold and retains deletion as none. -/
def ReceiptStep7 (token key : solana_pubkey.Pubkey) (r : Receipt1)
    (input output : Option Nat) : Prop :=
  if r.1.program_id = token then
    ∃ op b a, instructionOp3 r = some op ∧ RawEffect3 op key b a ∧
      vaultAmount1 b = input ∧ vaultAmount1 a = output
  else output = input

def ReceiptFold7 (token key : solana_pubkey.Pubkey) :
    List Receipt1 → Option Nat → Option Nat → Prop
  | [], input, output => output = input
  | r :: rs, input, output => ∃ mid, ReceiptStep7 token key r input mid ∧
      ReceiptFold7 token key rs mid output

/-- An unchanged G1 operation is identity on the amount observation. -/
theorem unchanged_step7 (token key : solana_pubkey.Pubkey) (r : Receipt1)
    (input output : Option Nat)
    (kind : r.1.program_id ≠ token ∨ instructionOp3 r = some .unchanged)
    (step : ReceiptStep7 token key r input output) : output = input := by
  by_cases program : r.1.program_id = token
  · obtain ⟨op,b,a,decoded,effect,bin,aout⟩ := (if_pos program).mp step
    have readonly : instructionOp3 r = some .unchanged := kind.resolve_left (by simpa [program])
    have equal := Option.some.inj (decoded.symm.trans readonly)
    subst op
    obtain ⟨n,bn,_,m,am,_,balance,_⟩ := effect
    have nm : m = n := by simpa [movement3] using balance
    rw [← bin,← aout,bn,am,nm]
  · exact (if_neg program).mp step

/-- A list of read-only or non-Token receipts cannot change amount. -/
theorem readonly_fold7 (token key : solana_pubkey.Pubkey) (rs : List Receipt1)
    (readonly : ∀ r ∈ rs, r.1.program_id ≠ token ∨ instructionOp3 r = some .unchanged)
    (input output : Option Nat) (fold : ReceiptFold7 token key rs input output) : output = input := by
  induction rs generalizing input with
  | nil => exact fold
  | cons r rs ih =>
    obtain ⟨mid,first,tail⟩ := fold
    exact (ih (fun s mem => readonly s (List.mem_cons_of_mem _ mem)) mid tail).trans
      (unchanged_step7 token key r input mid (readonly r List.mem_cons_self) first)

/-- Exact round-6 vault receipt traversal of the synthetic tree contains
only the foreign parent and read-only Token child (if their metas touch key).
The filter is unchanged; order and multiplicity are not replaced by a set. -/
theorem gap_receipts_readonly7 (token foreign key : solana_pubkey.Pubkey)
    (tokenIx foreignIx : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
    (tokenProgram : tokenIx.program_id = token)
    (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
    (tag : tokenIx.data.slice.val.head? = some (23#u8))
    (length : tokenIx.data.slice.val.length = 9) :
    ∀ r ∈ receipts6 key (ownershipGap7 tokenIx foreignIx infos foreign before after),
      r.1.program_id ≠ token ∨ instructionOp3 r = some .unchanged := by
  intro r member
  obtain ⟨o,member,eq⟩ := List.mem_map.mp member
  have rawMember := (List.mem_filter.mp member).1
  simp only [ownershipGap7,occurrences6,ite_true,List.append_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at rawMember
  rcases rawMember with rfl | rfl
  · subst r
    exact Or.inl (foreignProgram.trans_ne distinct)
  · subst r
    exact Or.inr (readOnly_op3 _ tag length)

/-- Explicit obstruction to the proposed inference FROM THE CURRENT RAW/G1
PROJECTIONS. All G1 steps in the exact vault receipt list are identity, while
the foreign raw WRITE can have any supplied different endpoint amount.
Together with ownership_gap_valid7, ownership_gap_domain7, and
ownerExec_amountEffect7 this is a nonvacuous interface countermodel.
It is NOT an actual SPL/runtime counterexample or a release finding. -/
theorem gap_not_receipt_fold7 (token foreign key : solana_pubkey.Pubkey)
    (tokenIx foreignIx : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState)
    (tokenProgram : tokenIx.program_id = token)
    (foreignProgram : foreignIx.program_id = foreign) (distinct : foreign ≠ token)
    (tag : tokenIx.data.slice.val.head? = some (23#u8))
    (length : tokenIx.data.slice.val.length = 9)
    (changed : vaultAmount1 (after key) ≠ vaultAmount1 (before key)) :
    ¬ ReceiptFold7 token key
      (receipts6 key (ownershipGap7 tokenIx foreignIx infos foreign before after))
      (vaultAmount1 (before key)) (vaultAmount1 (after key)) := by
  intro fold
  exact changed (readonly_fold7 token key _
    (gap_receipts_readonly7 token foreign key tokenIx foreignIx infos before after
      tokenProgram foreignProgram distinct tag length) _ _ fold)

/-- Root13's accepted operational package does not inspect the raw child
body either. This retains ALL its source/runtime premises; it does not
manufacture an actual successful source call or a validator instance.
Consequently its boundary conclusions alone cannot exclude ownershipGap7. -/
theorem root_body_irrelevant7 (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (success : Bool) (first second : Execution21) (events : List Step11) :
    VaultConfig.Sequence13.Root13 pool token mint pda key initial
      (.call ix infos signers before after success first) events →
    VaultConfig.Sequence13.Root13 pool token mint pda key initial
      (.call ix infos signers before after success second) events := by
  intro source
  cases source with
  | terminal => apply VaultConfig.Sequence13.Root13.terminal <;> assumption
  | handler => apply VaultConfig.Sequence13.Root13.handler <;> assumption
  | nonPool => apply VaultConfig.Sequence13.Root13.nonPool <;> assumption

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @root_body_irrelevant7
#check @combined_token_writes7
#check @foreign_write_amount7
#check @ownerExec_amountEffect7
#check @boundary_owner_not_prefix7
#check @ownership_gap_valid7
#check @ownership_gap_domain7
#check @rawEffect_owner_blind7
#check @unchanged_step7
#check @readonly_fold7
#check @gap_receipts_readonly7
#check @gap_not_receipt_fold7
#print axioms root_body_irrelevant7
#print axioms combined_token_writes7
#print axioms foreign_write_amount7
#print axioms ownerExec_amountEffect7
#print axioms boundary_owner_not_prefix7
#print axioms ownership_gap_valid7
#print axioms ownership_gap_domain7
#print axioms rawEffect_owner_blind7
#print axioms unchanged_step7
#print axioms readonly_fold7
#print axioms gap_receipts_readonly7
#print axioms gap_not_receipt_fold7
end AspisRefine.Pool.VaultCons.Write7
end
