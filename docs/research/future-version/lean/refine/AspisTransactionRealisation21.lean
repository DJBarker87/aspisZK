import AspisPaymentExperiment19
import AspisPaymentPhysicalEvent19

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2

/-- Ordered invocation tree. Atoms include direct account writes; calls include
CPIs and their complete child execution. No disjoint-account premise. -/
inductive Execution21 where
  | atom (before after : PhysicalAccountState)
  | call (ix : solana_instruction.Instruction)
      (accounts : Slice solana_account_info.AccountInfo)
      (signers : List solana_pubkey.Pubkey)
      (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21)
  | seq (first second : Execution21)

def Execution21.pre : Execution21 → PhysicalAccountState
  | .atom b _ => b
  | .call _ _ _ b _ _ _ => b
  | .seq a _ => a.pre

def Execution21.post : Execution21 → PhysicalAccountState
  | .atom _ a => a
  | .call _ _ _ b a success _ => if success then a else b
  | .seq _ b => b.post

/-- `atom` and `invoke` are the separately open validator semantics, NOT an
arbitrary permission to mutate state. Instantiating them with actual validator
execution is CUSTODY-TRACE20. The invocation row sees the complete child tree. -/
def Execution21.Valid
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop) : Execution21 → Prop
  | .atom b a => atom b a
  | .call ix accounts signers b a success body =>
      invoke ix accounts signers b a success body ∧ body.Valid atom invoke ∧
      body.pre = b ∧ body.post = a
  | .seq a b => a.Valid atom invoke ∧ b.Valid atom invoke ∧ a.post = b.pre

/-- Each transaction instruction is a root call. Failed CPIs may be caught;
a failed root aborts the transaction. -/
def Execution21.RootSuccess : Execution21 → Prop
  | .call _ _ _ _ _ success _ => success = true
  | _ => False

inductive Thread21 : List Execution21 → PhysicalAccountState → PhysicalAccountState → Prop
  | nil (s) : Thread21 [] s s
  | cons (e es b a) : e.pre = b → Thread21 es e.post a → Thread21 (e :: es) b a

/-- Complete transaction endpoints. Entry includes validator preprocessing
(fees); rolledBack retains the runtime-specified fee/nonce effects on failure.
Neither is silently equated to the original pre-state. -/
structure Transaction21 where
  instructions : List Execution21
  before : PhysicalAccountState
  entry : PhysicalAccountState
  tentative : PhysicalAccountState
  rolledBack : PhysicalAccountState
  committed : Bool

def Transaction21.after (t : Transaction21) : PhysicalAccountState :=
  if t.committed then t.tentative else t.rolledBack

/-- Exact selected-root identity and source outcome. This is an operational
source/validator realization target, not a custody or field-agreement axiom.
It covers rejection as well as success, and does not mention payouts. -/
def SourceCall21 (r : PaymentRun19) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = r.program ∧ ix.data.slice = r.data ∧ accounts = r.accounts ∧
      ∃ result,
        pair_forest.process_pair_forest_terminal_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          r.program r.accounts r.data r.slot r.rent r.before = .ok (result,r.after) ∧
        success = (match result with | .Ok _ => true | .Err _ => false)
  | _ => False

/-- Full ordered transaction with one selected top-level Pool call. Other
instructions may touch the SAME vault and destination. All physical endpoints
are threaded, including child CPI endpoints and rollback. `SourceCall21` must
be justified from validator/source execution, not manufactured from a payout. -/
def TransactionRealisation21
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
      PhysicalAccountState → Prop)
    (r : PaymentRun19) (t : Transaction21) : Prop :=
  atom t.before t.entry ∧
  (t.committed = false → rollback t.before t.entry t.tentative t.rolledBack) ∧
  Thread21 t.instructions t.entry t.tentative ∧
  (∀ e ∈ t.instructions, e.Valid atom invoke) ∧
  (t.committed = true ↔ ∀ e ∈ t.instructions, e.RootSuccess) ∧
  ∃ e ∈ t.instructions, SourceCall21 r e

 theorem committed_source_success21
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
      PhysicalAccountState → Prop)
    (r : PaymentRun19) (t : Transaction21)
    (realised : TransactionRealisation21 atom invoke rollback r t)
    (committed : t.committed = true) : HandlerSuccess19 r := by
  obtain ⟨_,_,_,_,hc,e,he,hs⟩ := realised
  have hok := hc.mp committed e he
  cases e with
  | atom b a => exact False.elim hs
  | seq a b => exact False.elim hs
  | call ix accounts signers b a success body =>
      obtain ⟨_,_,_,result,hr,hresult⟩ := hs
      cases result with
      | Ok v => cases v; exact hr
      | Err err => simp only [Execution21.RootSuccess] at hok; simp_all

 theorem rollback21 (t : Transaction21) (h : t.committed = false) :
    t.after = t.rolledBack := by simp [Transaction21.after,h]

/-- Small exact arithmetic countermodel: two individually exact settlements
produce a net transaction payout that is neither decoded instruction amount.
This refutes aggregate-to-single-fields inference, not on-chain soundness. -/
def ExactDelta21 (v0 d0 v1 d1 amount : Nat) : Prop :=
  v1 + amount = v0 ∧ d1 = d0 + amount

 theorem two_settlements_not_one_amount21 :
    ExactDelta21 20 0 15 5 5 ∧ ExactDelta21 15 5 10 10 5 ∧
    ExactDelta21 20 0 10 10 10 ∧ (5 : Nat) ≠ 10 := by
  norm_num [ExactDelta21]

 theorem net_delta_not_single_delta21 :
    ¬ (∀ v0 d0 v1 d1 v2 d2 a b total : Nat,
      ExactDelta21 v0 d0 v1 d1 a → ExactDelta21 v1 d1 v2 d2 b →
      ExactDelta21 v0 d0 v2 d2 total → a = total) := by
  intro h
  obtain ⟨ha,hb,ht,hne⟩ := two_settlements_not_one_amount21
  exact hne (h 20 0 15 5 10 10 5 5 10 ha hb ht)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @committed_source_success21
#check @rollback21
#check @two_settlements_not_one_amount21
#check @net_delta_not_single_delta21
#print axioms committed_source_success21
#print axioms rollback21
#print axioms two_settlements_not_one_amount21
#print axioms net_delta_not_single_delta21
end AspisRefine.Payment
end
