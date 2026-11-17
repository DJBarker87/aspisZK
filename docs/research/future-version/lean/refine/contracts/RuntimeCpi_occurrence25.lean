import AspisSettlementPayout22

/-!
RuntimeCpi-Occurrence25, verbatim clauses from P1-ACC-ROUND25-BOUNDARY.md.
Proposed, NOT adopted. The owner decides routing to RUNTIME-CUSTODY21.
The operational observation Step is an INPUT; it is not defined by this contract.

1. A reached `invoke(ix, infos)` or `invoke_signed(ix, infos, seeds)` operation
   observes exactly one **attempt** at path `parent ++ [k]`, at that point in
   the caller's execution, and advances that parent's cursor from `k` to
   `k+1`. Its immediate-call segment is the singleton consisting of that
   attempt. It observes no other immediate child. The attempt retains the
   exact instruction, ordered account infos, unsigned/signed tag, and exact
   seed slices for a signed call. All recursive calls made by the callee
   belong below that child path, not in the parent's immediate segment.
2. On successful invocation, that attempt has a successful entered frame.
   Its entry physical state is the state immediately before the operation;
   its exit state is the callee post-state used by the existing RuntimeCpi
   refresh, writable-set and successive-call contracts. The primitive result
   is the result of that same frame. Runtime-derived signer privileges use
   these seeds and the calling program id; no signer-list/seed equality or
   CPI entry reconstruction is postulated here.
3. On invocation rejection, retain the failed attempt, result and rollback
   at the same path. Distinguish rejection before callee entry from an entered
   callee failure. A failed pre-entry attempt must not be represented as a
   successful entered callee. The validator observation supplied by the owner
   must expose attempts if the desired equality includes *all* reached
   invokes; a trace of entered frames alone is insufficient on rejection
   paths. This distinction disappears for calls in a committed successful
   terminal run because the source propagates invocation errors.
4. Each opaque copy boundary contributes precisely the singleton invocation
   attempt of its underlying invoke, followed by the specified reads and no
   further invocation attempt. The indexes and copied values are the actual
   boundary arguments and outputs. A borrow failure after a successful invoke
   retains that successful child attempt even though the wrapper returns an
   error. Form 6 contributes its single unsigned invoke attempt, with the
   existing clear/invoke/get ordering; clear/get add no child. These clauses
   apply to all seven runtime methods and form 6, rather than just settlement.
5. Sequential operational steps concatenate immediate-call segments in
   execution order and thread their cursor and physical continuation state.
   Steps with no invocation operation contribute the empty segment and do
   not advance the cursor. A source exception stops evaluation at its reached
   prefix. For a root at transaction position `ri`, `parent = [ri]` and its
   cursor starts at zero. Root position is supplied by actual transaction
   evaluation, not inferred from equality with `PaymentRun19`.


The data below expose operation arguments, results and observations. No field
asserts a handler call list, a settlement predicate or attribution. `read` is
the supplied SDK read interpretation, not a newly adopted behavior assumption.
-/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Occurrence25
open Aeneas Aeneas.Std AspisX2

/-- Both on-chain errors and source exceptions stop the reached prefix. -/
inductive Outcome (α : Type) where
  | ok (value : α)
  | error (error : solana_program_error.ProgramError)
  | abort (error : Aeneas.Std.Error)
  | diverge

def Outcome.map {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .ok a => .ok (f a)
  | .error e => .error e
  | .abort e => .abort e
  | .diverge => .diverge

def Outcome.succeeded {α : Type} : Outcome α → Bool
  | .ok _ => true
  | _ => false

/-- A returned ProgramError can be caught by a source continuation; an
Aeneas abort/divergence cannot. The terminal caller propagates its invoke errors. -/
def Outcome.returned {α : Type} : Outcome α → Bool
  | .ok _ | .error _ => true
  | .abort _ | .diverge => false

abbrev ReturnData := Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)

/-- Observation data, not custody or effect assertions. -/
structure State where
  accounts : PhysicalAccountState
  returnData : ReturnData

inductive Method where
  | invoke
  | invokeSigned (seeds : Slice (Slice (Slice U8)))
  | copy (index : Usize)
  | copyTwo (first second : Usize)
  | signedCopy (seeds : Slice (Slice (Slice U8))) (index : Usize)
  | signedCopyTwo (seeds : Slice (Slice (Slice U8))) (first second : Usize)
  | signedOwnerCopy (seeds : Slice (Slice (Slice U8))) (ownerIndex index : Usize)
  | forReturnData

def Method.seeds : Method → Option (Slice (Slice (Slice U8)))
  | .invokeSigned s | .signedCopy s _ | .signedCopyTwo s _ _ | .signedOwnerCopy s _ _ => some s
  | _ => none

structure Invocation where
  caller : solana_pubkey.Pubkey
  instruction : solana_instruction.Instruction
  infos : Slice solana_account_info.AccountInfo
  method : Method

inductive Value where
  | unit
  | one (copy : account_write.AccountCopyV1)
  | two (first second : account_write.AccountCopyV1)
  | ownerCopy (owner : solana_pubkey.Pubkey) (copy : account_write.AccountCopyV1)
  | returned (data : ReturnData)

/-- A non-invocation source step may write accounts. This contract constrains
its invocation segment only, not its separate account-write semantics. -/
inductive Operation where
  | invoke (invocation : Invocation)
  | silent (result : Outcome Value) (after : State)

structure Frame where
  instruction : solana_instruction.Instruction
  infos : Slice solana_account_info.AccountInfo
  signers : List solana_pubkey.Pubkey
  before : PhysicalAccountState
  tentative : PhysicalAccountState
  result : Outcome Unit
  body : AspisRefine.Payment.Execution21

structure Attempt where
  path : List Nat
  caller : solana_pubkey.Pubkey
  instruction : solana_instruction.Instruction
  infos : Slice solana_account_info.AccountInfo
  seeds : Option (Slice (Slice (Slice U8)))
  before : State
  after : State
  result : Outcome Unit
  entered : Option Frame

/-- The same result and physical endpoints belong to the same entered frame.
No equality between a signer list and seeds, or CPI entry reconstruction.
The validator supplies the frame's runtime-derived signer privileges. -/
def Attempt.faithful (a : Attempt) : Prop :=
  match a.entered with
  | none => a.result.succeeded = false ∧ a.after.accounts = a.before.accounts
  | some f =>
    f.instruction = a.instruction ∧ f.infos = a.infos ∧
    f.before = a.before.accounts ∧ f.result = a.result ∧
    f.body.pre = f.before ∧ f.body.post = f.tentative ∧
    a.after.accounts = if a.result.succeeded then f.tentative else f.before

inductive Action where
  | attempt (a : Attempt)
  | copy (index : Usize) (result : Outcome account_write.AccountCopyV1)
  | owner (index : Usize) (result : Outcome solana_pubkey.Pubkey)
  | clear
  | get (result : Outcome ReturnData)

/-- The callbacks denote the ACTUAL supplied read observations at this state.
They do not carry a handler, payout or attribution conclusion. -/
structure Reads where
  copy : State → Slice solana_account_info.AccountInfo → Usize → Outcome account_write.AccountCopyV1
  owner : State → Slice solana_account_info.AccountInfo → Usize → Outcome solana_pubkey.Pubkey
  get : State → Outcome ReturnData

def readOne (read : Reads) (s : State) (infos : Slice solana_account_info.AccountInfo)
    (index : Usize) : Outcome Value × List Action :=
  let v := read.copy s infos index
  (v.map Value.one, [.copy index v])

def readTwo (read : Reads) (s : State) (infos : Slice solana_account_info.AccountInfo)
    (first second : Usize) : Outcome Value × List Action :=
  let v := read.copy s infos first
  match v with
  | .ok x =>
    let w := read.copy s infos second
    (w.map (Value.two x), [.copy first v, .copy second w])
  | .error e => (.error e, [.copy first v])
  | .abort e => (.abort e, [.copy first v])
  | .diverge => (.diverge, [.copy first v])

def readOwnerCopy (read : Reads) (s : State) (infos : Slice solana_account_info.AccountInfo)
    (ownerIndex index : Usize) : Outcome Value × List Action :=
  let v := read.owner s infos ownerIndex
  match v with
  | .ok x =>
    let w := read.copy s infos index
    (w.map (Value.ownerCopy x), [.owner ownerIndex v, .copy index w])
  | .error e => (.error e, [.owner ownerIndex v])
  | .abort e => (.abort e, [.owner ownerIndex v])
  | .diverge => (.diverge, [.owner ownerIndex v])

/-- A successful primitive followed by exactly its wrapper's reached reads.
Read failure stops the suffix, retaining the primitive attempt. -/
def suffix (read : Reads) (i : Invocation) (after : State) : Outcome Value × List Action :=
  match i.method with
  | .invoke | .invokeSigned _ => (.ok .unit, [])
  | .copy j | .signedCopy _ j => readOne read after i.infos j
  | .copyTwo j k | .signedCopyTwo _ j k => readTwo read after i.infos j k
  | .signedOwnerCopy _ j k => readOwnerCopy read after i.infos j k
  | .forReturnData =>
    let v := read.get after
    (v.map Value.returned, [.get v])

def beforeInvoke (i : Invocation) (s : State) : State :=
  match i.method with
  | .forReturnData => {s with returnData := none}
  | _ => s

def actionsBefore (i : Invocation) : List Action :=
  match i.method with
  | .forReturnData => [.clear]
  | _ => []

/-- Source exceptions and rejected invokes skip every wrapper read. -/
def finish (read : Reads) (i : Invocation) (a : Attempt) : Outcome Value × List Action :=
  match a.result with
  | .ok _ => suffix read i a.after
  | .error e => (.error e, [])
  | .abort e => (.abort e, [])
  | .diverge => (.diverge, [])

structure Observation where
  result : Outcome Value
  after : State
  segment : List Attempt
  cursor : Nat
  actions : List Action

abbrev Reached := List Nat → Nat → Operation → State → Prop

abbrev Step := List Nat → Nat → Operation → State → Observation → Prop

/-- Clauses 1--4 for ONE supplied operational boundary observation. -/
def Conforms (read : Reads) (parent : List Nat) (k : Nat)
    (op : Operation) (before : State) (out : Observation) : Prop :=
  match op with
  | .silent result after =>
    out.result = result ∧ out.after = after ∧ out.segment = [] ∧
    out.cursor = k ∧ out.actions = []
  | .invoke i => ∃ a,
    out.segment = [a] ∧ a.path = parent ++ [k] ∧ out.cursor = k + 1 ∧
    a.caller = i.caller ∧ a.instruction = i.instruction ∧ a.infos = i.infos ∧
    a.seeds = i.method.seeds ∧ a.before = beforeInvoke i before ∧
    a.faithful ∧ (a.result.succeeded = true → ∃ f, a.entered = some f) ∧
    out.after = a.after ∧ out.result = (finish read i a).1 ∧
    out.actions = actionsBefore i ++ [.attempt a] ++ (finish read i a).2

end AspisRefine.Occurrence25
namespace AspisX2
open AspisRefine.Occurrence25

/-- RuntimeCpi-Occurrence25: NOT an axiom and NOT adopted. `Step` is supplied
by the validator/emission execution correspondence, independently of Conforms.
The independent Reached relation is the source-operation domain; its exact
coverage by Step is required, so an empty Step cannot omit a reached invoke.
It is not an arbitrary successful pure function equation. Clause 5 is
implemented by Sequence below.
No whole-handler child-list or settlement-attribution equation occurs here. -/
def _root_.AspisContracts.RuntimeCpi.occurrence25
    (reached : AspisRefine.Occurrence25.Reached)
    (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step) : Prop :=
  (∀ parent k op before, reached parent k op before ↔ ∃ out, step parent k op before out) ∧
  ∀ parent k op before out, step parent k op before out → Conforms read parent k op before out

end AspisX2
namespace AspisRefine.Occurrence25

/-- Composition of operational observations (clause 5). An abort/divergence can only
end a reached prefix. A returned ProgramError may be caught by source control
flow; propagation ends the prefix instead. No rule skips a reached operation.
At transaction position ri the root starts at parent=[ri], cursor=0.
This is an operational derivation type, not a theorem that a supplied validator
root has such a derivation. -/
inductive Sequence (step : Step) (parent : List Nat) :
    Nat → State → List Operation → List Observation → Nat → State → Prop
  | nil (k s) : Sequence step parent k s [] [] k s
  | stop (k s op out) (h : step parent k op s out)
      (failed : out.result.succeeded = false) :
      Sequence step parent k s [op] [out] out.cursor out.after
  | next (k s op out ops outs endCursor after)
      (h : step parent k op s out) (returned : out.result.returned = true)
      (rest : Sequence step parent out.cursor out.after ops outs endCursor after) :
      Sequence step parent k s (op :: ops) (out :: outs) endCursor after

set_option pp.fullNames true
set_option pp.piBinderNames true
#check AspisContracts.RuntimeCpi.occurrence25
#print axioms AspisContracts.RuntimeCpi.occurrence25
end AspisRefine.Occurrence25
end
