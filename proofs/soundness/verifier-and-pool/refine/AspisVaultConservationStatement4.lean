import AspisVaultAmountEffect3

/-! Round 4 corrects the round-1 accounting specification (now superseded).
Processor dependency: registry spl-token-interface 2.0.0 instruction.rs:497-513
and 527-542: amount is the first eight bytes after the tag; checked forms also
require a decimals byte; trailing bytes are ignored. instructionOp3 already
implements this complete prefix domain, with decodedFlow1 as an exact-length
fast path and fallbackOp3 for the rest. This projection keeps precisely its
Transfer/TransferChecked and MintTo/MintToChecked cases. Burn/Close are NOT
credits and remain visible to the classification theorem. No external decoder
refinement or G2 receipt linkage is claimed. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

def decodedFlow4 (r : Receipt1) :
    Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) :=
  match instructionOp3 r with
  | some (.transfer source dest n) => some (false, some source, dest, n)
  | some (.mint dest n) => some (true, none, dest, n)
  | _ => none

/-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
excluding them is a required conservation proof obligation. -/
def contribution4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  if r.1.program_id ≠ token then (0,0,0) else
  match decodedFlow4 r with
  | none => (0,0,0)
  | some (minted,source,destination,amount) =>
    if minted then (0,0,if destination = key then amount else 0)
    else if source = some destination then (0,0,0)
    else if pool ∈ r.2 then
      (if destination = key then amount else 0,
       if source = some key then amount else 0,0)
    else (0,0,if destination = key then amount else 0)

def totals4 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  rs.foldl (fun a r => let b := contribution4 pool token key r
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)

/-- No truncated Nat subtraction and no wraparound. Existential amounts must
be exactly the two raw physical amount observations. -/
def Balance4 (pool token key : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
    b + (totals4 pool token key rs).2.1 =
      a + (totals4 pool token key rs).1 + (totals4 pool token key rs).2.2

/-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
identical observations cannot collapse into one map entry. -/
-- Observations1 is reused unchanged from round 1.

def transactionBalances4 (pool token key : solana_pubkey.Pubkey) :
    List ObservedTransaction13 → Observations1 → Prop
  | [], [] => True
  | t :: ts, rs :: rss =>
      rs.length = t.2.length ∧
      List.Forall₂ (fun r receipts => Balance4 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
      Balance4 pool token key t.1.before t.1.after rs.flatten ∧
      transactionBalances4 pool token key ts rss
  | _, _ => False

/-- ONE target predicate: the accepted round-13 operational domain, plus the
amount claim at every root, every transaction and the complete interval.
This definition does not prove the predicate inhabited. Raw receipt linkage,
D/W source attribution and amount semantics remain explicit record obligations.
No conservation conclusion is used as a premise or adopted runtime contract. -/
def VaultConservationStatement4 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  Transactions13 ts before after ∧ before key = initial ∧
  transactionBalances4 pool token key ts observations ∧
  Balance4 pool token key before after observations.flatten.flatten

set_option pp.fullNames true
set_option pp.piBinderNames true
#print decodedFlow4
#print VaultConservationStatement4
#print axioms VaultConservationStatement4
end AspisRefine.Pool.VaultCons
end
