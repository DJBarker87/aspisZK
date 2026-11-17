import AspisVaultTransactionSequence13

/-! VAULT-CONS round 1: a specification, NOT a conservation theorem.
Receipts below are raw observations. Their complete physical/source linkage is
an open obligation; no contract or hypothesis asserting conservation is added.
The target is not asserted for arbitrary, invented receipt lists. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

/-- Mathematical little-endian decoding, with no machine-word arithmetic. -/
def littleEndian1 : List U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * littleEndian1 bs

/-- Amount is independent of Initialized/Frozen. Short/long images are outside
this observation's domain, rather than silently decoding a missing byte as 0. -/
def vaultAmount1 (a : account_write.AccountCopyV1) : Option Nat :=
  if a.copied_data.deref.val.length = 165 then
    some (littleEndian1 ((a.copied_data.deref.val.drop 64).take 8))
  else none

/-- Raw successful, committed-effect instruction observation: instruction and
ALL invoking ancestors. Occurrences are positional list entries (duplicates
are retained). Excluding rolled-back child effects needs runtime linkage. -/
abbrev Receipt1 := solana_instruction.Instruction × List solana_pubkey.Pubkey

/-- Raw AccountMeta lookup; not an AccountInfo name or a token authority. -/
def metaKey1 (ix : solana_instruction.Instruction) (n : Nat) : Option solana_pubkey.Pubkey :=
  (ix.accounts.slice.val[n]?).map (fun m => m.pubkey)

/-- Exact legacy Transfer (3), TransferChecked (12), MintTo (7), MintToChecked
(14) wire shape. MintTo's account 0 is the mint, not a debited token account.
Instruction success supplies mint/decimals/authority checks in later proofs. -/
def decodedFlow1 (r : Receipt1) : Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) := do
  let ix := r.1
  let tag ← ix.data.slice.val.head?
  let checked := tag = 12#u8 ∨ tag = 14#u8
  if ix.data.slice.val.length ≠ (if checked then 10 else 9) then none else do
    let amount := littleEndian1 ((ix.data.slice.val.drop 1).take 8)
    if tag = 3#u8 ∨ tag = 12#u8 then
      let source ← metaKey1 ix 0
      let destination ← metaKey1 ix (if tag = 12#u8 then 2 else 1)
      some (false, some source, destination, amount)
    else if tag = 7#u8 ∨ tag = 14#u8 then
      let destination ← metaKey1 ix 1
      some (true, none, destination, amount)
    else none

/-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
excluding them is a required conservation proof obligation. -/
def contribution1 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  if r.1.program_id ≠ token then (0,0,0) else
  match decodedFlow1 r with
  | none => (0,0,0)
  | some (minted,source,destination,amount) =>
    if minted then (0,0,if destination = key then amount else 0)
    else if source = some destination then (0,0,0)
    else if pool ∈ r.2 then
      (if destination = key then amount else 0,
       if source = some key then amount else 0,0)
    else (0,0,if destination = key then amount else 0)

def totals1 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  rs.foldl (fun a r => let b := contribution1 pool token key r
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)

/-- No truncated Nat subtraction and no wraparound. Existential amounts must
be exactly the two raw physical amount observations. -/
def Balance1 (pool token key : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
    b + (totals1 pool token key rs).2.1 =
      a + (totals1 pool token key rs).1 + (totals1 pool token key rs).2.2

/-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
identical observations cannot collapse into one map entry. -/
abbrev Observations1 := List (List (List Receipt1))

def transactionBalances1 (pool token key : solana_pubkey.Pubkey) :
    List ObservedTransaction13 → Observations1 → Prop
  | [], [] => True
  | t :: ts, rs :: rss =>
      rs.length = t.2.length ∧
      List.Forall₂ (fun r receipts => Balance1 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
      Balance1 pool token key t.1.before t.1.after rs.flatten ∧
      transactionBalances1 pool token key ts rss
  | _, _ => False

/-- ONE target predicate: the accepted round-13 operational domain, plus the
amount claim at every root, every transaction and the complete interval.
This definition does not prove the predicate inhabited. Raw receipt linkage,
D/W source attribution and amount semantics remain explicit record obligations.
No conservation conclusion is used as a premise or adopted runtime contract. -/
def VaultConservationStatement1 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  Transactions13 ts before after ∧ before key = initial ∧
  transactionBalances1 pool token key ts observations ∧
  Balance1 pool token key before after observations.flatten.flatten

set_option pp.fullNames true
set_option pp.piBinderNames true
#print VaultConservationStatement1
#print Balance1
#print axioms littleEndian1
#print axioms vaultAmount1
#print axioms decodedFlow1
#print axioms contribution1
#print axioms totals1
#print axioms Balance1
#print axioms transactionBalances1
#print axioms VaultConservationStatement1
end AspisRefine.Pool.VaultCons
end
