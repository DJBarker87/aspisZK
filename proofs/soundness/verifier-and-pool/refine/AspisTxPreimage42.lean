import AspisAllKinds41

/-! Round 42. Transaction-level data shared by every kind: the observed transaction of ONE root
instruction, with the validator's fee and (optional) durable-nonce preprocessing between `before`
and `entry`, and the proof of the eight `TxFacts41` fields that do not depend on the kind.

`Preimage42 s fp prior nonce` is the state before preprocessing, given the entry state `s` (the
root's own pre-state): the fee payer `fp` held `prior` lamports, and, when the transaction uses a
durable nonce, the nonce account `nk` held the data `d` before the validator advanced it. Owners
are never changed. `TxOf42 root before` is the committed transaction `[root]` entered at
`root.pre`; its single observed root carries no step list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix42
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

def Preimage42 (s : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (prior : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)) : PhysicalAccountState :=
  fun k =>
    { copied_owner := (s k).copied_owner
      copied_lamports := if k = fp then prior else (s k).copied_lamports
      copied_data := match nonce with
        | some (nk, d) => if k = nk then d else (s k).copied_data
        | none => (s k).copied_data }

def TxOf42 (root : Execution21) (before : PhysicalAccountState) : ObservedTransaction13 :=
  (⟨[root], before, root.pre, root.post, before, true⟩, [(root, [])])

def Rss42 (token : solana_pubkey.Pubkey) (root : Execution21) : List (List Receipt1) :=
  [scopedReceipts16 token [] root]

/-- The custody preprocess holds for the fee-and-nonce preimage of a root's entry state. The only
premises are the System program identity and that a durable-nonce account, when there is one, is
System-owned in the entry state (the clause of `preprocess13` that allows its data to change). -/
theorem preprocess42 (system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (root : Execution21)
    (fp : solana_pubkey.Pubkey) (prior : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (nonceSystem : ∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) :
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system
      (TxOf42 root (Preimage42 root.pre fp prior nonce)).1 := by
  refine ⟨systemId, fun key => ⟨rfl, ?_⟩⟩
  cases nonce with
  | none => exact Or.inl rfl
  | some p =>
    obtain ⟨nk, d⟩ := p
    by_cases h : key = nk
    · subst h
      exact Or.inr (nonceSystem key d rfl)
    · left
      simp [TxOf42, Preimage42, h]

/-- The eight transaction facts, for the one-root transaction `TxOf42 root before`. Only the
distinctness of System and Token, the custody preprocess and the Pool-call count are premises. -/
theorem txFacts42 (pool token system : solana_pubkey.Pubkey) (root : Execution21)
    (before : PhysicalAccountState) (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system (TxOf42 root before).1)
    (onlyPool : AspisRefine.BorrowFix11.PoolCalls11 pool root = 1) :
    TxFacts41 pool token system root (TxOf42 root before) (Rss42 token root) :=
  ⟨systemDifferent, preprocess, rfl, rfl, rfl, Thread21.cons root [] root.pre root.post rfl (Thread21.nil _),
    rfl, onlyPool⟩

#print axioms preprocess42
#print axioms txFacts42
end AspisRefine.BorrowFix42
end
