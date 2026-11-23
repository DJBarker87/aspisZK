import AspisCheckpointWitness58
import AspisThreading43

/-! Round 58, part 5. The structural premises of the class `checkpoint` are jointly satisfiable.

`checkpoint_class_satisfier58`: a one-root transaction whose root is a Pool call with the body `seq (System call with an atom body that changes nothing) (atom)`,
the atom a data write at one account `k1` that is not Token-owned. It is in `TxClass58` through the constructor `checkpoint`, with `Raw6` for the execution relation that
admits exactly those two calls, `ForeignOnly43` (no Pool or Token call below the root), `ForeignRules44` (the owner-only data frame and the owner-change
projection hold at both atoms), `SysBodies26` (row S) and `AllCallsSucceeded`.
It shows that the premises of `checkpoint` and of `tx_class58_checkpoint` other than the run (`run`, `occurrence`) do not contradict one another, and that a
data write by the Pool at an account that is not Token-owned is allowed while the (Token-owned) vault `key` is covered by the class. It is NOT a witness for the emitted
instruction: the System call changes nothing and the Pool atom is one arbitrary write; no run of `process_pair_forest_checkpoint_with_runtime_v1` is exhibited. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix58
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix48
  AspisRefine.BorrowFix49
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix47
open AspisRefine.BorrowFix50 AspisRefine.BorrowFix51 AspisRefine.BorrowFix26
attribute [local instance] Classical.propDecidable

def writeAt58 (s : PhysicalAccountState) (k1 : solana_pubkey.Pubkey) (d : alloc.vec.Vec U8) : PhysicalAccountState :=
  fun k => if k = k1 then { s k with copied_data := d } else s k

def ckBody58 (pool system : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) : Execution21 :=
  .seq (call6 system s s (.atom s s)) (.atom s s')

def ckRoot58 (pool system : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) : Execution21 :=
  call6 pool s s' (ckBody58 pool system s s')

def ckExec58 (pool system : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) : Exec6 :=
  fun ix st => if ix = plainIx6 pool ∧ st = s then some s' else if ix = plainIx6 system ∧ st = s then some s else none

theorem ckBody_rowS58 (pool system : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) :
    SysBodies26 system (ckBody58 pool system s s') := by
  refine ⟨?_, trivial⟩
  intro _ _
  exact ⟨rfl, rfl, fun key _ => rfl⟩

theorem ckRaw58 (pool system : solana_pubkey.Pubkey) (poolNotSystem : pool ≠ system) (s s' : PhysicalAccountState) :
    Raw6 (fun _ _ => True) (ckExec58 pool system s s') (ckRoot58 pool system s s') := by
  have hne : plainIx6 system ≠ plainIx6 pool := fun h => poolNotSystem (congrArg solana_instruction.Instruction.program_id h).symm
  refine ⟨?_, ⟨⟨?_, trivial, rfl, rfl⟩, trivial, rfl⟩, rfl, rfl⟩
  · simp [Invoke6, ckExec58, ckRoot58, call6]
  · simp [Invoke6, ckExec58, call6, hne]

theorem checkpoint_class_satisfier58 (pool token system key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (poolNotSystem : pool ≠ system) (systemDifferent : system ≠ token) (poolToken : pool ≠ token)
    (s : PhysicalAccountState) (k1 : solana_pubkey.Pubkey) (d : alloc.vec.Vec U8)
    (notToken : (s k1).copied_owner ≠ token)
    (fp : solana_pubkey.Pubkey) (prior : U64) :
    TxClass58 pool token key initial
      (TxOf42 (ckRoot58 pool system s (writeAt58 s k1 d))
        (Preimage42 (ckRoot58 pool system s (writeAt58 s k1 d)).pre fp prior none))
      (Rss42 token (ckRoot58 pool system s (writeAt58 s k1 d))) := by
  have raw := ckRaw58 pool system poolNotSystem s (writeAt58 s k1 d)
  have ownerKept : ∀ key, ((writeAt58 s k1 d) key).copied_owner = (s key).copied_owner := by
    intro key
    by_cases h : key = k1 <;> simp [writeAt58, h]
  have rulesBody : ForeignRules44 token pool (ckBody58 pool system s (writeAt58 s k1 d)) := by
    refine ⟨⟨fun k _ _ => rfl, fun k hk => absurd rfl hk⟩, ?_, ?_⟩
    · intro k hk _
      by_cases h : k = k1
      · subst h; exact absurd hk notToken
      · simp [writeAt58, h]
    · intro k hk; exact absurd (ownerKept k) hk
  have onlyBody : ForeignOnly43 pool token (ckBody58 pool system s (writeAt58 s k1 d)) :=
    ⟨⟨fun h => poolNotSystem h.symm, systemDifferent, trivial⟩, trivial⟩
  refine TxClass58.checkpoint system rfl rfl ?_ rfl
    (preprocess42 system systemId _ fp prior none (by intro nk d h; simp at h)) systemDifferent poolToken ?_ ?_ ?_ ?_
    (fun _ _ => True) (ckExec58 pool system s (writeAt58 s k1 d)) ?_ ?_
  · exact Thread21.cons _ [] _ _ rfl (Thread21.nil _)
  · intro e he
    simp only [TxOf42, List.mem_singleton] at he
    subst he
    exact ⟨rfl, ⟨rfl, trivial⟩, trivial⟩
  · intro r' hr
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    exact ⟨plainIx6 pool, emptyInfos6, [], s, writeAt58 s k1 d, true, _, rfl⟩
  · intro r' hr ix' infos' sg' b' a' s' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1; rfl
  · intro r' hr ix' infos' sg' b' a' s' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h7; exact onlyBody
  · intro r' hr
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    exact raw
  · intro r' hr ix' infos' sg' b' a' s' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1 h7; exact rulesBody

#print axioms ckBody_rowS58
#print axioms ckRaw58
#print axioms checkpoint_class_satisfier58
end AspisRefine.BorrowFix58
end
