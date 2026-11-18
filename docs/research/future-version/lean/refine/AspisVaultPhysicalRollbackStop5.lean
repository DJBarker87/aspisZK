import AspisVaultPhysicalStatement4
import AspisAmountOccurrenceFixtures3

/-! Round 5 diagnostic. The failed branch of PhysicalTransaction4 does not
constrain Transaction21.rolledBack. This is a counterexample to the statement,
not an observation about validator rollback or the pinned program. -/
noncomputable section
namespace AspisRefine.BorrowFix5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix3 AspisRefine.BorrowFix4

/-- Fully constructed physical account; no successful opaque constructor. -/
def account5 (token : solana_pubkey.Pubkey) (n : U8) : account_write.AccountCopyV1 :=
  tokenByte3 ⟨token,0#u64,⟨Slice.from [] (by simp; scalar_tac)⟩⟩ token n

def state5 (token : solana_pubkey.Pubkey) (n : U8) : PhysicalAccountState :=
  fun _ => account5 token n

/-- The retained carrier permits an unconstrained failed rollback endpoint. -/
def failed5 (token : solana_pubkey.Pubkey) : ObservedTransaction13 :=
  (⟨[],state5 token 1#u8,state5 token 1#u8,state5 token 1#u8,
    state5 token 0#u8,false⟩,[])

theorem amount5 (token : solana_pubkey.Pubkey) (n : U8) :
    vaultAmount1 (account5 token n) = some n.val :=
  (token_byte_amount3 _ token n).2

/-- ALL four Layer2Statement4 premises hold, yet its conclusion fails.
The three keys are arbitrary parameters; no distinctness or source equation
is assumed. In particular this is stronger than a single-premise violator. -/
theorem failed_rollback_counterexample5 (pool token key : solana_pubkey.Pubkey) :
    let initial := account5 token 1#u8
    let before := state5 token 1#u8
    let after := state5 token 0#u8
    let ts := [failed5 token]
    let observations : Observations1 := [[]]
    initial.copied_data.deref.val.length = 165 ∧
    before key = initial ∧ Transactions13 ts before after ∧
    List.Forall₂ (PhysicalTransaction4 pool token key) ts observations ∧
    ¬ SolvencyConclusion4 pool token key observations before after := by
  dsimp only
  refine ⟨(token_byte_amount3 _ token (1#u8)).1.2.1,rfl,?_,?_,?_⟩
  · exact ⟨rfl,rfl⟩
  · exact .cons ⟨rfl,rfl⟩ .nil
  · rintro ⟨a,b,ha,hb,inequality⟩
    have one : vaultAmount1 (state5 token 1#u8 key) = some 1 := amount5 token (1#u8)
    have zero : vaultAmount1 (state5 token 0#u8 key) = some 0 := amount5 token (0#u8)
    have aa := Option.some.inj (ha.symm.trans one)
    have bb := Option.some.inj (hb.symm.trans zero)
    simp only [sequenceSum17,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.flatten_nil,deposits16,debits16] at inequality
    simp_all

/-- The unchanged round-4 statement cannot have a proof. No added axiom,
contract, emitted function, success fact or arithmetic premise is used. -/
theorem layer2_statement_false5 (pool token key : solana_pubkey.Pubkey) :
    ¬ Layer2Statement4 := by
  intro claimed
  obtain ⟨width,initial,thread,physical,bad⟩ := failed_rollback_counterexample5 pool token key
  exact bad (claimed pool token key (account5 token 1#u8) [failed5 token] [[]]
    (state5 token 1#u8) (state5 token 0#u8) width initial thread physical)

#print failed_rollback_counterexample5
#print layer2_statement_false5
#print axioms amount5
#print axioms failed_rollback_counterexample5
#print axioms layer2_statement_false5
end AspisRefine.BorrowFix5
end
