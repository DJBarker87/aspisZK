# Round 5 exact source and statement appendix
All paths below are additions. Line numbers belong to the source bytes hashed here. Full statements include every binder and definition used to interpret the local interface. No complete runtime refinement is claimed.

## docs/research/future-version/lean/refine/AspisVaultPhysicalRollbackStop5.lean
SHA256 6e92c2cada670df862b94d9fc7446f52f583c111fb9907ad0ba02094af795dff
```lean
   1  import AspisVaultPhysicalStatement4
   2  import AspisAmountOccurrenceFixtures3
   3
   4  /-! Round 5 diagnostic. The failed branch of PhysicalTransaction4 does not
   5  constrain Transaction21.rolledBack. This is a counterexample to the statement,
   6  not an observation about validator rollback or the pinned program. -/
   7  noncomputable section
   8  namespace AspisRefine.BorrowFix5
   9  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  10  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  11  open AspisRefine.Pool.VaultCons.Sequence17
  12  open AspisRefine.Pool.VaultConfig.Sequence13
  13  open AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
  14
  15  /-- Fully constructed physical account; no successful opaque constructor. -/
  16  def account5 (token : solana_pubkey.Pubkey) (n : U8) : account_write.AccountCopyV1 :=
  17    tokenByte3 ⟨token,0#u64,⟨Slice.from [] (by simp)⟩⟩ token n
  18
  19  def state5 (token : solana_pubkey.Pubkey) (n : U8) : PhysicalAccountState :=
  20    fun _ => account5 token n
  21
  22  /-- The retained carrier permits an unconstrained failed rollback endpoint. -/
  23  def failed5 (token : solana_pubkey.Pubkey) : ObservedTransaction13 :=
  24    (⟨[],state5 token 1#u8,state5 token 1#u8,state5 token 1#u8,
  25      state5 token 0#u8,false⟩,[])
  26
  27  theorem amount5 (token : solana_pubkey.Pubkey) (n : U8) :
  28      vaultAmount1 (account5 token n) = some n.val :=
  29    (token_byte_amount3 _ token n).2
  30
  31  /-- ALL four Layer2Statement4 premises hold, yet its conclusion fails.
  32  The three keys are arbitrary parameters; no distinctness or source equation
  33  is assumed. In particular this is stronger than a single-premise violator. -/
  34  theorem failed_rollback_counterexample5 (pool token key : solana_pubkey.Pubkey) :
  35      let initial := account5 token 1#u8
  36      let before := state5 token 1#u8
  37      let after := state5 token 0#u8
  38      let ts := [failed5 token]
  39      let observations : Observations1 := [[]]
  40      initial.copied_data.deref.val.length = 165 ∧
  41      before key = initial ∧ Transactions13 ts before after ∧
  42      List.Forall₂ (PhysicalTransaction4 pool token key) ts observations ∧
  43      ¬ SolvencyConclusion4 pool token key observations before after := by
  44    dsimp only
  45    refine ⟨(token_byte_amount3 _ token (1#u8)).1.2.1,rfl,?_,?_,?_⟩
  46    · exact ⟨rfl,rfl⟩
  47    · exact .cons ⟨rfl,rfl⟩ .nil
  48    · rintro ⟨a,b,ha,hb,inequality⟩
  49      have one : vaultAmount1 (state5 token 1#u8 key) = some 1 := amount5 token (1#u8)
  50      have zero : vaultAmount1 (state5 token 0#u8 key) = some 0 := amount5 token (0#u8)
  51      have aa := Option.some.inj (ha.symm.trans one)
  52      have bb := Option.some.inj (hb.symm.trans zero)
  53      simp only [sequenceSum17,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
  54        List.flatten_nil,deposits16,debits16] at inequality
  55      simp_all
  56
  57  /-- The unchanged round-4 statement cannot have a proof. No added axiom,
  58  contract, emitted function, success fact or arithmetic premise is used. -/
  59  theorem layer2_statement_false5 (pool token key : solana_pubkey.Pubkey) :
  60      ¬ Layer2Statement4 := by
  61    intro claimed
  62    obtain ⟨width,initial,thread,physical,bad⟩ := failed_rollback_counterexample5 pool token key
  63    exact bad (claimed pool token key (account5 token 1#u8) [failed5 token] [[]]
  64      (state5 token 1#u8) (state5 token 0#u8) width initial thread physical)
  65
  66  #check @failed_rollback_counterexample5
  67  #check @layer2_statement_false5
  68  #print axioms amount5
  69  #print axioms failed_rollback_counterexample5
  70  #print axioms layer2_statement_false5
  71  end AspisRefine.BorrowFix5
  72  end
```
