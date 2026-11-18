import AspisVaultPoolArithmetic16
import AspisVaultPoolSource16

/-! Round 16: amount accounting on the actual computed Pool log. The amount
contracts constrain the same primitive interpretations as the adopted endpoint.
The domain is explicitly the existing Initialized non-native G1 domain;
Frozen-input extension and physical deployment linkage remain separate. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
attribute [local instance] Classical.propDecidable

def debits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  (rs.map (fun r => (contribution4 pool token key r).2.1)).sum

def deposits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  (rs.map (fun r => (contribution4 pool token key r).1)).sum

/-- Receipt instructions are computed from the actual source log. System and
InitializeAccount3 contribute zero; only the planned Token transfers survive
numeric accounting. Verifier and WRITE are framed separately, not CPI terms. -/
def computedReceipts16 {R : Type} (pool : solana_pubkey.Pubkey) : List (Entry R) → List Receipt1 :=
  List.filterMap (fun e => match e with | .pool c => some (instruction c,[pool]) | _ => none)

/-- Repeats the unchanged G1 caller domain at each actual primitive state.
This contains no effect or amount equation. -/
def PoolDomain16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (token key : solana_pubkey.Pubkey) :
    PhysicalAccountState → List (Entry R) → Prop
  | _, [] => True
  | b, e :: es =>
      (match e with | .pool c => (instruction c).program_id = token → NonNative3 token (b key) | _ => True) ∧
      PoolDomain16 u s v w token key (effect u s v w b e) es

theorem noTransfer_contribution16 (builders : SystemBuilders12)
    (pool token key : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
    contribution4 pool token key (ix,[pool]) = (0,0,0) := by
  rcases good with built | tag
  · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
    have ne := system_built_not_token a b c d e f g h ix built token tokenId
    simp [contribution4,ne]
  · have decoded : instructionOp3 (ix,[pool]) = some .unchanged := by
      simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
    simp [contribution4,decodedFlow4,decoded]

theorem data_ledger16 (b a : account_write.AccountCopyV1)
    (same : systemConfig5 a = systemConfig5 b) : ledgerValue3 a = ledgerValue3 b := by
  have bytes : a.copied_data = b.copied_data := congrArg Prod.snd same
  simp only [ledgerValue3,vaultAmount1,bytes]

/-- Source-classified fold, not a preservation callback. Every nonzero term
is a successful source-planned Token transfer and uses round 3's full amount
projection. The induction also derives custody/liveness at each fold input. -/
theorem pool_fold_accounting16 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (pool token mint pda key : solana_pubkey.Pubkey)
    (arithmetic : PoolArithmetic16 token u s)
    (init : ExistingInit16 u s)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (readonly : Readonly16 v) (builders : SystemBuilders12)
    (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial)
    (b : PhysicalAccountState) (log : List (Entry R))
    (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
    (live : Live11 (b key)) (shape : GoodEntries16 log)
    (domain : PoolDomain16 u s v w token key b log)
    (excluded : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ log → a.key ≠ key) :
    custodyConfigurationBytes (fold u s v w b log key) = custodyConfigurationBytes initial ∧
    Live11 (fold u s v w b log key) ∧
    ledgerValue3 (fold u s v w b log key) + debits16 pool token key (computedReceipts16 pool log) =
      ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool log) ∧
    credits16 pool token key (computedReceipts16 pool log) = 0 := by
  induction log generalizing b with
  | nil => exact ⟨entry,live,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
  | cons e es ih =>
    have good := shape e List.mem_cons_self
    have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
    have one : custodyConfigurationBytes (effect u s v w b e key) = custodyConfigurationBytes (b key) ∧
        stateByte11 (effect u s v w b e key) = stateByte11 (b key) ∧
        ledgerValue3 (effect u s v w b e key) + debits16 pool token key (computedReceipts16 pool [e]) =
          ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool [e]) ∧
        credits16 pool token key (computedReceipts16 pool [e]) = 0 := by
      cases e with
      | pool c =>
        rcases good with nt | ⟨safe,success⟩
        · have same := noTransfer_step16 u s foreign init builders token mint pda initial initialization b key entry live c nt
          have split := same_data_split12 _ _ same
          have eq := data_ledger16 _ _ same
          have zero := noTransfer_contribution16 builders pool token key initialization.2.1 (instruction c) nt
          exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
            by simp [computedReceipts16,credits16,zero]⟩
        · have split := pool_step12 u s spl foreign builders token mint pda initial initialization b key entry live c safe
          by_cases isToken : (instruction c).program_id = token
          · obtain ⟨op,decoded,raw⟩ := call_rawEffect16 u s token key arithmetic c b isToken (domain.1 isToken) success [pool]
            have tags : (instruction c).data.slice.val.head? = some (12#u8) ∨
                (instruction c).data.slice.val.head? = some (18#u8) := by
              rcases safe with built | ⟨tag,tail,bytes,tagEq⟩
              · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
                exact False.elim (system_built_not_token a b c d e f g h _ built token initialization.2.1 isToken)
              · change (instruction c).data.val.head? = _ ∨ (instruction c).data.val.head? = _
                rw [bytes]
                rcases tagEq with rfl | rfl <;> simp
            obtain ⟨eq,zero,_⟩ := pool_ledger16 pool token key (instruction c,[pool]) op (b key)
              (poolEffect u s b c key) isToken (by simp) decoded (allowed_op16 _ _ tags decoded) raw
            exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16] using eq,
              by simpa [computedReceipts16,credits16] using zero⟩
          · have raw := foreign token (instruction c) b key owner isToken
            have same : systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
              cases c <;> first | exact raw.1 _ | exact raw.2 _ _
            have eq := data_ledger16 _ _ same
            have zero : contribution4 pool token key (instruction c,[pool]) = (0,0,0) := by simp [contribution4,isToken]
            exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
              by simp [computedReceipts16,credits16,zero]⟩
      | verifier c =>
        cases c with
        | invoke_for_return_data r a ix infos ans =>
          have same := readonly ix infos b key (good key)
          change custodyConfigurationBytes (v ix infos b key) = _ ∧ _
          simp only [effect,same]
          exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
      | WRITE a lo hi bytes ans =>
        have same := writeFrame a lo hi bytes b key (excluded a lo hi bytes ans List.mem_cons_self)
        change custodyConfigurationBytes (w a lo hi bytes b key) = _ ∧ _
        simp only [effect,same]
        exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
    have nextLive : Live11 (effect u s v w b e key) := by unfold Live11 at *; rw [one.2.1]; exact live
    have rest := ih (effect u s v w b e) (one.1.trans entry) nextLive
      (fun x mem => shape x (List.mem_cons_of_mem _ mem)) domain.2
      (fun a lo hi bytes ans mem => excluded a lo hi bytes ans (List.mem_cons_of_mem _ mem))
    refine ⟨rest.1,rest.2.1,?_,?_⟩
    · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
        cases e <;> rfl
      simp only [fold,List.foldl_cons,receipts,debits16,deposits16,List.map_append,List.sum_append] at *
      exact (by omega)
    · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
        cases e <;> rfl
      simp only [receipts,credits16,List.map_append,List.sum_append] at *
      omega

#print axioms noTransfer_contribution16
#print axioms data_ledger16
#print axioms pool_fold_accounting16
end AspisRefine.Pool.VaultCons.Hybrid16
end
