import AspisDepositFresh26

/-! Round 26. Layer 1 targets Statement26 for the FreshGenesis and
FreshRollover deposit modes. PROPOSITIONS only; nothing here is proved.
Antecedent classes:
 ADOPTED (quoted by name): Fixed10 and the round-10 entry, borrow, copy,
   amount rows; EntryData, EntryLamports, EntryOwner; the RuntimeCpi
   METAS-form unpassed-account clause (unpassedAccountsAt18), here at EVERY
   CPI node of this execution (the Token call and each System call), taken
   once per node; the SPL-LEGACY copy-two and amount-effect rows at the Token
   call; owner decisions of 19 November 2026 items 12 and 13 enter only in the
   witness (key bytes, account separation).
 CANDIDATE (not adopted): SystemBodies26 (row S). Plain wording: "A call to
   the System program changes only the accounts named in that call and makes
   no further calls."
 GUARDS (entry-image branch conditions): ModeEntry26.
 SOURCE-SUPPLIED OCCURRENCE: AtSuccessfulSites26, as AtSuccessfulSites10:
   the tree shape is stated for the candidates that are this execution's
   successful source snapshots only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix26
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Consecutive states of a list of executions from `s` to `t`. -/
def Chain26 : PhysicalAccountState → PhysicalAccountState → List Execution21 → Prop
  | s, t, [] => s = t
  | s, t, p :: ps => p.pre = s ∧ Chain26 p.post t ps

/-- The System calls made by create_or_allocate_pda_copy_v1 on the fresh page:
create_account (1 call), allocate then assign (2), or transfer, allocate,
assign (3); none when the page is already program-owned and zeroed. Each is a
successful call whose instruction comes from an emitted System builder,
addresses the fresh page, and is paid by the payer or the page. -/
def PrefixShape26 (system : solana_pubkey.Pubkey) (payer page : solana_account_info.AccountInfo)
    (infos : Slice solana_account_info.AccountInfo) (prep : processor.FreshPdaPreparationV1)
    (sys : List Execution21) : Prop :=
  match prep with
  | .ProgramOwnedZeroed => sys = []
  | .CreateOrAllocateSystemOwned =>
      (sys.length = 1 ∨ sys.length = 2 ∨ sys.length = 3) ∧
      ∀ p ∈ sys, ∃ ix signers b c body,
        p = Execution21.call ix infos signers b c true body ∧ ix.program_id = system ∧
        ∃ pk tk config debit, systemCall5 ix pk tk config debit ∧ tk = page.key ∧
          (pk = payer.key ∨ pk = page.key)

/-- The entry body: the System calls, the Token settlement, then `rest`. -/
def Body26 (sys : List Execution21) (token rest : Execution21) : Execution21 :=
  sys.foldr Execution21.seq (Execution21.seq token rest)

/-- Page write of the fresh page: one prefix write at offset 0. -/
def PageEnd26 : Mode26 → Usize
  | .genesis => 128#usize
  | .rollover => 96#usize

/-- Source-supplied occurrence for this execution's successful snapshots. -/
def AtSuccessfulSites26 (pool token system : solana_pubkey.Pubkey) (m : Mode26)
    (a : Nat → solana_account_info.AccountInfo) (data : Slice U8) (root : Execution21) : Prop :=
  let L := layout26 m
  ∀ inputs prep bump plan prefixBytes,
    SourceSites26 pool m a data inputs prep bump plan prefixBytes →
  ∃ (b b' c w1 w2 : PhysicalAccountState) (sys : List Execution21) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (entryIx : solana_instruction.Instruction),
    entryIx.program_id = pool ∧
    PrefixShape26 system (a L.payer) (a L.page) (SystemInfos26 L a) prep sys ∧
    Chain26 b b' sys ∧
    root = .call entryIx (Entry26 L a) [] b w2 true
      (Body26 sys (.call plan.instruction (Settle26 L a) signers b' c true tokenBody)
        (.seq (.atom c w1) (.atom w1 w2))) ∧
    (let child := Execution21.call plan.instruction (Settle26 L a) signers b' c true tokenBody
     let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
       account_write.invoke_copy_two_v1 ix infos first second
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
       plan.instruction (Settle26 L a) EmptySeeds10 0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
       plan.instruction (Settle26 L a) child) ∧
    WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
    WriteAt10 (a L.page) 0#usize (PageEnd26 m) prefixBytes w1 w2

/-- ADOPTED RuntimeCpi METAS-form unpassed-account clause at every CPI that is
a direct child of the entry body (the System calls and the Token call). -/
def ChildFrames26 : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => ChildFrames26 x ∧ ChildFrames26 y
  | .call ix infos signers b c success body =>
      AspisContracts.RuntimeCpi.unpassedAccountsAt18
        [Execution21.call ix infos signers b c success body] 0 ix infos
        (Execution21.call ix infos signers b c success body)

def CpiFrames26 : Execution21 → Prop
  | .call _ _ _ _ _ _ body => ChildFrames26 body
  | _ => True

/-- Direct writes inside one System call leave every account not addressed by
that call unchanged, and the writes form a chain of atoms. -/
def AtomsFrame26 (ix : solana_instruction.Instruction) : Execution21 → Prop
  | .atom b a => ∀ key, (∀ m ∈ ix.accounts.val, m.pubkey ≠ key) → a key = b key
  | .seq x y => AtomsFrame26 ix x ∧ AtomsFrame26 ix y ∧ x.post = y.pre
  | .call .. => False

def SysBodies26 (system : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => SysBodies26 system x ∧ SysBodies26 system y
  | .call ix _ _ b c success body =>
      ix.program_id = system → success = true →
        body.pre = b ∧ body.post = c ∧ AtomsFrame26 ix body

/-- CANDIDATE row S (not adopted). A call to the System program changes only
the accounts named in that call and makes no further calls. Taken for the
direct children of the entry body. -/
def SystemBodies26 (system : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call _ _ _ _ _ _ body => SysBodies26 system body
  | _ => True

/-- Antecedent of one fresh-page deposit, classed as in the file header. -/
def Antecedent26 (m : Mode26)
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  let L := layout26 m
  Fixed10 ∧
  entryIx.data.slice = data ∧
  pool ≠ token ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  (∀ i j, i < L.count → j < L.count → (a i).key = (a j).key → i = j) ∧
  ModeEntry26 pool system m a root.pre ∧
  NonNative3 token (root.pre (a (L.token + 3)).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry26 L a) root ∧
  AspisContracts.EntryLamports lamports (Entry26 L a) root ∧
  AspisContracts.EntryOwner (Entry26 L a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry26 L a) ∧
  AtSuccessfulSites26 pool token system m a data root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry26 L a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt
    (fun _ => processor.runtime_stack_height_v1) [root] 0 entryIx (Entry26 L a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
  depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry26 L a) data rent runtime =
    .ok (.Ok (),runtimeOut)

/-- Layer 1 target for ONE fresh-page deposit in mode `m`. The conclusion is
the six execution-local root clauses of PhysicalTransaction and the shared
source-determined values, as Statement17m. Not a theorem. -/
def Statement26 (m : Mode26) : Prop :=
  ∀ (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize),
  Antecedent26 m pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top →
  CpiFrames26 root →
  SystemBodies26 system root →
  let L := layout26 m
  LocalPhysical10 pool token (a (L.token + 3)).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1) (bump : U8)
      (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8),
    SourceSites26 pool m a data inputs prep bump plan prefixBytes ∧
    plan.instruction.program_id = token ∧
    plan.source = (a (L.token + 1)).key ∧ plan.mint = (a L.token).key ∧
    plan.vault = (a (L.token + 3)).key ∧ plan.authority = (a (L.token + 2)).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a (L.token + 1)).key (a L.token).key (a (L.token + 3)).key
      (a (L.token + 2)).key plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump', vault.pool_v1_vault_token_account_address pool (a 0).key =
      .ok ((a (L.token + 3)).key,bump')

def DepositLayer1Statement26 : Prop := Statement26 .genesis ∧ Statement26 .rollover

end AspisRefine.BorrowFix26
end
