import AspisRolloverPrepare40
import AspisGenesisSysWorld39

/-! Round 40. The physical world of the rollover deposit with a System-created next page when
the System leg is any list of one to three successful System calls (`create_account`, or
`transfer`, `allocate`, `assign`, or `allocate`, `assign`): the rollover counterpart of
`AspisGenesisSysWorld39`, at the rollover indices (payer 9, next page 3, System program 10, the
Token signer 6, the page prefix of 96 bytes). The leg is a function of the entry state
(`SysLeg39`); the per-call facts `StepGood39` and the lifting lemmas `chain_of_steps39`,
`keys_of_steps39` are the round 39 ones (they do not mention an index). `LegFacts40R` collects
the facts of a leg that the downstream rollover modules use. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix40R
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix39
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The data of one rollover execution tree. `leg` maps the entry state to the System leg. -/
structure Ctx40R where
  pool : solana_pubkey.Pubkey
  token : solana_pubkey.Pubkey
  a : Nat → solana_account_info.AccountInfo
  V : Fin 8 → solana_account_info.AccountInfo
  cells : PoolCellBytes
  lamports : PoolCellLamports
  base : account_write.AccountCopyV1
  rest : PhysicalAccountState
  lam : U64
  sourceHead : Array U8 64#usize
  vaultHead : Array U8 64#usize
  next : Array U8 768#usize
  prefixBytes : Array U8 96#usize
  leg : PhysicalAccountState → SysLeg39

def b40r (c : Ctx40R) : PhysicalAccountState := EntryWorld30 c.a c.cells c.lamports c.rest
def sys40r (c : Ctx40R) : List Execution21 := (c.leg (b40r c)).sys
def fin40r (c : Ctx40R) : PhysicalAccountState := (c.leg (b40r c)).fin

def c40r (c : Ctx40R) : PhysicalAccountState :=
  CopiesPost10 c.V (fin40r c) (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)

def w1_40r (c : Ctx40R) : PhysicalAccountState :=
  Splice10 (c.a 1) 0#usize 768#usize (Array.to_slice c.next) (c40r c)

def w2_40r (c : Ctx40R) : PhysicalAccountState :=
  Splice10 (c.a 3) 0#usize 96#usize (Array.to_slice c.prefixBytes) (w1_40r c)

def tokenCall40r (c : Ctx40R) : Execution21 :=
  .call (Plan14 c.token c.V).instruction (Settle26 (layout26 .rollover) c.a) [(c.a 6).key] (fin40r c) (c40r c) true
    (.atom (fin40r c) (c40r c))

def RolloverRoot40 (c : Ctx40R) : Execution21 :=
  .call (EntryInstruction30 c.pool c.a) (Entry26 (layout26 .rollover) c.a) [] (b40r c) (w2_40r c) true
    (Body26 (sys40r c) (tokenCall40r c) (.seq (.atom (c40r c) (w1_40r c)) (.atom (w1_40r c) (w2_40r c))))

/-- The facts about a leg that the downstream modules use. -/
structure LegFacts40R (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lam : U64) (pre : PhysicalAccountState) (L : SysLeg39) : Prop where
  chain : Chain26 pre L.fin L.sys
  shape : PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a) .CreateOrAllocateSystemOwned L.sys
  frames : ∀ p ∈ L.sys, ChildFrames26 p
  bodies : ∀ p ∈ L.sys, SysBodies26 system p
  metas : ∀ p ∈ L.sys, ∀ (ix : solana_instruction.Instruction) infos signers b c success body,
    p = Execution21.call ix infos signers b c success body →
    ∀ m ∈ ix.accounts.val, m.pubkey = (a 9).key ∨ m.pubkey = (a 3).key
  keys : ∀ key, key ≠ (a 3).key → key ≠ (a 9).key → L.fin key = pre key
  page : L.fin (a 3).key = CreatedPage30 pool lam

theorem legFacts_of_steps40r (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lam : U64) (pre : PhysicalAccountState)
    (steps : List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState))
    (fin : PhysicalAccountState)
    (len : steps.length = 1 ∨ steps.length = 2 ∨ steps.length = 3)
    (good : StepsGood39 system (a 9).key (a 3).key pre fin steps)
    (page : fin (a 3).key = CreatedPage30 pool lam)
    (signers : List solana_pubkey.Pubkey) :
    LegFacts40R system pool a lam pre ⟨stepsExec39 (SystemInfos26 (layout26 .rollover) a) signers steps,fin⟩ := by
  have each : ∀ t ∈ steps, StepGood39 system (a 9).key (a 3).key t.1 t.2.1 t.2.2 := by
    clear len page
    revert pre
    induction steps with
    | nil => intro pre h t ht; simp at ht
    | cons u r ih =>
      intro pre h t ht
      obtain ⟨ix,b,c⟩ := u
      obtain ⟨hb,hs,hr⟩ := h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hs
      · exact ih c hr t ht
  have memExec : ∀ p ∈ stepsExec39 (SystemInfos26 (layout26 .rollover) a) signers steps,
      ∃ t ∈ steps, p = sysCall39 (SystemInfos26 (layout26 .rollover) a) signers t.1 t.2.1 t.2.2 := by
    intro p hp
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hp
    exact ⟨t,ht,e.symm⟩
  refine ⟨chain_of_steps39 system (a 9).key (a 3).key _ signers steps pre fin good,?_,?_,?_,?_,?_,page⟩
  · refine ⟨by simpa [stepsExec39] using len,?_⟩
    intro p hp
    obtain ⟨t,ht,rfl⟩ := memExec p hp
    obtain ⟨program,caller,-,-⟩ := each t ht
    exact ⟨t.1,signers,t.2.1,t.2.2,.atom t.2.1 t.2.2,rfl,program,caller⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := memExec p hp
    obtain ⟨-,-,-,frame⟩ := each t ht
    intro reached key unpassed
    exact frame key unpassed
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := memExec p hp
    obtain ⟨-,-,-,frame⟩ := each t ht
    intro _ _
    exact ⟨rfl,rfl,frame⟩
  · intro p hp ix infos signers' b c success body e
    obtain ⟨t,ht,rfl⟩ := memExec p hp
    obtain ⟨-,-,bound,-⟩ := each t ht
    simp only [sysCall39,Execution21.call.injEq] at e
    obtain ⟨rfl,-⟩ := e
    exact bound
  · intro key hg hp
    exact keys_of_steps39 system (a 9).key (a 3).key key hp hg steps pre fin good

#print axioms legFacts_of_steps40r
end AspisRefine.BorrowFix40R
end
