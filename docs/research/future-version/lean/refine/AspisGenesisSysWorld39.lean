import AspisGenesisSysWorld38
import AspisGenesisSysPrepare39
import AspisRolloverSysTree30

/-! Round 39. The physical world of the genesis deposit with a System-created page when the
System leg is any list of successful System calls (one `create_account`, or `transfer`,
`allocate`, `assign`, or `allocate`, `assign`). The leg is a function of the entry state:
`SysLeg39` is the list of System calls and the state after them. The execution tree
`GenesisRoot39 c` is the round 38 tree with that list in place of the single `create_account`
call and the end state of the leg in place of `b'38`. The per-call facts that the round 38
modules proved for the single call (`StepGood39`: program id, the emitted builder, the
metas bound and the frame of the call) are stated once for any call and lifted to the list
(`LegFacts39`, `legFacts_of_steps39`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix39
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix38
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The System leg of one execution: the System calls of the entry body, in order, and the
state after the last of them. -/
structure SysLeg39 where
  sys : List Execution21
  fin : PhysicalAccountState

/-- The data of one genesis execution tree. `leg` maps the entry state to the System leg. -/
structure Ctx39 where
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
  prefixBytes : Array U8 128#usize
  leg : PhysicalAccountState → SysLeg39

def b39 (c : Ctx39) : PhysicalAccountState := EntryWorld28 c.a c.cells c.lamports c.rest
def sys39 (c : Ctx39) : List Execution21 := (c.leg (b39 c)).sys
def fin39 (c : Ctx39) : PhysicalAccountState := (c.leg (b39 c)).fin

def c39 (c : Ctx39) : PhysicalAccountState :=
  CopiesPost10 c.V (fin39 c) (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)

def w1_39 (c : Ctx39) : PhysicalAccountState :=
  Splice10 (c.a 1) 0#usize 768#usize (Array.to_slice c.next) (c39 c)

def w2_39 (c : Ctx39) : PhysicalAccountState :=
  Splice10 (c.a 2) 0#usize 128#usize (Array.to_slice c.prefixBytes) (w1_39 c)

def tokenCall39 (c : Ctx39) : Execution21 :=
  .call (Plan14 c.token c.V).instruction (Settle26 (layout26 .genesis) c.a) [(c.a 5).key] (fin39 c) (c39 c) true
    (.atom (fin39 c) (c39 c))

def GenesisRoot39 (c : Ctx39) : Execution21 :=
  .call (EntryInstruction28 c.pool c.a) (Entry26 (layout26 .genesis) c.a) [] (b39 c) (w2_39 c) true
    (Body26 (sys39 c) (tokenCall39 c) (.seq (.atom (c39 c) (w1_39 c)) (.atom (w1_39 c) (w2_39 c))))

/-- One System call of the leg: successful, with an atom body from `b` to `c`. -/
def sysCall39 (infos : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (b c : PhysicalAccountState) : Execution21 :=
  .call ix infos signers b c true (.atom b c)

/-- What one System call of the leg must satisfy: it goes to the System program, its
instruction comes from an emitted System builder that addresses the page (the payer, or the
page itself, paying), every meta addresses the payer or the page, and every account that is
not a meta keeps its state. -/
def StepGood39 (system : solana_pubkey.Pubkey) (payer page : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (b c : PhysicalAccountState) : Prop :=
  ix.program_id = system ∧
  (∃ pk tk config debit, systemCall5 ix pk tk config debit ∧ tk = page ∧ (pk = payer ∨ pk = page)) ∧
  (∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = page) ∧
  (∀ key, (∀ m ∈ ix.accounts.val, m.pubkey ≠ key) → c key = b key)

/-- A list of steps from `s` to `t`, each from the previous end state. -/
def StepsGood39 (system : solana_pubkey.Pubkey) (payer page : solana_pubkey.Pubkey) :
    PhysicalAccountState → PhysicalAccountState →
    List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState) → Prop
  | s, t, [] => s = t
  | s, t, (ix,b,c) :: r => b = s ∧ StepGood39 system payer page ix b c ∧ StepsGood39 system payer page c t r

def stepsExec39 (infos : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (steps : List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState)) :
    List Execution21 :=
  steps.map (fun t => sysCall39 infos signers t.1 t.2.1 t.2.2)

/-- The facts about a leg that the downstream modules use. -/
structure LegFacts39 (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lam : U64) (pre : PhysicalAccountState) (L : SysLeg39) : Prop where
  chain : Chain26 pre L.fin L.sys
  shape : PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a) .CreateOrAllocateSystemOwned L.sys
  frames : ∀ p ∈ L.sys, ChildFrames26 p
  bodies : ∀ p ∈ L.sys, SysBodies26 system p
  metas : ∀ p ∈ L.sys, ∀ (ix : solana_instruction.Instruction) infos signers b c success body,
    p = Execution21.call ix infos signers b c success body →
    ∀ m ∈ ix.accounts.val, m.pubkey = (a 8).key ∨ m.pubkey = (a 2).key
  keys : ∀ key, key ≠ (a 2).key → key ≠ (a 8).key → L.fin key = pre key
  page : L.fin (a 2).key = CreatedPage30 pool lam

theorem chain_of_steps39 (system : solana_pubkey.Pubkey) (payer page : solana_pubkey.Pubkey)
    (infos : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey) :
    ∀ (steps : List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState))
      (s t : PhysicalAccountState), StepsGood39 system payer page s t steps →
      Chain26 s t (stepsExec39 infos signers steps)
  | [], s, t, h => by
    have e : s = t := h
    exact e
  | (ix,b,c) :: r, s, t, h => by
    obtain ⟨hb,-,hr⟩ := h
    subst hb
    refine ⟨rfl,?_⟩
    exact chain_of_steps39 system payer page infos signers r c t hr

theorem keys_of_steps39 (system : solana_pubkey.Pubkey) (payer page : solana_pubkey.Pubkey)
    (key : solana_pubkey.Pubkey) (hp : key ≠ payer) (hg : key ≠ page) :
    ∀ (steps : List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState))
      (s t : PhysicalAccountState), StepsGood39 system payer page s t steps → t key = s key
  | [], s, t, h => by
    have e : s = t := h
    subst e
    rfl
  | (ix,b,c) :: r, s, t, h => by
    obtain ⟨hb,⟨-,-,bound,frame⟩,hr⟩ := h
    subst hb
    have step : c key = b key := frame key (by
      intro m hm e2
      rcases bound m hm with e | e
      · exact hp (e2.symm.trans e)
      · exact hg (e2.symm.trans e))
    rw [keys_of_steps39 system payer page key hp hg r c t hr,step]

theorem legFacts_of_steps39 (system pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (lam : U64) (pre : PhysicalAccountState)
    (steps : List (solana_instruction.Instruction × PhysicalAccountState × PhysicalAccountState))
    (fin : PhysicalAccountState)
    (len : steps.length = 1 ∨ steps.length = 2 ∨ steps.length = 3)
    (good : StepsGood39 system (a 8).key (a 2).key pre fin steps)
    (page : fin (a 2).key = CreatedPage30 pool lam)
    (signers : List solana_pubkey.Pubkey) :
    LegFacts39 system pool a lam pre ⟨stepsExec39 (SystemInfos26 (layout26 .genesis) a) signers steps,fin⟩ := by
  have each : ∀ t ∈ steps, StepGood39 system (a 8).key (a 2).key t.1 t.2.1 t.2.2 := by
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
  have memExec : ∀ p ∈ stepsExec39 (SystemInfos26 (layout26 .genesis) a) signers steps,
      ∃ t ∈ steps, p = sysCall39 (SystemInfos26 (layout26 .genesis) a) signers t.1 t.2.1 t.2.2 := by
    intro p hp
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hp
    exact ⟨t,ht,e.symm⟩
  refine ⟨chain_of_steps39 system (a 8).key (a 2).key _ signers steps pre fin good,?_,?_,?_,?_,?_,page⟩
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
    exact keys_of_steps39 system (a 8).key (a 2).key key hp hg steps pre fin good

#print axioms chain_of_steps39
#print axioms keys_of_steps39
#print axioms legFacts_of_steps39
end AspisRefine.BorrowFix39
end
