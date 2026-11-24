import AspisCheckpointSatisfier58

/-! Round 59, part 1. The checkpoint instruction's class without the premise `occurrence` of round 58.

Round 58's `tx_class58_checkpoint` took `occurrence` (every direct CPI of the physical root's body is a logged instruction of the run), which is one direction of the
proposed, not adopted `RuntimeCpi.children28` row. The deposit and withdrawal results of rounds 23 and 53 do not obtain the tree from the source run by a runtime row. Their
Layer 1 antecedents state the shape of the physical root's direct children as a SOURCE-SUPPLIED OCCURRENCE premise (`AtSuccessfulSites26`, AspisDepositLayer1Statement26.lean:64, with the
System calls described by `PrefixShape26`), classed by the lead (round 32 review, item 2) as identification 4(c) of the join statement, "not a row"; the Obs hypotheses (`Obs14`, `Obs53`)
constrain the source side only.

`AtSitesCk59` is the same class for the checkpoint instruction: conditional on the source run having succeeded, the root is a Pool call whose body is a list `sys` of at most three
successful System calls followed by `rest`, which has no CPI of its own (the shape of `Body26`, with the System calls described only as far as the class needs: their program is the System program).
`foreignOnly_of_sysChildren59` and `tx_class59_checkpoint` then derive `ForeignOnly43` and the class from the shape and the adopted row S, with NO log premise, no builder row and no `occurrence`.
`occurrence_not_forced59` compiles why this premise cannot be dropped: every other premise of the class constrains the tree only through row S, success of all calls, the trace and the owner-only rules,
and a root with an unlogged Token call satisfies row S and success; the class's `bodyOnly` field fails for it.
`ckRoot_sites59` shows the new premise is satisfied by the structural fixture of round 58. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix59
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix48
  AspisRefine.BorrowFix49
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix47
open AspisRefine.BorrowFix50 AspisRefine.BorrowFix51 AspisRefine.BorrowFix26 AspisRefine.BorrowFix58
open AspisRefine.Pool.VaultConfig Logged28
attribute [local instance] Classical.propDecidable

/-- A successful call to the System program. -/
def SysCall59 (system : solana_pubkey.Pubkey) (e : Execution21) : Prop :=
  ∃ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
      (b a : PhysicalAccountState) (body : Execution21), e = Execution21.call ix infos sg b a true body ∧ ix.program_id = system

/-- The body of the checkpoint root: the System calls of the account-creation helper, then the remainder. As `Body26`. -/
def CkBody59 (sys : List Execution21) (rest : Execution21) : Execution21 := sys.foldr Execution21.seq rest

/-- Every direct CPI of `body` is addressed to the System program. -/
def SysChildren59 (system : solana_pubkey.Pubkey) (body : Execution21) : Prop :=
  ∀ (ix : solana_instruction.Instruction) infos sg b a s cb,
    Execution21.call ix infos sg b a s cb ∈ directCalls22 body → ix.program_id = system

/-- Source-supplied occurrence for the checkpoint instruction, the class of `AtSuccessfulSites26`: conditional on the successful source run, the root's direct children
are at most three successful System calls (the creation helper makes one, two or three; none when the checkpoint account is already program-owned and zeroed). -/
def AtSitesCk59 {R : Type} (pool system : solana_pubkey.Pubkey) (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r out : R) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (root : Execution21) : Prop :=
  pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r = .ok (answer,out) →
  ∃ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
      (b a : PhysicalAccountState) (sys : List Execution21) (rest : Execution21),
    root = Execution21.call ix infos sg b a true (CkBody59 sys rest) ∧ ix.program_id = pool ∧
    sys.length ≤ 3 ∧ (∀ e ∈ sys, SysCall59 system e) ∧ directCalls22 rest = []

theorem directCalls_ckBody59 (system : solana_pubkey.Pubkey) (sys : List Execution21) (rest : Execution21)
    (hs : ∀ e ∈ sys, SysCall59 system e) (hr : directCalls22 rest = []) :
    directCalls22 (CkBody59 sys rest) = sys := by
  induction sys with
  | nil => simpa [CkBody59] using hr
  | cons e es ih =>
    obtain ⟨ix, infos, sg, b, a, body, he, _⟩ := hs e (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [CkBody59, List.foldr_cons, directCalls22, he] at ih' ⊢
    rw [ih']
    rfl

theorem sysChildren_of_sites59 (system : solana_pubkey.Pubkey) (sys : List Execution21) (rest : Execution21)
    (hs : ∀ e ∈ sys, SysCall59 system e) (hr : directCalls22 rest = []) :
    SysChildren59 system (CkBody59 sys rest) := by
  intro ix infos sg b a s cb hm
  rw [directCalls_ckBody59 system sys rest hs hr] at hm
  obtain ⟨ix', infos', sg', b', a', body', he, hp⟩ := hs _ hm
  have := he
  injection he with h1
  subst h1
  exact hp

theorem foreignOnly_of_sysChildren59 (pool token system : solana_pubkey.Pubkey)
    (poolNotSystem : pool ≠ system) (systemDifferent : system ≠ token) (body : Execution21) :
    SysChildren59 system body → SysBodies26 system body → AllCallsSucceeded body →
    ForeignOnly43 pool token body := by
  induction body with
  | atom b a => intro _ _ _; trivial
  | seq x y ihx ihy =>
    intro occ row ab
    refine ⟨ihx ?_ row.1 ab.1, ihy ?_ row.2 ab.2⟩
    · intro ix infos sg b a s cb hm
      exact occ ix infos sg b a s cb (by simp [AspisRefine.Payment.directCalls22, hm])
    · intro ix infos sg b a s cb hm
      exact occ ix infos sg b a s cb (by simp [AspisRefine.Payment.directCalls22, hm])
  | call ix infos sg b a s cb ih =>
    intro occ row ab
    have hs : ix.program_id = system :=
      occ ix infos sg b a s cb (by simp [AspisRefine.Payment.directCalls22])
    have succ : s = true := ab.1
    have frame := row hs succ
    exact ⟨by rw [hs]; exact fun h => poolNotSystem h.symm, by rw [hs]; exact systemDifferent,
      foreignOnly_of_atoms58 pool token ix cb frame.2.2⟩

/-- `tx_class58_checkpoint` with the premise `occurrence`, the run's log, the four builder rows and the builder-derived System-ness replaced by the shape premise `AtSitesCk59`. -/
theorem tx_class59_checkpoint {R : Type}
    (pool token system key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (poolNotSystem : pool ≠ system) (systemDifferent : system ≠ token) (poolToken : pool ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r out : R) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (run : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst pool accounts data rent r = .ok (answer,out))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (body : Execution21)
    (sites : AtSitesCk59 pool system inst pool accounts data rent r out answer (.call ix infos sg b a true body))
    (rowS : SysBodies26 system body) (succeeded : AllCallsSucceeded body)
    (writes : Writes6) (exec : Exec6)
    (trace : Raw6 writes exec (.call ix infos sg b a true body))
    (rules : ForeignRules44 token ix.program_id body)
    (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (nonceSystem : ∀ nk d, nonce = some (nk, d) → ((Execution21.call ix infos sg b a true body).pre nk).copied_owner = system) :
    TxClass58 pool token key initial
      (TxOf42 (.call ix infos sg b a true body) (Preimage42 (Execution21.call ix infos sg b a true body).pre fp prior nonce))
      (Rss42 token (.call ix infos sg b a true body)) := by
  obtain ⟨ix', infos', sg', b', a', sys, rest, hroot, isPool', _, hsys, hrest⟩ := sites run
  injection hroot with h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h7
  have hOnly := foreignOnly_of_sysChildren59 pool token system poolNotSystem systemDifferent (CkBody59 sys rest)
    (sysChildren_of_sites59 system sys rest hsys hrest) rowS succeeded
  refine TxClass58.checkpoint system rfl rfl ?_ rfl
    (preprocess42 system systemId _ fp prior nonce nonceSystem) systemDifferent poolToken ?_ ?_ ?_ ?_ writes exec ?_ ?_
  · exact Thread21.cons _ [] _ _ rfl (Thread21.nil _)
  · intro e he
    simp only [TxOf42, List.mem_singleton] at he
    subst he
    exact ⟨rfl, succeeded⟩
  · intro r' hr
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    exact ⟨ix, infos, sg, b, a, true, _, rfl⟩
  · intro r' hr ix'' infos'' sg'' b'' a'' s'' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1; exact isPool'
  · intro r' hr ix'' infos'' sg'' b'' a'' s'' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h7; exact hOnly
  · intro r' hr
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    exact trace
  · intro r' hr ix'' infos'' sg'' b'' a'' s'' body' h
    simp only [TxOf42, List.mem_singleton] at hr
    subst hr
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1 h7; exact rules

/-- The other premises of the class do not constrain the tree's direct children: a root body consisting of one successful call to the Token program satisfies row S (which speaks of System calls only) and
success of all calls, and is not in `ForeignOnly43`; the empty log of a successful run leaves it unlogged. Only `occurrence` (round 58) or `AtSitesCk59` (round 59) excludes it. -/
theorem occurrence_not_forced59 (pool token system : solana_pubkey.Pubkey) (systemDifferent : system ≠ token)
    (tokIx : solana_instruction.Instruction) (hT : tokIx.program_id = token)
    (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey) (b c : PhysicalAccountState) (cb : Execution21)
    (cbOk : AllCallsSucceeded cb) :
    let body := Execution21.call tokIx infos sg b c true cb
    SysBodies26 system body ∧ AllCallsSucceeded body ∧ ¬ ForeignOnly43 pool token body ∧
      ¬ SysChildren59 system body ∧ ¬ LogCalls58 ([] : List (CallRecord Unit)) body := by
  intro body
  refine ⟨?_, ⟨rfl, cbOk⟩, ?_, ?_, ?_⟩
  · intro hs _
    exact absurd (hs.symm.trans hT) systemDifferent
  · intro h
    exact h.2.1 hT
  · intro h
    exact systemDifferent ((h tokIx infos sg b c true cb (by simp [body, directCalls22])).symm.trans hT)
  · intro h
    obtain ⟨entry, hm, _⟩ := h tokIx infos sg b c true cb (by simp [body, directCalls22])
    exact absurd hm (by simp)

theorem ckRoot_sites59 {R : Type} (pool system : solana_pubkey.Pubkey) (s s' : PhysicalAccountState)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r out : R) (answer : core.result.Result Unit solana_program_error.ProgramError) :
    AtSitesCk59 pool system inst program accounts data rent r out answer (ckRoot58 pool system s s') := by
  intro _
  refine ⟨plainIx6 pool, emptyInfos6, [], s, s', [call6 system s s (.atom s s)], .atom s s', rfl, rfl, by simp, ?_, rfl⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨plainIx6 system, emptyInfos6, [], s, s, .atom s s, rfl, rfl⟩

#print axioms directCalls_ckBody59
#print axioms foreignOnly_of_sysChildren59
#print axioms tx_class59_checkpoint
#print axioms occurrence_not_forced59
#print axioms ckRoot_sites59
end AspisRefine.BorrowFix59
end
