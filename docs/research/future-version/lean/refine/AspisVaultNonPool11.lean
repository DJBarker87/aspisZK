import AspisVaultCustodySplit11
import AspisVaultNestedGate11
import AspisVaultOriginProjection11

/-! Round 11 root-level closure of the custody/FREEZE split. Nested Pool calls
are included: the actual source gate rejects before any CPI/WRITE, so none can
originate PDA signer privilege. No AS8I/C/D endpoint equality is needed. -/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.NonPool11
open Aeneas Aeneas.Std AspisX2 Primitive3 Split11 Gate11

theorem nonPool_signer_absent11 (root pool pda : solana_pubkey.Pubkey)
    (events : List Step11)
    (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
    (canonical : Canonical11 pool pda) (nonPool : root ≠ pool) :
    ∀ e ∈ events, pda ∉ e.signers := by
  intro e member signed
  obtain ⟨origin,⟨stack,constant,nested⟩,computed,nonempty⟩ :=
    origins canonical nonPool e member signed
  exact nonempty (nested_no_calls11 pool origin.accounts origin.data origin.height origin.top
    stack constant nested origin.answer origin.log computed)

theorem nonPool_occurrence_split11 (root token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (nonPool : root ≠ pool) (e : Step11) (member : e ∈ events)
    (ordinary : e.ordinaryVaultAuthority = true) (live : Live11 e.before)
    (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
    custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
    (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e) := by
  by_cases isToken : e.program = token
  · rcases spl initialization e member isToken ordinary live entry with packed | signed
    · exact ⟨packed_effect_custody11 _ _ packed.1,packed.2⟩
    · exact False.elim (nonPool_signer_absent11 root pool pda events origins canonical nonPool e member signed)
  · have beforeOwner : e.before.copied_owner = token :=
      (congrArg Prod.fst entry).trans initialization.1
    obtain ⟨sameOwner,sameData⟩ := (runtime canonical).1 e member beforeOwner isToken
    exact ⟨Prod.ext sameOwner (by simp only [custodyConfigurationBytes,sameData]),
      Or.inl (by simp only [stateByte11,sameData])⟩

/-- Both conclusions for a complete threaded non-Pool root, INCLUDING nested
Pool attempts and arbitrary same-vault other-program effects. FREEZE identifies
an actual observation in this root whenever the endpoint state byte differs. -/
theorem nonPool_root_split11 (root token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (nonPool : root ≠ pool) (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
    (before after : account_write.AccountCopyV1) (thread : Thread11 events before after)
    (entry : custodyConfigurationBytes before = custodyConfigurationBytes initial)
    (live : Live11 before) :
    custodyConfigurationBytes after = custodyConfigurationBytes initial ∧
    Live11 after ∧
    (stateByte11 after = stateByte11 before ∨ ∃ e ∈ events, FreezeInstruction11 token mint e) := by
  induction events generalizing before after with
  | nil =>
    change before = after at thread
    cases thread
    exact ⟨entry,live,Or.inl rfl⟩
  | cons e es ih =>
    obtain ⟨first,tail⟩ := thread
    have split := nonPool_occurrence_split11 root token mint pool pda initial (e :: es)
      spl runtime origins initialization canonical nonPool e List.mem_cons_self
      (ordinary e List.mem_cons_self) (first ▸ live) (first ▸ entry)
    have nextLive : Live11 e.after := by
      rcases split.2 with same | freeze
      · unfold Live11
        rw [same,first]
        exact live
      · rcases freeze.2.2.1 with frozen | thawed
        · exact Or.inr frozen.2.2
        · exact Or.inl thawed.2.2
    have rest := ih
      (fun init x mem isToken regular alive same =>
        spl init x (List.mem_cons_of_mem _ mem) isToken regular alive same)
      (fun can => ⟨
        fun x mem => (runtime can).1 x (List.mem_cons_of_mem _ mem),
        fun x mem => (runtime can).2 x (List.mem_cons_of_mem _ mem)⟩)
      (fun can different x mem => origins can different x (List.mem_cons_of_mem _ mem))
      (fun x mem => ordinary x (List.mem_cons_of_mem _ mem))
      e.after after tail (split.1.trans (first ▸ entry)) nextLive
    refine ⟨rest.1,rest.2.1,?_⟩
    rcases rest.2.2 with same | ⟨later,member,freeze⟩
    · rcases split.2 with unchanged | freeze
      · exact Or.inl (same.trans (unchanged.trans (congrArg stateByte11 first)))
      · exact Or.inr ⟨e,List.mem_cons_self,freeze⟩
    · exact Or.inr ⟨later,List.mem_cons_of_mem _ member,freeze⟩

/-- No freeze authority at every relevant occurrence: state is unchanged.
The deployment observation is separate; None is NOT silently assumed. -/
theorem nonPool_root_none11 (root token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 root pool pda events)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (nonPool : root ≠ pool) (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
    (before after : account_write.AccountCopyV1) (thread : Thread11 events before after)
    (entry : custodyConfigurationBytes before = custodyConfigurationBytes initial)
    (live : Live11 before) (none : ∀ e ∈ events, e.freezeAuthority = none) :
    custodyConfigurationBytes after = custodyConfigurationBytes initial ∧
    stateByte11 after = stateByte11 before := by
  have split := nonPool_root_split11 root token mint pool pda initial events spl runtime origins
    initialization canonical nonPool ordinary before after thread entry live
  refine ⟨split.1,?_⟩
  rcases split.2.2 with same | ⟨e,member,freeze⟩
  · exact same
  · exact False.elim (freeze_none11 token mint e (none e member) freeze)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @nonPool_signer_absent11
#check @nonPool_occurrence_split11
#check @nonPool_root_split11
#check @nonPool_root_none11
#print axioms nonPool_signer_absent11
#print axioms nonPool_occurrence_split11
#print axioms nonPool_root_split11
#print axioms nonPool_root_none11
end AspisRefine.Pool.VaultConfig.NonPool11
end
