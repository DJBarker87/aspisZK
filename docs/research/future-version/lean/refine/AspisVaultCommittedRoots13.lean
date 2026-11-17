import AspisVaultInitialLive13

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Sequence13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Split11

/-- Observation carrier, not a package of preservation assertions. -/
abbrev ObservedRoot13 := Execution21 × List Step11

def rootEvents13 (roots : List ObservedRoot13) : List Step11 := roots.flatMap Prod.snd

def RootResult13 (token mint : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (key : solana_pubkey.Pubkey) (r : ObservedRoot13) : Prop :=
  custodyConfigurationBytes (r.1.pre key) = custodyConfigurationBytes initial ∧
  custodyConfigurationBytes (r.1.post key) = custodyConfigurationBytes initial ∧
  (stateByte11 (r.1.post key) = stateByte11 (r.1.pre key) ∨
    ∃ e ∈ r.2, FreezeInstruction11 token mint e)

/-- Arbitrarily many roots, in order, with no disjoint-account condition. -/
theorem committed_roots13 (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda) (roots : List ObservedRoot13)
    (source : ∀ r ∈ roots, Root13 pool token mint pda key initial r.1 r.2)
    (success : ∀ r ∈ roots, r.1.RootSuccess)
    (before after : PhysicalAccountState)
    (thread : Thread21 (roots.map Prod.fst) before after)
    (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
    (live : Live11 (before key)) :
    custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
    Live11 (after key) ∧
    (stateByte11 (after key) = stateByte11 (before key) ∨
      ∃ e ∈ rootEvents13 roots, FreezeInstruction11 token mint e) ∧
    (∀ r ∈ roots, RootResult13 token mint initial key r) := by
  induction roots generalizing before after with
  | nil =>
    cases thread
    exact ⟨entry,live,Or.inl rfl,by simp⟩
  | cons r rs ih =>
    cases thread with
    | cons _ _ _ _ first tail =>
      have one := root_split13 pool token mint pda key initial initialization canonical r.1 r.2
        (source r List.mem_cons_self) (success r List.mem_cons_self)
        (by rw [first]; exact entry) (by rw [first]; exact live)
      have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
        (fun x hx => success x (List.mem_cons_of_mem _ hx)) r.1.post after tail one.1 one.2.1
      refine ⟨rest.1,rest.2.1,?_,?_⟩
      · rcases rest.2.2.1 with same | ⟨e,mem,freeze⟩
        · rcases one.2.2 with unchanged | ⟨e,mem,freeze⟩
          · exact Or.inl (same.trans (unchanged.trans (congrArg (fun st => stateByte11 (st key)) first)))
          · exact Or.inr ⟨e,by simp only [rootEvents13,List.flatMap_cons,List.mem_append]; exact Or.inl mem,freeze⟩
        · exact Or.inr ⟨e,by simp only [rootEvents13,List.flatMap_cons,List.mem_append] at *; exact Or.inr mem,freeze⟩
      · intro x mem
        rcases List.mem_cons.mp mem with eq | later
        · subst x
          exact ⟨by rw [first]; exact entry,one.1,one.2.2⟩
        · exact rest.2.2.2 x later

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @committed_roots13
#print axioms committed_roots13
end AspisRefine.Pool.VaultConfig.Sequence13
end
