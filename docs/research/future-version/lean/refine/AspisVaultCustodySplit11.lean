import contracts.SPL_LEGACY_EXEC21_custodySplit11
import contracts.RUNTIME_CUSTODY21_custodySplit11

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Split11
open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10
/-- A per-occurrence consequence, with the EXACT ancestry premise visible.
The ancestry exclusion is an intermediate case, not a claim about all non-Pool
roots. It is retained in the conclusion's implication to expose the open case. -/
theorem occurrence_split11 (token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (e : Step11) (member : e ∈ events) (live : Live11 e.before)
    (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
    pool ∉ e.ancestors →
    custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
    (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e) := by
  intro absent
  have beforeOwner : e.before.copied_owner = token :=
    (congrArg Prod.fst entry).trans initialization.1
  by_cases isToken : e.program = token
  · rcases spl initialization e member isToken live entry with packed | signed
    · exact ⟨packed_effect_custody11 _ _ packed.1,packed.2⟩
    · exact False.elim (absent ((runtime canonical).2 e member signed))
  · obtain ⟨sameOwner,sameData⟩ := (runtime canonical).1 e member beforeOwner isToken
    exact ⟨Prod.ext sameOwner (by simp only [custodyConfigurationBytes,sameData]),
      Or.inl (by simp only [stateByte11,sameData])⟩

/-- FREEZE / None case at the occurrence, independent of byte preservation.
The authority is the mint's authority AT EXECUTION, not a stale observation. -/
theorem freeze_none11 (token mint : solana_pubkey.Pubkey) (e : Step11)
    (none : e.freezeAuthority = none) : ¬ FreezeInstruction11 token mint e := by
  rintro ⟨_,_,_,authority,present,_,_⟩
  rw [none] at present
  cases present

/-- Complete explicit split for one occurrence; this does not erase the open
Pool-ancestor branch. There is no hypothesis assuming the requested equality. -/
theorem occurrence_or_pool_ancestor11 (token mint pool pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (events : List Step11)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (e : Step11) (member : e ∈ events) (live : Live11 e.before)
    (entry : custodyConfigurationBytes e.before = custodyConfigurationBytes initial) :
    pool ∈ e.ancestors ∨
      (custodyConfigurationBytes e.after = custodyConfigurationBytes e.before ∧
       (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) := by
  classical
  by_cases h : pool ∈ e.ancestors
  · exact Or.inl h
  · exact Or.inr (occurrence_split11 token mint pool pda initial events spl runtime initialization canonical e member live entry h)

/-- The round-10 symbolic counterexample still changes the OLD projection;
it preserves the NEW custody projection. This is an explicit split, not an
alteration of the model, initial domain, old theorem, or counterexample. -/
theorem freeze_preserves_custody11 (before after : account_write.AccountCopyV1)
    (head amount delegate tail : List U8)
    (hl : head.length = 64) (al : amount.length = 8) (dl : delegate.length = 36)
    (owner : after.copied_owner = before.copied_owner)
    (b : before.copied_data.deref.val = packed11 head amount delegate (1#u8) tail)
    (a : after.copied_data.deref.val = packed11 head amount delegate (2#u8) tail) :
    custodyConfigurationBytes after = custodyConfigurationBytes before ∧
    configurationBytes after ≠ configurationBytes before := by
  constructor
  · rw [packed_custody11 after head amount delegate tail (2#u8) hl al dl a,
      packed_custody11 before head amount delegate tail (1#u8) hl al dl b,owner]
  · intro equal
    have length : (head ++ amount ++ delegate).length = 108 := by
      simp only [List.length_append,hl,al,dl]
    have bb : before.copied_data.deref.val = freezeData10 (head ++ amount ++ delegate) tail (1#u8) := by
      simpa only [packed11,freezeData10,List.append_assoc] using b
    have aa : after.copied_data.deref.val = freezeData10 (head ++ amount ++ delegate) tail (2#u8) := by
      simpa only [packed11,freezeData10,List.append_assoc] using a
    have observed := congrArg (fun c => (c.2.drop 100).head?) equal
    rw [state_visible10 after _ tail (2#u8) length aa,
      state_visible10 before _ tail (1#u8) length bb] at observed
    have scalar := congrArg (fun x : U8 => x.val) (Option.some.inj observed)
    contradiction

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @occurrence_split11
#check @freeze_none11
#check @occurrence_or_pool_ancestor11
#check @freeze_preserves_custody11
#print axioms occurrence_split11
#print axioms freeze_none11
#print axioms occurrence_or_pool_ancestor11
#print axioms freeze_preserves_custody11
end AspisRefine.Pool.VaultConfig.Split11
end
