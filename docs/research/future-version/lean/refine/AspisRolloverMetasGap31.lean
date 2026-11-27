import AspisRolloverPremises31

/-! Round 31. The metas bound is not a consequence of the adopted builder rows.
The adopted rows give the System program id (`poolCreateAccount`) and bound the
WRITABLE metas to the payer and the target (`unseededWritable6`). An instruction
with one extra READ-ONLY meta on a third key satisfies both consequents and
violates the metas bound that `SysMetas30` needs (the unpassed-account clause
and candidate row S speak of every meta, read-only included). The builders
are opaque external declarations of the emission, so no definition decides it;
the bound needs the SDK row `SystemBuilderAccounts31`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2
attribute [local instance] Classical.propDecidable

theorem adopted_rows_leave_metas_open31 (system payer target vault : solana_pubkey.Pubkey)
    (vp : vault ≠ payer) (vt : vault ≠ target) :
    ∃ ix : solana_instruction.Instruction, ix.program_id = system ∧
      (∀ key, instructionWritable ix key → key = payer ∨ key = target) ∧
      ¬ (∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = target) := by
  refine ⟨{ program_id := system
            accounts := ⟨Array.to_slice (Array.make 3#usize
              [⟨payer,true,true⟩,⟨target,false,true⟩,⟨vault,false,false⟩])⟩
            data := ⟨Array.to_slice (Array.make 0#usize [])⟩ },rfl,?_,?_⟩
  · intro key ⟨am,mem,hk,hw⟩
    have mem' : am ∈ [(⟨payer,true,true⟩ : solana_instruction.account_meta.AccountMeta),⟨target,false,true⟩,
        ⟨vault,false,false⟩] := mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem'
    rcases mem' with rfl | rfl | rfl
    · exact Or.inl hk.symm
    · exact Or.inr hk.symm
    · simp at hw
  · intro all
    have := all ⟨vault,false,false⟩ (by
      change _ ∈ [(⟨payer,true,true⟩ : solana_instruction.account_meta.AccountMeta),⟨target,false,true⟩,
        ⟨vault,false,false⟩]
      simp)
    rcases this with h | h
    · exact vp h
    · exact vt h

#print axioms adopted_rows_leave_metas_open31
end AspisRefine.BorrowFix31
end
