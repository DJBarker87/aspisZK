import E2EPortHL5SatChecks
/-! Local countermodel for one-way metadata projections. No claim that the SDK emits this instruction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
namespace Fixture
variable (f : Fixture)

/-- Candidate with the correct keys and signer flags but a read-only target. -/
def readOnly : solana_instruction.Instruction :=
  ⟨f.sys, alloc.vec.Vec.from [⟨f.payer, true, true⟩, ⟨f.key, true, false⟩] (by simp; scalar_tac), f.bytes⟩

/-- Pointwise conclusions of program identity, key bound, occurrence, and
writable upper bound at the selected inputs. Neither a builder equation nor a
counterexample to the SDK implementation is asserted. -/
theorem insufficient_metadata :
    f.readOnly.program_id = f.sys ∧
    (∀ m ∈ f.readOnly.accounts.val, m.pubkey = f.payer ∨ m.pubkey = f.key) ∧
    (∃ m ∈ f.readOnly.accounts.val, m.pubkey = f.payer) ∧
    (∃ m ∈ f.readOnly.accounts.val, m.pubkey = f.key) ∧
    (∀ k, instructionWritable f.readOnly k → k = f.payer ∨ k = f.key) ∧
    ¬ instructionWritable f.readOnly f.key := by
  have hm : f.readOnly.accounts.val = [⟨f.payer, true, true⟩, ⟨f.key, true, false⟩] := by
    simp [readOnly, alloc.vec.Vec.from_val]
  have hbound : ∀ k, instructionWritable f.readOnly k → k = f.payer := by
    rintro k ⟨m, hin, he, hw⟩
    change m ∈ f.readOnly.accounts.val at hin
    rw [hm] at hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl
    · exact he.symm
    · contradiction
  refine ⟨rfl, ?_, ?_, ?_, fun k h => .inl (hbound k h), fun h => f.apart (hbound _ h).symm⟩
  · intro m h
    rw [hm] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · exact ⟨⟨f.payer, true, true⟩, by rw [hm]; exact List.mem_cons_self .., rfl⟩
  · exact ⟨⟨f.key, true, false⟩, by rw [hm]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩

/-- Necessity in the same system of rows used by porth6. -/
theorem no_readonly_creation
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (hb : solana_system_interface.instruction.create_account
      f.payer f.key f.funding f.space f.pool = .ok f.readOnly)
    (hr : account_write.invoke_signed_copy_owner_and_account_v1 f.readOnly infos seeds 0#usize 1#usize =
      .ok (.Ok (f.sys, f.fresh))) :
    ¬ ∃ s : SignedInvocationPostState, CopyOwnerAndAccountFrame s ∧
      SystemCreationLog f.sys idInvokePost s idInvokePost concreteWritePost f.before
        [Entry.pool (CallRecord.invoke_signed_copy_owner_and_account_v1 () () f.readOnly infos seeds
          0#usize 1#usize (.Ok (f.sys, f.fresh)))] := by
  rintro ⟨s, hf, hs⟩
  have h : SystemRowClauses f.sys f.readOnly f.before (s f.readOnly infos seeds f.before) := hs.1 trivial
  exact f.insufficient_metadata.2.2.2.2.2
    (create_requires_writable h hf hr rfl hb rfl (f.before_empty _) f.positive)

#print axioms insufficient_metadata
#print axioms no_readonly_creation
#print axioms owner
#print axioms frame
#print axioms signed_frame
end Fixture
end AspisE2E.PortH.L5.Sat
