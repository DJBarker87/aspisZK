import E2EPortHL5SatPinRun
import contracts.RuntimeCpi_poolSystem
import contracts.RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt

/-! Runtime rows for the nine unseeded creates. Each observation uses the
supplied signed interpretation at its own call's pre-state. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix1 AspisRefine.Payment
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.F16Audit

attribute [local instance] Classical.propDecidable

namespace Fixture

variable (f : Fixture)

/-- Recover the target's physical record from the indexed readback contract
once the actual reached child is linked to the emitted call and the effect. -/
theorem copy_of_reached {calls : List Execution21} {i : Nat} {root : Execution21}
    {sg : SignedInvocationPostState} {infos : Infos} {seeds : Seeds} {target : AI}
    (hreach : ReachedCall calls i f.ix infos root)
    (hcopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      calls i f.ix infos seeds 0#usize 1#usize root)
    (hread : account_write.invoke_signed_copy_owner_and_account_v1
      f.ix infos seeds 0#usize 1#usize = .ok (.Ok (f.sys, f.fresh)))
    (hindex : Slice.index_usize infos 1#usize = .ok target)
    (hkey : target.key = f.key)
    (hpost : root.post = sg f.ix infos seeds root.pre) :
    sg f.ix infos seeds root.pre f.key = f.fresh := by
  have hc := hcopy hreach _ _ _ hread hindex
  rwa [hpost, hkey] at hc

/-- The System footprint supplies the frame and both payer configuration
fields. Target readback and two-account balance conservation supply amounts. -/
theorem applyPaid_of_runtime {u : InvocationPostState} {sg : SignedInvocationPostState}
    (infos : Infos) (seeds : Seeds) (before : PhysicalAccountState)
    (hrow : AspisContracts.RuntimeCpi.poolSystem u sg)
    (hsystem : solana_sdk_ids.system_program.id = .ok f.sys)
    (hbuild : solana_system_interface.instruction.create_account
      f.payer f.key f.funding f.space f.pool = .ok f.ix)
    (hinvoke : solana_program.program.invoke_signed f.ix infos seeds = .ok (.Ok ()))
    (hready : Batch.ready f before)
    (hcopy : sg f.ix infos seeds before f.key = f.fresh)
    (hconserve : (sg f.ix infos seeds before f.payer).copied_lamports.val +
      (sg f.ix infos seeds before f.key).copied_lamports.val =
      (before f.payer).copied_lamports.val + (before f.key).copied_lamports.val) :
    sg f.ix infos seeds before = Batch.applyPaid f before := by
  have footprint := hrow.2 f.ix infos seeds before f.sys f.payer f.key true true hsystem
    (.create f.payer f.key f.pool f.funding f.space hbuild) hinvoke
  have hconfig := footprint.2.1 f.payer (Or.inr f.apart)
  have hpayer : (sg f.ix infos seeds before f.payer).copied_lamports =
      Sat.debit (before f.payer).copied_lamports f.funding := by
    apply UScalar.eq_of_val_eq
    rw [debit_val]
    rw [hcopy, hready.2.1] at hconserve
    change (sg f.ix infos seeds before f.payer).copied_lamports.val + f.funding.val =
      (before f.payer).copied_lamports.val + 0 at hconserve
    omega
  funext k
  by_cases ht : k = f.key
  · subst k
    simpa only [Batch.applyPaid, ↓reduceIte] using hcopy
  by_cases hp : k = f.payer
  · subst k
    have ho := congrArg Prod.fst hconfig
    have hd := congrArg Prod.snd hconfig
    change (sg f.ix infos seeds before f.payer).copied_owner = (before f.payer).copied_owner at ho
    change (sg f.ix infos seeds before f.payer).copied_data = (before f.payer).copied_data at hd
    simp only [Batch.applyPaid, f.apart, ↓reduceIte]
    generalize sg f.ix infos seeds before f.payer = payerAfter at ho hd hpayer ⊢
    generalize before f.payer = payerBefore at ho hd hpayer ⊢
    cases payerAfter
    cases payerBefore
    simp_all
  · simpa only [Batch.applyPaid, ht, hp, ↓reduceIte] using footprint.1 k ht hp

end Fixture

namespace Batch

variable (b : Batch)

/-- Reached raw success, target readback and pair conservation under the
shared signed effect on this creation prefix. -/
def ObservedCreates (sg : SignedInvocationPostState) : PhysicalAccountState → List Fixture → Prop
  | _, [] => True
  | before, f :: fs =>
      let after := sg f.ix (b.infos f) (b.seeds f) before
      solana_program.program.invoke_signed f.ix (b.infos f) (b.seeds f) = .ok (.Ok ()) ∧
      after f.key = f.fresh ∧
      (after f.payer).copied_lamports.val + (after f.key).copied_lamports.val =
        (before f.payer).copied_lamports.val + (before f.key).copied_lamports.val ∧
      ObservedCreates sg after fs

theorem agrees_of_runtime {sg : SignedInvocationPostState} {u : InvocationPostState}
    {st : PhysicalAccountState} {fs : List Fixture}
    {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)}
    (hc : b.Checks decode) (hr : b.Ready st fs)
    (hrow : AspisContracts.RuntimeCpi.poolSystem u sg)
    (hsystem : solana_sdk_ids.system_program.id = .ok b.sys)
    (hobs : b.ObservedCreates sg st fs) :
    b.Agrees sg st fs := by
  induction fs generalizing st with
  | nil =>
    intro pre f tail h
    cases pre <;> simp at h
  | cons f fs ih =>
    obtain ⟨hi, hc', hbal, hrest⟩ := hobs
    have hmem := hr.sub f (List.mem_cons_self ..)
    have hsys : solana_sdk_ids.system_program.id = .ok f.sys := by
      rwa [(b.same f hmem).1]
    have he := f.applyPaid_of_runtime _ _ st hrow hsys (hc.build f hmem) hi hr.head hc' hbal
    have hb : b.signed f.ix (b.infos f) (b.seeds f) st = applyPaid f st := by
      simp only [signed, b.found hmem, hr.head, ↓reduceIte]
    rw [he] at hrest
    have ha := ih hr.tail hrest
    intro pre g tail h
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact he.trans hb.symm
    | cons a pre =>
      change f :: fs = a :: (pre ++ g :: tail) at h
      have htail := (List.cons.inj h).2
      have hhead := (List.cons.inj h).1
      subst a
      rw [b.step hmem hr.head pre]
      exact ha pre g tail htail

end Batch

#print axioms Fixture.copy_of_reached
#print axioms Fixture.applyPaid_of_runtime
#print axioms Batch.agrees_of_runtime

end AspisE2E.PortH.L5.Sat
