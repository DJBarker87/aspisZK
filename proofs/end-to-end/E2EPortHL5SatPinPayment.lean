import E2EPortHL5SatRun

/-! Signed effects of the nine successful unseeded creates, using the system
creation log at the pre-states of the supplied signed interpretation. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.F16Audit
open AspisE2E.PortH

attribute [local instance] Classical.propDecidable

namespace Fixture

variable (f : Fixture)

theorem writable_keys {k : solana_pubkey.Pubkey} (h : instructionWritable f.ix k) :
    k = f.payer ∨ k = f.key := by
  obtain ⟨entry, hm, hk, _⟩ := h
  change entry ∈ f.ix.accounts.val at hm
  simp only [ix, alloc.vec.Vec.from_val, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Or.inl hk.symm
  · exact Or.inr hk.symm

/-- The funding and payer-field observations missing from SystemRowClauses.
The balance equation is over naturals. Its scope is one paid creation. -/
structure Payment (before after : PhysicalAccountState) : Prop where
  credit : (after f.key).copied_lamports = f.funding
  spend : (after f.payer).copied_lamports.val + f.funding.val =
    (before f.payer).copied_lamports.val
  payerOwner : (after f.payer).copied_owner = (before f.payer).copied_owner
  payerData : (after f.payer).copied_data = (before f.payer).copied_data

private theorem copy_eq {a b : account_write.AccountCopyV1}
    (ho : a.copied_owner = b.copied_owner) (hl : a.copied_lamports = b.copied_lamports)
    (hd : a.copied_data = b.copied_data) : a = b := by
  cases a
  cases b
  simp_all

theorem applyPaid_of_rows (st : PhysicalAccountState) (sg : SignedInvocationPostState)
    (infos : Infos) (seeds : Seeds) (hready : Batch.ready f st)
    (hbuild : solana_system_interface.instruction.create_account f.payer f.key f.funding
      f.space f.pool = .ok f.ix)
    (hcopy : account_write.invoke_signed_copy_owner_and_account_v1 f.ix infos seeds
      0#usize 1#usize = .ok (.Ok (f.sys, f.fresh)))
    (hframe : CopyOwnerAndAccountFrame sg)
    (hsys : SystemRowClauses f.sys f.ix st (sg f.ix infos seeds st))
    (hpay : f.Payment st (sg f.ix infos seeds st)) :
    sg f.ix infos seeds st = Batch.applyPaid f st := by
  have hdata : (st f.key).copied_data.deref.val = [] := by
    rw [hready.2.1]
    exact (f.before_empty f.key)
  obtain ⟨ho, hlen, hzero⟩ :=
    (hsys rfl).2.1 _ _ _ _ _ hbuild (congrArg account_write.AccountCopyV1.copied_owner hready.2.1) hdata
  have hbytes : (sg f.ix infos seeds st f.key).copied_data = f.fresh.copied_data := by
    apply alloc.vec.Vec.ext
    have hrep : (sg f.ix infos seeds st f.key).copied_data.deref.val =
        List.replicate f.space.val (0#u8) := List.eq_replicate_iff.mpr ⟨hlen, hzero⟩
    rw [← vec_deref_val, ← vec_deref_val, hrep, f.fresh_bytes]
  have hpayed : (sg f.ix infos seeds st f.payer).copied_lamports =
      Sat.debit (st f.payer).copied_lamports f.funding := by
    apply UScalar.eq_of_val_eq
    rw [debit_val]
    have hs := hpay.spend
    omega
  funext k
  by_cases hk : k = f.key
  · subst k
    simp only [Batch.applyPaid, ↓reduceIte]
    exact copy_eq ho hpay.credit hbytes
  by_cases hp : k = f.payer
  · subst k
    simp only [Batch.applyPaid, f.apart, ↓reduceIte]
    exact copy_eq hpay.payerOwner hpayed hpay.payerData
  · rw [hframe _ _ _ _ _ _ _ st hcopy k (fun h => (f.writable_keys h).elim hp hk)]
    simp only [Batch.applyPaid, hk, hp, ↓reduceIte]

end Fixture

namespace Batch

variable (b : Batch)

/-- Payment observations on the supplied interpretation's own ordered
calls, starting at the entry state. -/
def PaymentLog (sg : SignedInvocationPostState) : PhysicalAccountState → List Fixture → Prop
  | _, [] => True
  | before, f :: fs =>
      let after := sg f.ix (b.infos f) (b.seeds f) before
      f.Payment before after ∧ PaymentLog sg after fs

theorem agrees_of_rows {sg : SignedInvocationPostState} {u v : InvocationPostState}
    {w : WriteDataPostState} {st : PhysicalAccountState} {fs : List Fixture}
    {decode : List U8 → Option (U64 × solana_pubkey.Pubkey)}
    (hc : b.Checks decode) (hr : b.Ready st fs) (hf : CopyOwnerAndAccountFrame sg)
    (hs : SystemCreationLog b.sys u sg v w st (b.entries fs))
    (hp : b.PaymentLog sg st fs) :
    b.Agrees sg st fs := by
  induction fs generalizing st with
  | nil =>
    intro pre f tail h
    cases pre <;> simp at h
  | cons f fs ih =>
    obtain ⟨hs, ht⟩ := hs
    obtain ⟨hp, hrest⟩ := hp
    have hmem := hr.sub f (List.mem_cons_self ..)
    have hcall : SystemRowClauses f.sys f.ix st (sg f.ix (b.infos f) (b.seeds f) st) := by
      rw [(b.same f hmem).1]
      exact hs (by trivial)
    have he := f.applyPaid_of_rows st sg _ _ hr.head (hc.build f hmem) (hc.copy f hmem) hf hcall hp
    have hb : b.signed f.ix (b.infos f) (b.seeds f) st = applyPaid f st := by
      simp only [signed, b.found hmem, hr.head, ↓reduceIte]
    change SystemCreationLog b.sys u sg v w
      (sg f.ix (b.infos f) (b.seeds f) st) (b.entries fs) at ht
    rw [he] at ht hrest
    have ha := ih hr.tail ht hrest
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

#print axioms Fixture.applyPaid_of_rows
#print axioms Batch.agrees_of_rows

end Batch
end AspisE2E.PortH.L5.Sat
