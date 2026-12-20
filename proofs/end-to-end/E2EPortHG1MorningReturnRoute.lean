import E2EHarvestAdapterMagic

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX1

abbrev PaymentMagic (data : Slice U8) : Prop :=
  data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]

private theorem payment_magic_len {data : Slice U8} (magic : PaymentMagic data) : 4 ≤ data.val.length := by
  have size := congrArg List.length magic
  rw [List.length_take] at size
  simp only [List.length_cons, List.length_nil] at size
  omega

private theorem payment_magic_at (data : Slice U8) (magic : PaymentMagic data) (i : Usize)
    (hi : i.val < 4) :
    Slice.index_usize data i = .ok ([65#u8, 83#u8, 81#u8, 56#u8] : List U8)[i.val] := by
  have eq : data.val[i.val]? = some ([65#u8, 83#u8, 81#u8, 56#u8] : List U8)[i.val] := by
    rw [← List.getElem?_take_of_lt hi, magic, List.getElem?_eq_getElem (by simpa using hi)]
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, eq]

private theorem payment_not_stage1 (data : Slice U8) (magic : PaymentMagic data) (a : Array U8 2#usize) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 data (Array.to_slice a) = .ok false := by
  classical
  have length := payment_magic_len magic
  have different : data ≠ Array.to_slice a := by
    intro eq
    have small : a.val.length = 2 := by rw [a.property]; rfl
    rw [eq, Array.to_slice, Slice.from_val, small] at length
    omega
  rw [sliceEq, decide_eq_false different]

theorem admitted_payment_magic (data : Slice U8) (magic : PaymentMagic data) :
    pool_route.admitted data = .ok true := by
  have len := payment_magic_len magic
  have wide : Slice.len data ≥ 4#usize := by simp [Slice.len]; omega
  have b0 := payment_magic_at data magic 0#usize (by decide)
  have b1 := payment_magic_at data magic 1#usize (by decide)
  have b2 := payment_magic_at data magic 2#usize (by decide)
  have b3 := payment_magic_at data magic 3#usize (by decide)
  unfold pool_route.admitted
  simp only [full_slice, payment_not_stage1 data magic, bind_ok, Bool.false_eq_true,
    ite_false, wide, ite_true, b0, b1, b2, b3]
  rfl

/-- On ASQ8 bytes the adapter calls the stage-2 entry, preserving its
rejections and wrapping every successful byte output in `some`. -/
theorem adapter_on_payment_magic (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) (magic : PaymentMagic data) :
    r1_pool_adapter.process program accounts data = (do
      let result ← r1_pool_adapter.owned.stage2 program accounts data
      .ok (match result with | .Ok bytes => .Ok (some bytes) | .Err err => .Err err)) := by
  have len := payment_magic_len magic
  have nz : Slice.len data > 0#usize := by simp [Slice.len]; omega
  have head : Slice.index_usize data 0#usize = .ok 65#u8 :=
    payment_magic_at data magic 0#usize (by decide)
  have tag : 65#u8 ≠ pool_route.CLOSE_CHECKPOINT_TAG := by
    unfold pool_route.CLOSE_CHECKPOINT_TAG
    scalar_tac
  unfold r1_pool_adapter.process
  simp only [nz, ite_true, head, bind_tc_eq, bind_ok, tag, ite_false, full_slice,
    payment_not_stage1 data magic, Bool.false_eq_true]
  apply congrArg (Aeneas.Std.bind (r1_pool_adapter.owned.stage2 program accounts data))
  funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

#print axioms admitted_payment_magic
#print axioms adapter_on_payment_magic
end AspisE2E.PortH.G1
