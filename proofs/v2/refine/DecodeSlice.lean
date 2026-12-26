import Reserve
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open alloc.vec

def noWrapCount (n : Usize) := 20*n.val < UScalar.size .Usize

theorem decode_size (b : Slice U8) (n : Usize) (fit : noWrapCount n) :
    (Slice.len b != Usize.wrapping_mul n f5w24_format.F_BYTES) = true ↔
      b.val.length ≠ 20*n.val := by
  have eq (x y : Usize) : x = y ↔ x.val = y.val := ⟨congrArg UScalar.val,UScalar.val_eq_imp _ _⟩
  rw [bne_iff_ne,ne_eq,ne_eq,eq,Usize.wrapping_mul_val_eq,
    f5w24_format.F_BYTES,UScalar.ofNatCore_val_eq,Nat.mul_comm,Nat.mod_eq_of_lt fit]
  rfl

theorem decode_alloc_error (b : Slice U8) (n : Usize) (fit : noWrapCount n)
    (len : b.val.length = 20*n.val) (v : Vec Quintic) (e : alloc.collections.TryReserveError)
    (h : reserveF n = Result.ok (.Err e,v)) :
    decode_f_slice b n = Result.ok (.Err .Allocation) := by
  have err := alloc_reject n v e h
  unfold allocateF at err
  simp only [decode_f_slice,bind_lift,decode_size b n fit,len,ne_eq,not_true_eq_false,
    ↓reduceIte,err,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,bind_tc_ok]

open scoped Classical

theorem decode_reserved (b : Slice U8) (n : Usize) (fit : noWrapCount n)
    (len : b.val.length = 20*n.val) (v : Vec Quintic)
    (h : reserveF n = Result.ok (.Ok (),v)) :
    ∃ out, decode_f_slice b n = Result.ok
      (if wordsOK (bytes b.val) (20*n.val) then .Ok out else .Err .Semantic) ∧
      (wordsOK (bytes b.val) (20*n.val) → Decoded b n.val out) := by
  obtain ⟨u,alloc,cnt⟩ := reserved n v h
  unfold allocateF at alloc
  obtain ⟨ce,out,m,ch,run,ok,dec⟩ := decode_data b n.val len u cnt
  refine ⟨out,?_,fun good => dec (ok.mpr good)⟩
  simp only [decode_f_slice,bind_lift,decode_size b n fit,len,ne_eq,not_true_eq_false,↓reduceIte,
    alloc,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,ch,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
    run,Aeneas.Std.uncurry]
  simp only [bne_iff_ne,ne_eq,clear_mask,ok,ite_not]
  split <;> rfl

#print axioms decode_size
#print axioms decode_alloc_error
#print axioms decode_reserved
end
end V2.Refine
