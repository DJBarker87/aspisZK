import R2LEffectsSliceWrite
import R2LEffectsTimedPrefix

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding
set_option autoImplicit false

/-- Four symbolic slice writes, without reducing any caller-supplied byte. -/
def contextEncoding (context : StateOnlyHidingContext) : Array U8 81#usize :=
  let out := (Array.repeat 81#usize 0#u8).set 0#usize STATE_ONLY_HIDING_CONTEXT_VERSION
  let out := out.setSlice! 1 context.statement_digest.val
  let out := out.setSlice! 33 context.mask_nonce.val
  let out := out.setSlice! 65 (core.num.U64.to_le_bytes context.mask_layout_fingerprint).val
  out.setSlice! 73 (core.num.U64.to_le_bytes context.layout_factor_fingerprint).val

/-- Library range-write operation, with no prover computation in its body. -/
def contextWrite {n m : Usize} (a : Array U8 n) (lo hi : Usize) (src : Array U8 m) :
    Result (Array U8 n) := do
  let (slice,back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) a { start := lo, «end» := hi }
  let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 slice src.to_slice
  ok (back copied)

theorem context_write_source {n m : Usize} (a : Array U8 n) (lo hi : Usize) (src : Array U8 m)
    (ordered : lo ≤ hi) (bound : hi ≤ n) (size : m.val = hi.val - lo.val) :
    contextWrite a lo hi src = ok (a.setSlice! lo.val src.val) :=
  copy_array_range_then a lo hi src ok ordered bound size

/-- Factoring only the four library writes makes the continuation explicit. -/
theorem context_encode_writes (context : StateOnlyHidingContext) :
    StateOnlyHidingContext.encode context = (do
      let out ← Array.update (Array.repeat 81#usize 0#u8) 0#usize STATE_ONLY_HIDING_CONTEXT_VERSION
      let out ← contextWrite out 1#usize 33#usize context.statement_digest
      let out ← contextWrite out 33#usize 65#usize context.mask_nonce
      let out ← contextWrite out 65#usize 73#usize (core.num.U64.to_le_bytes context.mask_layout_fingerprint)
      contextWrite out 73#usize 81#usize (core.num.U64.to_le_bytes context.layout_factor_fingerprint)) := by
  simp only [StateOnlyHidingContext.encode,contextWrite,Aeneas.Std.uncurry,Std.bind_assoc,bind_tc_eq,lift,bind_ok]
  rfl

/-- The native context encoder returns for every 32-byte digest/nonce and both
fingerprint words. No platform, allocation or opaque library row is needed. -/
theorem context_encode_source (context : StateOnlyHidingContext) :
    StateOnlyHidingContext.encode context = ok (contextEncoding context) := by
  have first : Array.update (Array.repeat 81#usize 0#u8) 0#usize STATE_ONLY_HIDING_CONTEXT_VERSION =
      ok ((Array.repeat 81#usize 0#u8).set 0#usize STATE_ONLY_HIDING_CONTEXT_VERSION) := by
    obtain ⟨out,returned,eq⟩ := I2.spec_return7 _ _ (Array.update_spec
      (Array.repeat 81#usize 0#u8) 0#usize STATE_ONLY_HIDING_CONTEXT_VERSION (by
        simp only [Array.length_eq]; decide))
    exact eq ▸ returned
  rw [context_encode_writes,first]
  simp only [bind_ok]
  rw [context_write_source _ 1#usize 33#usize context.statement_digest (by decide) (by decide) (by decide)]
  simp only [bind_ok]
  rw [context_write_source _ 33#usize 65#usize context.mask_nonce (by decide) (by decide) (by decide)]
  simp only [bind_ok]
  rw [context_write_source _ 65#usize 73#usize (core.num.U64.to_le_bytes context.mask_layout_fingerprint)
    (by decide) (by decide) (by decide)]
  simp only [bind_ok]
  rw [context_write_source _ 73#usize 81#usize (core.num.U64.to_le_bytes context.layout_factor_fingerprint)
    (by decide) (by decide) (by decide)]
  rfl

/-- Exact symbolic byte layout of the returning context. -/
theorem context_encoding_bytes (context : StateOnlyHidingContext) :
    (contextEncoding context).val = [STATE_ONLY_HIDING_CONTEXT_VERSION] ++
      context.statement_digest.val ++ context.mask_nonce.val ++
      (core.num.U64.to_le_bytes context.mask_layout_fingerprint).val ++
      (core.num.U64.to_le_bytes context.layout_factor_fingerprint).val := by
  have hd : context.statement_digest.val.length = 32 := Array.property _
  have hn : context.mask_nonce.val.length = 32 := Array.property _
  have hm : (core.num.U64.to_le_bytes context.mask_layout_fingerprint).val.length = 8 := Array.property _
  have hf : (core.num.U64.to_le_bytes context.layout_factor_fingerprint).val.length = 8 := Array.property _
  simp [contextEncoding,Array.setSlice!_val,Array.set_val_eq,Array.repeat_val,
    List.setSlice!,Array.property,List.take_append,List.drop_append,List.append_assoc,
    List.take_of_length_le,hd,hn,hm,hf]

end PTOP.R2L
end
