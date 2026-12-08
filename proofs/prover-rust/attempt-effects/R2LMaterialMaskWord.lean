import R2LMaterialMaskBlock

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Pure cached-block decoder using the selected library's checked slice and
array conversion. Invalid offsets retain the library's failure outcome. -/
def consumeMaskBlock {H : Type}
    (self : aspis_prover.state_only_hiding.SeedExpander H) :
    Result (U32 × aspis_prover.state_only_hiding.SeedExpander H) := do
  let start := Usize.wrapping_mul 4#usize self.word
  let next := Usize.wrapping_add self.word 1#usize
  let finish := Usize.wrapping_add start 4#usize
  let s ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) self.block
    {start := start, «end» := finish}
  let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
  let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
  ok (core.num.U32.from_le_bytes a, {self with word := next})

/-- Exact field-mask word step. Refresh runs only at word=8, before decoding;
counter wrap, invalid offsets and every digest/library outcome are retained. -/
theorem mask_next_word {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : aspis_prover.state_only_hiding.SeedExpander H) :
    aspis_prover.state_only_hiding.SeedExpander.next_word dg self =
      if self.word = 8#usize then (do
        let bytes ← aspis_prover.state_only_hiding.state_only_mask_expander_block
          dg self.hash self.seed self.counter
        consumeMaskBlock {self with counter := core.num.U64.wrapping_add self.counter 1#u64, block := bytes, word := 0#usize})
      else consumeMaskBlock self := by
  unfold aspis_prover.state_only_hiding.SeedExpander.next_word consumeMaskBlock
  split <;> simp only [lift, bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc] <;> rfl

#print axioms mask_next_word
end PTOP.R2L.Material
end
