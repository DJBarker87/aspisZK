import R2LMaterialExpander

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Pure cached-block decoder using the selected library's checked slice and
array conversion. Invalid offsets retain the library's failure outcome. -/
def consumeBlock {H : Type}
    (self : aspis_prover.state_only_entropy.Profile21SourceExpander H) :
    Result (U32 × aspis_prover.state_only_entropy.Profile21SourceExpander H) := do
  let start := Usize.wrapping_mul 4#usize self.word
  let next := Usize.wrapping_add self.word 1#usize
  let finish := Usize.wrapping_add start 4#usize
  let s ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) self.block
    {start := start, «end» := finish}
  let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
  let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
  ok (core.num.U32.from_le_bytes a, {self with word := next})

/-- Exact source step: refresh only at word=8; the zeroizing dereference and
digest run before any cached bytes are decoded. Their fail/diverge outcomes
and counter wrap are retained, as are invalid-offset failures. -/
theorem next_word {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : aspis_prover.state_only_entropy.Profile21SourceExpander H) :
    aspis_prover.state_only_entropy.Profile21SourceExpander.next_word dg self =
      if self.word = 8#usize then (do
        let seed ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.seed
        let bytes ← aspis_prover.state_only_entropy.profile21_source_expander_block
          dg self.hash seed self.counter
        consumeBlock {self with counter := core.num.U64.wrapping_add self.counter 1#u64, block := bytes, word := 0#usize})
      else consumeBlock self := by
  unfold aspis_prover.state_only_entropy.Profile21SourceExpander.next_word consumeBlock
  split <;> simp only [lift, bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc] <;> rfl

#print axioms next_word
end PTOP.R2L.Material
end
