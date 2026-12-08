import R2LMaterialCursorProjection
import R2LMaterialMaskNew

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem cursor_zero_block :
    sourceState (fun _ => 0) = Array.repeat 32#usize 0#u8 := by
  apply Aeneas.Std.Array.ext
  simp only [sourceState,Array.make_val,Array.repeat_val]
  change List.ofFn (fun _ : Fin 32 => (0#u8)) = List.replicate 32 (0#u8)
  exact List.ofFn_const 32 (0#u8)

/-- Actual successful native constructor supplies the initial cursor invariant. -/
theorem mask_initial_at (oracle : Hash) (seed : State) (self : SeedExpander Hash)
    (created : SeedExpander.new oracleDigest oracle (sourceState seed) = ok self) :
    MaskCursorAt oracle seed self initial := by
  rw [mask_expander_new] at created
  cases Result.ok_injective created
  refine ⟨rfl,rfl,?_,cursor_zero_block.symm,?_,?_⟩
  · change (0#u64).val=0; rfl
  · change (8#usize).val=8; rfl
  · change 8≤8; omega

/-- Source construction supplies its counter/block/word invariant. Actual
zeroizing dereference readback remains explicit and is not inferred from as_ref. -/
theorem source_initial_at (oracle : Hash) (seed : State) (self : Profile21SourceExpander Hash)
    (created : Profile21SourceExpander.new oracleDigest oracle (sourceState seed) = ok self)
    (readback : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed = ok (sourceState seed)) :
    SourceCursorAt oracle seed self initial := by
  rw [expander_new] at created
  obtain ⟨wrapped,hwrapped,created⟩ := I1.bind_returns _ _ _ created
  cases Result.ok_injective created
  refine ⟨rfl,readback,?_,cursor_zero_block.symm,?_,?_⟩
  · change (0#u64).val=0; rfl
  · change (8#usize).val=8; rfl
  · change 8≤8; omega

/-- Concrete mask constructor plus arbitrary required count. No result equality
or success of any individual draw is an input. Exhaustion remains modeled. -/
theorem mask_initial_stream_result (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : SeedExpander Hash)
    (created : SeedExpander.new oracleDigest oracle (sourceState seed) = ok self) :
    Aeneas.Std.bind (scalarStream (SeedExpander.m31 oracleDigest) n self)
      (fun pair => ok (scalarListView pair.1,maskCursorView pair.2)) =
        ok ((stream oracle false seed n initial).value,(stream oracle false seed n initial).cursor) :=
  mask_stream_projection_result platform oracle seed n self initial (mask_initial_at oracle seed self created)

theorem source_initial_stream_result (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : Profile21SourceExpander Hash)
    (created : Profile21SourceExpander.new oracleDigest oracle (sourceState seed) = ok self)
    (readback : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seed = ok (sourceState seed)) :
    Aeneas.Std.bind (scalarStream (Profile21SourceExpander.m31 oracleDigest) n self)
      (fun pair => ok (scalarListView pair.1,sourceCursorView pair.2)) =
        ok ((stream oracle true seed n initial).value,(stream oracle true seed n initial).cursor) :=
  source_stream_projection_result platform oracle seed n self initial
    (source_initial_at oracle seed self created readback)

#print axioms cursor_zero_block
#print axioms mask_initial_at
#print axioms source_initial_at
#print axioms mask_initial_stream_result
#print axioms source_initial_stream_result
end PTOP.R2L.Material
end
