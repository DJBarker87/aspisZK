import PlatformWord
import R2LInhab3Rows

/-!
# Platform-Free Standard Library Rows (`W32iStdRowsNoPlatform`)

`PTOP.R2L.Inhab3.StdRows3` bundles 8 Rust-stdlib / `slice.chunks(8)` behavioral
rows together with `platform : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64`.
Because `platformWord_holds` discharges that platform field unconditionally on both
32-bit and 64-bit targets, `StdRowsNoPlatform` retains ONLY the 8 stdlib rows and
contains NO mention of `System.Platform.numBits` anywhere in its definition.
-/

noncomputable section
namespace PTOP.R2L.W32i
open Aeneas Aeneas.Std Result ProverAspis
open PTOP.R2L.Inhab PTOP.R2L.Inhab2 PTOP.R2L.Inhab3
set_option autoImplicit false

/-- The 5 Rust stdlib behavioral rows of `StdRows3`, with the `platform` field removed. -/
structure StdRowsNoPlatform : Prop where
  iterAll : ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool) (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (true, f)) →
    ∃ it_out,
      @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all T F inst ⟨s, 0⟩ f
        = ok (true, it_out)
  iterAny : ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool) (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (false, f)) →
    ∃ it_out,
      @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any T F inst ⟨s, 0⟩ f
        = ok (false, it_out)
  optBranch : ∀ {T : Type} (x : T),
    @core.option.Option.Insts.CoreOpsTry_traitTry.branch T (some x)
      = ok (core.ops.control_flow.ControlFlow.Continue x)
  arrayMap : ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F) (f : T → U),
    (∀ a, inst.call_mut state a = ok (f a, state)) →
    ∃ output : Array U n,
      @core.array.Array.map T F U n inst input state = ok output ∧
      ∀ i : Nat, i < n.val → output[i]! = f (input[i]!)
  chunks16 : ∀ s : Slice M31, s.val.length = 16 →
    ∃ (it0 : core.slice.iter.Chunks M31) (c0 : Slice M31)
      (it1 : core.slice.iter.Chunks M31) (c1 : Slice M31)
      (it2 it3 : core.slice.iter.Chunks M31),
      core.slice.Slice.chunks s 8#usize = ok it0 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it0
        = ok (some c0, it1) ∧ c0.val = s.val.take 8 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it1
        = ok (some c1, it2) ∧ c1.val = s.val.drop 8 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it2
        = ok (none, it3)

/-- Promote `StdRowsNoPlatform` to `StdRows3` by discharging `platform` via `platformWord_holds`. -/
theorem StdRowsNoPlatform.toStdRows3 (h : StdRowsNoPlatform) : StdRows3 :=
  { platform := platformWord_holds
    iterAll := h.iterAll
    iterAny := h.iterAny
    optBranch := h.optBranch
    arrayMap := h.arrayMap
    chunks16 := h.chunks16 }

end PTOP.R2L.W32i
