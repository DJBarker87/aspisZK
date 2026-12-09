import R2LGuardsRows

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Owner-adopted bit-reversal contract (owner decision 19 Nov item 15, `DomainSource.StdU32ReverseBits`):
`core::num::{u32}::reverse_bits` returns the bit-reversed `u32`. -/
def reverseWord32 (x : U32) : U32 := ⟨x.bv.reverse⟩

def StdU32ReverseBits : Prop :=
  ∀ x : U32, core.num.U32.reverse_bits x = ok (reverseWord32 x)

/-- Parameterized bundle of library/platform rows for the five guard theorems after
removing `reserve72` (replaced by a per-execution return condition), removing the
totality rows `sortTotal`/`dedupTotal` (avoided by the same per-execution return
condition), and deriving `hRev` from owner-adopted rows.

Rows in this bundle (5 total):
- `platform` (`PlatformWord64`), `tryReserveContents` (`StdVecTryReserveExactContents`),
  `sortRow` (`StdSortUnstableU16Adopted16Nov`), `dedupRow` (`StdVecDedupU16Adopted16Nov`),
  `revBits` (`StdU32ReverseBits`). -/
structure GuardLibraryRows2Spec
    (numBits : Nat)
    (TryReserveErr : Type)
    (vecTryReserveExact : {T : Type} → Type → alloc.vec.Vec T → Usize →
      Result ((core.result.Result Unit TryReserveErr) × (alloc.vec.Vec T)))
    (sliceSortU16 : Slice U16 → Result (Slice U16))
    (vecDedupU16 : alloc.vec.Vec U16 → Result (alloc.vec.Vec U16))
    (revBits : U32 → Result U32) : Prop where
  platform : numBits = 32 ∨ numBits = 64
  tryReserveContents : ∀ (T A : Type) (v v' : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit TryReserveErr),
    vecTryReserveExact A v n = ok (r, v') → v'.val = v.val
  sortRow : ∀ (s s' : Slice U16), sliceSortU16 s = ok s' →
    List.Perm s'.val s.val ∧ List.Pairwise (fun a b => a.val ≤ b.val) s'.val
  dedupRow : ∀ (v v' : alloc.vec.Vec U16), vecDedupU16 v = ok v' →
    v'.val = I3.dedupConsec26 v.val
  revBits : ∀ x : U32, revBits x = ok (reverseWord32 x)

/-- Instantiation of `GuardLibraryRows2Spec` at the actual Aeneas-emitted
Rust stdlib external declarations and platform word size. -/
abbrev GuardLibraryRows2 : Prop :=
  GuardLibraryRows2Spec
    System.Platform.numBits
    alloc.collections.TryReserveError
    @alloc.vec.Vec.try_reserve_exact
    (core.slice.Slice.sort_unstable core.cmp.OrdU16)
    (alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16)
    core.num.U32.reverse_bits

/-! ### Exact projections & derivations from adopted rows -/

theorem GuardLibraryRows2.toPlatform (R : GuardLibraryRows2) : I1.PlatformWord64 := R.platform
theorem GuardLibraryRows2.toTryReserveContents (R : GuardLibraryRows2) : StdVecTryReserveExactContents :=
  R.tryReserveContents
theorem GuardLibraryRows2.toSortRow (R : GuardLibraryRows2) : I3.StdSortUnstableU16Adopted16Nov := R.sortRow
theorem GuardLibraryRows2.toDedupRow (R : GuardLibraryRows2) : I3.StdVecDedupU16Adopted16Nov := R.dedupRow
theorem GuardLibraryRows2.toStdRevBits (R : GuardLibraryRows2) : StdU32ReverseBits := R.revBits

/-- Derivation of `ReverseBitsTotal` from the owner-adopted `StdU32ReverseBits`. -/
theorem reverseBitsTotal_of_adopted (h : StdU32ReverseBits) : ReverseBitsTotal :=
  fun x => ⟨reverseWord32 x, h x⟩

theorem GuardLibraryRows2.toRevBits (R : GuardLibraryRows2) : ReverseBitsTotal :=
  reverseBitsTotal_of_adopted R.revBits

/-! ### Compiled real-function consistency model for `GuardLibraryRows2Spec` -/

theorem mapListFnMut_pure {T F U : Type} (inst : core.ops.function.FnMut F T U)
    (l : List T) (state : F) (f : T → U)
    (hf : ∀ a, inst.call_mut state a = ok (f a, state)) :
    mapListFnMut inst l state = ok ⟨l.map f, List.length_map f⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [mapListFnMut, hf x, bind_tc_eq, bind_ok, ih, List.map_cons]

/-- Exact bit-reversal model matching `StdU32ReverseBits`. -/
def revBitsModel2 (x : U32) : Result U32 := ok (reverseWord32 x)

/-- Compiled consistency model: all 7 adopted rows together with the 1 remaining row
(`StdVecTryReserveExactContents`) hold simultaneously for real Lean functions with
zero external axioms. -/
theorem guardLibraryRows2_model :
    GuardLibraryRows2Spec
      64
      Unit
      @vecTryReserveExactModel
      sliceSortU16Model
      vecDedupU16Model
      revBitsModel2 where
  platform := Or.inr rfl
  tryReserveContents := fun _ _ _ _ _ _ h => by
    have := Prod.mk.inj (Result.ok_injective h)
    rw [this.2]
  sortRow := fun s s' h => by
    cases Result.ok_injective h
    simpa only [Slice.from_val] using And.intro (insSortU16_perm s.val) (insSortU16_sorted s.val)
  dedupRow := fun v v' h => by
    cases Result.ok_injective h
    simp only [alloc.vec.Vec.from_val]
  revBits := fun _ => rfl

#print axioms guardLibraryRows2_model

end PTOP.R2L.C
end
