import Pair
import Root
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
open V2.Sound.RO.Exchange.Strict.Sequential
open core.option.Option.Insts
open scoped Classical
noncomputable section

theorem branch_some {T : Type} (x : T) : CoreOpsTry_traitTry.branch (some x) =
    Result.ok (core.ops.control_flow.ControlFlow.Continue x) := by
  simp only [CoreOpsTry_traitTry.branch,core.option.Option.ok_or_some,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem branch_none (T : Type) : CoreOpsTry_traitTry.branch (none : Option T) =
    Result.ok (core.ops.control_flow.ControlFlow.Break none) := by
  simp only [CoreOpsTry_traitTry.branch,core.option.Option.ok_or_none,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem no_residual (T : Type) (x : Option Never) :
    CoreOpsTry_traitFromResidualOptionNever.from_residual T x = Result.ok none := by
  cases x with
  | some y => cases y
  | none =>
    simp [CoreOpsTry_traitFromResidualOptionNever.from_residual,core.option.Option.ok_or_none,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]

theorem option_laws : OptionLaws :=
  ⟨branch_some,branch_none _,no_residual _ _⟩

theorem optional_index (x y : Option U64) :
    CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 x y = Result.ok (decide (x = y)) := by
  cases x <;> cases y <;>
    simp [CoreCmpPartialEqOption.eq,core.cmp.PartialEqU64,core.cmp.impls.PartialEqU64.eq]

theorem equal_bytes (xs ys : List U8) : bytes xs = bytes ys ↔ xs = ys := by
  have inj : Function.Injective byte := fun x y h =>
    UScalar.val_eq_imp x y (by rw [← byte_val,← byte_val y,h])
  exact (List.map_injective_iff.mpr inj).eq_iff

-- The homogeneous slice comparison argument follows AspisMerkleArrayEquality.
theorem slice_ne {n : Usize} (s : Slice U8) (r : Array U8 n) :
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s r =
    Result.ok (decide (bytes s.val ≠ bytes r.val)) := by
  have h := core.slice.cmp.PartialEqSlice.ne_homo_spec core.cmp.PartialEqU8 s r.to_slice
    (by intro x y; simp [core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.ne])
  unfold Slice.Insts.CoreCmpPartialEqArray.ne
  cases e : core.slice.cmp.PartialEqSlice.ne core.cmp.PartialEqU8 s r.to_slice <;>
    rw [e] at h <;> simp [Slice.eq_iff] at h
  rename_i b
  cases b <;> simp_all [Ne,equal_bytes]

theorem slice_eq {n : Usize} (s : Slice U8) (r : Array U8 n) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s r =
    Result.ok (decide (bytes s.val = bytes r.val)) := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s r.to_slice
    (by intro x y; simp [core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.ne])
  unfold Slice.Insts.CoreCmpPartialEqArray.eq
  cases e : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s r.to_slice <;>
    rw [e] at h <;> simp [Slice.eq_iff] at h
  rename_i b
  cases b <;> simp_all [equal_bytes]

theorem root_law : RootLaw := fun s r => slice_ne s r

theorem decode_pair (b : Slice U8) :
    ∃ r, Decic.from_le_bytes b = Result.ok r ∧
      r.map absG = (if validPair (bytes b.val) then some (readG (bytes b.val) 0) else none) ∧
      ∀ x, r = some x → CanonG x := g_decode option_laws b

#print axioms branch_some
#print axioms branch_none
#print axioms no_residual
#print axioms option_laws
#print axioms optional_index
#print axioms equal_bytes
#print axioms slice_ne
#print axioms slice_eq
#print axioms root_law
#print axioms decode_pair
end
end V2.Refine
