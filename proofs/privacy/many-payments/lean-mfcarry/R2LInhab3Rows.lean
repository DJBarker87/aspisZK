import R2LInhab2Std

/-! cl-inhab3: the repaired library-row bundle and its model.

`RowsOver` is ONE structure whose fields are the nine rows, stated over abstract functions
(and an abstract chunk-iterator type `Ch`).  `StdRows3` instantiates it at the emitted
translated constants; `rows3_model` instantiates it at ordinary Lean functions and proves
every field, so the bundle is satisfiable.

Rows 1-8 are the rows of `StdRows2` verbatim (now over parameters).  The refuted row
`StdSliceChunks` is REPLACED by the smaller row `chunks16`: the one emitted use
(`format.pool_v1_nullifier`, chunk size 8 over the 16-word slice `nk ++ salt`) needs only
that `slice.chunks(8)` on a 16-element `M31` slice yields the first 8, then the last 8
elements, then `None`.  It mentions one slice and one iterator chain, so the
`rem`-per-iterator inconsistency of `StdSliceChunks` cannot arise. -/

noncomputable section
namespace PTOP.R2L.Inhab3
open Aeneas Aeneas.Std Result ProverAspis
open PTOP.R2L.Inhab PTOP.R2L.Inhab2
set_option autoImplicit false
set_option maxHeartbeats 400000

abbrev M31 := aspis_core.field.M31

/-- The nine rows over abstract functions. -/
structure RowsOver
    (numBits : Nat)
    (optEq : Option U32 → Option U32 → Result Bool)
    (rcontains : core.ops.range.RangeInclusive Usize → Usize → Result Bool)
    (all : ∀ {T F : Type}, core.ops.function.FnMut F T Bool → core.slice.iter.Iter T → F →
      Result (Bool × core.slice.iter.Iter T))
    (any : ∀ {T F : Type}, core.ops.function.FnMut F T Bool → core.slice.iter.Iter T → F →
      Result (Bool × core.slice.iter.Iter T))
    (rcont : core.ops.range.Range Usize → Usize → Result Bool)
    (branch : ∀ {T : Type}, Option T →
      Result (core.ops.control_flow.ControlFlow (Option Never) T))
    (amap : ∀ {T F U : Type} {N : Usize}, core.ops.function.FnMut F T U → Array T N → F →
      Result (Array U N))
    (Ch : Type)
    (chunks : Slice M31 → Usize → Result Ch)
    (next : Ch → Result (Option (Slice M31) × Ch)) : Prop where
  platform : numBits = 64
  optEqU32 : ∀ a b : Option U32, optEq a b = ok (decide (a = b))
  rangeIncl : ∀ lo hi x : Usize,
    (do let range ← core.ops.range.RangeInclusive.new lo hi
        rcontains range x) = ok (decide (lo ≤ x ∧ x ≤ hi))
  iterAll : ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool) (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (true, f)) →
    ∃ it_out, all inst ⟨s, 0⟩ f = ok (true, it_out)
  iterAny : ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool) (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (false, f)) →
    ∃ it_out, any inst ⟨s, 0⟩ f = ok (false, it_out)
  rangeUsize : ∀ (r : core.ops.range.Range Usize) (x : Usize),
    rcont r x = ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val))
  optBranch : ∀ {T : Type} (x : T),
    branch (some x) = ok (core.ops.control_flow.ControlFlow.Continue x)
  arrayMap : ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F) (f : T → U),
    (∀ a, inst.call_mut state a = ok (f a, state)) →
    ∃ output : Array U n, amap inst input state = ok output ∧
      ∀ i : Nat, i < n.val → output[i]! = f (input[i]!)
  chunks16 : ∀ s : Slice M31, s.val.length = 16 →
    ∃ (it0 : Ch) (c0 : Slice M31) (it1 : Ch) (c1 : Slice M31) (it2 it3 : Ch),
      chunks s 8#usize = ok it0 ∧
      next it0 = ok (some c0, it1) ∧ c0.val = s.val.take 8 ∧
      next it1 = ok (some c1, it2) ∧ c1.val = s.val.drop 8 ∧
      next it2 = ok (none, it3)

/-- The bundle at the emitted translated constants: the ONLY hypothesis of the final theorems. -/
abbrev StdRows3 : Prop :=
  RowsOver System.Platform.numBits
    (core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU32)
    (core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize)
    @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    @core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
    (core.ops.range.Range.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize)
    @core.option.Option.Insts.CoreOpsTry_traitTry.branch
    @core.array.Array.map
    (core.slice.iter.Chunks M31)
    core.slice.Slice.chunks
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next

/-- The replacement chunks row, at the emitted constants. -/
def StdChunks16 : Prop :=
  ∀ s : Slice M31, s.val.length = 16 →
    ∃ (it0 : core.slice.iter.Chunks M31) (c0 : Slice M31) (it1 : core.slice.iter.Chunks M31)
      (c1 : Slice M31) (it2 it3 : core.slice.iter.Chunks M31),
      core.slice.Slice.chunks s 8#usize = ok it0 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it0 =
        ok (some c0, it1) ∧ c0.val = s.val.take 8 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it1 =
        ok (some c1, it2) ∧ c1.val = s.val.drop 8 ∧
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it2 =
        ok (none, it3)

/-! ### Accessors: the `StdRows2` rows 1-8 and the new chunks row from `StdRows3` -/

theorem StdRows3.platformW (h : StdRows3) : I1.PlatformWord64 :=
  @RowsOver.platform _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.optEq (h : StdRows3) : I1.StdOptionEqU32 :=
  @RowsOver.optEqU32 _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.range (h : StdRows3) : I2.StdRangeInclusiveContains :=
  @RowsOver.rangeIncl _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.all (h : StdRows3) : StdSliceIterAll :=
  @RowsOver.iterAll _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.any (h : StdRows3) : StdSliceIterAny :=
  @RowsOver.iterAny _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.rangeU (h : StdRows3) : StdRangeContainsUsize :=
  @RowsOver.rangeUsize _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.branch (h : StdRows3) : StdOptionTryBranch :=
  @RowsOver.optBranch _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.amap (h : StdRows3) : StdArrayMapPure :=
  @RowsOver.arrayMap _ _ _ _ _ _ _ _ _ _ _ h
theorem StdRows3.chunks (h : StdRows3) : StdChunks16 :=
  @RowsOver.chunks16 _ _ _ _ _ _ _ _ _ _ _ h

/-! ### The model: ordinary Lean functions satisfying every field -/

def mOptEq (a b : Option U32) : Result Bool := ok (decide (a = b))

def mAllL {T F : Type} (inst : core.ops.function.FnMut F T Bool) : List T → F → Result Bool
  | [], _ => ok true
  | x :: xs, f => do
      let r ← inst.call_mut f x
      if r.1 then mAllL inst xs r.2 else ok false

def mAnyL {T F : Type} (inst : core.ops.function.FnMut F T Bool) : List T → F → Result Bool
  | [], _ => ok false
  | x :: xs, f => do
      let r ← inst.call_mut f x
      if r.1 then ok true else mAnyL inst xs r.2

def mAll {T F : Type} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (f : F) : Result (Bool × core.slice.iter.Iter T) := do
  let b ← mAllL inst (it.slice.val.drop it.i) f
  ok (b, it)

def mAny {T F : Type} (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T)
    (f : F) : Result (Bool × core.slice.iter.Iter T) := do
  let b ← mAnyL inst (it.slice.val.drop it.i) f
  ok (b, it)

def mRange (r : core.ops.range.Range Usize) (x : Usize) : Result Bool :=
  ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val))

def mBranch {T : Type} : Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (core.ops.control_flow.ControlFlow.Continue x)
  | none => ok (core.ops.control_flow.ControlFlow.Break none)

def mMapL {T F U : Type} (inst : core.ops.function.FnMut F T U) : List T → F → Result (List U)
  | [], _ => ok []
  | a :: rest, st => do
      let r ← inst.call_mut st a
      let us ← mMapL inst rest r.2
      ok (r.1 :: us)

def mMap {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U) (input : Array T N)
    (st : F) : Result (Array U N) := do
  let us ← mMapL inst input.val st
  if h : us.length = N.val then ok (Array.make N us h) else fail .panic

def mChunks (s : Slice M31) (sz : Usize) : Result (Slice M31 × Nat) := ok (s, sz.val)

def mNext (it : Slice M31 × Nat) : Result (Option (Slice M31) × (Slice M31 × Nat)) :=
  if it.1.val = [] then ok (none, it) else
    ok (some (Slice.from (it.1.val.take it.2)
          (by have := it.1.property; simp only [List.length_take]; omega)),
        (Slice.from (it.1.val.drop it.2)
          (by have := it.1.property; simp only [List.length_drop]; omega), it.2))

theorem mAllL_true {T F : Type} (inst : core.ops.function.FnMut F T Bool) (f : F) :
    ∀ l : List T, (∀ x ∈ l, inst.call_mut f x = ok (true, f)) → mAllL inst l f = ok true
  | [], _ => rfl
  | x :: xs, h => by
      have hx := h x (by simp)
      have ih := mAllL_true inst f xs (fun y hy => h y (by simp [hy]))
      simp [mAllL, hx, bind_ok, ih]

theorem mAnyL_false {T F : Type} (inst : core.ops.function.FnMut F T Bool) (f : F) :
    ∀ l : List T, (∀ x ∈ l, inst.call_mut f x = ok (false, f)) → mAnyL inst l f = ok false
  | [], _ => rfl
  | x :: xs, h => by
      have hx := h x (by simp)
      have ih := mAnyL_false inst f xs (fun y hy => h y (by simp [hy]))
      simp [mAnyL, hx, bind_ok, ih]

theorem mMapL_pure {T F U : Type} (inst : core.ops.function.FnMut F T U) (st : F) (f : T → U)
    (h : ∀ a, inst.call_mut st a = ok (f a, st)) :
    ∀ l : List T, mMapL inst l st = ok (l.map f)
  | [] => rfl
  | a :: rest => by
      simp only [mMapL, h a, bind_ok, mMapL_pure inst st f h rest, List.map_cons]

theorem mNext_nil (it : Slice M31 × Nat) (h : it.1.val = []) : mNext it = ok (none, it) := by
  unfold mNext; rw [if_pos h]

theorem mNext_cons (it : Slice M31 × Nat) (h : it.1.val ≠ []) :
    ∃ c it', mNext it = ok (some c, it') ∧ c.val = it.1.val.take it.2 ∧
      it'.1.val = it.1.val.drop it.2 ∧ it'.2 = it.2 :=
  ⟨Slice.from (it.1.val.take it.2)
      (by have := it.1.property; simp only [List.length_take]; omega),
    (Slice.from (it.1.val.drop it.2)
      (by have := it.1.property; simp only [List.length_drop]; omega), it.2),
    by unfold mNext; rw [if_neg h], Slice.from_val _ _, Slice.from_val _ _, rfl⟩

theorem model_chunks16 : ∀ s : Slice M31, s.val.length = 16 →
    ∃ (it0 : Slice M31 × Nat) (c0 : Slice M31) (it1 : Slice M31 × Nat) (c1 : Slice M31)
      (it2 it3 : Slice M31 × Nat),
      mChunks s 8#usize = ok it0 ∧
      mNext it0 = ok (some c0, it1) ∧ c0.val = s.val.take 8 ∧
      mNext it1 = ok (some c1, it2) ∧ c1.val = s.val.drop 8 ∧
      mNext it2 = ok (none, it3) := by
  intro s hs
  have h8 : (8#usize).val = 8 := rfl
  have hne0 : (s, (8#usize).val).1.val ≠ [] := by
    intro h; change s.val = [] at h; rw [h] at hs; simp at hs
  obtain ⟨c0, it1, hn0, hc0, hr1, hs1⟩ := mNext_cons (s, (8#usize).val) hne0
  simp only [h8] at hc0 hr1 hs1
  have hne1 : it1.1.val ≠ [] := by
    intro h; rw [hr1] at h; have hl := congrArg List.length h
    rw [List.length_drop, hs, List.length_nil] at hl; omega
  obtain ⟨c1, it2, hn1, hc1, hr2, _⟩ := mNext_cons it1 hne1
  rw [hs1, hr1] at hc1
  rw [hs1, hr1] at hr2
  have hnil2 : it2.1.val = [] := by
    rw [hr2]; exact List.drop_eq_nil_iff.mpr (by rw [List.length_drop]; omega)
  refine ⟨(s, (8#usize).val), c0, it1, c1, it2, it2, rfl, hn0, hc0, hn1, ?_, mNext_nil it2 hnil2⟩
  rw [hc1]; apply List.take_of_length_le; rw [List.length_drop]; omega

/-- **The model of the whole bundle**: every field holds for ordinary Lean functions. -/
theorem rows3_model :
    RowsOver 64 mOptEq I2.rangeContainsModel @mAll @mAny mRange @mBranch @mMap
      (Slice M31 × Nat) mChunks mNext where
  platform := rfl
  optEqU32 := fun _ _ => rfl
  rangeIncl := fun lo hi x => by
    simp only [core.ops.range.RangeInclusive.new, bind_ok, I2.rangeContainsModel]
  iterAll := fun {T F} inst s f hf => by
    refine ⟨⟨s, 0⟩, ?_⟩
    simp only [mAll, List.drop_zero, mAllL_true inst f s.val hf, bind_ok]
  iterAny := fun {T F} inst s f hf => by
    refine ⟨⟨s, 0⟩, ?_⟩
    simp only [mAny, List.drop_zero, mAnyL_false inst f s.val hf, bind_ok]
  rangeUsize := fun _ _ => rfl
  optBranch := fun {T} _ => rfl
  arrayMap := fun {T F U} [Inhabited T] [Inhabited U] {n} inst input state f hf => by
    have hlen : (input.val.map f).length = n.val := by
      rw [List.length_map]; exact input.property
    refine ⟨Array.make n (input.val.map f) hlen, ?_, ?_⟩
    · simp only [mMap, mMapL_pure inst state f hf, bind_ok, dif_pos hlen]
    · intro i hi
      have hi' : i < input.val.length := by rw [input.property]; exact hi
      rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq, Array.make_val]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
  chunks16 := model_chunks16

#print axioms rows3_model
#print axioms StdRows3.all
#print axioms StdRows3.chunks
end PTOP.R2L.Inhab3
end
