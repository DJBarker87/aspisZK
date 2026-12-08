import R2LBridgeRow0
import R2LBridge4Wide
import R2LBridge5Domain

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Parameterized bundle of library/platform rows used across the five
guard bridges (`B_extra`, `B_early16`, `B_guard3`, `B_trace`, `B_guard4_uncond`)
and their call-site input-binding proofs.
Parameterizing over abstract functions (and the opaque `TryReserveErr` type)
allows proving consistency via a real Lean function model (`guardLibraryRows_model`)
with zero external axioms. -/
structure GuardLibraryRowsSpec
    (numBits : Nat)
    (TryReserveErr : Type)
    (vecTryReserveExact : {T : Type} → Type → alloc.vec.Vec T → Usize →
      Result ((core.result.Result Unit TryReserveErr) × (alloc.vec.Vec T)))
    (arrayMap : {T F U : Type} → {N : Usize} → core.ops.function.FnMut F T U →
      Array T N → F → Result (Array U N))
    (sliceSortU16 : Slice U16 → Result (Slice U16))
    (vecDedupU16 : alloc.vec.Vec U16 → Result (alloc.vec.Vec U16))
    (optBranch : {α : Type} → Option α →
      Result (core.ops.control_flow.ControlFlow (Option Never) α))
    (revBits : U32 → Result U32) : Prop where
  platform : numBits = 32 ∨ numBits = 64
  reserve72 : ∀ v : alloc.vec.Vec aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1,
    v.val.length = 64 → ∃ out, vecTryReserveExact alloc.alloc.Global v 72#usize = ok (.Ok (), out)
  tryReserveContents : ∀ (T A : Type) (v v' : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit TryReserveErr),
    vecTryReserveExact A v n = ok (r, v') → v'.val = v.val
  arrayMapElem : ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) (b : Array U N),
    arrayMap inst a f = ok b →
    ∀ (i : Nat) (hi : i < N.val),
      ∃ f' f'', inst.call_mut f' (a.val[i]'(by rw [a.property]; exact hi)) =
        ok (b.val[i]'(by rw [b.property]; exact hi), f'')
  sortTotal : ∀ s : Slice U16, ∃ s', sliceSortU16 s = ok s'
  sortRow : ∀ (s s' : Slice U16), sliceSortU16 s = ok s' →
    List.Perm s'.val s.val ∧ List.Pairwise (fun a b => a.val ≤ b.val) s'.val
  dedupTotal : ∀ v : alloc.vec.Vec U16, ∃ v', vecDedupU16 v = ok v'
  dedupRow : ∀ (v v' : alloc.vec.Vec U16), vecDedupU16 v = ok v' →
    v'.val = I3.dedupConsec26 v.val
  hbranch : ∀ {α : Type} (x : α),
    optBranch (some x) = ok (core.ops.control_flow.ControlFlow.Continue x)
  hRev : ∀ x : U32, ∃ y : U32, revBits x = ok y

/-- Instantiation of `GuardLibraryRowsSpec` at the actual Aeneas-emitted
Rust stdlib external declarations and platform word size. -/
abbrev GuardLibraryRows : Prop :=
  GuardLibraryRowsSpec
    System.Platform.numBits
    alloc.collections.TryReserveError
    @alloc.vec.Vec.try_reserve_exact
    @core.array.Array.map
    (core.slice.Slice.sort_unstable core.cmp.OrdU16)
    (alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16)
    @core.option.Option.Insts.CoreOpsTry_traitTry.branch
    core.num.U32.reverse_bits

/-- Contract for `alloc::vec::Vec::try_reserve_exact`: preserves elements. -/
def StdVecTryReserveExactContents : Prop :=
  ∀ (T A : Type) (v v' : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError),
    alloc.vec.Vec.try_reserve_exact A v n = ok (r, v') → v'.val = v.val

/-- Contract for `core::array::[T; N]::map`: each output element is produced by `f`. -/
def StdArrayMapElementwise : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) (b : Array U N),
    core.array.Array.map inst a f = ok b →
    ∀ (i : Nat) (hi : i < N.val),
      ∃ f' f'', inst.call_mut f' (a.val[i]'(by rw [a.property]; exact hi)) =
        ok (b.val[i]'(by rw [b.property]; exact hi), f'')

/-! ### Exact projections to the named library rows -/

theorem GuardLibraryRows.toPlatform (R : GuardLibraryRows) : I1.PlatformWord64 := R.platform
theorem GuardLibraryRows.toReserve72 (R : GuardLibraryRows) : I2.StdVecTryReserveExactRows72Success := R.reserve72
theorem GuardLibraryRows.toTryReserveContents (R : GuardLibraryRows) : StdVecTryReserveExactContents :=
  R.tryReserveContents
theorem GuardLibraryRows.toArrayMap (R : GuardLibraryRows) : StdArrayMapElementwise :=
  R.arrayMapElem
theorem GuardLibraryRows.toSortTotal (R : GuardLibraryRows) : StdSortUnstableU16Total := R.sortTotal
theorem GuardLibraryRows.toSortRow (R : GuardLibraryRows) : I3.StdSortUnstableU16Adopted16Nov := R.sortRow
theorem GuardLibraryRows.toDedupTotal (R : GuardLibraryRows) : StdVecDedupU16Total := R.dedupTotal
theorem GuardLibraryRows.toDedupRow (R : GuardLibraryRows) : I3.StdVecDedupU16Adopted16Nov := R.dedupRow
theorem GuardLibraryRows.toOptBranch (R : GuardLibraryRows) : OptionTryBranchSome := R.hbranch
theorem GuardLibraryRows.toRevBits (R : GuardLibraryRows) : ReverseBitsTotal := R.hRev

/-! ### Real Lean function model for `GuardLibraryRowsSpec` -/

/-- Insertion into a `List U16` ordered by `.val`. -/
def insertU16 (x : U16) : List U16 → List U16
  | [] => [x]
  | y :: ys => if x.val ≤ y.val then x :: y :: ys else y :: insertU16 x ys

/-- Insertion sort on `List U16`. -/
def insSortU16 : List U16 → List U16
  | [] => []
  | x :: xs => insertU16 x (insSortU16 xs)

theorem insertU16_length (x : U16) (l : List U16) :
    (insertU16 x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertU16]
    split <;> simp [ih]

theorem insSortU16_length (l : List U16) : (insSortU16 l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insSortU16, insertU16_length, ih, List.length_cons]

theorem insertU16_perm (x : U16) (l : List U16) :
    List.Perm (insertU16 x l) (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertU16]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem insSortU16_perm (l : List U16) : List.Perm (insSortU16 l) l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    exact (insertU16_perm x (insSortU16 xs)).trans (List.Perm.cons x ih)

theorem insertU16_mem (x z : U16) (l : List U16) :
    z ∈ insertU16 x l ↔ z = x ∨ z ∈ l := by
  simpa [List.mem_cons] using (insertU16_perm x l).mem_iff (a := z)

theorem insertU16_sorted (x : U16) (l : List U16)
    (hl : List.Pairwise (fun a b => a.val ≤ b.val) l) :
    List.Pairwise (fun a b => a.val ≤ b.val) (insertU16 x l) := by
  induction l with
  | nil => simp [insertU16]
  | cons y ys ih =>
    simp only [insertU16]
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    split
    · rename_i hxy
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact Nat.le_trans hxy (hy z hz'), hl⟩
    · rename_i hxy
      have hyx : y.val ≤ x.val := Nat.le_of_not_ge hxy
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases (insertU16_mem x z ys).mp hz with rfl | hz'
        · exact hyx
        · exact hy z hz', ih hys⟩

theorem insSortU16_sorted (l : List U16) :
    List.Pairwise (fun a b => a.val ≤ b.val) (insSortU16 l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertU16_sorted x (insSortU16 xs) ih

/-- Model for `core::slice::[u16]::sort_unstable`. -/
def sliceSortU16Model (s : Slice U16) : Result (Slice U16) :=
  ok (Slice.from (insSortU16 s.val) (by simpa [insSortU16_length] using Slice.length_ineq s))

theorem dedupFrom26_length_le (a : U16) (l : List U16) :
    (I3.dedupFrom26 a l).length ≤ l.length + 1 := by
  induction l generalizing a with
  | nil => simp [I3.dedupFrom26]
  | cons b ys ih =>
    simp only [I3.dedupFrom26]
    split
    · exact Nat.le_trans (ih a) (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih b)

theorem dedupConsec26_length_le (l : List U16) :
    (I3.dedupConsec26 l).length ≤ l.length := by
  cases l with
  | nil => simp [I3.dedupConsec26]
  | cons a ys =>
    simpa [I3.dedupConsec26, List.length_cons] using dedupFrom26_length_le a ys

/-- Model for `alloc::vec::Vec<u16>::dedup`. -/
def vecDedupU16Model (v : alloc.vec.Vec U16) : Result (alloc.vec.Vec U16) :=
  ok (alloc.vec.Vec.from (I3.dedupConsec26 v.val)
    (Nat.le_trans (dedupConsec26_length_le v.val)
      (by simpa [alloc.vec.Vec.deref] using Slice.length_ineq (alloc.vec.Vec.deref v))))

/-- Model for `<Option<T> as core::ops::Try>::branch`. -/
def optBranchModel {α : Type} :
    Option α → Result (core.ops.control_flow.ControlFlow (Option Never) α)
  | some x => ok (core.ops.control_flow.ControlFlow.Continue x)
  | none => ok (core.ops.control_flow.ControlFlow.Break none)

/-- 32-bit reversal on `Nat` (exact bit-order reversal of low 32 bits). -/
def revBits32Nat (n : Nat) : Nat :=
  (List.range 32).foldl (fun acc i => acc * 2 + ((n >>> i) &&& 1)) 0

theorem revBits32Nat_lt (n : Nat) : revBits32Nat n < 2 ^ 32 := by
  have h : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a i => a * 2 + ((n >>> i) &&& 1)) acc) < (acc + 1) * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
      have hbit : ((n >>> i) &&& 1) ≤ 1 := Nat.and_le_right
      have h1 := ih (acc * 2 + ((n >>> i) &&& 1))
      have h2 : (acc * 2 + ((n >>> i) &&& 1) + 1) * 2 ^ is.length ≤
          (acc + 1) * (2 ^ is.length * 2) := by
        have : acc * 2 + ((n >>> i) &&& 1) + 1 ≤ (acc + 1) * 2 := by omega
        calc (acc * 2 + ((n >>> i) &&& 1) + 1) * 2 ^ is.length
            ≤ ((acc + 1) * 2) * 2 ^ is.length := Nat.mul_le_mul_right _ this
          _ = (acc + 1) * (2 ^ is.length * 2) := by ring
      exact Nat.lt_of_lt_of_le h1 h2
  have := h (List.range 32) 0
  simpa [revBits32Nat, List.length_range] using this

/-- Model for `core::num::u32::reverse_bits`. -/
def revBitsModel (x : U32) : Result U32 :=
  ok (UScalar.ofNatCore (revBits32Nat x.val) (revBits32Nat_lt x.val))

/-- Model for `alloc::vec::Vec::try_reserve_exact`. -/
def vecTryReserveExactModel {T : Type} (_ : Type) (v : alloc.vec.Vec T) (_ : Usize) :
    Result ((core.result.Result Unit Unit) × (alloc.vec.Vec T)) :=
  ok (.Ok (), v)

/-- Sequential `FnMut` map over a list, preserving length. -/
def mapListFnMut {T F U : Type} (inst : core.ops.function.FnMut F T U) :
    (l : List T) → F → Result { r : List U // r.length = l.length }
  | [], _ => ok ⟨[], rfl⟩
  | x :: xs, f =>
    (inst.call_mut f x) >>= fun p =>
      (mapListFnMut inst xs p.2) >>= fun r1 =>
        ok ⟨p.1 :: r1.val, by simp [r1.property]⟩

theorem mapListFnMut_getElem {T F U : Type} (inst : core.ops.function.FnMut F T U) :
    ∀ (l : List T) (f : F) (r : { r : List U // r.length = l.length }),
      mapListFnMut inst l f = ok r →
      ∀ (i : Nat) (hi : i < l.length),
        ∃ f' f'', inst.call_mut f' l[i] = ok (r.val[i]'(by rw [r.property]; exact hi), f'')
  | [], _, _, _, _, hi => by cases hi
  | x :: xs, f, r, h, i, hi => by
    unfold mapListFnMut at h
    obtain ⟨p, hp, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
    have hr : (⟨p.1 :: r1.val, by simp [r1.property]⟩ : { r : List U // r.length = (x :: xs).length }) = r :=
      Result.ok_injective h
    subst hr
    cases i with
    | zero => exact ⟨f, p.2, hp⟩
    | succ i' =>
      exact mapListFnMut_getElem inst xs p.2 r1 hr1 i' (Nat.lt_of_succ_lt_succ hi)

/-- Model for `core::array::[T; N]::map`. -/
def arrayMapModel {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) : Result (Array U N) :=
  (mapListFnMut inst a.val f) >>= fun r =>
    ok (Array.from r.val (r.property.trans a.property))

/-- Compiled consistency model: all eleven rows in `GuardLibraryRowsSpec` hold
simultaneously for real Lean functions with zero external axioms. -/
theorem guardLibraryRows_model :
    GuardLibraryRowsSpec
      64
      Unit
      @vecTryReserveExactModel
      @arrayMapModel
      sliceSortU16Model
      vecDedupU16Model
      @optBranchModel
      revBitsModel where
  platform := Or.inr rfl
  reserve72 := fun v _ => ⟨v, rfl⟩
  tryReserveContents := fun _ _ _ _ _ _ h => by
    have := Prod.mk.inj (Result.ok_injective h)
    rw [this.2]
  arrayMapElem := fun inst a f b h i hi => by
    unfold arrayMapModel at h
    obtain ⟨r, hmap, h⟩ := I1.bind_returns _ _ _ h
    have hb : Array.from r.val (r.property.trans a.property) = b := Result.ok_injective h
    subst hb
    simpa only [Array.from_val] using
      mapListFnMut_getElem inst a.val f r hmap i (by rw [a.property]; exact hi)
  sortTotal := fun s => ⟨_, rfl⟩
  sortRow := fun s s' h => by
    cases Result.ok_injective h
    simpa only [Slice.from_val] using And.intro (insSortU16_perm s.val) (insSortU16_sorted s.val)
  dedupTotal := fun v => ⟨_, rfl⟩
  dedupRow := fun v v' h => by
    cases Result.ok_injective h
    simp only [alloc.vec.Vec.from_val]
  hbranch := fun _ => rfl
  hRev := fun x => ⟨UScalar.ofNatCore (revBits32Nat x.val) (revBits32Nat_lt x.val), rfl⟩

#print axioms guardLibraryRows_model

end PTOP.R2L.C
end
