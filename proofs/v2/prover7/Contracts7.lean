import CircleOrderAndSimd

namespace V2.Prover7
open Aeneas Aeneas.Std AspisV2Prover
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open alloc.vec
noncomputable section

abbrev Four := Array U64 4#usize
abbrev BaseColumn := Array U32 1024#usize
abbrev R := core.result.Result

/-- The argument types are the specialisations in the attempt. S and Z are
the representations of the nonce store and Zeroizing<[u8; 32]>. -/
structure Library (S Z E : Type) where
  sha : Slice U8 → Result Block
  lt : Four → Four → Result Bool
  contains : core.ops.range.Range Usize → Usize → Result Bool
  empty : Result S
  insert : S → Block × Block → Result (Bool × S)
  wrap : Block → Result Z
  deref : Z → Result Block
  asRef : Z → Result (Slice U8)
  wipe : Z → Result Z
  box : Vec BaseColumn → Result (Slice BaseColumn)
  convert : Slice BaseColumn → Result (R (Array BaseColumn 27#usize) (Slice BaseColumn))
  reserve : {T : Type} → Vec T → Usize → Result (R Unit E × Vec T)
  truncate : {T : Type} → Vec T → Usize → Result (Vec T)
  clear : {T : Type} → Vec T → Result (Vec T)
  isErr : {T D : Type} → R T D → Result Bool
  sort : Slice U32 → Result (Slice U32)
  dedup : Vec U32 → Result (Vec U32)
  rev32 : U32 → Result U32
  rev8 : U8 → Result U8

variable {S Z E : Type} (l : Library S Z E)

/-- crates/aspis-r1-cost-probe/src/speed_kernels.rs:1103-1106 -/
structure FastSHA : Prop where
  sha_eq : ∀ s, l.sha s = .ok (sha256Real (bytes s.val))

/-- core/src/array/mod.rs:416 -/
structure ArrayLess : Prop where
  less_eq : ∀ a b, l.lt a b = .ok (lex4U64 a b)

/-- core/src/ops/range.rs:127-130 -/
structure Contains : Prop where
  contains_eq : ∀ r x, l.contains r x = .ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val))

/-- alloc/src/collections/btree/set.rs:900-902,1642 -/
structure FreshInsert : Prop where
  fresh_eq : ∃ s, l.empty = .ok s ∧ ∀ a b, ∃ t, l.insert s (a,b) = .ok (true,t)

/-- zeroize 1.8.1 src/lib.rs:630,686,706, and the Deref implementation. -/
structure Zeroizing : Prop where
  wrapper_eq : ∃ f : Block → Z, (∀ x, l.wrap x = .ok (f x)) ∧ (∀ x, l.deref (f x) = .ok x) ∧
    (∀ x, l.asRef (f x) = .ok (Array.to_slice x)) ∧ (∀ x, ∃ y, l.wipe (f x) = .ok y)

/-- alloc/src/vec/mod.rs:1731 and alloc/src/boxed/convert.rs:272 -/
structure Box27 : Prop where
  box_eq : ∀ (v : Vec BaseColumn), v.val.length = 27 → ∃ s a, l.box v = .ok s ∧ l.convert s = .ok (.Ok a) ∧ a.val = v.val

/-- alloc/src/vec/mod.rs:1578. This specifies successful reservations within the
V2-PIN-5 prover byte budget (`(v.len() + n) * size_of::<T>() ≤ 2^18`, `262,144` bytes). -/
structure Reserve : Prop where
  reserve_eq : ∀ {T : Type} {sz : ℕ} (v : Vec T) (n : Usize),
    ReserveElemSize T sz →
    (v.val.length + n.val) * sz ≤ reserveByteBound →
    l.reserve v n = .ok (.Ok (), v)

/-- alloc/src/vec/mod.rs:1816 -/
structure Truncate : Prop where
  truncate_eq : ∀ {T} (v : Vec T) (n : Usize), ∃ w, l.truncate v n = .ok w ∧ w.val = v.val.take n.val

/-- alloc/src/vec/mod.rs:3103 -/
structure Clear : Prop where
  clear_eq : ∀ {T} (v : Vec T), l.clear v = .ok (Vec.new T)

/-- core/src/result.rs:647 -/
structure IsErr : Prop where
  isErr_eq : ∀ {T D} (r : R T D), l.isErr r = .ok (match r with | .Err _ => true | .Ok _ => false)

/-- core/src/slice/mod.rs:3150-3152 -/
structure Sort32 : Prop where
  sort_eq : ∀ s, ∃ t, l.sort s = .ok t ∧ t.val.Perm s.val ∧ t.val.Pairwise (fun a b => a.val ≤ b.val)

/-- alloc/src/vec/mod.rs:3802 -/
structure Dedup32 : Prop where
  dedup_eq : ∀ v, ∃ w, l.dedup v = .ok w ∧ w.val = listDedup v.val

/-- core/src/num/uint_macros.rs:829, u32 invocation in num/mod.rs:1292 -/
structure Reverse32 : Prop where
  rev32_eq : ∀ x, l.rev32 x = .ok (UScalar.ofNatCore (bitRev32 x.val) (bitRev32_lt x.val))

/-- core/src/num/uint_macros.rs:829, u8 invocation in num/mod.rs:587 -/
structure Reverse8 : Prop where
  rev8_eq : ∀ x, l.rev8 x = .ok (UScalar.ofNatCore (bitRev8 x.val) (bitRev8_lt x.val))

structure Contracts : Prop extends FastSHA l, ArrayLess l, Contains l, FreshInsert l, Zeroizing l,
    Box27 l, Reserve l, Truncate l, Clear l, IsErr l, Sort32 l, Dedup32 l, Reverse32 l, Reverse8 l

private theorem shorter (xs : List U32) : (listDedup xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons b ys =>
      rw [listDedup]
      split <;> simp only [List.length_cons] at * <;> omega

private def le32b (x y : U32) := decide (x.val ≤ y.val)

def reference : Library (List (Block × Block)) Block Unit where
  sha s := .ok (sha256Real (bytes s.val))
  lt a b := .ok (lex4U64 a b)
  contains r x := .ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val))
  empty := .ok []
  insert s p := .ok (if p ∈ s then (false,s) else (true,p::s))
  wrap x := .ok x
  deref x := .ok x
  asRef x := .ok (Array.to_slice x)
  wipe _ := .ok (Array.repeat 32#usize 0#u8)
  box v := .ok v.slice
  convert s := if h : s.val.length = (27#usize).val then .ok (.Ok (Array.from s.val h)) else .ok (.Err s)
  reserve v _ := .ok (.Ok (),v)
  truncate v n := .ok (Vec.from (v.val.take n.val) (by rw [List.length_take]; exact (min_le_right _ _).trans v.property))
  clear _ := .ok (Vec.new _)
  isErr r := .ok (match r with | .Err _ => true | .Ok _ => false)
  sort s := .ok (Slice.from (s.val.mergeSort le32b)
    ((List.mergeSort_perm _ _).length_eq.le.trans s.property))
  dedup v := .ok (Vec.from (listDedup v.val) ((shorter _).trans v.property))
  rev32 x := .ok (UScalar.ofNatCore (bitRev32 x.val) (bitRev32_lt x.val))
  rev8 x := .ok (UScalar.ofNatCore (bitRev8 x.val) (bitRev8_lt x.val))

theorem reference_ok : Contracts reference := by
  refine ⟨⟨fun _ => rfl⟩, ⟨fun _ _ => rfl⟩, ⟨fun _ _ => rfl⟩,
    ⟨[],rfl,fun a b => ⟨[(a,b)],by simp [reference]⟩⟩,
    ⟨id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => ⟨_,rfl⟩⟩, ⟨?_⟩,
    ⟨fun _ _ _ _ => rfl⟩, ⟨?_⟩, ⟨fun _ => rfl⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩,
    ⟨fun _ => rfl⟩, ⟨fun _ => rfl⟩⟩
  · intro v hv
    have h : v.slice.val.length = (27#usize).val := hv
    exact ⟨v.slice, Array.from _ h, rfl, by simp only [reference, dite_eq_left h], Array.from_val _ h⟩
  · intro T v n
    exact ⟨_, rfl, Vec.from_val _ _⟩
  · intro T D r
    cases r <;> rfl
  · intro s
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [Slice.from_val]
      exact List.mergeSort_perm _ _
    · rw [Slice.from_val]
      have h := List.pairwise_mergeSort (le := le32b)
        (by simp only [le32b, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [le32b, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) s.val
      simpa only [le32b, decide_eq_true_eq] using h
  · intro v
    exact ⟨_, rfl, Vec.from_val _ _⟩

/-- Operations at the specialisations of the pinned external declarations. -/
def pinned : Library (alloc.collections.btree.set.BTreeSet (Block × Block) alloc.alloc.Global)
    (zeroize.Zeroizing Block) alloc.collections.TryReserveError where
  sha := speed_kernels.sha256_fast.sha256
  lt := Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdU64
  contains := core.ops.range.Range.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
    core.cmp.PartialOrdUsize
  empty := alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default _
  insert := alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
    (Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)
      (Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8))
  wrap := zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  deref := zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  asRef := zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
    (Array.Insts.CoreConvertAsRefSlice U8 32#usize) (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  wipe := zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
  box := alloc.vec.Vec.into_boxed_slice alloc.alloc.Global
  convert := BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 27#usize
  reserve := fun v n => alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n
  truncate := fun v n => alloc.vec.Vec.truncate alloc.alloc.Global v n
  clear := fun v => alloc.vec.Vec.clear alloc.alloc.Global v
  isErr := fun r => core.result.Result.is_err r
  sort := core.slice.Slice.sort_unstable core.cmp.OrdU32
  dedup := alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32
  rev32 := core.num.U32.reverse_bits
  rev8 := core.num.U8.reverse_bits

theorem pinned_iff : Contracts pinned ↔
    FastOracle sha256Real ∧ ArrayLtU64Spec ∧ RangeContainsUsizeSpec ∧ FreshBTreeSetInsertSpec ∧
    ZeroizingSpec ∧ BoxArray27InitSpec ∧ TryReserveExactSpec ∧ VecTruncateSpec ∧ VecClearSpec ∧
    (∀ {T E : Type} (r : R T E), core.result.Result.is_err r =
      Result.ok (match r with | .Err _ => true | .Ok _ => false)) ∧
    SliceSortUnstableU32Spec ∧ VecDedupU32Spec ∧ U32ReverseBitsExactSpec ∧ U8ReverseBitsExactSpec := by
  constructor
  · intro h
    exact ⟨h.sha_eq,h.less_eq,h.contains_eq,h.fresh_eq,h.wrapper_eq,h.box_eq,h.reserve_eq,
      h.truncate_eq,h.clear_eq,h.isErr_eq,h.sort_eq,h.dedup_eq,h.rev32_eq,h.rev8_eq⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,m,n,o⟩
    exact ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩,⟨f⟩,⟨g⟩,⟨h⟩,⟨i⟩,⟨j⟩,⟨k⟩,⟨m⟩,⟨n⟩,⟨o⟩⟩

#print axioms reference_ok
#print axioms pinned_iff
end
end V2.Prover7
