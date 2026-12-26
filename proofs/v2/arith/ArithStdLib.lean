import Contracts11

noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover alloc.vec
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover7 V2.Prover8 V2.Prover10 V2.Prover11
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ## Proofs of all 13 value-only `RustStdLib` contracts

Using the faithful value-only definitions supplied in `AspisV2/FunsExternal.lean`,
`AspisV2Prover/TypesExternal.lean`, and `AspisV2Prover/FunsExternal.lean` via
`docs/v2-128/arith/externals_arith.py`, every one of the 13 value-only contracts
(`ArrayLess`, `Contains`, `Zeroizing`, `Truncate`, `Clear`, `IsErr`, `Sort32`,
`Dedup32`, `Reverse32`, `Reverse8`, `IteratorAnySpec`, `SliceSortUnstableU16Spec`,
`VecDedupSpec`) is proved unconditionally with zero external axioms.

Only the three heap-allocation contracts (`FreshInsert`, `Box27`, and the
262,144-byte `ReserveElemSize`-restricted `Reserve`) remain as explicit premises
inside `HonestDeviceAllocations` (owner 19 Dec 2026 rule). -/

private theorem reverseBitsBv_getLsbD {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) :
    (_root_.reverseBitsBv x).getLsbD i = x.getLsbD (w - 1 - i) := by
  unfold _root_.reverseBitsBv
  simp [hi]

private theorem reverseBitsBv_toNat_eq_rev :
    ∀ {w : Nat} (x : BitVec w),
      (_root_.reverseBitsBv x).toNat = V2.ZK3.Honest.Trial.Domain.rev w x.toNat
  | 0, x => by
    simp only [V2.ZK3.Honest.Trial.Domain.rev]
    have hlt := (_root_.reverseBitsBv x).isLt
    omega
  | w + 1, x => by
    rw [V2.ZK3.Honest.Trial.Domain.rev]
    have hsplit : ∀ (y : BitVec (w + 1)),
        y.toNat = (if y.getLsbD w then 1 else 0) * 2 ^ w + (y.setWidth w).toNat := by
      intro y
      have hdiv : y.toNat / 2 ^ w = if y.getLsbD w then 1 else 0 := by
        have hbit : y.getLsbD w = Nat.testBit y.toNat w := rfl
        rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt2 : y.toNat < 2 ^ w * 2 := by
          have h := y.isLt
          rw [Nat.pow_succ] at h
          exact h
        have hq : y.toNat / 2 ^ w < 2 := Nat.div_lt_of_lt_mul hlt2
        cases hq_val : y.toNat / 2 ^ w with
        | zero => simp
        | succ k =>
          have hk : k = 0 := by omega
          subst hk
          simp
      have hmod : (y.setWidth w).toNat = y.toNat % 2 ^ w := BitVec.toNat_setWidth w y
      have hdm := (Nat.div_add_mod y.toNat (2 ^ w)).symm
      rw [hdiv, mul_comm] at hdm
      rw [hmod]
      exact hdm
    rw [hsplit (_root_.reverseBitsBv x)]
    have hmsb : (_root_.reverseBitsBv x).getLsbD w = (x.toNat % 2 == 1) := by
      rw [reverseBitsBv_getLsbD x w (by omega)]
      have h0 : w + 1 - 1 - w = 0 := by omega
      rw [h0]
      change Nat.testBit x.toNat 0 = (x.toNat % 2 == 1)
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]
    have hfirst : (if (_root_.reverseBitsBv x).getLsbD w then 1 else 0) = x.toNat % 2 := by
      rw [hmsb]
      rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]
    rw [hfirst]
    let x' : BitVec w := (x >>> 1).setWidth w
    have htrunc : (_root_.reverseBitsBv x).setWidth w = _root_.reverseBitsBv x' := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
          reverseBitsBv_getLsbD x i (by omega),
          reverseBitsBv_getLsbD x' i hi]
      have hsub1 : w + 1 - 1 - i = (w - 1 - i) + 1 := by omega
      have hsub2 : w - 1 - i < w := by omega
      rw [hsub1]
      simp only [x', BitVec.getLsbD_setWidth, decide_eq_true hsub2, Bool.true_and,
        BitVec.getLsbD_ushiftRight]
      simp [Nat.add_comm]
    have hx' : x'.toNat = x.toNat / 2 := by
      change ((x >>> 1).setWidth w).toNat = x.toNat / 2
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hlt2 : x.toNat < 2 ^ w * 2 := by
        have h := x.isLt
        rw [Nat.pow_succ] at h
        exact h
      have hlt : x.toNat / 2 < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2)
      exact Nat.mod_eq_of_lt hlt
    rw [htrunc, reverseBitsBv_toNat_eq_rev x', hx']

theorem reverse8_proved : ∀ x : U8,
    core.num.U8.reverse_bits x = Result.ok (UScalar.ofNatCore (ty := .U8) (bitRev8 x.val) (bitRev8_lt x.val)) := by
  intro x
  unfold core.num.U8.reverse_bits UScalar.ofNatCore bitRev8
  apply congrArg Result.ok
  apply congrArg (UScalar.mk (ty := .U8))
  apply BitVec.eq_of_toNat_eq
  rw [reverseBitsBv_toNat_eq_rev x.bv]
  rfl

theorem reverse32_proved : ∀ x : U32,
    core.num.U32.reverse_bits x = Result.ok (UScalar.ofNatCore (ty := .U32) (bitRev32 x.val) (bitRev32_lt x.val)) := by
  intro x
  unfold core.num.U32.reverse_bits UScalar.ofNatCore bitRev32
  apply congrArg Result.ok
  apply congrArg (UScalar.mk (ty := .U32))
  apply BitVec.eq_of_toNat_eq
  rw [reverseBitsBv_toNat_eq_rev x.bv]
  rfl

theorem isErr_proved : ∀ {T D : Type} (r : core.result.Result T D),
    core.result.Result.is_err r = Result.ok (match r with | .Err _ => true | .Ok _ => false) := by
  intro T D r
  cases r <;> rfl

theorem iteratorAny_proved :
    V2.Prover8.IteratorAnySpec (@core.iter.traits.iterator.Iterator.any.default) :=
  ⟨fun _ _ _ _ => rfl⟩

theorem clear_proved : ∀ {T : Type} (v : Vec T),
    alloc.vec.Vec.clear alloc.alloc.Global v = Result.ok (Vec.new T) :=
  fun _ => rfl

theorem truncate_proved : ∀ {T : Type} (v : Vec T) (n : Usize),
    ∃ w, alloc.vec.Vec.truncate alloc.alloc.Global v n = Result.ok w ∧ w.val = v.val.take n.val :=
  fun _ _ => ⟨_, rfl, Vec.from_val _ _⟩

theorem contains_proved : ∀ (r : core.ops.range.Range Usize) (x : Usize),
    core.ops.range.Range.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize r x = Result.ok (decide (r.start.val ≤ x.val ∧ x.val < r.«end».val)) := by
  intro r x
  unfold core.ops.range.Range.contains
  change (Std.bind (Result.ok (decide (r.start.val ≤ x.val))) fun b =>
    if b then Result.ok (decide (x.val < r.«end».val)) else Result.ok false) = _
  rw [bind_ok]
  by_cases h1 : r.start.val ≤ x.val
  · by_cases h2 : x.val < r.«end».val <;> simp [h1, h2]
  · simp [h1]

private theorem arrayLexLt_u64_step (a b : U64) (xs ys : List U64) (p : Prop) [Decidable p]
    (hrest : _root_.arrayLexLt core.cmp.PartialOrdU64 xs ys = Result.ok (decide p)) :
    _root_.arrayLexLt core.cmp.PartialOrdU64 (a :: xs) (b :: ys) =
      Result.ok (decide (a.val < b.val ∨ (a.val = b.val ∧ p))) := by
  unfold _root_.arrayLexLt
  change (Std.bind (Result.ok (some (compare a.val b.val))) fun o =>
    match o with
    | some .lt => Result.ok true
    | some .eq => _root_.arrayLexLt core.cmp.PartialOrdU64 xs ys
    | some .gt => Result.ok false
    | none => Result.ok false) = _
  rw [bind_ok]
  rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
  · have hc : compare a.val b.val = .lt := by simp [compare, compareOfLessAndEq, hlt]
    rw [hc]; simp [hlt]
  · have hc : compare a.val b.val = .eq := by
      simp [compare, compareOfLessAndEq, heq]
    rw [hc, hrest]; simp [heq]
  · have hc : compare a.val b.val = .gt := by
      have hnl : ¬ a.val < b.val := by omega
      have hne : a.val ≠ b.val := by omega
      simp [compare, compareOfLessAndEq, hnl, hne]
    have hnl : ¬ a.val < b.val := by omega
    have hne : a.val ≠ b.val := by omega
    rw [hc]; simp [hnl, hne]

theorem arrayLess_proved : ∀ (a b : Four),
    Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdU64 a b = Result.ok (lex4U64 a b) := by
  intro a b
  have hla : a.val.length = 4 := a.property
  have hlb : b.val.length = 4 := b.property
  rcases ha : a.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp [ha] at hla
  rcases hb : b.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp [hb] at hlb
  unfold Array.Insts.CoreCmpPartialOrdArray.lt lex4U64
  rw [ha, hb]
  have hnil : _root_.arrayLexLt core.cmp.PartialOrdU64 [] [] = Result.ok (decide False) := rfl
  have h3 := arrayLexLt_u64_step a3 b3 [] [] False hnil
  have h3' : _root_.arrayLexLt core.cmp.PartialOrdU64 [a3] [b3] = Result.ok (decide (a3.val < b3.val)) := by
    simpa using h3
  have h2 := arrayLexLt_u64_step a2 b2 [a3] [b3] (a3.val < b3.val) h3'
  have h1 := arrayLexLt_u64_step a1 b1 [a2, a3] [b2, b3] (a2.val < b2.val ∨ a2.val = b2.val ∧ a3.val < b3.val) h2
  have h0 := arrayLexLt_u64_step a0 b0 [a1, a2, a3] [b1, b2, b3]
    (a1.val < b1.val ∨ a1.val = b1.val ∧ (a2.val < b2.val ∨ a2.val = b2.val ∧ a3.val < b3.val)) h1
  simpa using h0

private theorem leOfRustOrd_u32 (x y : U32) :
    _root_.leOfRustOrd core.cmp.OrdU32 x y = decide (x.val ≤ y.val) := by
  unfold _root_.leOfRustOrd
  have hcmp : core.cmp.OrdU32.cmp x y = Result.ok (compare x.val y.val) := rfl
  rw [hcmp]
  have hne : (Result.ok (compare x.val y.val) ≠ Result.ok Ordering.gt) ↔ x.val ≤ y.val := by
    constructor
    · intro h
      by_contra hlt
      have h1 : ¬ x.val < y.val := by omega
      have h2 : x.val ≠ y.val := by omega
      have hc : compare x.val y.val = .gt := by simp [compare, compareOfLessAndEq, h1, h2]
      exact h (congrArg Result.ok hc)
    · intro hle heq
      have hc : compare x.val y.val = .gt := Result.ok_injective heq
      rcases Nat.lt_or_eq_of_le hle with hlt | hq
      · simp [compare, compareOfLessAndEq, hlt] at hc
      · simp [compare, compareOfLessAndEq, hq] at hc
  by_cases h : x.val ≤ y.val
  · simp [hne, h]
  · simp [hne, h]

private theorem leOfRustOrd_u16 (x y : U16) :
    _root_.leOfRustOrd core.cmp.OrdU16 x y = decide (x.val ≤ y.val) := by
  unfold _root_.leOfRustOrd
  have hcmp : core.cmp.OrdU16.cmp x y = Result.ok (compare x.val y.val) := rfl
  rw [hcmp]
  have hne : (Result.ok (compare x.val y.val) ≠ Result.ok Ordering.gt) ↔ x.val ≤ y.val := by
    constructor
    · intro h
      by_contra hlt
      have h1 : ¬ x.val < y.val := by omega
      have h2 : x.val ≠ y.val := by omega
      have hc : compare x.val y.val = .gt := by simp [compare, compareOfLessAndEq, h1, h2]
      exact h (congrArg Result.ok hc)
    · intro hle heq
      have hc : compare x.val y.val = .gt := Result.ok_injective heq
      rcases Nat.lt_or_eq_of_le hle with hlt | hq
      · simp [compare, compareOfLessAndEq, hlt] at hc
      · simp [compare, compareOfLessAndEq, hq] at hc
  by_cases h : x.val ≤ y.val
  · simp [hne, h]
  · simp [hne, h]

theorem sort32_proved : ∀ s : Slice U32,
    ∃ t : Slice U32,
      core.slice.Slice.sort_unstable core.cmp.OrdU32 s = Result.ok t ∧
      t.val.Perm s.val ∧ t.val.Pairwise (fun a b => a.val ≤ b.val) := by
  intro s
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [Slice.from_val]
    exact List.mergeSort_perm _ _
  · rw [Slice.from_val]
    have hle : _root_.leOfRustOrd core.cmp.OrdU32 = fun a b => decide (a.val ≤ b.val) := by
      funext a b; exact leOfRustOrd_u32 a b
    rw [hle]
    have h := List.pairwise_mergeSort (le := fun a b : U32 => decide (a.val ≤ b.val))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) s.val
    simpa only [decide_eq_true_eq] using h

theorem sliceSortUnstableU16_proved :
    V2.Prover11.SliceSortUnstableU16Spec (@core.slice.Slice.sort_unstable) := by
  refine ⟨fun s => ?_⟩
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [Slice.from_val]
    exact List.mergeSort_perm _ _
  · rw [Slice.from_val]
    have hle : _root_.leOfRustOrd core.cmp.OrdU16 = fun a b => decide (a.val ≤ b.val) := by
      funext a b; exact leOfRustOrd_u16 a b
    rw [hle]
    have h := List.pairwise_mergeSort (le := fun a b : U16 => decide (a.val ≤ b.val))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) s.val
    simpa only [decide_eq_true_eq] using h

private theorem listDedupBy_eq_listDedup {T : Type} [DecidableEq T]
    (eq : T → T → Result Bool) (heq : ∀ a b, eq a b = Result.ok (decide (a = b)))
    (xs : List T) :
    ∃ hlen, _root_.listDedupBy eq xs = Result.ok ⟨listDedup xs, hlen⟩ := by
  induction xs with
  | nil => exact ⟨Nat.le_refl 0, rfl⟩
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨Nat.le_refl 1, rfl⟩
    | cons b tl =>
      obtain ⟨hlen, hrec⟩ := ih
      by_cases hab : a = b
      · refine ⟨by simp [listDedup, hab]; exact Nat.le_trans hlen (Nat.le_succ _), ?_⟩
        unfold _root_.listDedupBy
        rw [heq a b, bind_ok, hrec, bind_ok]
        simp [listDedup, hab]
      · refine ⟨by simp [listDedup, hab]; exact hlen, ?_⟩
        unfold _root_.listDedupBy
        rw [heq a b, bind_ok, hrec, bind_ok]
        simp [listDedup, hab]

theorem dedup32_proved : ∀ v : Vec U32,
    ∃ w : Vec U32,
      alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32 v = Result.ok w ∧
      w.val = listDedup v.val := by
  intro v
  obtain ⟨hlen, hd⟩ := listDedupBy_eq_listDedup core.cmp.PartialEqU32.eq (fun _ _ => rfl) v.val
  refine ⟨Vec.from (listDedup v.val) (Nat.le_trans hlen v.property), ?_, Vec.from_val _ _⟩
  unfold alloc.vec.Vec.dedup
  dsimp only
  rw [hd, bind_ok]

theorem vecDedup16_proved :
    V2.Prover11.VecDedupSpec (@alloc.vec.Vec.dedup) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨hlen, hd⟩ := listDedupBy_eq_listDedup core.cmp.PartialEqU16.eq (fun _ _ => rfl) v.val
  refine ⟨Vec.from (listDedup v.val) (Nat.le_trans hlen v.property), ?_, Vec.from_val _ _⟩
  unfold dedup16 alloc.vec.Vec.dedup
  dsimp only
  rw [hd, bind_ok]

private theorem mapMWithLen_const {T : Type} (f : T → Result T) (c : T)
    (hf : ∀ x, f x = Result.ok c) (xs : List T) :
    ∃ hlen, _root_.mapMWithLen f xs = Result.ok ⟨List.replicate xs.length c, hlen⟩ := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨hlen, hrec⟩ := ih
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    unfold _root_.mapMWithLen
    rw [hf x, bind_ok, hrec, bind_ok]
    rfl

theorem zeroizing_proved :
    ∃ f : Block → zeroize.Zeroizing Block,
      (∀ x, zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x = Result.ok (f x)) ∧
      (∀ x, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (f x) = Result.ok x) ∧
      (∀ x, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
          (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
          (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (f x) =
          Result.ok (Array.to_slice x)) ∧
      (∀ x, ∃ y, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) (f x) = Result.ok y) := by
  refine ⟨zeroize.Zeroizing.mk, fun _ => rfl, fun _ => rfl, fun x => ?_, fun x => ?_⟩
  · unfold zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
    change Array.Insts.CoreConvertAsRefSlice.as_ref x = Result.ok (Array.to_slice x)
    unfold Array.Insts.CoreConvertAsRefSlice.as_ref Array.to_slice
    rfl
  · have hf : ∀ u : U8, (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize u =
        Result.ok 0#u8 := fun _ => rfl
    obtain ⟨hlen, hm⟩ := mapMWithLen_const _ 0#u8 hf x.val
    refine ⟨⟨Array.make 32#usize (List.replicate x.val.length 0#u8) (hlen.trans x.property)⟩, ?_⟩
    unfold zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    change (Std.bind (Array.Insts.ZeroizeZeroize.zeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) x)
      (fun y => Result.ok (zeroize.Zeroizing.mk y))) = _
    unfold Array.Insts.ZeroizeZeroize.zeroize
    rw [hm, bind_ok, bind_ok]

#print axioms reverse8_proved
#print axioms reverse32_proved
#print axioms isErr_proved
#print axioms iteratorAny_proved
#print axioms clear_proved
#print axioms truncate_proved
#print axioms contains_proved
#print axioms arrayLess_proved
#print axioms sort32_proved
#print axioms sliceSortUnstableU16_proved
#print axioms dedup32_proved
#print axioms vecDedup16_proved
#print axioms zeroizing_proved

end V2.Coupling.Fifteen.Arith
