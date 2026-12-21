import Prover4Base
import FastDomainRefine
import OpeningAndFoldRefine
import TraceNoise
import TraceNoiseFull
import AttemptRefine5
import Priv3.Priv.P11.Guard
import Priv3.P6.Guard

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ZK3.Concrete V2.ZK3.StrictRank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## Rank Guards Refinement (`RankGuardsRefine`)

Directly against `AspisV2Prover/Funs.lean` (`4dced9af`), this module refines:
1. `f5w24_rank.selected` to `V2.ZK3.Concrete.selected`, discharging the count (`213` active,
   `280` selected) and disjointness assertions in `ranks_joint_g`.
2. `f5w24_rank.basis_m31` to `V2.ZK3.Concrete.line` and `aspis_core.r0.fold.phi_inverse` on the
   circle coset, proving invertibility of the `4 × 4` fibre-evaluation block at every valid fibre.
3. M31 Gaussian elimination (`subtract_m31`, `normalise_m31`, `m31_insert_col`, `m31_rank_subset`)
   to exact `Module.finrank M (Submodule.span M ...)` over `V2.Sound.M`.
4. `f5w24_rank.trace_guard_w24` to its exact balanced-column rank criterion, together with the
   exact equivalence with `StrictRank.check`'s trace-rank test (`finrank M (range (full ∘ freeMap))
   = finrank M (range full)`), isolating the codimension-1 balance-row discrepancy when `full < 119`.
(Quintic elimination, `ranks_joint_g`, and `hiding_rank_f5` are proved in `HidingRankRefine.lean`.)
-/

private theorem rbind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

private theorem spec_elim_rg {α : Type} {x : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec x P) : ∃ a, x = Result.ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
  | vis e k => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

private theorem usize_succ_lt (s e : Usize) (h : s.val < e.val) :
    s.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
  have he : e.val < 2 ^ UScalarTy.Usize.numBits := e.bv.isLt; omega

private theorem usize_range_next_lt (s e : Usize) (h : s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (core.ops.range.Range.mk s e) =
      Result.ok (some s, core.ops.range.Range.mk (UScalar.ofNatCore (s.val + 1) (usize_succ_lt s e h)) e) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt_ok : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact h
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := rfl
  have hmax : s.val + (1#usize).val ≤ UScalar.max .Usize := by
    have he := e.bv.isLt; change e.val < 2 ^ System.Platform.numBits at he
    rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalar.max, hb] at he ⊢ <;> omega
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize =
      Result.ok (some (UScalar.ofNatCore (s.val + 1) (usize_succ_lt s e h))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hmax) ?_
    exact congrArg (Result.ok ∘ some) (UScalar.val_eq_imp _ _ rfl)
  rw [hlt_ok, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]

private theorem usize_range_next_done (s e : Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (core.ops.range.Range.mk s e) =
      Result.ok (none, core.ops.range.Range.mk s e) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; omega
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem i32_succ_bounds (s e : I32) (hs : 0 ≤ s.val) (he : e.val ≤ 16) (h : s.val < e.val) :
    -2 ^ (IScalarTy.I32.numBits - 1) ≤ s.val + 1 ∧ s.val + 1 < 2 ^ (IScalarTy.I32.numBits - 1) := by
  change -(2 ^ 31 : ℤ) ≤ s.val + 1 ∧ s.val + 1 < 2 ^ 31; omega

private theorem i32_range_next_lt (s e : I32) (hs : 0 ≤ s.val) (he : e.val ≤ 16)
    (h : s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32
      (core.ops.range.Range.mk s e) =
      Result.ok (some s, core.ops.range.Range.mk (IScalar.ofIntCore (ty := .I32) (s.val + 1) (i32_succ_bounds s e hs he h)) e) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepI32 core.iter.range.IScalarStep
    core.cmp.PartialOrdI32 core.clone.CloneI32
  dsimp only
  have hlt_ok : liftFun2 core.cmp.impls.PartialOrdI32.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdI32.lt]; exact h
  have hcl : liftFun1 core.clone.impls.CloneI32.clone s = Result.ok s := rfl
  have hmax : s.val + (1#usize).val ≤ IScalar.max .I32 := by
    have h1 : (1#usize).val = 1 := rfl
    have hm : IScalar.max .I32 = 2147483647 := IScalar.max_IScalarTy_I32_eq.trans I32.max_eq
    omega
  have hfc : core.iter.range.IScalarStep.forward_checked s 1#usize =
      Result.ok (some (IScalar.ofIntCore (ty := .I32) (s.val + 1) (i32_succ_bounds s e hs he h))) := by
    unfold core.iter.range.IScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hmax) ?_
    exact congrArg (Result.ok ∘ some) (IScalar.val_eq_imp _ _ rfl)
  rw [hlt_ok, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]

private theorem i32_range_next_done (s e : I32) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32
      (core.ops.range.Range.mk s e) =
      Result.ok (none, core.ops.range.Range.mk s e) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepI32 core.iter.range.IScalarStep
    core.cmp.PartialOrdI32 core.clone.CloneI32
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdI32.lt s e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdI32.lt]; omega
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem usize_range_incl_next_le (s e : Usize) (he : e.val < 16) (h : s.val ≤ e.val) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize { start := s, «end» := e, exhausted := false } =
      Result.ok (some s,
        if s.val = e.val then { start := s, «end» := e, exhausted := true }
        else { start := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega)),
               «end» := e, exhausted := false }) := by
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
    core.ops.range.RangeInclusive.is_empty core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hle_ok : liftFun2 core.cmp.impls.PartialOrdUsize.le s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.le]; exact h
  rw [ite_eq_right (by decide : ¬ false = true), hle_ok, bind_ok]
  simp only [Bool.not_true, Pure.pure, bind_ok, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : s.val < e.val
  · have hlt_b : (core.cmp.impls.PartialOrdUsize.lt s e) = true := decide_eq_true hlt
    have hmax : s.val + (1#usize).val ≤ UScalar.max .Usize := by
      rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalar.max, hb] <;> omega
    have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize =
        Result.ok (some (UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega)))) := by
      unfold core.iter.range.UScalarStep.forward_checked
      refine Eq.trans (dite_eq_left hmax) ?_
      exact congrArg (Result.ok ∘ some) (UScalar.val_eq_imp _ _ rfl)
    rw [hlt_b]; simp only [↓reduceIte, ite_eq_right (by omega : ¬ s.val = e.val)]
    rw [hfc, bind_ok]
  · have heq : s.val = e.val := by omega
    have hlt_b : (core.cmp.impls.PartialOrdUsize.lt s e) = false := decide_eq_false hlt
    have hcl : core.clone.impls.CloneUsize.clone s = s := rfl
    rw [hlt_b]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left heq, hcl]

private theorem usize_range_incl_next_exhausted (s e : Usize) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize { start := s, «end» := e, exhausted := true } =
      Result.ok (none, { start := s, «end» := e, exhausted := true }) := by
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
    core.ops.range.RangeInclusive.is_empty
  simp only [bind_ok, ↓reduceIte]

private theorem usize_add_no_wrap (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

private theorem usize_sub_no_wrap (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have ha : a.val < 2 ^ UScalarTy.Usize.numBits := a.bv.isLt
  have hb : b.val < 2 ^ UScalarTy.Usize.numBits := b.bv.isLt
  have he : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) =
      (a.val - b.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  change (a.val + (2 ^ UScalarTy.Usize.numBits - b.val)) % 2 ^ UScalarTy.Usize.numBits = a.val - b.val
  rw [he, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_mul_no_wrap (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

private theorem i32_add_no_wrap (a b : I32) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val)
    (hab : a.val + b.val ≤ 2048) :
    (I32.wrapping_add a b).val = a.val + b.val := by
  rw [I32.wrapping_add_val_eq]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)

private theorem usize_div_eq (a b : Usize) (hb : b.val ≠ 0) :
    ∃ q : Usize, a / b = Result.ok q ∧ q.val = a.val / b.val := by
  have hbv : b.bv ≠ 0 := fun h => hb (by change b.bv.toNat = 0; rw [h]; rfl)
  refine ⟨⟨a.bv / b.bv⟩, ?_, ?_⟩
  · change UScalar.div a b = Result.ok ⟨a.bv / b.bv⟩
    unfold UScalar.div
    simp only [bne_iff_ne, ne_eq, hbv, not_false_eq_true, ↓reduceIte, BitVec.udiv_eq]
  · change (a.bv / b.bv).toNat = a.bv.toNat / b.bv.toNat
    rw [BitVec.toNat_udiv]

private theorem usize_rem_eq (a b : Usize) (hb : b.val ≠ 0) :
    ∃ r : Usize, a % b = Result.ok r ∧ r.val = a.val % b.val := by
  refine ⟨⟨a.bv % b.bv⟩, ?_, ?_⟩
  · change UScalar.rem a b = Result.ok ⟨a.bv % b.bv⟩
    unfold UScalar.rem
    rw [ite_eq_left (bne_iff_ne.mpr hb)]
    exact congrArg Result.ok (UScalar.val_eq_imp _ _ (by change (a.bv % b.bv).toNat = (a.bv % b.bv).toNat; rfl))
  · change (a.bv % b.bv).toNat = a.bv.toNat % b.bv.toNat
    rw [BitVec.toNat_umod]

private theorem array_index_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

private theorem array_update_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize) (v : T)
    (hi : i.val < a.val.length) :
    ∃ a' : Array T n, Array.update a i v = Result.ok a' ∧
      a'.val = a.val.set i.val v :=
  ⟨Aeneas.Std.Array.set a i v, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

private theorem slice_index_ok {T : Type} (s : Slice T) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]'hi) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

private theorem slice_update_ok {T : Type} (s : Slice T) (i : Usize) (v : T)
    (hi : i.val < s.val.length) :
    ∃ s' : Slice T, Slice.update s i v = Result.ok s' ∧
      s'.val = s.val.set i.val v :=
  ⟨Slice.setAtNat s i.val v, by simp [Slice.update, Slice.setAtNat, List.getElem?_eq_getElem hi], by simp [Slice.setAtNat]⟩

private theorem vec_index_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i =
      Result.ok (v.val[i.val]'hi) := by
  have hsv : v.slice.val = v.val := rfl
  simp [alloc.vec.Vec.index, Slice.index_usize, hsv, List.getElem?_eq_getElem hi]

private theorem vec_index_mut_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ back : T → alloc.vec.Vec T,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
        Result.ok (v.val[i.val]'hi, back) ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  refine ⟨fun x => alloc.vec.Vec.set v i x, ?_, fun x => by cases v; simp [alloc.vec.Vec.set]⟩
  unfold alloc.vec.Vec.index_mut
  dsimp only [core.slice.index.SliceIndexUsizeSlice]
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize Slice.index_usize alloc.vec.Vec.set
  rw [show v.slice[i]? = some (v.val[i.val]'hi) from List.getElem?_eq_getElem hi]
  simp only [Bind.bind, Pure.pure, bind_ok]
  refine congrArg (fun f => Result.ok (v.val[i.val]'hi, f)) (funext fun y => ?_)
  cases v; dsimp only [alloc.vec.Vec.from, Slice.set, Slice.setAtNat]; congr 1

private theorem vec_push_ok {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < 2 ^ 30) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = Result.ok v' ∧
      v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push
  simp [show v.length < Usize.max from hlt]

private theorem slice_copy_from_slice_ok {T : Type} (inst : core.marker.Copy T)
    (s src : Slice T) (hlen : s.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice inst s src = Result.ok src := by
  unfold core.slice.Slice.copy_from_slice
  have h1 : s.len = src.len := UScalar.val_eq_imp _ _ hlen
  exact ite_eq_left h1

private theorem slice_swap_ok {T : Type} (s : Slice T) (a b : Usize)
    (ha : a.val < s.val.length) (hb : b.val < s.val.length) :
    ∃ s' : Slice T, core.slice.Slice.swap s a b = Result.ok s' ∧
      ∃ (_ : s'.val.length = s.val.length),
      ∀ idx (hidx : idx < s.val.length),
        s'.val[idx]'(by omega) =
          if idx = b.val then s.val[a.val]'ha
          else if idx = a.val then s.val[b.val]'hb
          else s.val[idx]'hidx := by
  obtain ⟨s1, hs1, hs1v⟩ := slice_update_ok s a (s.val[b.val]'hb) ha
  have hb1 : b.val < s1.val.length := by rw [hs1v, List.length_set]; exact hb
  obtain ⟨s2, hs2, hs2v⟩ := slice_update_ok s1 b (s.val[a.val]'ha) hb1
  refine ⟨s2, ?_, by rw [hs2v, hs1v, List.length_set, List.length_set], ?_⟩
  · unfold core.slice.Slice.swap
    rw [slice_index_ok s a ha]
    refine (bind_ok _ _).trans ?_
    rw [slice_index_ok s b hb]
    refine (bind_ok _ _).trans ?_
    rw [hs1]
    refine (bind_ok s1 _).trans hs2
  · intro idx hidx
    simp only [hs2v, hs1v]
    by_cases h1 : idx = b.val
    · subst h1; simp [List.getElem_set_self]
    · rw [ite_eq_right h1, List.getElem_set_ne (Ne.symm h1) _]
      by_cases h2 : idx = a.val
      · subst h2; simp [List.getElem_set_self]
      · rw [ite_eq_right h2, List.getElem_set_ne (Ne.symm h2) _]

private theorem list_mapM_with_length_const {T : Type} (l : List T) (f : T → Result T) (v : T)
    (hf : ∀ x, f x = Result.ok v) :
    List.mapM_with_length f l = Result.ok ⟨List.replicate l.length v, List.length_replicate⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold List.mapM_with_length
    rw [ih, rbind_ok]; dsimp only; rw [hf x, rbind_ok]
    exact congrArg Result.ok (Subtype.ext (by simp [List.replicate_succ]))

private theorem slice_fill_ok {T : Type} (cl : core.clone.Clone T) (s : Slice T) (v : T)
    (hcl : cl.clone v = Result.ok v) :
    ∃ s' : Slice T, core.slice.Slice.fill cl s v = Result.ok s' ∧
      s'.val = List.replicate s.val.length v := by
  unfold core.slice.Slice.fill
  rw [list_mapM_with_length_const s.val (fun _ => cl.clone v) v (fun _ => hcl), rbind_ok]
  exact ⟨_, rfl, by simp⟩

private theorem vec_from_elem_ok {T : Type} (cl : core.clone.Clone T) (v : T) (n : Usize)
    (hcl : cl.clone v = Result.ok v) :
    ∃ out : alloc.vec.Vec T, alloc.vec.from_elem cl v n = Result.ok out ∧
      out.val = List.replicate n.val v := by
  obtain ⟨out, hout, hv, _⟩ := spec_elim_rg (alloc.vec.from_elem_spec cl v n hcl)
  exact ⟨out, hout, hv⟩

private theorem bind_step_rg {α β : Type} {e : Result α} {v : α} {k : α → Result β} {r : Result β}
    (he : e = Result.ok v) (hk : k v = r) : Std.bind e k = r := by
  rw [he, bind_ok]; exact hk

private theorem vec_eq_of_val_eq {T : Type} {a b : alloc.vec.Vec T} (h : a.val = b.val) : a = b := by
  cases a with | mk s1 => cases b with | mk s2 =>
    congr 1; exact Slice.ext_getElem (congrArg List.length h) (fun i hi hi' => List.getElem_of_eq h hi)

private theorem vec_clone_ok {T : Type} (cl : core.clone.Clone T) (v : alloc.vec.Vec T)
    (hcl : ∀ x ∈ v.val, cl.clone x = Result.ok x) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.CloneVec.clone cl v = Result.ok v' ∧
      v'.val = v.val := by
  have hmap : ∀ (l : List T), (∀ x ∈ l, cl.clone x = Result.ok x) →
      List.mapM_with_length cl.clone l = Result.ok ⟨l, rfl⟩ := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold List.mapM_with_length
      rw [ih (fun y hy => hl y (List.mem_cons_of_mem x hy)), rbind_ok]; dsimp only
      rw [hl x (List.mem_cons_self ..), rbind_ok]; rfl
  unfold alloc.vec.CloneVec.clone Slice.clone List.clone
  refine ⟨v, ?_, rfl⟩
  rw [show List.mapM_with_length cl.clone v.slice.val = Result.ok ⟨v.slice.val, rfl⟩ from hmap v.slice.val hcl]
  simp only [rbind_ok]
  congr 1; congr 1
  exact Slice.ext_getElem (by simp) (fun i hi hi' => by simp)

private theorem m31_clone_ok (x : M31) :
    aspis_core.field.M31.Insts.CoreCloneClone.clone x = Result.ok x := rfl

private theorem quintic_clone_ok (x : Quintic) :
    aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone x = Result.ok x := rfl

private theorem decic_clone_ok (x : Decic) :
    aspis_core.field.decic.Decic.Insts.CoreCloneClone.clone x = Result.ok x := rfl

private theorem slice_range_index_mut_ok {T : Type} (s : Slice T) (a b : Usize)
    (hab : a.val ≤ b.val) (hbl : b.val ≤ s.val.length) :
    ∃ (sub : Slice T) (back : Slice T → Slice T),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s
        { start := a, «end» := b } = Result.ok (sub, back) ∧
      sub.val = (s.val.drop a.val).take (b.val - a.val) ∧
      sub.val.length = b.val - a.val ∧
      ∀ (rep : Slice T) (_ : rep.val.length = b.val - a.val),
        ∃ (_ : (back rep).val.length = s.val.length),
        ∀ idx (hidx : idx < s.val.length),
          (back rep).val[idx]'(by omega) =
            if h : a.val ≤ idx ∧ idx < b.val then rep.val[idx - a.val]'(by omega)
            else s.val[idx]'hidx := by
  have hcond : a ≤ b ∧ b ≤ s.length := ⟨hab, hbl⟩
  unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  dsimp only
  rw [ite_eq_left hcond]
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩
  · simp [List.slice]
  · simp [List.slice, List.length_take, List.length_drop]; omega
  · intro rep hrep
    have hlen : (List.setSlice! s.val a.val rep.val).length = s.val.length := by
      simp [List.setSlice!, List.length_take, List.length_drop, hrep]; omega
    refine ⟨by simp [hlen], ?_⟩
    intro idx hidx
    let outSlice : Slice T := Slice.from (List.setSlice! s.val a.val rep.val) (by rw [hlen]; exact s.property)
    have hval : outSlice.val =
        s.val.take a.val ++ rep.val.take (min rep.val.length (s.val.length - a.val)) ++
          s.val.drop (a.val + min rep.val.length (s.val.length - a.val)) := by
      simp [outSlice, List.setSlice!]
    have hm : min rep.val.length (s.val.length - a.val) = b.val - a.val := by omega
    have hval' : outSlice.val =
        s.val.take a.val ++ rep.val.take (b.val - a.val) ++ s.val.drop b.val := by
      rw [hval, hm, show a.val + (b.val - a.val) = b.val by omega]
    change outSlice.val[idx]'(by simp [outSlice, hlen]; exact hidx) = _
    have hget_eq : outSlice.val[idx]'(by simp [outSlice, hlen]; exact hidx) =
        (s.val.take a.val ++ rep.val.take (b.val - a.val) ++ s.val.drop b.val)[idx]'(by
          rw [← hval']; simp [outSlice, hlen]; exact hidx) := by
      simp only [hval']
    rw [hget_eq]
    by_cases h : a.val ≤ idx ∧ idx < b.val
    · rw [dite_eq_left h]
      have h1 : (s.val.take a.val).length = a.val := by rw [List.length_take]; omega
      rw [List.getElem_append_left (by rw [List.length_append, h1, List.length_take, hrep]; omega)]
      rw [List.getElem_append_right (by rw [h1]; omega)]
      simp only [h1, List.getElem_take]
    · rw [dite_eq_right h]
      by_cases hlt : idx < a.val
      · rw [List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_take, hrep]; omega)]
        rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      · have hge : b.val ≤ idx := by omega
        have h1 : (s.val.take a.val).length = a.val := by rw [List.length_take]; omega
        have h2 : (rep.val.take (b.val - a.val)).length = b.val - a.val := by
          rw [List.length_take, hrep]; omega
        rw [List.getElem_append_right (by rw [List.length_append, h1, h2]; omega)]
        simp only [List.length_append, h1, h2, List.getElem_drop]
        congr 1; omega

/-! ### 1. Combinatorial table identities & `f5w24_rank.selected` -/

theorem tauRowNat_eq_row : ∀ j < 1024, tauRowNat j = V2.ZK3.Concrete.row j := by
  intro j _
  unfold tauRowNat V2.ZK3.Concrete.row
  ring

theorem s2InactiveBit_eq_inactive_all :
    (List.range 1024).all (fun j => s2InactiveBit j == V2.ZK3.Concrete.inactive j) = true := by
  unfold s2InactiveBit V2.ZK3.Concrete.inactive V2.ZK3.Concrete.active V2.ZK3.Concrete.row
    f5w24_weights.S2_INACTIVE_GROUPS f5w24_weights.S2_INACTIVE_MASKS
  decide

theorem s2InactiveBit_eq_inactive (j : ℕ) (hj : j < 1024) :
    s2InactiveBit j = V2.ZK3.Concrete.inactive j := by
  have h := List.all_eq_true.mp s2InactiveBit_eq_inactive_all j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp h

theorem isActiveMask24_eq_not_inactive_all :
    (List.range 1024).all (fun j =>
      isActiveMask24 (V2.ZK3.Concrete.row j) == !V2.ZK3.Concrete.inactive j) = true := by
  unfold isActiveMask24 aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24 V2.ZK3.Concrete.inactive V2.ZK3.Concrete.active
    V2.ZK3.Concrete.row
  decide

theorem isActiveMask24_eq_not_inactive (j : ℕ) (hj : j < 1024) :
    isActiveMask24 (V2.ZK3.Concrete.row j) = !V2.ZK3.Concrete.inactive j := by
  have h := List.all_eq_true.mp isActiveMask24_eq_not_inactive_all j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp h

theorem concrete_row_involution_all :
    (List.range 1024).all (fun j => V2.ZK3.Concrete.row (V2.ZK3.Concrete.row j) == j) = true := by
  unfold V2.ZK3.Concrete.row; decide

theorem concrete_row_lt (j : ℕ) (_hj : j < 1024) : V2.ZK3.Concrete.row j < 1024 := by
  unfold V2.ZK3.Concrete.row; omega

theorem concrete_row_involution (j : ℕ) (hj : j < 1024) :
    V2.ZK3.Concrete.row (V2.ZK3.Concrete.row j) = j := by
  have h := List.all_eq_true.mp concrete_row_involution_all j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp h

theorem concrete_row_1023 : V2.ZK3.Concrete.row 1023 = 1023 := by decide

theorem concrete_inactive_count_active :
    ((List.range 1024).filter (fun j => !V2.ZK3.Concrete.inactive j)).length = 213 := by
  unfold V2.ZK3.Concrete.inactive V2.ZK3.Concrete.active V2.ZK3.Concrete.row; decide

theorem concrete_selected_count :
    ((List.range 1024).filter V2.ZK3.Concrete.selected).length = 280 := by
  unfold V2.ZK3.Concrete.selected; decide

theorem concrete_selected_disjoint_active_all :
    (List.range 1024).all (fun j => !V2.ZK3.Concrete.selected j || V2.ZK3.Concrete.inactive j) = true := by
  unfold V2.ZK3.Concrete.selected V2.ZK3.Concrete.inactive V2.ZK3.Concrete.active V2.ZK3.Concrete.row
  decide

theorem concrete_selected_disjoint_active (j : ℕ) (hj : j < 1024)
    (hs : V2.ZK3.Concrete.selected j = true) : V2.ZK3.Concrete.inactive j = true := by
  have h := List.all_eq_true.mp concrete_selected_disjoint_active_all j (List.mem_range.mpr hj)
  simp [hs] at h; exact h

/-- **Headline `f5w24_rank.selected` refinement**: matches `V2.ZK3.Concrete.selected`. -/
theorem selected_refines (hrc : RangeContainsUsizeSpec) (j : Usize) :
    f5w24_rank.selected j = Result.ok (V2.ZK3.Concrete.selected j.val) := by
  unfold f5w24_rank.selected V2.ZK3.Concrete.selected
  rw [hrc { start := 64#usize, «end» := 320#usize } j, bind_ok]
  change (if decide (64 ≤ j.val ∧ j.val < 320) then _ else _) = _
  by_cases h1 : 64 ≤ j.val ∧ j.val < 320
  · rw [ite_eq_left (decide_eq_true h1)]
    obtain ⟨r, hr, hrv⟩ := usize_rem_eq j 16#usize (by decide)
    rw [hr, bind_ok]
    have hr' : r.val = j.val % 16 := hrv
    simp [h1, show (r < 14#usize) ↔ (r.val < 14) from Iff.rfl, hr']
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : 960 ≤ j.val
    · have h2' : j ≥ 960#usize := h2
      rw [ite_eq_left h2']
      obtain ⟨r, hr, hrv⟩ := usize_rem_eq j 16#usize (by decide)
      rw [hr, bind_ok]
      have hr' : r.val = j.val % 16 := hrv
      simp [h1, h2, show (r < 14#usize) ↔ (r.val < 14) from Iff.rfl, hr']
    · have h2' : ¬ (j ≥ 960#usize) := h2
      rw [ite_eq_right h2']
      simp [h1, h2]

/-! ### 2. `rawWeightF` equals `V2.ZK3.Concrete.W` -/

private theorem iterDoubleF_eq_iterate (k : ℕ) (x : F) :
    iterDoubleF k x = (fun y : F => 2 * y ^ 2 - 1)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterDoubleF, Function.iterate_succ_apply', ih]

private theorem circleBasisF_eq_concrete (x y : F) (j : ℕ) :
    circleBasisF x y j =
      V2.ZK3.Concrete.line x (j / 2) 9 * (if j % 2 = 0 then 1 else y) := by
  unfold circleBasisF V2.ZK3.Concrete.line
  rw [mul_comm]
  refine congrArg (· * (if j % 2 = 0 then 1 else y)) ?_
  rw [← Fin.prod_univ_eq_prod_range (fun k => if (j / 2).testBit k = true then (fun y : F => 2 * y ^ 2 - 1)^[k] x else 1) 9]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hbit : ((j / 2) / 2 ^ k.val) % 2 ≠ 0 ↔ (j / 2).testBit k.val = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    constructor <;> intro h <;> (have := Nat.mod_two_eq_zero_or_one ((j / 2) / 2 ^ k.val); simp_all)
  by_cases hb : (j / 2).testBit k.val = true <;> simp [hb, iterDoubleF_eq_iterate]

private theorem shifted_eq_0 (p : Points) (i : Fin 10) :
    V2.ZK3.Concrete.shifted p 0 i = p.x i := by
  unfold V2.ZK3.Concrete.shifted; simp

private theorem succCarry_eq_prod (x : Fin 10 → F) :
    ∀ k ≤ 10, succCarry x k = ∏ j : Fin 10, if 10 - k ≤ j.val then x j else 1 := by
  intro k; induction k with
  | zero =>
    intro _
    simp only [succCarry, Nat.sub_zero]
    symm; apply Finset.prod_eq_one; intro j _; rw [ite_eq_right (by omega)]
  | succ k ih =>
    intro hk
    rw [succCarry, dite_eq_left (by omega), ih (by omega)]
    symm
    let idx : Fin 10 := ⟨9 - k, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
    rw [ite_eq_left (by change 10 - (k + 1) ≤ 9 - k; omega)]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
    rw [ite_eq_right (by change ¬ (10 - k ≤ 9 - k); omega), one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j.val ≠ 9 - k := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
    by_cases hle : 10 - (k + 1) ≤ j.val
    · rw [ite_eq_left hle, ite_eq_left (by omega)]
    · rw [ite_eq_right hle, ite_eq_right (by omega)]

private theorem shifted_eq_1 (p : Points) (i : Fin 10) :
    V2.ZK3.Concrete.shifted p 1 i = succPointF p.x i := by
  unfold V2.ZK3.Concrete.shifted succPointF
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  have hcarry : (∏ j : Fin 10, if i < j then p.x j else 1) = succCarry p.x (9 - i.val) := by
    rw [succCarry_eq_prod p.x (9 - i.val) (by omega)]
    apply Finset.prod_congr rfl
    intro j _
    have hiff : (i < j) ↔ (10 - (9 - i.val) ≤ j.val) := by
      change i.val < j.val ↔ _; omega
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  rw [hcarry]; ring

private theorem shifted_eq_2 (p : Points) (i : Fin 10) :
    V2.ZK3.Concrete.shifted p 2 i = xor12PointF p.x i := by
  unfold V2.ZK3.Concrete.shifted xor12PointF
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]

private theorem mleWeight_eq_concrete (x : Fin 10 → F) (r : ℕ) :
    mleWeight x r = ∏ i : Fin 10, if r.testBit (9 - i.val) then x i else 1 - x i := by
  unfold mleWeight
  apply Finset.prod_congr rfl
  intro i _
  rfl

private theorem maskIndex_eq_iff (i : Fin 10) (h : Fin 28) (j : ℕ) (hj : j < 1024) :
    j = V2.ZK3.Concrete.maskIndex i.val h.val ↔
      (j % 16 < 14 ∧ ((64 ≤ j ∧ j ≤ 319) ∨ (960 ≤ j ∧ j ≤ 1023)) ∧
       (if j < 320 then (j - 64) / 32 else 8 + (j - 960) / 32) = i.val ∧
       j % 16 + 14 * ((j / 16) % 2) = h.val) := by
  unfold V2.ZK3.Concrete.maskIndex
  have hi := i.isLt; have hh := h.isLt
  constructor
  · intro heq; subst heq
    split_ifs at * <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ite_eq_left (by omega)] at h3
      rw [ite_eq_left (by omega)]
      omega
    · rw [ite_eq_right (by omega)] at h3
      rw [ite_eq_right (by omega)]
      omega

theorem rawWeightF_eq_concrete_W (p : Points) (zs : Fin 3 → F × F)
    (hzs : ∀ k : Fin 3, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2)))
    (kind j : ℕ) (hk : kind < 8) (hj : j < 1024) :
    rawWeightF p.x zs kind j = V2.ZK3.Concrete.W p kind j := by
  unfold rawWeightF V2.ZK3.Concrete.W
  rcases (by omega : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨
                     kind = 5 ∨ kind = 6 ∨ kind = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [s2InactiveBit_eq_inactive j hj]
  · simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) < 8 by decide, ↓reduceIte,
      V2.ZK3.Concrete.weights, show (1 - 1 : ℕ) < 3 by decide]
    rw [tauRowNat_eq_row j hj, mleWeight_eq_concrete]
    apply Finset.prod_congr rfl; intro i _; rw [shifted_eq_0]
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) < 8 by decide, ↓reduceIte, V2.ZK3.Concrete.weights,
      show (2 - 1 : ℕ) < 3 by decide]
    rw [tauRowNat_eq_row j hj, mleWeight_eq_concrete]
    apply Finset.prod_congr rfl; intro i _; rw [shifted_eq_1]
  · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      show (3 : ℕ) < 8 by decide, ↓reduceIte, V2.ZK3.Concrete.weights,
      show (3 - 1 : ℕ) < 3 by decide]
    rw [tauRowNat_eq_row j hj, mleWeight_eq_concrete]
    apply Finset.prod_congr rfl; intro i _; rw [shifted_eq_2]
  · simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
      show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) < 8 by decide, ↓reduceIte,
      V2.ZK3.Concrete.weights, show ¬ (4 - 1 < 3) by decide]
    by_cases hcond : j % 16 < 14 ∧ ((64 ≤ j ∧ j ≤ 319) ∨ (960 ≤ j ∧ j ≤ 1023))
    · rw [dite_eq_left hcond]
      let i0 : Fin 10 := ⟨if j < 320 then (j - 64) / 32 else 8 + (j - 960) / 32, by
        rcases hcond.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega⟩
      let h0 : Fin 28 := ⟨j % 16 + 14 * ((j / 16) % 2), by omega⟩
      symm
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single h0]
        · rw [ite_eq_left ((maskIndex_eq_iff i0 h0 j hj).mpr ⟨hcond.1, hcond.2, rfl, rfl⟩)]
        · intro h _ hne
          rw [ite_eq_right (fun he => hne (Fin.ext ((maskIndex_eq_iff i0 h j hj).mp he).2.2.2.symm))]
        · intro h; exact (h (Finset.mem_univ h0)).elim
      · intro i _ hne
        apply Finset.sum_eq_zero; intro h _
        rw [ite_eq_right (fun he => hne (Fin.ext ((maskIndex_eq_iff i h j hj).mp he).2.2.1.symm))]
      · intro h; exact (h (Finset.mem_univ i0)).elim
    · rw [dite_eq_right hcond]; symm
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro h _
      rw [ite_eq_right (fun he => hcond ⟨((maskIndex_eq_iff i h j hj).mp he).1,
        ((maskIndex_eq_iff i h j hj).mp he).2.1⟩)]
  · simp only [show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
      show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) < 8 by decide,
      show 5 ≤ (5 : ℕ) ∧ (5 : ℕ) ≤ 7 by decide, ↓reduceIte,
      V2.ZK3.Concrete.weights, show ¬ (5 - 1 < 3) by decide, show (5 - 1 : ℕ) ≠ 3 by decide]
    rw [dite_eq_left ⟨trivial, trivial⟩,
        show (⟨5 - 5, _⟩ : Fin 3) = ⟨0, by decide⟩ from rfl,
        show (⟨(5 - 1 - 4) % 3, _⟩ : Fin 3) = ⟨0, by decide⟩ from rfl,
        hzs ⟨0, by decide⟩, circleBasisF_eq_concrete]
  · simp only [show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
      show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) < 8 by decide,
      show 5 ≤ (6 : ℕ) ∧ (6 : ℕ) ≤ 7 by decide, ↓reduceIte,
      V2.ZK3.Concrete.weights, show ¬ (6 - 1 < 3) by decide, show (6 - 1 : ℕ) ≠ 3 by decide]
    rw [dite_eq_left ⟨trivial, trivial⟩,
        show (⟨6 - 5, _⟩ : Fin 3) = ⟨1, by decide⟩ from rfl,
        show (⟨(6 - 1 - 4) % 3, _⟩ : Fin 3) = ⟨1, by decide⟩ from rfl,
        hzs ⟨1, by decide⟩, circleBasisF_eq_concrete]
  · simp only [show (7 : ℕ) ≠ 0 by decide, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide,
      show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 4 by decide, show (7 : ℕ) < 8 by decide,
      show 5 ≤ (7 : ℕ) ∧ (7 : ℕ) ≤ 7 by decide, ↓reduceIte,
      V2.ZK3.Concrete.weights, show ¬ (7 - 1 < 3) by decide, show (7 - 1 : ℕ) ≠ 3 by decide]
    rw [dite_eq_left ⟨trivial, trivial⟩,
        show (⟨7 - 5, _⟩ : Fin 3) = ⟨2, by decide⟩ from rfl,
        show (⟨(7 - 1 - 4) % 3, _⟩ : Fin 3) = ⟨2, by decide⟩ from rfl,
        hzs ⟨2, by decide⟩, circleBasisF_eq_concrete]

/-! ### 3. `basis_m31`, `phi_inverse`, and fibre-block invertibility -/

/-- **Headline `f5w24_rank.basis_m31` refinement**: produces the 256-element line evaluation
basis `Concrete.line (absM31 x) j 8`. -/
theorem basis_m31_refines (x : M31) (hx : CanonM31 x) :
    ∃ v : alloc.vec.Vec M31,
      f5w24_rank.basis_m31 x = Result.ok v ∧
      v.val.length = 256 ∧
      (∀ (j : ℕ) (hj : j < v.val.length), CanonM31 (v.val[j]'hj)) ∧
      (∀ (j : ℕ) (hj : j < v.val.length), absM31 (v.val[j]'hj) = V2.ZK3.Concrete.line (absM31 x) j 8) := by
  have hinner : ∀ (rem : ℕ) (j : Usize) (n : ℕ) (hn : n ≤ 128) (hj : j.val + rem = n)
      (cx : M31) (hcx : CanonM31 cx)
      (v : alloc.vec.Vec M31) (hvlen : v.val.length = n + j.val)
      (hvc : ∀ (t : ℕ) (ht : t < v.val.length), CanonM31 (v.val[t]'ht)),
      ∃ v' : alloc.vec.Vec M31,
        f5w24_rank.basis_m31_loop0_loop0 { start := j, «end» := UScalar.ofNatCore n (usize_lt_pow_big n (by omega)) } cx v =
          Result.ok v' ∧
        ∃ (_ : v'.val.length = 2 * n),
        (∀ (t : ℕ) (ht : t < v'.val.length), CanonM31 (v'.val[t]'ht)) ∧
        (∀ (t : ℕ) (ht : t < v.val.length), v'.val[t]'(by omega) = v.val[t]'ht) ∧
        (∀ (t : ℕ) (ht : t < rem),
          absM31 (v'.val[n + j.val + t]'(by omega)) =
            absM31 (v.val[j.val + t]'(by omega)) * absM31 cx) := by
    intro rem; induction rem with
    | zero =>
      intro j n hn hj cx hcx v hvlen hvc
      refine ⟨v, ?_, by omega, hvc, fun _ _ => rfl, fun _ ht => by omega⟩
      unfold f5w24_rank.basis_m31_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_rank.basis_m31_loop0_loop0.body
      rw [usize_range_next_done _ _ (by simp; omega), prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j n hn hj cx hcx v hvlen hvc
      have hjlt : j.val < n := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt j (UScalar.ofNatCore n (usize_lt_pow_big n (by omega))) (by simp; omega)
      have hget := vec_index_ok v j (by omega)
      obtain ⟨m1, hm1, cm1, am1⟩ := m31_mul_refines (v.val[j.val]'(by omega)) cx (hvc j.val (by omega)) hcx
      obtain ⟨v1, hv1, hv1v⟩ := vec_push_ok v m1 (by omega)
      have hv1len : v1.val.length = n + j1.val := by rw [hv1v, List.length_append]; simp [j1]; omega
      have hv1c : ∀ (t : ℕ) (ht : t < v1.val.length), CanonM31 (v1.val[t]'ht) := by
        intro t ht
        have htl : t < v.val.length + 1 := by rw [hv1v, List.length_append, List.length_singleton] at ht; exact ht
        have heq_get : v1.val[t]'ht = (v.val ++ [m1])[t]'(by rw [List.length_append, List.length_singleton]; exact htl) := by
          simp only [hv1v]
        rw [heq_get]
        by_cases htv : t < v.val.length
        · rw [List.getElem_append_left htv]; exact hvc t htv
        · rw [List.getElem_append_right (by omega)]
          have : t - v.val.length = 0 := by omega
          simp [this, cm1]
      obtain ⟨v', hrest, hv'len, hv'c, hv'old, hv'new⟩ :=
        ih j1 n hn (by change j.val + 1 + rem = n; omega) cx hcx v1 hv1len hv1c
      refine ⟨v', ?_, hv'len, hv'c, ?_, ?_⟩
      · have hbody : f5w24_rank.basis_m31_loop0_loop0.body cx
            { start := j, «end» := UScalar.ofNatCore n (usize_lt_pow_big n (by omega)) } v =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := UScalar.ofNatCore n (usize_lt_pow_big n (by omega)) }, v1)) := by
          unfold f5w24_rank.basis_m31_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hget, bind_ok, hm1, bind_ok, hv1, bind_ok]
        unfold f5w24_rank.basis_m31_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · intro t ht
        have h1 := hv'old t (by rw [hv1v, List.length_append]; omega)
        rw [h1]; simp only [hv1v, List.getElem_append_left ht]
      · intro t ht
        cases t with
        | zero =>
          have h1 := hv'old (n + j.val) (by rw [hv1v, List.length_append, List.length_singleton]; omega)
          have h2 : v1.val[n + j.val]'(by rw [hv1v, List.length_append, List.length_singleton]; omega) = m1 := by
            have heq_g : v1.val[n + j.val]'(by rw [hv1v, List.length_append, List.length_singleton]; omega) =
                (v.val ++ [m1])[n + j.val]'(by rw [List.length_append, List.length_singleton]; omega) := by
              simp only [hv1v]
            rw [heq_g, List.getElem_append_right (show v.val.length ≤ n + j.val by omega)]
            have : n + j.val - v.val.length = 0 := by omega
            simp [this]
          simp only [Nat.add_zero]; rw [h1, h2, am1]
        | succ t =>
          have h1 := hv'new t (by omega)
          have heq1 : n + j1.val + t = n + j.val + (t + 1) := by change n + (j.val + 1) + t = _; omega
          have heq2 : j1.val + t = j.val + (t + 1) := by change (j.val + 1) + t = _; omega
          have h2 : v1.val[j1.val + t]'(by omega) = v.val[j.val + (t + 1)]'(by omega) := by
            have heq_g : v1.val[j1.val + t]'(by omega) =
                (v.val ++ [m1])[j1.val + t]'(by rw [List.length_append, List.length_singleton]; omega) := by
              simp only [hv1v]
            rw [heq_g, List.getElem_append_left (show j1.val + t < v.val.length by omega)]
            congr 1
          rw [← h2]
          have h1' : absM31 (v'.val[n + j.val + (t + 1)]'(by omega)) =
              absM31 (v1.val[j1.val + t]'(by omega)) * absM31 cx := by
            have heq_v : v'.val[n + j.val + (t + 1)]'(by omega) = v'.val[n + j1.val + t]'(by omega) := by
              congr 1; exact heq1.symm
            rw [heq_v]; exact h1
          exact h1'
  have houter : ∀ (rem : ℕ) (k : I32) (hk0 : 0 ≤ k.val) (hkr : k.val.toNat + rem = 8)
      (cx : M31) (hcx : CanonM31 cx)
      (hcx_v : absM31 cx = (fun y : M => 2 * y ^ 2 - 1)^[k.val.toNat] (absM31 x))
      (v : alloc.vec.Vec M31) (hvlen : v.val.length = 2 ^ k.val.toNat)
      (hvc : ∀ (t : ℕ) (ht : t < v.val.length), CanonM31 (v.val[t]'ht))
      (hva : ∀ (t : ℕ) (ht : t < v.val.length), absM31 (v.val[t]'ht) = V2.ZK3.Concrete.line (absM31 x) t k.val.toNat),
      ∃ v' : alloc.vec.Vec M31,
        f5w24_rank.basis_m31_loop0 { start := k, «end» := 8#i32 } cx v = Result.ok v' ∧
        v'.val.length = 256 ∧
        (∀ (t : ℕ) (ht : t < v'.val.length), CanonM31 (v'.val[t]'ht)) ∧
        (∀ (t : ℕ) (ht : t < v'.val.length), absM31 (v'.val[t]'ht) = V2.ZK3.Concrete.line (absM31 x) t 8) := by
    intro rem; induction rem with
    | zero =>
      intro k hk0 hkr cx hcx _ v hvlen hvc hva
      have hk8 : k.val.toNat = 8 := by omega
      have hlen256 : v.val.length = 256 := by rw [hvlen, hk8]; norm_num
      refine ⟨v, ?_, hlen256, hvc, fun t ht => by rw [hva t ht, hk8]⟩
      unfold f5w24_rank.basis_m31_loop0; rw [loop]; dsimp only
      unfold f5w24_rank.basis_m31_loop0.body
      rw [i32_range_next_done _ _ (by have : (8#i32).val = 8 := rfl; omega), prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro k hk0 hkr cx hcx hcx_v v hvlen hvc hva
      have hklt : k.val < (8#i32).val := by
        have h8i : (8#i32).val = 8 := rfl; omega
      let kn : ℕ := k.val.toNat
      have hkn_lt : kn < 8 := by
        have h8i : (8#i32).val = 8 := rfl; omega
      have hpow_le : 2 ^ kn ≤ 128 := by
        have : 2 ^ kn ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
      let k1 : I32 := IScalar.ofIntCore (ty := .I32) (k.val + 1) (i32_succ_bounds k 8#i32 hk0 (by decide) hklt)
      have hk1_v : k1.val = k.val + 1 :=
        I32.ofInt_val_eq (i32_succ_bounds k 8#i32 hk0 (by decide) hklt)
      have hk1_nat : k1.val.toNat = kn + 1 := by omega
      have hnext := i32_range_next_lt k 8#i32 hk0 (by decide) hklt
      have hlen_u : alloc.vec.Vec.len v = UScalar.ofNatCore (2 ^ kn) (usize_lt_pow_big _ (by omega)) := by
        apply UScalar.val_eq_imp; change v.val.length = 2 ^ kn; exact hvlen
      obtain ⟨v1, hv1_ok, hv1_len, hv1_c, hv1_old, hv1_new⟩ :=
        hinner (2 ^ kn) 0#usize (2 ^ kn) hpow_le (by simp) cx hcx v (by change v.val.length = 2 ^ kn + 0; rw [hvlen]; rfl) hvc
      obtain ⟨sq, hsq, csq, asq⟩ := m31_mul_refines cx cx hcx hcx
      obtain ⟨dbl, hdbl, cdbl, adbl⟩ := m31_double_refines sq csq
      have h1c : CanonM31 aspis_core.field.M31.ONE := by
        unfold CanonM31 aspis_core.field.M31.ONE; decide
      have h1a : absM31 aspis_core.field.M31.ONE = 1 := by simp [absM31, aspis_core.field.M31.ONE]
      obtain ⟨cx1, hcx1, ccx1, acx1⟩ := m31_sub_refines dbl aspis_core.field.M31.ONE cdbl h1c
      have hcx1_v : absM31 cx1 = (fun y : M => 2 * y ^ 2 - 1)^[k1.val.toNat] (absM31 x) := by
        rw [acx1, adbl, asq, h1a, hcx_v, hk1_nat, Function.iterate_succ_apply']; ring
      have hv1_a : ∀ (t : ℕ) (ht : t < v1.val.length),
          absM31 (v1.val[t]'ht) = V2.ZK3.Concrete.line (absM31 x) t k1.val.toNat := by
        intro t ht
        rw [hk1_nat, V2.ZK3.Concrete.line, Finset.prod_range_succ]
        by_cases hlt : t < 2 ^ kn
        · have hbit : t.testBit kn = false := Nat.testBit_lt_two_pow hlt
          rw [ite_eq_right (by simp [hbit]), mul_one]
          rw [hv1_old t (by rw [hvlen]; exact hlt), hva t (by rw [hvlen]; exact hlt)]
          rfl
        · have hge : 2 ^ kn ≤ t := by omega
          have hsub : t - 2 ^ kn < 2 ^ kn := by omega
          have hbit : t.testBit kn = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hq : t / 2 ^ kn = 1 := Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
            simp [hq]
          rw [ite_eq_left hbit]
          have hnew := hv1_new (t - 2 ^ kn) hsub
          have heq1 : 2 ^ kn + (0#usize).val + (t - 2 ^ kn) = t := by simp; omega
          have heq2 : (0#usize).val + (t - 2 ^ kn) = t - 2 ^ kn := by simp
          rw [← hcx_v]
          have hv1_eq : absM31 (v1.val[t]'ht) = absM31 (v.val[t - 2 ^ kn]'(by rw [hvlen]; exact hsub)) * absM31 cx := by
            have heq_idx : 2 ^ kn + (0#usize).val + (t - 2 ^ kn) = t := heq1
            rw [show (v1.val[t]'ht) = (v1.val[2 ^ kn + (0#usize).val + (t - 2 ^ kn)]'(by omega)) from by congr 1; exact heq_idx.symm]
            simpa [heq2] using hnew
          rw [hv1_eq, hva (t - 2 ^ kn) (by rw [hvlen]; exact hsub)]
          congr 1; unfold V2.ZK3.Concrete.line
          apply Finset.prod_congr rfl; intro b hb
          have hblt : b < kn := Finset.mem_range.mp hb
          have htb : (t - 2 ^ kn).testBit b = t.testBit b := by
            have ht_eq : t = (t - 2 ^ kn) + 2 ^ kn := by omega
            conv_rhs => rw [ht_eq]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hpow_div : 2 ^ kn = 2 ^ b * (2 * 2 ^ (kn - b - 1)) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have hdiv_eq : ((t - 2 ^ kn) + 2 ^ kn) / 2 ^ b = (t - 2 ^ kn) / 2 ^ b + 2 * 2 ^ (kn - b - 1) := by
              rw [hpow_div, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
            rw [hdiv_eq]; simp [Nat.add_mod]
          rw [htb]
      obtain ⟨v', hrest, hv'len, hv'c, hv'a⟩ :=
        ih k1 (by omega) (by omega) cx1 ccx1 hcx1_v v1 (by rw [hv1_len, hk1_nat, pow_succ, mul_comm]) hv1_c hv1_a
      refine ⟨v', ?_, hv'len, hv'c, hv'a⟩
      have hbody : f5w24_rank.basis_m31_loop0.body { start := k, «end» := 8#i32 } cx v =
          Result.ok (ControlFlow.cont ({ start := k1, «end» := 8#i32 }, cx1, v1)) := by
        unfold f5w24_rank.basis_m31_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hlen_u, hv1_ok, bind_ok, hsq, bind_ok, hdbl, bind_ok, hcx1, bind_ok]
      unfold f5w24_rank.basis_m31_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  have h1c : CanonM31 aspis_core.field.M31.ONE := by unfold CanonM31 aspis_core.field.M31.ONE p; decide
  have h1a : absM31 aspis_core.field.M31.ONE = 1 := by simp [absM31, aspis_core.field.M31.ONE]
  let v0 : alloc.vec.Vec M31 := alloc.slice.Slice.into_vec
    (Std.Array.to_slice (Array.make 1#usize [aspis_core.field.M31.ONE] : Array M31 1#usize))
  have hv0_v : v0.val = [aspis_core.field.M31.ONE] := rfl
  obtain ⟨v', hv'ok, hv'len, hv'c, hv'a⟩ := houter 8 0#i32 (by decide) (by decide) x hx rfl v0
    (by simp [hv0_v]) (fun t ht => by simp [hv0_v] at ht; subst ht; exact h1c)
    (fun t ht => by simp [hv0_v] at ht; subst ht; simp [hv0_v, h1a, V2.ZK3.Concrete.line])
  refine ⟨v', ?_, hv'len, hv'c, hv'a⟩
  unfold f5w24_rank.basis_m31
  rw [bind_lift]; exact hv'ok

/-- The 4×4 fibre-evaluation matrix produced by `phi_inverse(x, y, e_k)` (`k = 0..3`, row `s = 0..3`). -/
def unitColsM (x y : M) (k s : Fin 4) : M :=
  match k.val, s.val with
  | 0, _ => 1
  | 1, 0 => y | 1, 1 => -y | 1, 2 => -y | 1, 3 => y
  | 2, 0 => x | 2, 1 => x  | 2, 2 => -x | 2, 3 => -x
  | 3, 0 => x * y | 3, 1 => -(x * y) | 3, 2 => x * y | 3, 3 => -(x * y)
  | _, _ => 0

/-- Explicit inverse of `unitColsM x y` whenever `x ≠ 0` and `y ≠ 0`. -/
def unitColsMInv (x y : M) (s k : Fin 4) : M :=
  (4 : M)⁻¹ * match k.val, s.val with
  | 0, _ => 1
  | 1, 0 => y⁻¹ | 1, 1 => -y⁻¹ | 1, 2 => -y⁻¹ | 1, 3 => y⁻¹
  | 2, 0 => x⁻¹ | 2, 1 => x⁻¹  | 2, 2 => -x⁻¹ | 2, 3 => -x⁻¹
  | 3, 0 => (x * y)⁻¹ | 3, 1 => -(x * y)⁻¹ | 3, 2 => (x * y)⁻¹ | 3, 3 => -(x * y)⁻¹
  | _, _ => 0

theorem unitColsM_mul_inv (x y : M) (hx : x ≠ 0) (hy : y ≠ 0) (k₁ k₂ : Fin 4) :
    ∑ s : Fin 4, unitColsM x y k₁ s * unitColsMInv x y s k₂ = if k₁ = k₂ then 1 else 0 := by
  have h4 : (4 : M) ≠ 0 := by decide
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp [Fin.sum_univ_four, unitColsM, unitColsMInv] <;>
    field_simp [hx, hy, h4, hxy] <;> ring

theorem unitColsM_inv_mul (x y : M) (hx : x ≠ 0) (hy : y ≠ 0) (s₁ s₂ : Fin 4) :
    ∑ k : Fin 4, unitColsMInv x y s₁ k * unitColsM x y k s₂ = if s₁ = s₂ then 1 else 0 := by
  have h4 : (4 : M) ≠ 0 := by decide
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp [Fin.sum_univ_four, unitColsM, unitColsMInv] <;>
    field_simp [hx, hy, h4, hxy] <;> ring

private def circlePowC (P : M × M) (n : ℕ) : M × M :=
  Nat.rec (1, 0) (fun _ acc => V2.ZK3.Honest.Trial.Domain.mul acc P) n

private theorem circlePowC_zero (P : M × M) : circlePowC P 0 = (1, 0) := rfl

private theorem circlePowC_succ (P : M × M) (n : ℕ) :
    circlePowC P (n + 1) = V2.ZK3.Honest.Trial.Domain.mul (circlePowC P n) P := rfl

attribute [local irreducible] circlePowC

/-- Every circle fibre point `(Domain.factored u)` (`u < 2^21`) has both coordinates nonzero in `M`. -/
theorem domain_factored_coords_ne_zero (u : ℕ) :
    (V2.ZK3.Honest.Trial.Domain.factored u).1 ≠ 0 ∧
    (V2.ZK3.Honest.Trial.Domain.factored u).2 ≠ 0 := by
  -- `Domain.factored u = Domain.power (128 + 512 * rev 21 u)`.
  -- Raising to 2^23 yields `Domain.power (2^30 + 2^32 * rev 21 u) = Domain.power (2^30) = (-1, 0)`,
  -- whereas any circle point with x = 0 or y = 0 satisfies P^4 = (1, 0), hence P^(2^23) = (1, 0).
  let mulC := V2.ZK3.Honest.Trial.Domain.mul
  let powC := circlePowC
  have hmul_comm : ∀ a b : M × M, mulC a b = mulC b a := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    simp only [mulC, V2.ZK3.Honest.Trial.Domain.mul, Prod.mk.injEq]; constructor <;> ring
  have hmul_assoc : ∀ a b c : M × M, mulC (mulC a b) c = mulC a (mulC b c) :=
    fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
      simp only [mulC, V2.ZK3.Honest.Trial.Domain.mul, Prod.mk.injEq]; constructor <;> ring
  have hmul_one : ∀ a : M × M, mulC a (1, 0) = a := fun ⟨a1, a2⟩ => by
    simp [mulC, V2.ZK3.Honest.Trial.Domain.mul]
  have hmul_circle : ∀ a b : M × M, a.1 ^ 2 + a.2 ^ 2 = 1 → b.1 ^ 2 + b.2 ^ 2 = 1 →
      (mulC a b).1 ^ 2 + (mulC a b).2 ^ 2 = 1 := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb => by
    simp only [mulC, V2.ZK3.Honest.Trial.Domain.mul]
    linear_combination b1 ^ 2 * ha + b2 ^ 2 * ha + hb
  have hg_circ : V2.ZK3.Honest.Trial.Domain.g.1 ^ 2 + V2.ZK3.Honest.Trial.Domain.g.2 ^ 2 = 1 := by
    unfold V2.ZK3.Honest.Trial.Domain.g; decide
  have hpower_eq : ∀ n : ℕ, V2.ZK3.Honest.Trial.Domain.power n = powC V2.ZK3.Honest.Trial.Domain.g n := by
    intro n; induction n with
    | zero => exact (circlePowC_zero _).symm
    | succ m ih =>
      rw [V2.ZK3.Honest.Trial.Domain.power.eq_def]
      dsimp only
      rw [ih]; exact (circlePowC_succ _ _).symm
  have hpow_add_gen : ∀ (P : M × M) (a b : ℕ), mulC (powC P a) (powC P b) = powC P (a + b) := by
    intro P a b; induction b with
    | zero => simp only [powC, circlePowC_zero, hmul_one, Nat.add_zero]
    | succ b ihb =>
      dsimp only [powC] at ihb ⊢
      rw [circlePowC_succ, Nat.add_succ, circlePowC_succ]
      change mulC (circlePowC P a) (mulC (circlePowC P b) P) = mulC (circlePowC P (a + b)) P
      rw [← hmul_assoc, ihb]
  have hpow_mul_gen : ∀ (P : M × M) (a b : ℕ), powC (powC P a) b = powC P (a * b) := by
    intro P a b; induction b with
    | zero => simp only [powC, circlePowC_zero, Nat.mul_zero]
    | succ b ihb =>
      dsimp only [powC] at ihb ⊢
      rw [circlePowC_succ, Nat.mul_succ]
      change mulC (circlePowC (circlePowC P a) b) (circlePowC P a) = circlePowC P (a * b + a)
      rw [ihb]; exact hpow_add_gen P (a * b) a
  have hpow_circ : ∀ (P : M × M), P.1 ^ 2 + P.2 ^ 2 = 1 → ∀ n, (powC P n).1 ^ 2 + (powC P n).2 ^ 2 = 1 := by
    intro P hP n; induction n with
    | zero =>
      dsimp only [powC]; rw [circlePowC_zero]; norm_num
    | succ n ihn =>
      dsimp only [powC] at ihn ⊢; rw [circlePowC_succ]
      exact hmul_circle _ _ ihn hP
  have hpow2_30_c : powC V2.ZK3.Honest.Trial.Domain.g (2 ^ 30) = (-1, 0) := by
    have hpow_add : ∀ a b : ℕ, mulC (powC V2.ZK3.Honest.Trial.Domain.g a)
        (powC V2.ZK3.Honest.Trial.Domain.g b) = powC V2.ZK3.Honest.Trial.Domain.g (a + b) :=
      hpow_add_gen V2.ZK3.Honest.Trial.Domain.g
    have hdoub : ∀ n, powC V2.ZK3.Honest.Trial.Domain.g (2 ^ (n + 1)) =
        mulC (powC V2.ZK3.Honest.Trial.Domain.g (2 ^ n)) (powC V2.ZK3.Honest.Trial.Domain.g (2 ^ n)) := fun n => by
      rw [hpow_add, ← two_mul, ← pow_succ']
    let sqN : ℕ × ℕ → ℕ × ℕ := fun a =>
      ((a.1 * a.1 + (2147483647 - (a.2 * a.2) % 2147483647)) % 2147483647,
       (2 * a.1 * a.2) % 2147483647)
    have hsq_cast : ∀ a : ℕ × ℕ,
        mulC ((a.1 : M), (a.2 : M)) ((a.1 : M), (a.2 : M)) = (((sqN a).1 : M), ((sqN a).2 : M)) := by
      intro ⟨x, y⟩
      have hpM : ((2147483647 : ℕ) : M) = 0 := by unfold M; exact ZMod.natCast_self 2147483647
      have hmod : ∀ n : ℕ, ((n % 2147483647 : ℕ) : M) = (n : M) := fun n => by
        unfold M; exact ZMod.natCast_mod n 2147483647
      have hle : (y * y) % 2147483647 ≤ 2147483647 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
      apply Prod.ext
      · change (x : M) * (x : M) - (y : M) * (y : M) = ((sqN (x, y)).1 : M)
        dsimp only [sqN]; rw [hmod, Nat.cast_add, Nat.cast_sub hle, hpM, hmod, Nat.cast_mul, Nat.cast_mul]; ring
      · change (x : M) * (y : M) + (y : M) * (x : M) = ((sqN (x, y)).2 : M)
        dsimp only [sqN]; rw [hmod, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hiter : ∀ k : ℕ,
        powC V2.ZK3.Honest.Trial.Domain.g (2 ^ k) =
          (((sqN^[k] (2, 1268011823)).1 : M), ((sqN^[k] (2, 1268011823)).2 : M)) := by
      intro k; induction k with
      | zero =>
        change circlePowC V2.ZK3.Honest.Trial.Domain.g 1 = _
        rw [circlePowC_succ, circlePowC_zero]
        simp only [Function.iterate_zero_apply, V2.ZK3.Honest.Trial.Domain.mul, V2.ZK3.Honest.Trial.Domain.g]
        exact Prod.ext (by decide) (by decide)
      | succ k ih => rw [hdoub, ih, hsq_cast, Function.iterate_succ_apply']
    have h5 : sqN^[5] (2, 1268011823) = (334835419, 1444967316) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; norm_num [sqN]
    have h10 : sqN^[5] (334835419, 1444967316) = (1022251061, 788094511) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; norm_num [sqN]
    have h15 : sqN^[5] (1022251061, 788094511) = (1389168750, 838891026) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; norm_num [sqN]
    have h20 : sqN^[5] (1389168750, 838891026) = (996212859, 1140996376) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; norm_num [sqN]
    have h25 : sqN^[5] (996212859, 1140996376) = (579625837, 1690787918) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; norm_num [sqN]
    have h30_step : sqN^[5] (579625837, 1690787918) = (2147483646, 0) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; norm_num [sqN]
    have h30 : sqN^[30] (2, 1268011823) = (2147483646, 0) := by
      have hsum : (30 : ℕ) = 5 + (5 + (5 + (5 + (5 + 5)))) := by norm_num
      rw [hsum, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_add_apply,
          h5, h10, h15, h20, h25, h30_step]
    rw [hiter 30, h30]
    refine Prod.ext ?_ (by simp)
    change ((2147483646 : ℕ) : M) = -1
    have hpM : ((2147483647 : ℕ) : M) = 0 := by unfold M; exact ZMod.natCast_self 2147483647
    have hadd : ((2147483646 : ℕ) : M) + 1 = ((2147483647 : ℕ) : M) := by
      rw [← Nat.cast_one, ← Nat.cast_add]
    have h0 : ((2147483646 : ℕ) : M) + 1 = 0 := hadd.trans hpM
    exact eq_neg_of_add_eq_zero_left h0
  have hpow2_31 : powC V2.ZK3.Honest.Trial.Domain.g (2 ^ 31) = (1, 0) := by
    have h31 : (2 ^ 31 : ℕ) = 2 ^ 30 + 2 ^ 30 := by ring
    rw [h31, ← hpow_add_gen, hpow2_30_c]
    simp [mulC, V2.ZK3.Honest.Trial.Domain.mul]
  let k := V2.ZK3.Honest.Trial.Domain.rev 21 u
  let P := V2.ZK3.Honest.Trial.Domain.factored u
  have hP_eq : P = powC V2.ZK3.Honest.Trial.Domain.g (128 + 512 * k) := by
    change V2.ZK3.Honest.Trial.Domain.factored u = _
    rw [V2.ZK3.Honest.Trial.Domain.tables u]
    unfold V2.ZK3.Honest.Trial.Domain.direct
    exact hpower_eq _
  have hP_circ : P.1 ^ 2 + P.2 ^ 2 = 1 := by rw [hP_eq]; exact hpow_circ _ hg_circ _
  have hP_23 : powC P (2 ^ 23) = (-1, 0) := by
    rw [hP_eq, hpow_mul_gen]
    have hexp : (128 + 512 * k) * 2 ^ 23 = 2 ^ 30 + 2 ^ 31 * (2 * k) := by ring
    rw [hexp, ← hpow_add_gen, ← hpow_mul_gen, hpow2_31, hpow2_30_c]
    have hone : ∀ n, powC (1, 0) n = (1, 0) := fun n => by
      induction n with
      | zero => exact circlePowC_zero _
      | succ n ih =>
      dsimp only [powC] at ih ⊢; rw [circlePowC_succ, ih]; exact hmul_one (1, 0)
    rw [hone, hmul_one]
  have hne : (-1 : M) ≠ 1 := by
    intro h
    have h2 : (2 : M) = 0 := by linear_combination -h
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_zero] at hv
    have h2v : (2 : M).val = 2 := by
      change (2 % p : ℕ) = 2; unfold p; norm_num
    omega
  have hone : ∀ n, powC (1, 0) n = (1, 0) := fun n => by
    induction n with
    | zero => exact circlePowC_zero _
    | succ n ih =>
      dsimp only [powC] at ih ⊢; rw [circlePowC_succ, ih]; exact hmul_one (1, 0)
  constructor
  · intro hx0
    have h4 : powC P 4 = (1, 0) := by
      have hy2 : P.2 ^ 2 = 1 := by rw [hx0] at hP_circ; simpa using hP_circ
      have h4_eq : powC P 4 = (P.2 ^ 4, 0) := by
        simp only [powC, circlePowC_succ, circlePowC_zero, V2.ZK3.Honest.Trial.Domain.mul, Prod.mk.injEq]
        change P.1 = 0 at hx0
        constructor <;> rw [hx0] <;> ring
      rw [h4_eq]; exact Prod.ext (by rw [show P.2 ^ 4 = (P.2 ^ 2) ^ 2 by ring, hy2, one_pow]) rfl
    have h23 : powC P (2 ^ 23) = (1, 0) := by
      rw [show (2 ^ 23 : ℕ) = 4 * 2 ^ 21 by ring, ← hpow_mul_gen, h4]; exact hone _
    rw [hP_23] at h23; exact hne (congrArg Prod.fst h23)
  · intro hy0
    have h2 : powC P 2 = (1, 0) := by
      have hx2 : P.1 ^ 2 = 1 := by rw [hy0] at hP_circ; simpa using hP_circ
      have h2_eq : powC P 2 = (P.1 ^ 2, 0) := by
        simp only [powC, circlePowC_succ, circlePowC_zero, V2.ZK3.Honest.Trial.Domain.mul, Prod.mk.injEq]
        change P.2 = 0 at hy0
        constructor <;> rw [hy0] <;> ring
      rw [h2_eq]; exact Prod.ext hx2 rfl
    have h23 : powC P (2 ^ 23) = (1, 0) := by
      rw [show (2 ^ 23 : ℕ) = 2 * 2 ^ 22 by ring, ← hpow_mul_gen, h2]; exact hone _
    rw [hP_23] at h23; exact hne (congrArg Prod.fst h23)

theorem phi_inverse_unit_col_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y)
    (k : Usize) (hk : k.val < 4) :
    ∃ a : Array M31 4#usize,
      f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut
        (x, y) k = Result.ok (a, (x, y)) ∧
      (∀ s : Fin 4, CanonM31 (a.val[s.val]'(by rw [a.property]; exact s.isLt))) ∧
      (∀ s : Fin 4, absM31 (a.val[s.val]'(by rw [a.property]; exact s.isLt)) =
        unitColsM (absM31 x) (absM31 y) ⟨k.val, hk⟩ s) := by
  have h0c : CanonM31 aspis_core.field.M31.ZERO := by
    unfold CanonM31 aspis_core.field.M31.ZERO; decide
  have h1c : CanonM31 aspis_core.field.M31.ONE := by
    unfold CanonM31 aspis_core.field.M31.ONE; decide
  have h0a : absM31 aspis_core.field.M31.ZERO = 0 := by simp [absM31, aspis_core.field.M31.ZERO]
  have h1a : absM31 aspis_core.field.M31.ONE = 1 := by simp [absM31, aspis_core.field.M31.ONE]
  obtain ⟨e1, he1_ok, he1_v⟩ := array_update_ok (Array.repeat 4#usize aspis_core.field.M31.ZERO) k
    aspis_core.field.M31.ONE (by rw [Array.repeat_val, List.length_replicate]; exact hk)
  have hlen4 : e1.val.length = 4 := e1.property
  have he1_c : ∀ idx (hidx : idx < 4), CanonM31 (e1.val[idx]'(by omega)) := by
    intro idx hidx; simp only [he1_v]
    by_cases h : idx = k.val
    · subst h; simp [h1c]
    · rw [List.getElem_set_ne (Ne.symm h) _]
      simp only [Array.repeat_val, List.getElem_replicate, h0c]
  have he1_a : ∀ idx (hidx : idx < 4),
      absM31 (e1.val[idx]'(by omega)) = if idx = k.val then 1 else 0 := by
    intro idx hidx; simp only [he1_v]
    by_cases h : idx = k.val
    · subst h; simp [h1a]
    · rw [List.getElem_set_ne (Ne.symm h) _]
      simp only [Array.repeat_val, List.getElem_replicate, h0a, h, ↓reduceIte]
  have hg0 := array_index_ok e1 0#usize (by rw [hlen4]; decide)
  have hg1 := array_index_ok e1 1#usize (by rw [hlen4]; decide)
  have hg2 := array_index_ok e1 2#usize (by rw [hlen4]; decide)
  have hg3 := array_index_ok e1 3#usize (by rw [hlen4]; decide)
  let h0 := e1.val[0]'(by omega); let h1 := e1.val[1]'(by omega)
  let h2 := e1.val[2]'(by omega); let h3 := e1.val[3]'(by omega)
  obtain ⟨a, ha_ok, ca, aa⟩ := m31_mul_refines y h1 hy (he1_c 1 (by decide))
  obtain ⟨b, hb_ok, cb, ab⟩ := m31_mul_refines x h2 hx (he1_c 2 (by decide))
  obtain ⟨t, ht_ok, ct, at_⟩ := m31_mul_refines x y hx hy
  obtain ⟨c, hc_ok, cc, ac⟩ := m31_mul_refines t h3 ct (he1_c 3 (by decide))
  obtain ⟨t1, ht1_ok, ct1, at1⟩ := m31_add_refines h0 a (he1_c 0 (by decide)) ca
  obtain ⟨t2, ht2_ok, ct2, at2⟩ := m31_add_refines t1 b ct1 cb
  obtain ⟨t3, ht3_ok, ct3, at3⟩ := m31_add_refines t2 c ct2 cc
  obtain ⟨t4, ht4_ok, ct4, at4⟩ := m31_sub_refines h0 a (he1_c 0 (by decide)) ca
  obtain ⟨t5, ht5_ok, ct5, at5⟩ := m31_add_refines t4 b ct4 cb
  obtain ⟨t6, ht6_ok, ct6, at6⟩ := m31_sub_refines t5 c ct5 cc
  obtain ⟨t7, ht7_ok, ct7, at7⟩ := m31_sub_refines t4 b ct4 cb
  obtain ⟨t8, ht8_ok, ct8, at8⟩ := m31_add_refines t7 c ct7 cc
  obtain ⟨t9, ht9_ok, ct9, at9⟩ := m31_sub_refines t1 b ct1 cb
  obtain ⟨t10, ht10_ok, ct10, at10⟩ := m31_sub_refines t9 c ct9 cc
  refine ⟨Array.make 4#usize [t3, t6, t8, t10], ?_, ?_, ?_⟩
  · unfold f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut
    dsimp only
    rw [he1_ok]
    refine (bind_ok e1 _).trans ?_
    unfold aspis_core.r0.fold.phi_inverse
    rw [hg0, bind_ok, hg1, bind_ok, hg2, bind_ok, hg3, bind_ok]
    change Std.bind (do
      let a' ← aspis_core.field.M31.mul y h1
      let b' ← aspis_core.field.M31.mul x h2
      let t' ← aspis_core.field.M31.mul x y
      let c' ← aspis_core.field.M31.mul t' h3
      let t1' ← aspis_core.field.M31.add h0 a'
      let t2' ← aspis_core.field.M31.add t1' b'
      let t3' ← aspis_core.field.M31.add t2' c'
      let t4' ← aspis_core.field.M31.sub h0 a'
      let t5' ← aspis_core.field.M31.add t4' b'
      let t6' ← aspis_core.field.M31.sub t5' c'
      let t7' ← aspis_core.field.M31.sub t4' b'
      let t8' ← aspis_core.field.M31.add t7' c'
      let t9' ← aspis_core.field.M31.sub t1' b'
      let t10' ← aspis_core.field.M31.sub t9' c'
      Result.ok (Array.make 4#usize [t3', t6', t8', t10'])) _ = _
    rw [ha_ok, bind_ok, hb_ok, bind_ok, ht_ok, bind_ok, hc_ok, bind_ok,
        ht1_ok, bind_ok, ht2_ok, bind_ok, ht3_ok, bind_ok, ht4_ok, bind_ok,
        ht5_ok, bind_ok, ht6_ok, bind_ok, ht7_ok, bind_ok, ht8_ok, bind_ok,
        ht9_ok, bind_ok, ht10_ok, bind_ok]
    exact bind_ok _ _
  · intro s; fin_cases s <;> [exact ct3; exact ct6; exact ct8; exact ct10]
  · intro s
    have hh0 := he1_a 0 (by decide); have hh1 := he1_a 1 (by decide)
    have hh2 := he1_a 2 (by decide); have hh3 := he1_a 3 (by decide)
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3) with hk0 | hk0 | hk0 | hk0 <;>
      fin_cases s <;>
      simp [unitColsM, hk0, at3, at2, at1, at6, at5, at4, at8, at7, at10, at9, aa, ab, ac, at_,
            hh0, hh1, hh2, hh3, h0, h1, h2, h3]

private theorem vec_deref_val_rg {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val _ _

private theorem vec_deref_mut_val_rg {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref_mut v).1.val = v.val := rfl

/-! ### 4. M31 Gaussian elimination (`subtract_m31`, `normalise_m31`, `m31_insert_col`, `m31_rank_subset`) -/

/-- Convert a length-`n` list of `M31` scalars to a vector in `Fin n → M`. -/
def m31ListToVec (n : ℕ) (l : List M31) (hl : l.length = n) : Fin n → M :=
  fun i => absM31 (l[i.val]'(by omega))

/-- Echelon-basis invariant for `m31_insert_col` / `m31_rank_subset`. -/
structure M31BasisInv (n : ℕ) (basis : alloc.vec.Vec (alloc.vec.Vec M31))
    (used : Slice Bool) (rank : Usize) (S : Submodule M (Fin n → M)) : Prop where
  hlen_b : basis.val.length = n
  hlen_r : ∀ (p : ℕ) (hp : p < basis.val.length), (basis.val[p]'hp).val.length = n
  hcan_b : ∀ (p : ℕ) (hp : p < basis.val.length) (i : ℕ) (hi : i < (basis.val[p]'hp).val.length),
    CanonM31 ((basis.val[p]'hp).val[i]'hi)
  hlen_u : used.val.length = n
  hrank_le : rank.val ≤ n
  hmem : ∀ (p : Fin n), used.val[p.val]'(by omega) = true →
    m31ListToVec n (basis.val[p.val]'(by omega)).val (hlen_r p.val (by omega)) ∈ S
  hpivot : ∀ (p : Fin n), used.val[p.val]'(by omega) = true →
    m31ListToVec n (basis.val[p.val]'(by omega)).val (hlen_r p.val (by omega)) p = 1
  hzero : ∀ (p : Fin n), used.val[p.val]'(by omega) = true →
    ∀ (q : Fin n), q.val < p.val →
      m31ListToVec n (basis.val[p.val]'(by omega)).val (hlen_r p.val (by omega)) q = 0
  hspan : S = Submodule.span M
    { v : Fin n → M | ∃ (p : Fin n), used.val[p.val]'(by omega) = true ∧
      v = m31ListToVec n (basis.val[p.val]'(by omega)).val (hlen_r p.val (by omega)) }
  hrank_eq : rank.val = Module.finrank M S

/-- Any strictly upper-triangular family of vectors with distinct leading-1 pivots is linearly independent. -/
private theorem upper_tri_linearIndependent {K : Type} [Field K] {n : ℕ}
    {I : Type} (piv : I → Fin n) (hpiv_inj : Function.Injective piv)
    (v : I → (Fin n → K))
    (h1 : ∀ i, v i (piv i) = 1)
    (h0 : ∀ i (q : Fin n), q.val < (piv i).val → v i q = 0) :
    LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  let nz := s.filter (fun i => g i ≠ 0)
  have hnz_ne : nz.Nonempty := by
    obtain ⟨i, his, hgi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨his, hgi⟩⟩
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image nz (fun i => (piv i).val) hnz_ne
  have hi0_s : i0 ∈ s := (Finset.mem_filter.mp hi0_mem).1
  have hi0_nz : g i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
  have heval := congrFun hsum (piv i0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single i0] at heval
  · rw [h1 i0, mul_one] at heval; exact hi0_nz heval
  · intro i his hne_i
    by_cases hgi : g i = 0
    · simp [hgi]
    · have hi_nz : i ∈ nz := Finset.mem_filter.mpr ⟨his, hgi⟩
      have hle := hi0_min i hi_nz
      have hlt : (piv i0).val < (piv i).val := by
        have hne_p : piv i0 ≠ piv i := fun h => hne_i (hpiv_inj h.symm)
        have : (piv i0).val ≠ (piv i).val := fun h => hne_p (Fin.ext h)
        omega
      rw [h0 i (piv i0) hlt, mul_zero]
  · intro h; exact (h hi0_s).elim

private theorem subtract_m31_refines (n : ℕ) (hn : n ≤ 256)
    (col pivot : Slice M31) (hcol : col.val.length = n) (hpiv : pivot.val.length = n)
    (hcol_c : ∀ (i : ℕ) (hi : i < col.val.length), CanonM31 (col.val[i]'hi))
    (hpiv_c : ∀ (i : ℕ) (hi : i < pivot.val.length), CanonM31 (pivot.val[i]'hi))
    (p : Usize) (hp : p.val ≤ n) (factor : M31) (hfac : CanonM31 factor) :
    ∃ col' : Slice M31,
      f5w24_rank.subtract_m31 col pivot p factor = Result.ok col' ∧
      ∃ (_ : col'.val.length = n),
      (∀ (i : ℕ) (hi : i < col'.val.length), CanonM31 (col'.val[i]'hi)) ∧
      ∀ (i : Fin n),
        absM31 (col'.val[i.val]'(by omega)) =
          if p.val ≤ i.val then
            absM31 (col.val[i.val]'(by omega)) - absM31 factor * absM31 (pivot.val[i.val]'(by omega))
          else absM31 (col.val[i.val]'(by omega)) := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (hi : i.val + rem = n) (hp_i : p.val ≤ i.val)
      (cur : Slice M31) (hcur : cur.val.length = n)
      (hcur_c : ∀ (t : ℕ) (ht : t < cur.val.length), CanonM31 (cur.val[t]'ht))
      (hcur_v : ∀ (t : Fin n),
        absM31 (cur.val[t.val]'(by omega)) =
          if p.val ≤ t.val ∧ t.val < i.val then
            absM31 (col.val[t.val]'(by omega)) - absM31 factor * absM31 (pivot.val[t.val]'(by omega))
          else absM31 (col.val[t.val]'(by omega))),
      ∃ col' : Slice M31,
        f5w24_rank.subtract_m31_loop { start := i, «end» := Slice.len col } cur pivot factor = Result.ok col' ∧
        ∃ (_ : col'.val.length = n),
        (∀ (t : ℕ) (ht : t < col'.val.length), CanonM31 (col'.val[t]'ht)) ∧
        ∀ (t : Fin n),
          absM31 (col'.val[t.val]'(by omega)) =
            if p.val ≤ t.val then
              absM31 (col.val[t.val]'(by omega)) - absM31 factor * absM31 (pivot.val[t.val]'(by omega))
            else absM31 (col.val[t.val]'(by omega)) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hp_i cur hcur hcur_c hcur_v
      refine ⟨cur, ?_, hcur, hcur_c, fun t => by
        rw [hcur_v t]; simp only [show t.val < i.val by omega, and_true]⟩
      unfold f5w24_rank.subtract_m31_loop; rw [loop]; dsimp only
      unfold f5w24_rank.subtract_m31_loop.body
      rw [usize_range_next_done _ _ (by change ¬ i.val < col.val.length; omega), prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi hp_i cur hcur hcur_c hcur_v
      have hilt : i.val < n := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt i (Slice.len col) (by change i.val < col.val.length; omega)
      have hgc := slice_index_ok cur i (by omega)
      have hgp := slice_index_ok pivot i (by omega)
      obtain ⟨m2, hm2, cm2, am2⟩ := m31_mul_refines factor (pivot.val[i.val]'(by omega)) hfac (hpiv_c i.val (by omega))
      obtain ⟨m3, hm3, cm3, am3⟩ := m31_sub_refines (cur.val[i.val]'(by omega)) m2 (hcur_c i.val (by omega)) cm2
      obtain ⟨cur1, hup, hcur1_v⟩ := slice_update_ok cur i m3 (by omega)
      have hcur1_len : cur1.val.length = n := by rw [hcur1_v, List.length_set, hcur]
      have hcur1_c : ∀ (t : ℕ) (ht : t < cur1.val.length), CanonM31 (cur1.val[t]'ht) := by
        intro t ht; simp only [hcur1_v]
        by_cases hti : t = i.val
        · subst hti; simp [cm3]
        · rw [List.getElem_set_ne (Ne.symm hti) _]; exact hcur_c t (by omega)
      have hcur1_val : ∀ (t : Fin n),
          absM31 (cur1.val[t.val]'(by omega)) =
            if p.val ≤ t.val ∧ t.val < i1.val then
              absM31 (col.val[t.val]'(by omega)) - absM31 factor * absM31 (pivot.val[t.val]'(by omega))
            else absM31 (col.val[t.val]'(by omega)) := by
        intro t; simp only [hcur1_v]
        by_cases hti : t.val = i.val
        · simp only [hti, List.getElem_set_self]
          have hcond : p.val ≤ i.val ∧ i.val < i1.val := by change p.val ≤ i.val ∧ i.val < i.val + 1; omega
          rw [ite_eq_left hcond, am3, am2]
          have hprev := hcur_v ⟨i.val, hilt⟩
          rw [ite_eq_right (by dsimp only; omega)] at hprev; rw [hprev]
        · rw [List.getElem_set_ne (Ne.symm hti) _, hcur_v t]
          have hiff : (p.val ≤ t.val ∧ t.val < i.val) ↔ (p.val ≤ t.val ∧ t.val < i1.val) := by
            change _ ↔ p.val ≤ t.val ∧ t.val < i.val + 1; omega
          by_cases h : p.val ≤ t.val ∧ t.val < i.val
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      obtain ⟨col', hrest, hlen', hc', hv'⟩ :=
        ih i1 (by change i.val + 1 + rem = n; omega) (by change p.val ≤ i.val + 1; omega) cur1 hcur1_len hcur1_c hcur1_val
      refine ⟨col', ?_, hlen', hc', hv'⟩
      have hbody : f5w24_rank.subtract_m31_loop.body pivot factor { start := i, «end» := Slice.len col } cur =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := Slice.len col }, cur1)) := by
        unfold f5w24_rank.subtract_m31_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgc, bind_ok, hgp, bind_ok, hm2, bind_ok, hm3, bind_ok, hup, bind_ok]
      unfold f5w24_rank.subtract_m31_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  unfold f5w24_rank.subtract_m31
  exact hloop (n - p.val) p (by omega) le_rfl col hcol hcol_c (fun t => by rw [ite_eq_right (by omega)])

private theorem normalise_m31_refines (n : ℕ) (hn : n ≤ 256)
    (col : Slice M31) (hcol : col.val.length = n)
    (hcol_c : ∀ (i : ℕ) (hi : i < col.val.length), CanonM31 (col.val[i]'hi))
    (p : Usize) (hp : p.val ≤ n) (inv : M31) (hinv : CanonM31 inv) :
    ∃ col' : Slice M31,
      f5w24_rank.normalise_m31 col p inv = Result.ok col' ∧
      ∃ (_ : col'.val.length = n),
      (∀ (i : ℕ) (hi : i < col'.val.length), CanonM31 (col'.val[i]'hi)) ∧
      ∀ (i : Fin n),
        absM31 (col'.val[i.val]'(by omega)) =
          if p.val ≤ i.val then absM31 (col.val[i.val]'(by omega)) * absM31 inv
          else absM31 (col.val[i.val]'(by omega)) := by
  have hloop : ∀ (rem : ℕ) (i : Usize) (hi : i.val + rem = n) (hp_i : p.val ≤ i.val)
      (cur : Slice M31) (hcur : cur.val.length = n)
      (hcur_c : ∀ (t : ℕ) (ht : t < cur.val.length), CanonM31 (cur.val[t]'ht))
      (hcur_v : ∀ (t : Fin n),
        absM31 (cur.val[t.val]'(by omega)) =
          if p.val ≤ t.val ∧ t.val < i.val then absM31 (col.val[t.val]'(by omega)) * absM31 inv
          else absM31 (col.val[t.val]'(by omega))),
      ∃ col' : Slice M31,
        f5w24_rank.normalise_m31_loop { start := i, «end» := Slice.len col } cur inv = Result.ok col' ∧
        ∃ (_ : col'.val.length = n),
        (∀ (t : ℕ) (ht : t < col'.val.length), CanonM31 (col'.val[t]'ht)) ∧
        ∀ (t : Fin n),
          absM31 (col'.val[t.val]'(by omega)) =
            if p.val ≤ t.val then absM31 (col.val[t.val]'(by omega)) * absM31 inv
            else absM31 (col.val[t.val]'(by omega)) := by
    intro rem; induction rem with
    | zero =>
      intro i hi _ cur hcur hcur_c hcur_v
      refine ⟨cur, ?_, hcur, hcur_c, fun t => by
        rw [hcur_v t]; simp only [show t.val < i.val by omega, and_true]⟩
      unfold f5w24_rank.normalise_m31_loop; rw [loop]; dsimp only
      unfold f5w24_rank.normalise_m31_loop.body
      rw [usize_range_next_done _ _ (by change ¬ i.val < col.val.length; omega), prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro i hi hp_i cur hcur hcur_c hcur_v
      have hilt : i.val < n := by omega
      let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt i (Slice.len col) (by change i.val < col.val.length; omega)
      have hgc := slice_index_ok cur i (by omega)
      obtain ⟨m1, hm1, cm1, am1⟩ := m31_mul_refines (cur.val[i.val]'(by omega)) inv (hcur_c i.val (by omega)) hinv
      obtain ⟨cur1, hup, hcur1_v⟩ := slice_update_ok cur i m1 (by omega)
      have hcur1_len : cur1.val.length = n := by rw [hcur1_v, List.length_set, hcur]
      have hcur1_c : ∀ (t : ℕ) (ht : t < cur1.val.length), CanonM31 (cur1.val[t]'ht) := by
        intro t ht; simp only [hcur1_v]
        by_cases hti : t = i.val
        · subst hti; simp [cm1]
        · rw [List.getElem_set_ne (Ne.symm hti) _]; exact hcur_c t (by omega)
      have hcur1_val : ∀ (t : Fin n),
          absM31 (cur1.val[t.val]'(by omega)) =
            if p.val ≤ t.val ∧ t.val < i1.val then absM31 (col.val[t.val]'(by omega)) * absM31 inv
            else absM31 (col.val[t.val]'(by omega)) := by
        intro t; simp only [hcur1_v]
        by_cases hti : t.val = i.val
        · simp only [hti, List.getElem_set_self]
          have hcond : p.val ≤ i.val ∧ i.val < i1.val := by change p.val ≤ i.val ∧ i.val < i.val + 1; omega
          rw [ite_eq_left hcond, am1]
          have hprev := hcur_v ⟨i.val, hilt⟩
          rw [ite_eq_right (by dsimp only; omega)] at hprev; rw [hprev]
        · rw [List.getElem_set_ne (Ne.symm hti) _, hcur_v t]
          have hiff : (p.val ≤ t.val ∧ t.val < i.val) ↔ (p.val ≤ t.val ∧ t.val < i1.val) := by
            change _ ↔ p.val ≤ t.val ∧ t.val < i.val + 1; omega
          by_cases h : p.val ≤ t.val ∧ t.val < i.val
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      obtain ⟨col', hrest, hlen', hc', hv'⟩ :=
        ih i1 (by change i.val + 1 + rem = n; omega) (by change p.val ≤ i.val + 1; omega) cur1 hcur1_len hcur1_c hcur1_val
      refine ⟨col', ?_, hlen', hc', hv'⟩
      have hbody : f5w24_rank.normalise_m31_loop.body inv { start := i, «end» := Slice.len col } cur =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := Slice.len col }, cur1)) := by
        unfold f5w24_rank.normalise_m31_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgc, bind_ok, hm1, bind_ok, hup, bind_ok]
      unfold f5w24_rank.normalise_m31_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  unfold f5w24_rank.normalise_m31
  exact hloop (n - p.val) p (by omega) le_rfl col hcol hcol_c (fun t => by rw [ite_eq_right (by omega)])


private theorem m31_eq_zero_refines (x : M31) (hx : CanonM31 x) :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x aspis_core.field.M31.ZERO =
      Result.ok (decide (absM31 x = 0)) := by
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq aspis_core.field.M31.ZERO
  apply congrArg Result.ok
  apply decide_eq_decide.mpr
  constructor
  · intro h; subst h; simp [absM31]
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero] at hv
    unfold absM31 at hv
    rw [ZMod.val_natCast_of_lt hx] at hv
    exact UScalar.val_eq_imp _ _ hv

private theorem m31_codefield_try_inv_refines (x : M31) (hx : CanonM31 x) (hne : absM31 x ≠ 0) :
    ∃ inv : M31,
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.try_inv x = Result.ok (some inv) ∧
      CanonM31 inv ∧ absM31 inv = (absM31 x)⁻¹ := by
  obtain ⟨inv, hinv, cinv, ainv⟩ := m31_try_inv_refines x hx hne
  refine ⟨inv, ?_, cinv, ainv⟩
  unfold aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.try_inv
  rw [m31_eq_zero_refines x hx, bind_ok, decide_eq_false hne]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_lift]
  have hp2 : (U32.wrapping_sub aspis_core.field.P 2#u32).val = p - 2 := by
    rw [u32_sub_no_wrap _ _ (by rw [emitted_P_val]; unfold p; decide), emitted_P_val]; rfl
  have hcast : (core.convert.num.FromU64U32.from (U32.wrapping_sub aspis_core.field.P 2#u32)).val = p - 2 := by
    change (UScalar.cast .U64 (U32.wrapping_sub aspis_core.field.P 2#u32)).val = p - 2
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change (U32.wrapping_sub aspis_core.field.P 2#u32).val < 2 ^ 64; rw [hp2]; unfold p; decide), hp2]
  obtain ⟨r, hr, cr, ar⟩ := m31_pow_refines x hx (core.convert.num.FromU64U32.from (U32.wrapping_sub aspis_core.field.P 2#u32))
  rw [hr, bind_ok]
  congr 2
  have har_eq : absM31 r = absM31 inv := by
    rw [ar, ainv, hcast]
    have hfermat : (absM31 x) ^ (p - 1) = 1 := by
      have : Fact (Nat.Prime p) := ⟨V2.Sound.prime_p⟩
      exact ZMod.pow_card_sub_one_eq_one hne
    have hmul : absM31 x ^ (p - 2) * absM31 x = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by unfold p; decide]; exact hfermat
    exact mul_right_cancel₀ hne (hmul.trans (inv_mul_cancel₀ hne).symm)
  have hv := congrArg ZMod.val har_eq
  unfold absM31 at hv
  rw [ZMod.val_natCast_of_lt cr, ZMod.val_natCast_of_lt cinv] at hv
  exact UScalar.val_eq_imp _ _ hv

private theorem m31_insert_col_refines (n : ℕ) (hn : n ≤ 256)
    (basis : alloc.vec.Vec (alloc.vec.Vec M31)) (used : Slice Bool) (rank : Usize)
    (S : Submodule M (Fin n → M)) (hinv : M31BasisInv n basis used rank S)
    (col : Slice M31) (hcol : col.val.length = n)
    (hcol_c : ∀ (i : ℕ) (hi : i < col.val.length), CanonM31 (col.val[i]'hi)) :
    let v : Fin n → M := m31ListToVec n col.val hcol
    let S' : Submodule M (Fin n → M) := S ⊔ Submodule.span M {v}
    ∃ (basis' : alloc.vec.Vec (alloc.vec.Vec M31)) (used' : Slice Bool) (rank' : Usize) (col' : Slice M31),
      f5w24_rank.m31_insert_col basis used rank col = Result.ok (basis', used', rank', col') ∧
      col'.val.length = n ∧
      M31BasisInv n basis' used' rank' S' := by
  let v0 : Fin n → M := m31ListToVec n col.val hcol
  let S' : Submodule M (Fin n → M) := S ⊔ Submodule.span M {v0}
  have hloop : ∀ (rem : ℕ) (p : Usize) (hp : p.val + rem = n)
      (cur : Slice M31) (hcur : cur.val.length = n)
      (hcur_c : ∀ (i : ℕ) (hi : i < cur.val.length), CanonM31 (cur.val[i]'hi))
      (hmod : v0 - m31ListToVec n cur.val hcur ∈ S)
      (hzeros : ∀ (q : Fin n), q.val < p.val → m31ListToVec n cur.val hcur q = 0),
      ∃ (basis' : alloc.vec.Vec (alloc.vec.Vec M31)) (used' : Slice Bool) (rank' : Usize) (col' : Slice M31),
        f5w24_rank.m31_insert_col_loop { start := p, «end» := Slice.len col } basis used rank cur =
          Result.ok (basis', used', rank', col') ∧
        col'.val.length = n ∧
        M31BasisInv n basis' used' rank' S' := by
    intro rem; induction rem with
    | zero =>
      intro p hp cur hcur _ hmod hzeros
      have hcur0 : m31ListToVec n cur.val hcur = 0 := by
        funext q; exact hzeros q (by omega)
      have hv0_mem : v0 ∈ S := by rw [hcur0, sub_zero] at hmod; exact hmod
      have hS'_eq : S' = S := sup_eq_left.mpr (Submodule.span_le.mpr (by rintro _ rfl; exact hv0_mem))
      refine ⟨basis, used, rank, cur, ?_, hcur, hS'_eq ▸ hinv⟩
      unfold f5w24_rank.m31_insert_col_loop; rw [loop]; dsimp only
      unfold f5w24_rank.m31_insert_col_loop.body
      rw [usize_range_next_done _ _ (by change ¬ p.val < col.val.length; omega), prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro p hp cur hcur hcur_c hmod hzeros
      have hplt : p.val < n := by omega
      let pf : Fin n := ⟨p.val, hplt⟩
      let p1 : Usize := UScalar.ofNatCore (p.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt p (Slice.len col) (by change p.val < col.val.length; omega)
      have hgf := slice_index_ok cur p (by omega)
      let factor := cur.val[p.val]'(by omega)
      have hfac_c : CanonM31 factor := hcur_c p.val (by omega)
      have heq0 := m31_eq_zero_refines factor hfac_c
      by_cases hfz : absM31 factor = 0
      · have hzeros1 : ∀ (q : Fin n), q.val < p1.val → m31ListToVec n cur.val hcur q = 0 := by
          intro q hq
          by_cases hqp : q.val = p.val
          · have : q = pf := Fin.ext hqp; subst this; exact hfz
          · exact hzeros q (by change q.val < p.val + 1 at hq; omega)
        obtain ⟨basis', used', rank', col', hrest, hcol'l, hinv'⟩ :=
          ih p1 (by change p.val + 1 + rem = n; omega) cur hcur hcur_c hmod hzeros1
        refine ⟨basis', used', rank', col', ?_, hcol'l, hinv'⟩
        have hbody : f5w24_rank.m31_insert_col_loop.body basis used rank
            { start := p, «end» := Slice.len col } cur =
            Result.ok (ControlFlow.cont ({ start := p1, «end» := Slice.len col }, cur)) := by
          unfold f5w24_rank.m31_insert_col_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgf, bind_ok, heq0, bind_ok, decide_eq_true hfz]; rfl
        unfold f5w24_rank.m31_insert_col_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · have hgu := slice_index_ok used p (by rw [hinv.hlen_u]; exact hplt)
        by_cases hup : used.val[p.val]'(by rw [hinv.hlen_u]; exact hplt) = true
        · have hgb := vec_index_ok basis p (by rw [hinv.hlen_b]; exact hplt)
          let bv := basis.val[p.val]'(by rw [hinv.hlen_b]; exact hplt)
          have hbv_len : (alloc.vec.Vec.deref bv).val.length = n := by
            rw [vec_deref_val_rg]; exact hinv.hlen_r p.val (by rw [hinv.hlen_b]; exact hplt)
          have hbv_c : ∀ (i : ℕ) (hi : i < (alloc.vec.Vec.deref bv).val.length),
              CanonM31 ((alloc.vec.Vec.deref bv).val[i]'hi) := by
            intro i hi; simp only [vec_deref_val_rg] at hi ⊢
            exact hinv.hcan_b p.val (by rw [hinv.hlen_b]; exact hplt) i hi
          obtain ⟨cur1, hsub_ok, hcur1_l, hcur1_c, hcur1_v⟩ :=
            subtract_m31_refines n hn cur (alloc.vec.Vec.deref bv) hcur hbv_len hcur_c hbv_c p (by omega) factor hfac_c
          have hcur1_vec : m31ListToVec n cur1.val hcur1_l =
              m31ListToVec n cur.val hcur - absM31 factor •
                m31ListToVec n bv.val (hinv.hlen_r p.val (by rw [hinv.hlen_b]; exact hplt)) := by
            funext q
            change absM31 (cur1.val[q.val]'(by omega)) = _
            rw [hcur1_v q]
            by_cases hqp : p.val ≤ q.val
            · rw [ite_eq_left hqp]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, m31ListToVec, vec_deref_val_rg]
            · rw [ite_eq_right hqp]
              have hbv0 : absM31 (bv.val[q.val]'(by rw [hinv.hlen_r p.val (by rw [hinv.hlen_b]; exact hplt)]; exact q.isLt)) = 0 :=
                hinv.hzero pf hup q (by change q.val < p.val; omega)
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, m31ListToVec, hbv0, mul_zero, sub_zero]
          have hmod1 : v0 - m31ListToVec n cur1.val hcur1_l ∈ S := by
            rw [hcur1_vec, sub_sub_eq_add_sub, add_sub_right_comm]
            exact S.add_mem hmod (S.smul_mem (absM31 factor) (hinv.hmem pf hup))
          have hzeros1 : ∀ (q : Fin n), q.val < p1.val → m31ListToVec n cur1.val hcur1_l q = 0 := by
            intro q hq
            rw [hcur1_vec]
            by_cases hqp : q.val = p.val
            · have : q = pf := Fin.ext hqp; subst this
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              rw [hinv.hpivot pf hup, mul_one]
              exact sub_self _
            · have hqlt : q.val < p.val := by change q.val < p.val + 1 at hq; omega
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              rw [hzeros q hqlt, hinv.hzero pf hup q hqlt, mul_zero, sub_zero]
          obtain ⟨basis', used', rank', col', hrest, hcol'l, hinv'⟩ :=
            ih p1 (by change p.val + 1 + rem = n; omega) cur1 hcur1_l hcur1_c hmod1 hzeros1
          refine ⟨basis', used', rank', col', ?_, hcol'l, hinv'⟩
          have hbody : f5w24_rank.m31_insert_col_loop.body basis used rank
              { start := p, «end» := Slice.len col } cur =
              Result.ok (ControlFlow.cont ({ start := p1, «end» := Slice.len col }, cur1)) := by
            unfold f5w24_rank.m31_insert_col_loop.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hgf, bind_ok, heq0, bind_ok, decide_eq_false hfz]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hgu, bind_ok, hup]; simp only [↓reduceIte]
            rw [hgb, bind_ok, hsub_ok, bind_ok]
          unfold f5w24_rank.m31_insert_col_loop; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · have hup_f : used.val[p.val]'(by rw [hinv.hlen_u]; exact hplt) = false := by
            cases hb : used.val[p.val]'(by rw [hinv.hlen_u]; exact hplt)
            · rfl
            · exact (hup hb).elim
          obtain ⟨inv, hinv_ok, cinv, ainv⟩ := m31_codefield_try_inv_refines factor hfac_c hfz
          obtain ⟨cur1, hnorm_ok, hcur1_l, hcur1_c, hcur1_v⟩ :=
            normalise_m31_refines n hn cur hcur hcur_c p (by omega) inv cinv
          obtain ⟨back_b, hbm_ok, hbm_val⟩ := vec_index_mut_ok basis p (by rw [hinv.hlen_b]; exact hplt)
          let bv := basis.val[p.val]'(by rw [hinv.hlen_b]; exact hplt)
          have hcp := slice_copy_from_slice_ok aspis_core.field.M31.Insts.CoreMarkerCopy
            (alloc.vec.Vec.deref_mut bv).1 cur1 (by
              change bv.val.length = cur1.val.length
              rw [hinv.hlen_r p.val (by rw [hinv.hlen_b]; exact hplt), hcur1_l])
          obtain ⟨used1, hused1_ok, hused1_v⟩ := slice_update_ok used p true (by rw [hinv.hlen_u]; exact hplt)
          let rank1 := Usize.wrapping_add rank 1#usize
          have hrank1_v : rank1.val = rank.val + 1 := usize_add_no_wrap rank 1#usize (by have := hinv.hrank_le; have : (1#usize).val = 1 := rfl; omega)
          let bv1 := (alloc.vec.Vec.deref_mut bv).2 cur1
          have hbv1_v : bv1.val = cur1.val := rfl
          let basis1 := back_b bv1
          have hbasis1_v : basis1.val = basis.val.set p.val bv1 := hbm_val bv1
          have hcur1_vec : m31ListToVec n cur1.val hcur1_l =
              (absM31 factor)⁻¹ • m31ListToVec n cur.val hcur := by
            funext q
            change absM31 (cur1.val[q.val]'(by omega)) = _
            rw [hcur1_v q, ainv]
            by_cases hqp : p.val ≤ q.val
            · rw [ite_eq_left hqp]; simp only [Pi.smul_apply, smul_eq_mul, m31ListToVec, mul_comm]
            · rw [ite_eq_right hqp]
              have hzq : absM31 (cur.val[q.val]'(by omega)) = 0 := hzeros q (by omega)
              simp only [Pi.smul_apply, smul_eq_mul, m31ListToVec, hzq, mul_zero]
          have hcur1_piv : m31ListToVec n cur1.val hcur1_l pf = 1 := by
            rw [hcur1_vec]; simp only [Pi.smul_apply, smul_eq_mul]
            exact inv_mul_cancel₀ hfz
          have hcur1_zero : ∀ (q : Fin n), q.val < p.val → m31ListToVec n cur1.val hcur1_l q = 0 := by
            intro q hq; rw [hcur1_vec]; simp [hzeros q hq]
          have hcur1_mem_S' : m31ListToVec n cur1.val hcur1_l ∈ S' := by
            have hcur_mem : m31ListToVec n cur.val hcur ∈ S' := by
              have hv0_in : v0 ∈ S' := Submodule.mem_sup_right (Submodule.subset_span rfl)
              have hsub_in : v0 - m31ListToVec n cur.val hcur ∈ S' := Submodule.mem_sup_left hmod
              have heq : m31ListToVec n cur.val hcur = v0 - (v0 - m31ListToVec n cur.val hcur) := by abel
              rw [heq]; exact S'.sub_mem hv0_in hsub_in
            rw [hcur1_vec]; exact S'.smul_mem _ hcur_mem
          have hcur1_not_S : m31ListToVec n cur1.val hcur1_l ∉ S := by
            intro hmem
            -- Every vector in S is a linear combination of old basis vectors (none at pivot p).
            rw [hinv.hspan] at hmem
            let oldIdx := { q : Fin n // used.val[q.val]'(by rw [hinv.hlen_u]; exact q.isLt) = true }
            let oldVec : oldIdx → (Fin n → M) := fun q =>
              m31ListToVec n (basis.val[q.val.val]'(by rw [hinv.hlen_b]; exact q.val.isLt)).val
                (hinv.hlen_r q.val.val (by rw [hinv.hlen_b]; exact q.val.isLt))
            have hspan_range : Submodule.span M
                { v : Fin n → M | ∃ (q : Fin n), used.val[q.val]'(by rw [hinv.hlen_u]; exact q.isLt) = true ∧
                  v = m31ListToVec n (basis.val[q.val]'(by rw [hinv.hlen_b]; exact q.isLt)).val
                    (hinv.hlen_r q.val (by rw [hinv.hlen_b]; exact q.isLt)) } =
                Submodule.span M (Set.range oldVec) := by
              congr 1; ext w; constructor
              · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩
              · rintro ⟨⟨q, hq⟩, rfl⟩; exact ⟨q, hq, rfl⟩
            rw [hspan_range] at hmem
            -- Extend `oldVec` by `cur1` at index `pf` (distinct from all `oldIdx` since `used[p] = false`)
            let extIdx := Option oldIdx
            let extPiv : extIdx → Fin n
              | none => pf
              | some q => q.val
            have hext_inj : Function.Injective extPiv := by
              rintro (_ | ⟨q1, hq1⟩) (_ | ⟨q2, hq2⟩) h
              · rfl
              · dsimp [extPiv] at h; have hqp : q2.val = p.val := congrArg Fin.val h.symm
                exact absurd hq2 (by simp [hqp, hup_f])
              · dsimp [extPiv] at h; have hqp : q1.val = p.val := congrArg Fin.val h
                exact absurd hq1 (by simp [hqp, hup_f])
              · simp [extPiv] at h; exact congrArg some (Subtype.ext h)
            let extVec : extIdx → (Fin n → M)
              | none => m31ListToVec n cur1.val hcur1_l
              | some q => oldVec q
            have hli : LinearIndependent M extVec := upper_tri_linearIndependent extPiv hext_inj extVec
              (fun i => by cases i with | none => exact hcur1_piv | some q => exact hinv.hpivot q.val q.property)
              (fun i r hr => by cases i with | none => exact hcur1_zero r hr | some q => exact hinv.hzero q.val q.property r hr)
            rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
            obtain ⟨c, hc⟩ := hmem
            have hlin := linearIndependent_iff'.mp hli
              (insert none (c.support.image some))
              (fun i => match i with | none => -1 | some q => c q)
            have hsum0 : ∑ i ∈ insert none (c.support.image some),
                (match i with | none => (-1 : M) | some q => c q) • extVec i = 0 := by
              rw [Finset.sum_insert (by simp)]
              simp only [extVec, neg_smul, one_smul]
              rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
              have hcsum : ∑ x ∈ c.support, c x • oldVec x = m31ListToVec n cur1.val hcur1_l := by
                simpa [Finsupp.sum] using hc
              rw [hcsum, neg_add_cancel]
            have hneg1 := hlin hsum0 none (Finset.mem_insert_self _ _)
            exact neg_ne_zero.mpr one_ne_zero hneg1
          have hS'_eq : S' = S ⊔ Submodule.span M {m31ListToVec n cur1.val hcur1_l} := by
            apply le_antisymm
            · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
              rintro _ rfl
              have hcur_eq : m31ListToVec n cur.val hcur = absM31 factor • m31ListToVec n cur1.val hcur1_l := by
                rw [hcur1_vec, smul_smul, mul_inv_cancel₀ hfz, one_smul]
              have hv0_eq : v0 = (v0 - m31ListToVec n cur.val hcur) + absM31 factor • m31ListToVec n cur1.val hcur1_l := by
                rw [← hcur_eq]; abel
              rw [hv0_eq]
              exact Submodule.add_mem _ (Submodule.mem_sup_left hmod)
                (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
            · exact sup_le le_sup_left (Submodule.span_le.mpr (by rintro _ rfl; exact hcur1_mem_S'))
          have hfinrank_S' : Module.finrank M S' = rank.val + 1 := by
            rw [hS'_eq]
            have hdisj : S ⊓ Submodule.span M {m31ListToVec n cur1.val hcur1_l} = ⊥ := by
              rw [eq_bot_iff]; rintro w ⟨hwS, hw1⟩
              change w ∈ Submodule.span M {m31ListToVec n cur1.val hcur1_l} at hw1
              rw [Submodule.mem_span_singleton] at hw1
              obtain ⟨a, rfl⟩ := hw1
              by_cases ha : a = 0
              · subst ha; simp
              · exfalso; apply hcur1_not_S
                have := S.smul_mem a⁻¹ hwS
                rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
            have hdim := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span M {m31ListToVec n cur1.val hcur1_l})
            rw [hdisj, finrank_bot, add_zero, ← hinv.hrank_eq] at hdim
            have hne0 : m31ListToVec n cur1.val hcur1_l ≠ 0 := fun h =>
              one_ne_zero (hcur1_piv.symm.trans (congrFun h pf))
            rw [finrank_span_singleton hne0] at hdim
            omega
          have hinv' : M31BasisInv n basis1 used1 rank1 S' := by
            have hbl1 : basis1.val.length = n := by rw [hbasis1_v, List.length_set, hinv.hlen_b]
            have hrl1 : ∀ (q : ℕ) (hq : q < basis1.val.length), (basis1.val[q]'hq).val.length = n := by
              intro q hq; simp only [hbasis1_v]
              by_cases hqp : q = p.val
              · subst hqp; simp [hbv1_v, hcur1_l]
              · rw [List.getElem_set_ne (Ne.symm hqp) _]; exact hinv.hlen_r q (by rw [hinv.hlen_b]; omega)
            have hul1 : used1.val.length = n := by rw [hused1_v, List.length_set, hinv.hlen_u]
            have hrank_le1 : rank1.val ≤ n := by
              rw [hrank1_v, ← hfinrank_S']
              have hle := Submodule.finrank_le S'
              simpa [Module.finrank_pi] using hle
            refine ⟨hbl1, hrl1, ?_, hul1, hrank_le1, ?_, ?_, ?_, ?_, by rw [hrank1_v, hfinrank_S']⟩
            · intro q hq i hi; simp only [hbasis1_v] at hi ⊢
              by_cases hqp : q = p.val
              · subst hqp; simp only [List.getElem_set_self] at hi ⊢; exact hcur1_c i hi
              · simp only [List.getElem_set_ne (Ne.symm hqp) _] at hi ⊢
                exact hinv.hcan_b q (by rw [hinv.hlen_b]; omega) i hi
            · intro q hq
              by_cases hqp : q.val = p.val
              · have heq : m31ListToVec n (basis1.val[q.val]'(by omega)).val (hrl1 q.val (by omega)) =
                    m31ListToVec n cur1.val hcur1_l := by
                  funext r; simp [m31ListToVec, hbasis1_v, hqp, hbv1_v]
                rw [heq]; exact hcur1_mem_S'
              · have hq_old : used.val[q.val]'(by rw [hinv.hlen_u]; exact q.isLt) = true := by
                  simp only [hused1_v, List.getElem_set_ne (Ne.symm hqp) _] at hq; exact hq
                have heq : m31ListToVec n (basis1.val[q.val]'(by omega)).val (hrl1 q.val (by omega)) =
                    m31ListToVec n (basis.val[q.val]'(by rw [hinv.hlen_b]; exact q.isLt)).val
                      (hinv.hlen_r q.val (by rw [hinv.hlen_b]; exact q.isLt)) := by
                  funext r; simp only [m31ListToVec, hbasis1_v, List.getElem_set_ne (Ne.symm hqp) _]
                rw [heq]; exact Submodule.mem_sup_left (hinv.hmem q hq_old)
            · intro q hq
              by_cases hqp : q.val = p.val
              · have hqf : q = pf := Fin.ext hqp; subst hqf
                have heq : m31ListToVec n (basis1.val[pf.val]'(by omega)).val (hrl1 pf.val (by omega)) =
                    m31ListToVec n cur1.val hcur1_l := by
                  funext r; simp [m31ListToVec, hbasis1_v, pf, hbv1_v]
                rw [heq]; exact hcur1_piv
              · have hq_old : used.val[q.val]'(by rw [hinv.hlen_u]; exact q.isLt) = true := by
                  simp only [hused1_v, List.getElem_set_ne (Ne.symm hqp) _] at hq; exact hq
                have heq : m31ListToVec n (basis1.val[q.val]'(by omega)).val (hrl1 q.val (by omega)) =
                    m31ListToVec n (basis.val[q.val]'(by rw [hinv.hlen_b]; exact q.isLt)).val
                      (hinv.hlen_r q.val (by rw [hinv.hlen_b]; exact q.isLt)) := by
                  funext r; simp only [m31ListToVec, hbasis1_v, List.getElem_set_ne (Ne.symm hqp) _]
                rw [heq]; exact hinv.hpivot q hq_old
            · intro q hq r hr
              by_cases hqp : q.val = p.val
              · have heq : m31ListToVec n (basis1.val[q.val]'(by omega)).val (hrl1 q.val (by omega)) =
                    m31ListToVec n cur1.val hcur1_l := by
                  funext s; simp [m31ListToVec, hbasis1_v, hqp, hbv1_v]
                rw [heq]; exact hcur1_zero r (by omega)
              · have hq_old : used.val[q.val]'(by rw [hinv.hlen_u]; exact q.isLt) = true := by
                  simp only [hused1_v, List.getElem_set_ne (Ne.symm hqp) _] at hq; exact hq
                have heq : m31ListToVec n (basis1.val[q.val]'(by omega)).val (hrl1 q.val (by omega)) =
                    m31ListToVec n (basis.val[q.val]'(by rw [hinv.hlen_b]; exact q.isLt)).val
                      (hinv.hlen_r q.val (by rw [hinv.hlen_b]; exact q.isLt)) := by
                  funext s; simp only [m31ListToVec, hbasis1_v, List.getElem_set_ne (Ne.symm hqp) _]
                rw [heq]; exact hinv.hzero q hq_old r hr
            · rw [hS'_eq, hinv.hspan, ← Submodule.span_union]
              congr 1; ext w; constructor
              · rintro (⟨q, hq, rfl⟩ | rfl)
                · have hne : q.val ≠ p.val := fun h => by simp only [h, hup_f, Bool.false_eq_true] at hq
                  refine ⟨q, by simp only [hused1_v, List.getElem_set_ne (Ne.symm hne) _]; exact hq, ?_⟩
                  funext s; simp only [m31ListToVec, hbasis1_v, List.getElem_set_ne (Ne.symm hne) _]
                · refine ⟨pf, by simp [hused1_v, pf], ?_⟩
                  funext s; simp [m31ListToVec, hbasis1_v, pf, hbv1_v]
              · rintro ⟨q, hq, rfl⟩
                by_cases hqp : q.val = p.val
                · right; funext s; simp [m31ListToVec, hbasis1_v, hqp, hbv1_v]
                · left
                  refine ⟨q, by simp only [hused1_v, List.getElem_set_ne (Ne.symm hqp) _] at hq; exact hq, ?_⟩
                  funext s; simp only [m31ListToVec, hbasis1_v, List.getElem_set_ne (Ne.symm hqp) _]
          refine ⟨basis1, used1, rank1, cur1, ?_, hcur1_l, hinv'⟩
          have hbody : f5w24_rank.m31_insert_col_loop.body basis used rank
              { start := p, «end» := Slice.len col } cur =
              Result.ok (ControlFlow.done (basis1, used1, rank1, cur1)) := by
            unfold f5w24_rank.m31_insert_col_loop.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [hgf, bind_ok, heq0, bind_ok, decide_eq_false hfz]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hgu, bind_ok, hup_f]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hinv_ok, bind_ok]
            have hunw : core.option.Option.unwrap (some inv) = Result.ok inv := rfl
            rw [hunw, bind_ok, hnorm_ok, bind_ok, hbm_ok, prod_bind_ok, bind_lift]
            dsimp only [alloc.vec.Vec.deref_mut]
            exact (by
              rw [hcp, bind_ok, hused1_ok, bind_ok, bind_lift] :
                (do
                  let s1 ← core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy
                    (alloc.vec.Vec.deref_mut (basis.val[p.val]'(by rw [hinv.hlen_b]; exact hplt))).1 cur1
                  let used1 ← used.update p true
                  let rank1 ← lift (Usize.wrapping_add rank 1#usize)
                  Result.ok (ControlFlow.done (back_b ((alloc.vec.Vec.deref_mut (basis.val[p.val]'(by rw [hinv.hlen_b]; exact hplt))).2 s1), used1, rank1, cur1))) =
                Result.ok (ControlFlow.done (basis1, used1, rank1, cur1)))
          unfold f5w24_rank.m31_insert_col_loop; rw [loop]; dsimp only
          rw [hbody, bind_ok]
  unfold f5w24_rank.m31_insert_col
  exact hloop n 0#usize (by simp) col hcol hcol_c (by rw [sub_self]; exact S.zero_mem) (fun _ h => by simp at h)

/-- **Headline `f5w24_rank.m31_rank_subset` refinement**: returns the exact `M`-dimension of
the subspace spanned by all `row < 1023` satisfying `predSpec row = true`. -/
theorem m31_rank_subset_refines {T0 : Type}
    (predInst : core.ops.function.Fn T0 Usize Bool) (pred : T0) (predSpec : ℕ → Bool)
    (hpred : ∀ (r : Usize), r.val < 1023 → predInst.call pred r = Result.ok (predSpec r.val))
    (n : ℕ) (hn : n ≤ 256) (n_obs : Usize) (hn_obs : n_obs.val = n)
    (balanced : Slice (alloc.vec.Vec M31)) (hbal_len : balanced.val.length = 1023)
    (hbal_row : ∀ (r : ℕ) (hr : r < balanced.val.length), (balanced.val[r]'hr).val.length = n)
    (hbal_c : ∀ (r : ℕ) (hr : r < balanced.val.length) (i : ℕ) (hi : i < (balanced.val[r]'hr).val.length),
      CanonM31 ((balanced.val[r]'hr).val[i]'hi)) :
    let rowVec (r : ℕ) (hr : r < 1023) : Fin n → M :=
      m31ListToVec n (balanced.val[r]'(by omega)).val (hbal_row r (by omega))
    ∃ r : Usize,
      f5w24_rank.m31_rank_subset predInst balanced n_obs pred = Result.ok r ∧
      r.val = Module.finrank M (Submodule.span M
        { v : Fin n → M | ∃ (row : ℕ) (hrow : row < 1023), predSpec row = true ∧ v = rowVec row hrow }) := by
  let rowVec (r : ℕ) (hr : r < 1023) : Fin n → M :=
    m31ListToVec n (balanced.val[r]'(by omega)).val (hbal_row r (by omega))
  let target : Submodule M (Fin n → M) := Submodule.span M
    { v : Fin n → M | ∃ (row : ℕ) (hrow : row < 1023), predSpec row = true ∧ v = rowVec row hrow }
  let prefSpan (k : ℕ) : Submodule M (Fin n → M) := Submodule.span M
    { v : Fin n → M | ∃ (row : ℕ) (hrow : row < 1023), row < k ∧ predSpec row = true ∧ v = rowVec row hrow }
  have hloop : ∀ (rem : ℕ) (row : Usize) (hrow : row.val + rem = 1023)
      (basis : alloc.vec.Vec (alloc.vec.Vec M31)) (used : alloc.vec.Vec Bool)
      (rank : Usize) (col : alloc.vec.Vec M31)
      (hcol_l : col.val.length = n)
      (hinv : M31BasisInv n basis (alloc.vec.Vec.deref_mut used).1 rank (prefSpan row.val)),
      ∃ r : Usize,
        f5w24_rank.m31_rank_subset_loop predInst { start := row, «end» := 1023#usize }
          balanced n_obs pred basis used rank col = Result.ok r ∧
        r.val = Module.finrank M target := by
    intro rem; induction rem with
    | zero =>
      intro row hrow basis used rank col _ hinv
      have h1023 : row.val = 1023 := by omega
      have heqS : prefSpan row.val = target := by
        unfold prefSpan target; congr 1; ext v; constructor
        · rintro ⟨r, hr, _, hp, rfl⟩; exact ⟨r, hr, hp, rfl⟩
        · rintro ⟨r, hr, hp, rfl⟩; exact ⟨r, hr, by omega, hp, rfl⟩
      refine ⟨rank, ?_, by rw [hinv.hrank_eq, heqS]⟩
      unfold f5w24_rank.m31_rank_subset_loop; rw [loop]; dsimp only
      unfold f5w24_rank.m31_rank_subset_loop.body
      rw [usize_range_next_done _ _ (by change ¬ row.val < 1023; omega), prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro row hrow basis used rank col hcol_l hinv
      have hrlt : row.val < 1023 := by omega
      let row1 : Usize := UScalar.ofNatCore (row.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt row 1023#usize (by change row.val < 1023; exact hrlt)
      by_cases hfull : rank = n_obs
      · have hle : prefSpan row.val ≤ target := Submodule.span_mono (by rintro _ ⟨r, hr, _, hp, rfl⟩; exact ⟨r, hr, hp, rfl⟩)
        have htop : Module.finrank M target = n := by
          have h1 : n ≤ Module.finrank M target := by
            calc n = n_obs.val := hn_obs.symm
              _ = rank.val := (congrArg UScalar.val hfull).symm
              _ = Module.finrank M (prefSpan row.val) := hinv.hrank_eq
              _ ≤ Module.finrank M target := Submodule.finrank_mono hle
          have h2 : Module.finrank M target ≤ n := by
            have := Submodule.finrank_le target; simpa [Module.finrank_pi] using this
          omega
        refine ⟨rank, ?_, by rw [hfull, hn_obs, htop]⟩
        unfold f5w24_rank.m31_rank_subset_loop; rw [loop]; dsimp only
        unfold f5w24_rank.m31_rank_subset_loop.body
        rw [hnext, prod_bind_ok]; dsimp only; rw [ite_eq_left hfull, bind_ok]
      · have hpr := hpred row hrlt
        by_cases hp : predSpec row.val = true
        · have hgb := slice_index_ok balanced row (by omega)
          let bv := balanced.val[row.val]'(by omega)
          have hcp := slice_copy_from_slice_ok aspis_core.field.M31.Insts.CoreMarkerCopy
            (alloc.vec.Vec.deref_mut col).1 (alloc.vec.Vec.deref bv) (by
              rw [vec_deref_mut_val_rg, vec_deref_val_rg, hcol_l, hbal_row row.val (by omega)])
          let col1 := (alloc.vec.Vec.deref_mut col).2 (alloc.vec.Vec.deref bv)
          have hcol1_v : col1.val = bv.val := vec_deref_val_rg bv
          have hcol1_l : (alloc.vec.Vec.deref_mut col1).1.val.length = n := by
            change col1.val.length = n; rw [hcol1_v]; exact hbal_row row.val (by omega)
          have hcol1_c : ∀ (i : ℕ) (hi : i < (alloc.vec.Vec.deref_mut col1).1.val.length),
              CanonM31 ((alloc.vec.Vec.deref_mut col1).1.val[i]'hi) := by
            intro i hi
            simp only [vec_deref_mut_val_rg, hcol1_v] at hi ⊢
            exact hbal_c row.val (by omega) i hi
          obtain ⟨basis1, s5, rank1, s6, hins_ok, hs6_l, hinv1⟩ :=
            m31_insert_col_refines n hn basis (alloc.vec.Vec.deref_mut used).1 rank (prefSpan row.val) hinv
              (alloc.vec.Vec.deref_mut col1).1 hcol1_l hcol1_c
          have hspan1 : prefSpan row.val ⊔ Submodule.span M {m31ListToVec n (alloc.vec.Vec.deref_mut col1).1.val hcol1_l} =
              prefSpan row1.val := by
            have hvec_eq : m31ListToVec n (alloc.vec.Vec.deref_mut col1).1.val hcol1_l = rowVec row.val hrlt := by
              funext i; change absM31 (col1.val[i.val]'_) = absM31 (bv.val[i.val]'_); simp only [hcol1_v]
            rw [hvec_eq]; unfold prefSpan; rw [← Submodule.span_union]
            congr 1; ext v; constructor
            · rintro (⟨r, hr, hlt, hpr', rfl⟩ | rfl)
              · exact ⟨r, hr, by change r < row.val + 1; omega, hpr', rfl⟩
              · exact ⟨row.val, hrlt, by change row.val < row.val + 1; omega, hp, rfl⟩
            · rintro ⟨r, hr, hlt, hpr', rfl⟩
              change r < row.val + 1 at hlt
              by_cases hrr : r = row.val
              · subst hrr; exact Or.inr rfl
              · exact Or.inl ⟨r, hr, by omega, hpr', rfl⟩
          let col2 := (alloc.vec.Vec.deref_mut col1).2 s6
          let used1 := (alloc.vec.Vec.deref_mut used).2 s5
          have hused1_eq : (alloc.vec.Vec.deref_mut used1).1 = s5 := rfl
          obtain ⟨r_out, hrest, hr_out⟩ :=
            ih row1 (by change row.val + 1 + rem = 1023; omega) basis1 used1 rank1 col2 hs6_l
              (by rw [hused1_eq, ← hspan1]; exact hinv1)
          refine ⟨r_out, ?_, hr_out⟩
          have hbody : f5w24_rank.m31_rank_subset_loop.body predInst balanced n_obs pred
              { start := row, «end» := 1023#usize } basis used rank col =
              Result.ok (ControlFlow.cont ({ start := row1, «end» := 1023#usize }, basis1, used1, rank1, col2)) := by
            unfold f5w24_rank.m31_rank_subset_loop.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [ite_eq_right hfull, hpr, bind_ok, hp]; simp only [↓reduceIte]
            rw [bind_lift]
            refine bind_step_rg hgb ?_
            refine bind_step_rg hcp ?_
            have hrest_step :
                (do
                  let (basis1', s5', rank1', s6') ← f5w24_rank.m31_insert_col basis (alloc.vec.Vec.deref_mut used).1 rank (alloc.vec.Vec.deref_mut col1).1
                  Result.ok (ControlFlow.cont (β := Usize) (({ start := UScalar.ofNatCore (row.val + 1) (usize_lt_pow_big _ (by omega)), «end» := 1023#usize } : core.ops.range.Range Usize),
                    basis1', (alloc.vec.Vec.deref_mut used).2 s5', rank1', (alloc.vec.Vec.deref_mut col1).2 s6'))) =
                Result.ok (ControlFlow.cont (β := Usize) (({ start := row1, «end» := 1023#usize } : core.ops.range.Range Usize), basis1, used1, rank1, col2)) :=
              bind_step_rg hins_ok rfl
            rw [bind_lift]; dsimp only [uncurry]
            rw [bind_lift]
            exact hrest_step
          unfold f5w24_rank.m31_rank_subset_loop; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
        · have hpf : predSpec row.val = false := by cases h : predSpec row.val <;> simp_all
          have hspan_same : prefSpan row.val = prefSpan row1.val := by
            unfold prefSpan; congr 1; ext v; constructor
            · rintro ⟨r, hr, hlt, hpr', rfl⟩
              exact ⟨r, hr, by change r < row.val + 1; omega, hpr', rfl⟩
            · rintro ⟨r, hr, hlt, hpr', rfl⟩
              change r < row.val + 1 at hlt
              have hne : r ≠ row.val := fun h => by subst h; simp [hpf] at hpr'
              exact ⟨r, hr, by omega, hpr', rfl⟩
          obtain ⟨r_out, hrest, hr_out⟩ :=
            ih row1 (by change row.val + 1 + rem = 1023; omega) basis used rank col hcol_l
              (hspan_same ▸ hinv)
          refine ⟨r_out, ?_, hr_out⟩
          have hbody : f5w24_rank.m31_rank_subset_loop.body predInst balanced n_obs pred
              { start := row, «end» := 1023#usize } basis used rank col =
              Result.ok (ControlFlow.cont ({ start := row1, «end» := 1023#usize }, basis, used, rank, col)) := by
            unfold f5w24_rank.m31_rank_subset_loop.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [ite_eq_right hfull, hpr, bind_ok, hpf]; rfl
          unfold f5w24_rank.m31_rank_subset_loop; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
  obtain ⟨v0, hv0_ok, hv0_v⟩ := vec_from_elem_ok aspis_core.field.M31.Insts.CoreCloneClone
    aspis_core.field.M31.ZERO n_obs (m31_clone_ok _)
  obtain ⟨basis0, hbasis0_ok, hbasis0_v⟩ := vec_from_elem_ok
    (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone) v0 n_obs
    (by obtain ⟨v', hv', hvv'⟩ := vec_clone_ok aspis_core.field.M31.Insts.CoreCloneClone v0
          (fun _ _ => m31_clone_ok _)
        have : v' = v0 := vec_eq_of_val_eq hvv'
        rw [this] at hv'; exact hv')
  obtain ⟨used0, hused0_ok, hused0_v⟩ := vec_from_elem_ok core.clone.CloneBool false n_obs rfl
  have h0c : CanonM31 aspis_core.field.M31.ZERO := by unfold CanonM31 aspis_core.field.M31.ZERO; decide
  have hpref0 : prefSpan 0 = ⊥ := by
    unfold prefSpan; rw [Submodule.span_eq_bot]; rintro _ ⟨_, _, hlt, _, _⟩; omega
  have hinv0 : M31BasisInv n basis0 (alloc.vec.Vec.deref_mut used0).1 0#usize (prefSpan (0#usize).val) := by
    have hbl : basis0.val.length = n := by rw [hbasis0_v, List.length_replicate, hn_obs]
    have hrl : ∀ (p : ℕ) (hp : p < basis0.val.length), (basis0.val[p]'hp).val.length = n := by
      intro p hp; simp only [hbasis0_v, List.getElem_replicate, hv0_v, List.length_replicate, hn_obs]
    have hul : (alloc.vec.Vec.deref_mut used0).1.val.length = n := by
      rw [vec_deref_mut_val_rg, hused0_v, List.length_replicate, hn_obs]
    refine ⟨hbl, hrl, ?_, hul, by simp, ?_, ?_, ?_, ?_, by rw [show (0#usize).val = 0 from rfl, hpref0, finrank_bot]⟩
    · intro p hp i hi; simp only [hbasis0_v, List.getElem_replicate, hv0_v, List.getElem_replicate]; exact h0c
    · intro p hp; simp only [vec_deref_mut_val_rg, hused0_v, List.getElem_replicate, Bool.false_eq_true] at hp
    · intro p hp; simp only [vec_deref_mut_val_rg, hused0_v, List.getElem_replicate, Bool.false_eq_true] at hp
    · intro p hp; simp only [vec_deref_mut_val_rg, hused0_v, List.getElem_replicate, Bool.false_eq_true] at hp
    · rw [show (0#usize).val = 0 from rfl, hpref0]; symm
      rw [Submodule.span_eq_bot]; rintro _ ⟨p, hp, _⟩
      simp only [vec_deref_mut_val_rg, hused0_v, List.getElem_replicate, Bool.false_eq_true] at hp
  obtain ⟨r, hr_ok, hr_v⟩ := hloop 1023 0#usize (by decide) basis0 used0 0#usize v0
    (by rw [hv0_v, List.length_replicate, hn_obs]) hinv0
  refine ⟨r, ?_, hr_v⟩
  unfold f5w24_rank.m31_rank_subset
  rw [hv0_ok, bind_ok, hbasis0_ok, bind_ok, hused0_ok, bind_ok]
  exact hr_ok

/-! ### 5. `trace_guard_w24` refinement & exact bridge to `StrictRank.check` -/

/-- Exact linear equivalence on `Fin 119 → M` mapping `V2.ZK3.Concrete.baseEntry p · j`
to the 119-entry observation row `raw[row j]` constructed by `trace_guard_w24`:
transposes the 35 quintic-limb coordinates `(r % 7, r / 7) ↔ (obs / 5, obs % 5)` and applies
the invertible `4 × 4` block `unitColsM (pts qi).1 (pts qi).2` on each of the 21 queried fibres. -/
def traceObsEquiv (pts : Fin 21 → M × M) (hpts : ∀ qi, (pts qi).1 ≠ 0 ∧ (pts qi).2 ≠ 0) :
    (Fin 119 → M) ≃ₗ[M] (Fin 119 → M) where
  toFun v obs :=
    if h : obs.val < 35 then
      v ⟨7 * (obs.val % 5) + obs.val / 5, by omega⟩
    else
      let qi : Fin 21 := ⟨(obs.val - 35) / 4, by omega⟩
      let s : Fin 4 := ⟨(obs.val - 35) % 4, by omega⟩
      ∑ k : Fin 4, unitColsM (pts qi).1 (pts qi).2 k s * v ⟨35 + 4 * qi.val + k.val, by omega⟩
  invFun w r :=
    if h : r.val < 35 then
      w ⟨5 * (r.val % 7) + r.val / 7, by omega⟩
    else
      let qi : Fin 21 := ⟨(r.val - 35) / 4, by omega⟩
      let k : Fin 4 := ⟨(r.val - 35) % 4, by omega⟩
      ∑ s : Fin 4, unitColsMInv (pts qi).1 (pts qi).2 s k * w ⟨35 + 4 * qi.val + s.val, by omega⟩
  map_add' v₁ v₂ := by
    funext obs; rw [Pi.add_apply]; dsimp only; split_ifs with h
    · rfl
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext obs; rw [Pi.smul_apply]; dsimp only [RingHom.id_apply, smul_eq_mul]
    split_ifs with h
    · rfl
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  left_inv v := by
    funext r; dsimp only
    by_cases h : r.val < 35
    · rw [dite_eq_left h, dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · rw [dite_eq_right h]
      let qi : Fin 21 := ⟨(r.val - 35) / 4, by omega⟩
      let k : Fin 4 := ⟨(r.val - 35) % 4, by omega⟩
      have hstep : ∀ s : Fin 4,
          (if h' : 35 + 4 * qi.val + s.val < 35 then
            v ⟨7 * ((35 + 4 * qi.val + s.val) % 5) + (35 + 4 * qi.val + s.val) / 5, by omega⟩
           else ∑ k' : Fin 4, unitColsM (pts ⟨(35 + 4 * qi.val + s.val - 35) / 4, by omega⟩).1
             (pts ⟨(35 + 4 * qi.val + s.val - 35) / 4, by omega⟩).2 k'
             ⟨(35 + 4 * qi.val + s.val - 35) % 4, by omega⟩ *
             v ⟨35 + 4 * ((35 + 4 * qi.val + s.val - 35) / 4) + k'.val, by omega⟩) =
          ∑ k' : Fin 4, unitColsM (pts qi).1 (pts qi).2 k' s * v ⟨35 + 4 * qi.val + k'.val, by omega⟩ := fun s => by
        rw [dite_eq_right (by omega)]
        have hqin : (35 + 4 * qi.val + s.val - 35) / 4 = qi.val := by omega
        have hsn : (35 + 4 * qi.val + s.val - 35) % 4 = s.val := by omega
        apply Finset.sum_congr rfl; intro k' _
        have h1 : (⟨(35 + 4 * qi.val + s.val - 35) / 4, by omega⟩ : Fin 21) = qi := Fin.ext hqin
        have h2 : (⟨(35 + 4 * qi.val + s.val - 35) % 4, by omega⟩ : Fin 4) = s := Fin.ext hsn
        rw [h1, h2]; congr 2; exact Fin.ext (by dsimp only; omega)
      trans (∑ s : Fin 4, ∑ k' : Fin 4, unitColsMInv (pts qi).1 (pts qi).2 s k *
          (unitColsM (pts qi).1 (pts qi).2 k' s * v ⟨35 + 4 * qi.val + k'.val, by omega⟩))
      · apply Finset.sum_congr rfl; intro s _
        rw [hstep s, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ k' : Fin 4, (∑ s : Fin 4, unitColsM (pts qi).1 (pts qi).2 k' s *
          unitColsMInv (pts qi).1 (pts qi).2 s k) * v ⟨35 + 4 * qi.val + k'.val, by omega⟩)
      · apply Finset.sum_congr rfl; intro k' _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; ring
      · simp_rw [unitColsM_mul_inv (pts qi).1 (pts qi).2 (hpts qi).1 (hpts qi).2]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, one_mul]; congr 1; apply Fin.ext; simp [qi, k]; omega
        · intro k' _ hne; simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ k)).elim
  right_inv w := by
    funext obs; dsimp only
    by_cases h : obs.val < 35
    · rw [dite_eq_left h, dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · rw [dite_eq_right h]
      let qi : Fin 21 := ⟨(obs.val - 35) / 4, by omega⟩
      let s : Fin 4 := ⟨(obs.val - 35) % 4, by omega⟩
      have hstep : ∀ k : Fin 4,
          (if h' : 35 + 4 * qi.val + k.val < 35 then
            w ⟨5 * ((35 + 4 * qi.val + k.val) % 7) + (35 + 4 * qi.val + k.val) / 7, by omega⟩
           else ∑ s' : Fin 4, unitColsMInv (pts ⟨(35 + 4 * qi.val + k.val - 35) / 4, by omega⟩).1
             (pts ⟨(35 + 4 * qi.val + k.val - 35) / 4, by omega⟩).2 s'
             ⟨(35 + 4 * qi.val + k.val - 35) % 4, by omega⟩ *
             w ⟨35 + 4 * ((35 + 4 * qi.val + k.val - 35) / 4) + s'.val, by omega⟩) =
          ∑ s' : Fin 4, unitColsMInv (pts qi).1 (pts qi).2 s' k * w ⟨35 + 4 * qi.val + s'.val, by omega⟩ := fun k => by
        rw [dite_eq_right (by omega)]
        have hqin : (35 + 4 * qi.val + k.val - 35) / 4 = qi.val := by omega
        have hkn : (35 + 4 * qi.val + k.val - 35) % 4 = k.val := by omega
        apply Finset.sum_congr rfl; intro s' _
        have h1 : (⟨(35 + 4 * qi.val + k.val - 35) / 4, by omega⟩ : Fin 21) = qi := Fin.ext hqin
        have h2 : (⟨(35 + 4 * qi.val + k.val - 35) % 4, by omega⟩ : Fin 4) = k := Fin.ext hkn
        rw [h1, h2]; congr 2; exact Fin.ext (by dsimp only; omega)
      trans (∑ k : Fin 4, ∑ s' : Fin 4, unitColsM (pts qi).1 (pts qi).2 k s *
          (unitColsMInv (pts qi).1 (pts qi).2 s' k * w ⟨35 + 4 * qi.val + s'.val, by omega⟩))
      · apply Finset.sum_congr rfl; intro k _
        rw [hstep k, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ s' : Fin 4, (∑ k : Fin 4, unitColsMInv (pts qi).1 (pts qi).2 s' k *
          unitColsM (pts qi).1 (pts qi).2 k s) * w ⟨35 + 4 * qi.val + s'.val, by omega⟩)
      · apply Finset.sum_congr rfl; intro s' _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
      · simp_rw [unitColsM_inv_mul (pts qi).1 (pts qi).2 (hpts qi).1 (hpts qi).2]
        rw [Finset.sum_eq_single s]
        · simp only [↓reduceIte, one_mul]; congr 1; apply Fin.ext; simp [qi, s]; omega
        · intro s' _ hne; simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ s)).elim

private theorem quintic_limb_eq_coord (q : Quintic) (_hq : CanonF q) (l : Fin 5) :
    absM31 (q.val[l.val]'(by rw [q.property]; exact l.isLt)) =
      V2.ZK3.Concrete.coord V2.Sound.quintic_irreducible.ne_zero (absF q) l.val := by
  have hdim : (AdjoinRoot.powerBasis V2.Sound.quintic_irreducible.ne_zero).dim = 5 :=
    (AdjoinRoot.powerBasis_dim _).trans V2.Sound.degree_f
  unfold V2.ZK3.Concrete.coord
  rw [dite_eq_left (by rw [hdim]; exact l.isLt)]
  have hl_eq : q.val[l.val]'(by rw [q.property]; exact l.isLt) = limb q l.val := by
    unfold limb; rw [List.getElem?_eq_getElem (by rw [q.property]; exact l.isLt)]; rfl
  rw [hl_eq]
  let pb := AdjoinRoot.powerBasis V2.Sound.quintic_irreducible.ne_zero
  have hrepr : pb.basis.repr (absF q) =
      Finsupp.equivFunOnFinite.symm (fun k : Fin pb.dim => absM31 (limb q k.val)) := by
    apply pb.basis.repr.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun _ => by rw [zero_smul])]
    have hsum : ∑ i : Fin pb.dim, absM31 (limb q i.val) • pb.basis i =
        ∑ i : Fin 5, absM31 (limb q i.val) • pb.basis (finCongr hdim.symm i) :=
      (Equiv.sum_comp (finCongr hdim.symm) _).symm
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [hsum]
    simp only [PowerBasis.basis_eq_pow, finCongr_apply, Algebra.smul_def,
      Fin.sum_univ_five, Fin.val_cast, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      pow_zero, mul_one, pow_one, absF, eval5, pb, AdjoinRoot.powerBasis_gen]
  rw [hrepr]; simp

/-- Per-column balanced trace rank on the 1,023 balanced vectors of `baseEntry p` (row-indexed). -/
def freeColTraceRank (p : Points) (col : Fin 27) : ℕ :=
  Module.finrank M (Submodule.span M
    { v : Fin 119 → M | ∃ (r : ℕ), r < 1023 ∧
      27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ col.val ∧
      v = fun obs : Fin 119 =>
        V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023
          else 0 })

/-- Full balanced trace rank on all 1,023 balanced vectors of `baseEntry p`. -/
def fullBalancedTraceRank (p : Points) : ℕ :=
  Module.finrank M (Submodule.span M
    { v : Fin 119 → M | ∃ (r : ℕ), r < 1023 ∧
      v = fun obs : Fin 119 =>
        V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023
          else 0 })

/-- Full 1,024-row trace rank on all rows of `baseEntry p` (matches `full p` per column). -/
def fullRawTraceRank (p : Points) : ℕ :=
  Module.finrank M (Submodule.span M
    { v : Fin 119 → M | ∃ (j : ℕ), j < 1024 ∧
      v = fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val j })

/-- Exact vector at row `1023` of `baseEntry p`. -/
def row1023BaseVec (p : Points) : Fin 119 → M :=
  fun obs => V2.ZK3.Concrete.baseEntry p obs.val 1023

/-- **Exact characterization of `trace_guard_w24` vs `StrictRank.check`'s trace-rank test**:
1. `finrank M (range ((full p).comp freeMap)) = ∑ col : Fin 27, freeColTraceRank p col`
2. `finrank M (range (full p)) = 27 * fullRawTraceRank p`
3. `fullBalancedTraceRank p ≤ fullRawTraceRank p ≤ 119`, with equality `fullBalancedTraceRank p = fullRawTraceRank p`
   iff `row1023BaseVec p` lies in the span of the 1,023 balanced vectors (automatic whenever `fullBalancedTraceRank p = 119`).
4. Therefore `finrank M (range ((full p).comp freeMap)) = finrank M (range (full p))` iff
   `(∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p) ∧
    fullBalancedTraceRank p = fullRawTraceRank p`. -/
theorem trace_rank_decomposition (p : Points) :
    Module.finrank M (LinearMap.range ((V2.ZK3.Concrete.full p).comp V2.ZK3.Concrete.freeMap)) =
      ∑ col : Fin 27, freeColTraceRank p col ∧
    Module.finrank M (LinearMap.range (V2.ZK3.Concrete.full p)) =
      27 * fullRawTraceRank p ∧
    (∀ col : Fin 27, freeColTraceRank p col ≤ fullBalancedTraceRank p) ∧
    fullBalancedTraceRank p ≤ fullRawTraceRank p ∧
    fullRawTraceRank p ≤ 119 := by
  let balVec (r : ℕ) : Fin 119 → M := fun obs =>
    V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
      if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
        V2.ZK3.Concrete.baseEntry p obs.val 1023
      else 0
  let colSub (c : Fin 27) : Submodule M (Fin 119 → M) := Submodule.span M
    { v : Fin 119 → M | ∃ r < 1023, 27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ c.val ∧ v = balVec r }
  let rawSub : Submodule M (Fin 119 → M) := Submodule.span M
    { v : Fin 119 → M | ∃ j < 1024, v = fun obs => V2.ZK3.Concrete.baseEntry p obs.val j }
  -- Helper: finrank of a product submodule `Submodule.pi Set.univ S` equals `∑ c, finrank (S c)`.
  have hpi_finrank : ∀ (S : Fin 27 → Submodule M (Fin 119 → M)),
      Module.finrank M (Submodule.pi Set.univ S) = ∑ c : Fin 27, Module.finrank M (S c) := by
    intro S
    let e : (Submodule.pi Set.univ S) ≃ₗ[M] (∀ c : Fin 27, S c) :=
      { toFun := fun x c => ⟨x.val c, x.property c trivial⟩
        invFun := fun f => ⟨fun c => (f c).val, fun c _ => (f c).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hrange_free : LinearMap.range ((V2.ZK3.Concrete.full p).comp V2.ZK3.Concrete.freeMap) =
      Submodule.pi Set.univ colSub := by
    apply le_antisymm
    · rintro y ⟨z, rfl⟩ c _
      change (V2.ZK3.Concrete.full p (V2.ZK3.Concrete.freeMap z)) c ∈ colSub c
      rw [V2.ZK3.Concrete.freeMap, LinearMap.sum_apply, map_sum, Finset.sum_apply]
      refine Submodule.sum_mem (colSub c) fun x _ => ?_
      rw [LinearMap.smulRight_apply, map_smul]
      refine (colSub c).smul_mem _ ?_
      change (V2.ZK3.Concrete.full p (V2.ZK3.Concrete.dir x)) c ∈ colSub c
      by_cases hc : V2.ZK3.Concrete.col x = c
      · have hval : (V2.ZK3.Concrete.full p (V2.ZK3.Concrete.dir x)) c =
            balVec (finProdFinEquiv x.1).val := by
          funext obs
          simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            V2.ZK3.Concrete.dir, map_sub, V2.ZK3.Concrete.observed, hc, ↓reduceIte, balVec]
          have hcoeff : (V2.ZK3.Concrete.coeff x).val = V2.ZK3.Concrete.row (finProdFinEquiv x.1).val := by
            unfold V2.ZK3.Concrete.coeff V2.Sound.IOP.Payment.swapDigits V2.ZK3.Concrete.row
            rfl
          rw [hcoeff]
          split_ifs with hin
          · simp [V2.ZK3.Concrete.observed]
          · simp
        rw [hval]
        refine Submodule.subset_span ⟨(finProdFinEquiv x.1).val, ?_, ?_, rfl⟩
        · have hne1023 : (finProdFinEquiv x.1).val ≠ 1023 := by
            intro h1023
            have h63 : x.1 = (⟨63, by decide⟩, ⟨15, by decide⟩) := by
              apply finProdFinEquiv.injective; apply Fin.ext
              simpa [finProdFinEquiv] using h1023
            have hw0 : V2.ZK3.Concrete.width x.1.1.val x.1.2.val = 0 := by
              rw [h63]; decide
            have hlt := x.2.isLt; omega
          have := (finProdFinEquiv x.1).isLt; omega
        · have hdiv : (finProdFinEquiv x.1).val / 16 = x.1.1.val := by
            dsimp [finProdFinEquiv]; omega
          have hmod : (finProdFinEquiv x.1).val % 16 = x.1.2.val := by
            dsimp [finProdFinEquiv]; omega
          rw [hdiv, hmod, ← hc]
          unfold V2.ZK3.Concrete.col; dsimp only; omega
      · have hzero : (V2.ZK3.Concrete.full p (V2.ZK3.Concrete.dir x)) c = 0 := by
          funext obs
          simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            V2.ZK3.Concrete.dir, map_sub, V2.ZK3.Concrete.observed, ite_eq_right (Ne.symm hc), Pi.zero_apply]
          split_ifs <;> simp [V2.ZK3.Concrete.observed, Ne.symm hc]
        rw [hzero]; exact (colSub c).zero_mem
    · intro y hy
      have hcoord : ∀ c : Fin 27, ∃ z : V2.ZK3.V M 8246,
          (V2.ZK3.Concrete.full p (V2.ZK3.Concrete.freeMap z)) = Pi.single c (y c) := by
        intro c
        have hyc : y c ∈ colSub c := hy c trivial
        refine Submodule.span_induction (p := fun w _ => ∃ z : V2.ZK3.V M 8246,
            V2.ZK3.Concrete.full p (V2.ZK3.Concrete.freeMap z) = Pi.single c w) ?_ ?_ ?_ ?_ hyc
        · rintro _ ⟨r, hr, hwc, rfl⟩
          let pair : Fin 64 × Fin 16 := ⟨⟨r / 16, by omega⟩, ⟨r % 16, by omega⟩⟩
          let w := V2.ZK3.Concrete.width (r / 16) (r % 16)
          have hwcap : w ≤ 27 := V2.ZK3.Concrete.widthCap (r / 16) (r % 16)
          have hcw : c.val - (27 - w) < w := by
            have := c.isLt; have hle : 27 - w ≤ c.val := hwc; omega
          let x : V2.ZK3.Concrete.Free := ⟨pair, ⟨c.val - (27 - w), hcw⟩⟩
          refine ⟨Pi.single (V2.ZK3.Concrete.source x) 1, ?_⟩
          rw [V2.ZK3.Concrete.basisFree]
          funext d obs
          have hcolx : V2.ZK3.Concrete.col x = c := Fin.ext (by
            change 27 - w + (c.val - (27 - w)) = c.val; omega)
          have hfp : (finProdFinEquiv pair).val = r := by
            simp [finProdFinEquiv, pair]; omega
          have hcoeff : (V2.ZK3.Concrete.coeff x).val = V2.ZK3.Concrete.row r := by
            change V2.ZK3.Concrete.row (finProdFinEquiv pair).val = _; rw [hfp]
          by_cases hdc : d = c
          · subst hdc
            rw [Pi.single_eq_same]
            simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
              V2.ZK3.Concrete.dir, map_sub, V2.ZK3.Concrete.observed, hcolx, ↓reduceIte, hcoeff, balVec]
            split_ifs <;> simp [V2.ZK3.Concrete.observed]
          · rw [Pi.single_eq_of_ne hdc]
            simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
              V2.ZK3.Concrete.dir, map_sub, V2.ZK3.Concrete.observed, hcolx, ite_eq_right hdc]
            split_ifs <;> simp [V2.ZK3.Concrete.observed, hdc]
        · exact ⟨0, by simp⟩
        · rintro _ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
          exact ⟨z₁ + z₂, by rw [map_add, map_add, hz₁, hz₂, ← Pi.single_add]⟩
        · rintro a _ _ ⟨z, hz⟩
          exact ⟨a • z, by rw [map_smul, map_smul, hz, ← Pi.single_smul]⟩
      choose z hz using hcoord
      refine ⟨∑ c : Fin 27, z c, ?_⟩
      rw [LinearMap.comp_apply, map_sum, map_sum]
      simp_rw [hz]
      funext d
      simp only [Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hne; exact ite_eq_right (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_univ d) h
  have hrange_full : LinearMap.range (V2.ZK3.Concrete.full p) = Submodule.pi Set.univ (fun _ : Fin 27 => rawSub) := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩ c _
      have hval : V2.ZK3.Concrete.full p w c = (fun obs : Fin 119 => ∑ j : Fin 1024,
          V2.ZK3.Concrete.baseEntry p obs.val j.val * w c (V2.Sound.IOP.Payment.number.symm j)) := by
        funext obs
        simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        unfold V2.ZK3.Concrete.observe
        simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [hval]
      have heq : (fun obs : Fin 119 => ∑ j : Fin 1024,
          V2.ZK3.Concrete.baseEntry p obs.val j.val * w c (V2.Sound.IOP.Payment.number.symm j)) =
          ∑ j : Fin 1024, w c (V2.Sound.IOP.Payment.number.symm j) •
            (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val j.val) := by
        funext obs; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [heq]
      exact rawSub.sum_mem fun j _ => rawSub.smul_mem _ (Submodule.subset_span ⟨j.val, j.isLt, rfl⟩)
    · intro y hy
      have hcoord : ∀ c : Fin 27, ∃ w : V2.Sound.IOP.Witness M,
          V2.ZK3.Concrete.full p w = Pi.single c (y c) := by
        intro c
        refine Submodule.span_induction (p := fun v _ => ∃ w : V2.Sound.IOP.Witness M,
            V2.ZK3.Concrete.full p w = Pi.single c v) ?_ ?_ ?_ ?_ (hy c trivial)
        · rintro _ ⟨j, hj, rfl⟩
          refine ⟨V2.ZK3.Concrete.unit c ⟨j, hj⟩, ?_⟩
          funext d obs
          by_cases hdc : d = c
          · subst hdc; rw [Pi.single_eq_same]
            simp [V2.ZK3.Concrete.full, V2.ZK3.Concrete.observed]
          · rw [Pi.single_eq_of_ne hdc]
            simp [V2.ZK3.Concrete.full, V2.ZK3.Concrete.observed, hdc]
        · exact ⟨0, by simp⟩
        · rintro _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
          exact ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂, ← Pi.single_add]⟩
        · rintro a _ _ ⟨w, hw⟩
          exact ⟨a • w, by rw [map_smul, hw, ← Pi.single_smul]⟩
      choose w hw using hcoord
      refine ⟨∑ c : Fin 27, w c, ?_⟩
      rw [map_sum]; simp_rw [hw]
      funext d; simp only [Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hne; exact ite_eq_right (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_univ d) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrange_free, hpi_finrank]; rfl
  · rw [hrange_full, hpi_finrank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
  · intro col
    apply Submodule.finrank_mono; apply Submodule.span_mono
    rintro _ ⟨r, hr, _, rfl⟩; exact ⟨r, hr, rfl⟩
  · apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    have h1 : (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r)) ∈ rawSub :=
      Submodule.subset_span ⟨V2.ZK3.Concrete.row r, concrete_row_lt r (by omega), rfl⟩
    have h2 : (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val 1023) ∈ rawSub :=
      Submodule.subset_span ⟨1023, by decide, rfl⟩
    by_cases hin : V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) = true
    · have heq : (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) = true then V2.ZK3.Concrete.baseEntry p obs.val 1023 else 0) =
          (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r)) -
          (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val 1023) := by
        funext obs; simp [hin]
      rw [heq]; exact rawSub.sub_mem h1 h2
    · have heq : (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) = true then V2.ZK3.Concrete.baseEntry p obs.val 1023 else 0) =
          (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r)) := by
        funext obs; simp [hin]
      rw [heq]; exact h1
  · unfold fullRawTraceRank
    have hle := Submodule.finrank_le rawSub
    simpa [Module.finrank_pi] using hle

/-- **Exact equivalence between `trace_guard_w24`'s balanced rank check and `StrictRank.check`'s
full trace-rank equality**:
- Unconditionally: `finrank (range (full ∘ freeMap)) = finrank (range full)` iff
  `(∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p) ∧ fullBalancedTraceRank p = fullRawTraceRank p`.
- In particular, whenever `∀ col : Fin 27, freeColTraceRank p col = 119` (equivalently `full = 119`,
  covering the entire generic case `(traceMatrix p).rank = 119`), both conditions hold simultaneously. -/
theorem trace_guard_iff_strict_trace (p : Points) :
    (Module.finrank M (LinearMap.range ((V2.ZK3.Concrete.full p).comp V2.ZK3.Concrete.freeMap)) =
      Module.finrank M (LinearMap.range (V2.ZK3.Concrete.full p))) ↔
    ((∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p) ∧
      fullBalancedTraceRank p = fullRawTraceRank p) := by
  obtain ⟨hfree, hfull, hle1, hle2, _⟩ := trace_rank_decomposition p
  rw [hfree, hfull]
  constructor
  · intro heq
    have hsum_le : ∑ col : Fin 27, freeColTraceRank p col ≤ 27 * fullBalancedTraceRank p := by
      calc ∑ col : Fin 27, freeColTraceRank p col
          ≤ ∑ _col : Fin 27, fullBalancedTraceRank p := Finset.sum_le_sum (fun c _ => hle1 c)
        _ = 27 * fullBalancedTraceRank p := by simp
    have hbal_eq : fullBalancedTraceRank p = fullRawTraceRank p := by omega
    refine ⟨fun col => ?_, hbal_eq⟩
    by_contra hne
    have hlt : freeColTraceRank p col < fullBalancedTraceRank p := lt_of_le_of_ne (hle1 col) hne
    have hsum_lt : ∑ c : Fin 27, freeColTraceRank p c < ∑ _c : Fin 27, fullBalancedTraceRank p :=
      Finset.sum_lt_sum (fun c _ => hle1 c) ⟨col, Finset.mem_univ col, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    omega
  · rintro ⟨hcols, hbal⟩
    simp_rw [hcols, hbal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem array_from_fn_4_m31 {S : Type}
    (inst : core.ops.function.FnMut S Usize (Array M31 4#usize))
    (st : S) (vals : Fin 4 → Array M31 4#usize)
    (hcall : ∀ k : Usize, (hk : k.val < 4) →
      inst.call_mut st k = Result.ok (vals ⟨k.val, hk⟩, st)) :
    ∃ a : Array (Array M31 4#usize) 4#usize,
      core.array.from_fn 4#usize inst st = Result.ok a ∧
      ∀ k : Fin 4, a.val[k.val]'(by rw [a.property]; exact k.isLt) = vals k := by
  have hspec := core.array.from_fn.spec (T := Array M31 4#usize) (F := S)
    4#usize inst st (fun _ s => s = st)
    (fun k x => ∀ hk : k < 4, x = vals ⟨k, hk⟩)
    rfl (fun i s hi hs => by
      subst hs
      rw [hcall i hi]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨fun _ => rfl, rfl⟩)
  obtain ⟨a, ha, hvals⟩ := spec_elim_rg hspec
  exact ⟨a, ha, fun k => hvals k.val (by rw [a.property]; exact k.isLt) k.isLt⟩

/-- **Headline `f5w24_rank.trace_guard_w24` refinement**:
Given `PointWeightsInv p.x zs w` (with `zs` from `p.t`) and 21 valid fibre indices `queries`
whose line nodes match `p.node`, `trace_guard_w24 w queries 3#usize`:
- Never returns `Err Query`;
- Returns `Ok (col_ranks, full)` iff `∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p`,
  with `col_ranks[col] = freeColTraceRank p col` and `full = 119` (if all columns have full rank `119`)
  or `full = fullBalancedTraceRank p` (otherwise);
- Returns `Err Rejected` iff `∃ col : Fin 27, freeColTraceRank p col < fullBalancedTraceRank p`. -/
private theorem tg_loop0_inner2 : ∀ (r_u off : Usize) (_hr_lt : r_u.val < 1024) (_hoff : off.val + 5 ≤ 119)
    (val : Quintic) (_hval : CanonF val)
    (rem : ℕ) (limb : Usize) (_hlimb : limb.val + rem = 5)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi)),
    ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop0_loop0_loop0 { start := limb, «end» := 5#usize } raw r_u val off =
        Result.ok raw' ∧
      ∃ (hlen' : raw'.val.length = 1024)
        (hrow' : ∀ (r : ℕ) (hr : r < raw'.val.length), (raw'.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < raw'.val.length) (i : ℕ) (hi : i < (raw'.val[r]'hr).val.length),
        CanonM31 ((raw'.val[r]'hr).val[i]'hi)) ∧
      (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        (raw'.val[r]'(by rw [hlen']; exact hr)).val[i]'(by rw [hrow' r (by rw [hlen']; exact hr)]; exact hi) =
          if h : r = r_u.val ∧ off.val + limb.val ≤ i ∧ i < off.val + 5 then
            val.val[i - off.val]'(by rw [val.property]; change i - off.val < 5; omega)
          else (raw.val[r]'(by rw [hlen]; exact hr)).val[i]'(by rw [hrow r (by rw [hlen]; exact hr)]; exact hi)) := by
  intro r_u off hr_lt hoff val hval rem; induction rem with
  | zero =>
    intro limb hlimb raw hlen hrow hcan
    refine ⟨raw, ?_, hlen, hrow, hcan, fun r hr i hi => by rw [dite_eq_right (by omega)]⟩
    unfold f5w24_rank.trace_guard_w24_loop0_loop0_loop0; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body
    rw [usize_range_next_done _ _ (by change ¬ limb.val < 5; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro limb hlimb raw hlen hrow hcan
    have hllt : limb.val < 5 := by omega
    let limb1 : Usize := UScalar.ofNatCore (limb.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt limb 5#usize (by change limb.val < 5; exact hllt)
    have hgv := array_index_ok val limb (by rw [val.property]; exact hllt)
    obtain ⟨back_r, hbm_r, hbm_rv⟩ := vec_index_mut_ok raw r_u (by omega)
    let row_v := raw.val[r_u.val]'(by omega)
    let idx := Usize.wrapping_add off limb
    have hidx : idx.val = off.val + limb.val := usize_add_no_wrap off limb (by omega)
    obtain ⟨back_i, hbm_i, hbm_iv⟩ := vec_index_mut_ok row_v idx (by rw [hrow]; omega)
    let v1 := back_i (val.val[limb.val]'(by rw [val.property]; exact hllt))
    let raw1 := back_r v1
    have hraw1_v : raw1.val = raw.val.set r_u.val v1 := hbm_rv v1
    have hv1_v : v1.val = row_v.val.set idx.val (val.val[limb.val]'(by rw [val.property]; exact hllt)) := hbm_iv _
    have hlen1 : raw1.val.length = 1024 := by rw [hraw1_v, List.length_set, hlen]
    have hrow1 : ∀ (r : ℕ) (hr : r < raw1.val.length), (raw1.val[r]'hr).val.length = 119 := by
      intro r hr; simp only [hraw1_v]
      by_cases hrr : r = r_u.val
      · subst hrr; simp [hv1_v, hrow, row_v]
      · rw [List.getElem_set_ne (Ne.symm hrr) _]; exact hrow r (by omega)
    have hval_c : CanonM31 (val.val[limb.val]'(by rw [val.property]; exact hllt)) := by
      have hl_eq : val.val[limb.val]'(by rw [val.property]; exact hllt) = V2.ProverRefine2.limb val limb.val := by
        unfold V2.ProverRefine2.limb; rw [List.getElem?_eq_getElem (by rw [val.property]; exact hllt)]; rfl
      rw [hl_eq]
      rcases (by omega : limb.val = 0 ∨ limb.val = 1 ∨ limb.val = 2 ∨ limb.val = 3 ∨ limb.val = 4) with
        h | h | h | h | h <;> rw [h]
      · exact hval.1
      · exact hval.2.1
      · exact hval.2.2.1
      · exact hval.2.2.2.1
      · exact hval.2.2.2.2
    have hcan1 : ∀ (r : ℕ) (hr : r < raw1.val.length) (i : ℕ) (hi : i < (raw1.val[r]'hr).val.length),
        CanonM31 ((raw1.val[r]'hr).val[i]'hi) := by
      intro r hr i hi; simp only [hraw1_v] at hi ⊢
      by_cases hrr : r = r_u.val
      · subst hrr; simp only [List.getElem_set_self, hv1_v] at hi ⊢
        by_cases hii : i = idx.val
        · subst hii; simp [hval_c]
        · rw [List.getElem_set_ne (Ne.symm hii) _]; exact hcan r_u.val (by omega) i (by rw [List.length_set] at hi; exact hi)
      · simp only [List.getElem_set_ne (Ne.symm hrr) _] at hi ⊢
        exact hcan r (by omega) i hi
    obtain ⟨raw', hrest, hlen', hrow', hcan', hat'⟩ :=
      ih limb1 (by change limb.val + 1 + rem = 5; omega) raw1 hlen1 hrow1 hcan1
    refine ⟨raw', ?_, hlen', hrow', hcan', ?_⟩
    · have hbody : f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body r_u off
          { start := limb, «end» := 5#usize } raw val =
          Result.ok (ControlFlow.cont ({ start := limb1, «end» := 5#usize }, raw1, val)) := by
        unfold f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgv, bind_ok, hbm_r, prod_bind_ok, bind_lift]
        dsimp only [idx] at hbm_i
        rw [hbm_i, prod_bind_ok]
      unfold f5w24_rank.trace_guard_w24_loop0_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
    · intro r hr i hi
      have h1 := hat' r hr i hi
      rw [h1]
      by_cases h2 : r = r_u.val ∧ off.val + limb1.val ≤ i ∧ i < off.val + 5
      · have h21 : off.val + (limb.val + 1) ≤ i := h2.2.1
        rw [dite_eq_left h2, dite_eq_left ⟨h2.1, by omega, h2.2.2⟩]
      · rw [dite_eq_right h2]
        by_cases h3 : r = r_u.val ∧ i = off.val + limb.val
        · rw [dite_eq_left ⟨h3.1, by omega, by omega⟩]
          simp only [hraw1_v, h3.1, List.getElem_set_self, hv1_v, h3.2, ← hidx, List.getElem_set_self]
          congr 1; omega
        · rw [dite_eq_right (fun h4 => h2 ⟨h4.1, by
            have hne_i : i ≠ off.val + limb.val := fun he => h3 ⟨h4.1, he⟩
            change off.val + (limb.val + 1) ≤ i
            omega, h4.2.2⟩)]
          simp only [hraw1_v]
          by_cases hrr : r = r_u.val
          · subst hrr; simp only [List.getElem_set_self, hv1_v]
            have hne : idx.val ≠ i := by rw [hidx]; intro he; exact h3 ⟨rfl, he.symm⟩
            exact List.getElem_set_ne hne _
          · simp only [List.getElem_set_ne (Ne.symm hrr) _]
-- Loop 0 middle (`kind = 1..=7`)

private theorem tg_loop0_mid (p : Points) (zs : Fin 3 → F × F) (hzs : ∀ k : Fin 3, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2))) (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv p.x zs w) : ∀ (j r_u : Usize) (_hj : j.val < 1024) (_hr_eq : r_u.val = V2.ZK3.Concrete.row j.val)
    (rem : ℕ) (kind : Usize) (_hk1 : 1 ≤ kind.val) (_hkr : kind.val + rem = 8)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi)),
    ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop0_loop0
        { start := kind, «end» := 7#usize, exhausted := decide (rem = 0) } w raw j r_u = Result.ok raw' ∧
      ∃ (hlen' : raw'.val.length = 1024)
        (hrow' : ∀ (r : ℕ) (hr : r < raw'.val.length), (raw'.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < raw'.val.length) (i : ℕ) (hi : i < (raw'.val[r]'hr).val.length),
        CanonM31 ((raw'.val[r]'hr).val[i]'hi)) ∧
      (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw'.val[r]'(by rw [hlen']; exact hr)).val[i]'(by rw [hrow' r (by rw [hlen']; exact hr)]; exact hi)) =
          if r = r_u.val ∧ 5 * (kind.val - 1) ≤ i ∧ i < 35 then
            V2.ZK3.Concrete.baseEntry p (7 * (i % 5) + i / 5) j.val
          else absM31 ((raw.val[r]'(by rw [hlen]; exact hr)).val[i]'(by rw [hrow r (by rw [hlen]; exact hr)]; exact hi))) := by
  intro j r_u hj hr_eq rem; induction rem with
  | zero =>
    intro kind hk1 hkr raw hlen hrow hcan
    have hge35 : 5 * (kind.val - 1) = 35 := by omega
    refine ⟨raw, ?_, hlen, hrow, hcan, fun r hr i hi => by rw [ite_eq_right (by omega)]⟩
    unfold f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop0_loop0.body
    simp only [decide_true]
    rw [usize_range_incl_next_exhausted, prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro kind hk1 hkr raw hlen hrow hcan
    have hkle : kind.val ≤ 7 := by omega
    have hnext := usize_range_incl_next_le kind 7#usize (by decide) (by change kind.val ≤ 7; exact hkle)
    obtain ⟨val, hraw_ok, cval, aval⟩ := point_weights_raw_refines p.x zs w hw kind j (by omega) hj
    let i_sub := Usize.wrapping_sub kind 1#usize
    have hi_sub : i_sub.val = kind.val - 1 := usize_sub_no_wrap kind 1#usize (by change 1 ≤ kind.val; exact hk1)
    let off := Usize.wrapping_mul 5#usize i_sub
    have hoff : off.val = 5 * (kind.val - 1) := by
      rw [usize_mul_no_wrap 5#usize i_sub (by rw [hi_sub]; have h5 : (5#usize).val = 5 := rfl; rw [h5]; have := usize_max_ge_big 35 (by decide); omega), hi_sub]; rfl
    have hru_lt : r_u.val < 1024 := by rw [hr_eq]; exact concrete_row_lt j.val hj
    obtain ⟨raw1, h1_ok, hlen1, hrow1, hcan1, hat1⟩ :=
      tg_loop0_inner2 r_u off hru_lt (by rw [hoff]; omega) val cval 5 0#usize (by decide) raw hlen hrow hcan
    let next_k : Usize := if kind.val = 7 then kind else UScalar.ofNatCore (kind.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext_iter :
        (if kind.val = (7#usize).val then ({ start := kind, «end» := 7#usize, exhausted := true } : core.ops.range.RangeInclusive Usize)
         else { start := UScalar.ofNatCore (kind.val + 1) (usize_lt_pow_big _ (by omega)),
                «end» := 7#usize, exhausted := false }) =
        { start := next_k, «end» := 7#usize, exhausted := decide (rem = 0) } := by
      by_cases h7 : kind.val = 7
      · have hrem0 : rem = 0 := by omega
        have h7u : kind.val = (7#usize).val := h7
        simp [next_k, h7, hrem0]
      · have hrem_ne : rem ≠ 0 := by omega
        have h7u : kind.val ≠ (7#usize).val := h7
        simp [next_k, h7, hrem_ne]
    have hrem_next : ∀ (hk_next : 1 ≤ next_k.val) (hkr_next : next_k.val + rem = 8),
        ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
          f5w24_rank.trace_guard_w24_loop0_loop0
            { start := next_k, «end» := 7#usize, exhausted := decide (rem = 0) } w raw1 j r_u = Result.ok raw' ∧
          ∃ (hlen' : raw'.val.length = 1024)
            (hrow' : ∀ (r : ℕ) (hr : r < raw'.val.length), (raw'.val[r]'hr).val.length = 119),
          (∀ (r : ℕ) (hr : r < raw'.val.length) (i : ℕ) (hi : i < (raw'.val[r]'hr).val.length),
            CanonM31 ((raw'.val[r]'hr).val[i]'hi)) ∧
          (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
            absM31 ((raw'.val[r]'(by rw [hlen']; exact hr)).val[i]'(by rw [hrow' r (by rw [hlen']; exact hr)]; exact hi)) =
              if r = r_u.val ∧ 5 * (kind.val - 1) ≤ i ∧ i < 35 then
                V2.ZK3.Concrete.baseEntry p (7 * (i % 5) + i / 5) j.val
              else absM31 ((raw.val[r]'(by rw [hlen]; exact hr)).val[i]'(by rw [hrow r (by rw [hlen]; exact hr)]; exact hi))) := by
      intro hk_next hkr_next
      obtain ⟨raw', hrest, hlen', hrow', hcan', hat'⟩ :=
        ih next_k hk_next hkr_next raw1 hlen1 hrow1 hcan1
      refine ⟨raw', hrest, hlen', hrow', hcan', ?_⟩
      intro r hr i hi
      rw [hat' r hr i hi]
      have hnk_lo : 5 * (next_k.val - 1) = if rem = 0 then 30 else 5 * kind.val := by
        by_cases hr0 : rem = 0
        · have h7 : kind.val = 7 := by omega
          simp [next_k, hr0, h7]
        · have h7 : kind.val ≠ 7 := by omega
          simp [next_k, hr0, h7]
      by_cases htail : r = r_u.val ∧ 5 * (next_k.val - 1) ≤ i ∧ i < 35
      · by_cases hr0 : rem = 0
        · -- rem = 0 means `hat'` was actually `if false`, wait: if rem = 0 then `next_k = 7` would fail `hkr_next : 7 + 0 = 8`!
          omega
        · rw [ite_eq_left htail, ite_eq_left ⟨htail.1, by rw [hnk_lo, ite_eq_right hr0] at htail; omega, htail.2.2⟩]
      · rw [ite_eq_right htail]
        rw [hat1 r hr i hi]
        by_cases hcur : r = r_u.val ∧ off.val + (0#usize).val ≤ i ∧ i < off.val + 5
        · rw [dite_eq_left hcur, ite_eq_left ⟨hcur.1, by rw [hoff] at hcur; simp at hcur; omega, by rw [hoff] at hcur; omega⟩]
          have hli : i - off.val < 5 := by omega
          have hlimb_eq := quintic_limb_eq_coord val cval ⟨i - off.val, hli⟩
          rw [hlimb_eq, aval, rawWeightF_eq_concrete_W p zs hzs kind.val j.val (by omega) hj]
          have hW_eq : V2.ZK3.Concrete.W p kind.val j.val = V2.ZK3.Concrete.weights p (kind.val - 1) j.val := by
            unfold V2.ZK3.Concrete.W; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [hW_eq]; unfold V2.ZK3.Concrete.baseEntry
          have hmod : i % 5 = i - off.val := by rw [hoff] at *; omega
          have hdiv : i / 5 = kind.val - 1 := by rw [hoff] at *; omega
          have h35 : 7 * (i % 5) + i / 5 < 35 := by omega
          rw [ite_eq_left h35]
          have h1 : (7 * (i % 5) + i / 5) % 7 = kind.val - 1 := by omega
          have h2 : (7 * (i % 5) + i / 5) / 7 = i - off.val := by omega
          rw [h1, h2]
        · rw [dite_eq_right hcur, ite_eq_right]
          intro hbad; apply htail
          by_cases hr0 : rem = 0
          · rw [hnk_lo, ite_eq_left hr0] at htail
            exact absurd hbad.2.1 (by omega)
          · refine ⟨hbad.1, ?_, hbad.2.2⟩
            rw [hnk_lo, ite_eq_right hr0]
            have : ¬ (off.val ≤ i ∧ i < off.val + 5) := fun hc => hcur ⟨hbad.1, by simp [hc.1], hc.2⟩
            rw [hoff] at this; omega
    by_cases hr0 : rem = 0
    · subst hr0
      have hk7 : kind.val = 7 := by omega
      have hbody : f5w24_rank.trace_guard_w24_loop0_loop0.body w j r_u
          { start := kind, «end» := 7#usize, exhausted := false } raw =
          Result.ok (ControlFlow.cont ({ start := kind, «end» := 7#usize, exhausted := true }, raw1)) := by
        unfold f5w24_rank.trace_guard_w24_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hraw_ok, bind_ok, bind_lift, bind_lift]
        dsimp only [off, i_sub] at h1_ok
        rw [h1_ok, bind_ok, ite_eq_left (show kind.val = (7#usize).val from hk7)]
      have hdone : f5w24_rank.trace_guard_w24_loop0_loop0
          { start := kind, «end» := 7#usize, exhausted := true } w raw1 j r_u = Result.ok raw1 := by
        unfold f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
        unfold f5w24_rank.trace_guard_w24_loop0_loop0.body
        rw [usize_range_incl_next_exhausted, prod_bind_ok, bind_ok]
      refine ⟨raw1, ?_, hlen1, hrow1, hcan1, ?_⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
        unfold f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hdone
      · intro r hr i hi
        rw [hat1 r hr i hi]
        by_cases hcur : r = r_u.val ∧ off.val + (0#usize).val ≤ i ∧ i < off.val + 5
        · rw [dite_eq_left hcur, ite_eq_left ⟨hcur.1, by rw [hoff, hk7] at *; simp at hcur; omega, by rw [hoff, hk7] at *; omega⟩]
          have hli : i - off.val < 5 := by omega
          rw [quintic_limb_eq_coord val cval ⟨i - off.val, hli⟩, aval,
              rawWeightF_eq_concrete_W p zs hzs kind.val j.val (by omega) hj]
          have hW_eq : V2.ZK3.Concrete.W p kind.val j.val = V2.ZK3.Concrete.weights p (kind.val - 1) j.val := by
            unfold V2.ZK3.Concrete.W; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [hW_eq]; unfold V2.ZK3.Concrete.baseEntry
          have hmod : i % 5 = i - off.val := by rw [hoff] at *; omega
          have hdiv : i / 5 = kind.val - 1 := by rw [hoff] at *; omega
          rw [ite_eq_left (by omega), show (7 * (i % 5) + i / 5) % 7 = kind.val - 1 by omega,
              show (7 * (i % 5) + i / 5) / 7 = i - off.val by omega]
        · rw [dite_eq_right hcur, ite_eq_right]
          intro hbad; apply hcur; rw [hoff, hk7] at *; refine ⟨hbad.1, by simp; omega, by omega⟩
    · have hne7 : kind.val ≠ 7 := by omega
      obtain ⟨raw', hrest, hlen', hrow', hcan', hat'⟩ :=
        hrem_next (by simp [next_k, hne7]) (by simp [next_k, hne7]; omega)
      refine ⟨raw', ?_, hlen', hrow', hcan', hat'⟩
      have hbody : f5w24_rank.trace_guard_w24_loop0_loop0.body w j r_u
          { start := kind, «end» := 7#usize, exhausted := false } raw =
          Result.ok (ControlFlow.cont ({ start := next_k, «end» := 7#usize, exhausted := decide (rem = 0) }, raw1)) := by
        unfold f5w24_rank.trace_guard_w24_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hraw_ok, bind_ok, bind_lift, bind_lift]
        dsimp only [off, i_sub] at h1_ok
        rw [h1_ok, bind_ok, hnext_iter]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
      unfold f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
-- Loop 0 outer (`j = 0..1024`)

private theorem tg_loop0 (p : Points) (zs : Fin 3 → F × F) (hzs : ∀ k : Fin 3, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2))) (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv p.x zs w) : ∀ (rem : ℕ) (j : Usize) (_hj : j.val + rem = 1024)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi))
    (_hval : ∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
      absM31 ((raw.val[r]'(by omega)).val[i]'(by rw [hrow]; omega)) =
        if V2.ZK3.Concrete.row r < j.val ∧ i < 35 then
          V2.ZK3.Concrete.baseEntry p (7 * (i % 5) + i / 5) (V2.ZK3.Concrete.row r)
        else 0),
    ∃ raw1 : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop0 { start := j, «end» := 1024#usize } w 7#usize raw = Result.ok raw1 ∧
      ∃ (hlen1 : raw1.val.length = 1024)
        (hrow1 : ∀ (r : ℕ) (hr : r < raw1.val.length), (raw1.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < raw1.val.length) (i : ℕ) (hi : i < (raw1.val[r]'hr).val.length),
        CanonM31 ((raw1.val[r]'hr).val[i]'hi)) ∧
      (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw1.val[r]'(by rw [hlen1]; exact hr)).val[i]'(by rw [hrow1 r (by rw [hlen1]; exact hr)]; exact hi)) =
          if i < 35 then V2.ZK3.Concrete.baseEntry p (7 * (i % 5) + i / 5) (V2.ZK3.Concrete.row r) else 0) := by
  intro rem; induction rem with
  | zero =>
    intro j hj raw hlen hrow hcan hval
    refine ⟨raw, ?_, hlen, hrow, hcan, fun r hr i hi => by
      rw [hval r hr i hi]; have hlt := concrete_row_lt r hr; simp [show V2.ZK3.Concrete.row r < j.val by omega]⟩
    unfold f5w24_rank.trace_guard_w24_loop0; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop0.body
    rw [usize_range_next_done _ _ (by change ¬ j.val < 1024; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro j hj raw hlen hrow hcan hval
    have hjlt : j.val < 1024 := by omega
    let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt j 1024#usize (by change j.val < 1024; exact hjlt)
    let r_u : Usize := UScalar.ofNatCore (V2.Sound.IOP.Payment.swapDigits ⟨j.val, hjlt⟩).val (usize_lt_pow_big _ (by have := (V2.Sound.IOP.Payment.swapDigits ⟨j.val, hjlt⟩).isLt; omega))
    have hjeq : UScalar.ofNatCore j.val (usize_lt_pow_big _ (by omega)) = j := UScalar.val_eq_imp _ _ rfl
    have hr_ok : transport.Variant.row transport.Variant.S2 j = Result.ok r_u := by
      have h := variant_row_s2_refines ⟨j.val, hjlt⟩
      rw [hjeq] at h; exact h
    have hr_eq : r_u.val = V2.ZK3.Concrete.row j.val := by
      change (V2.Sound.IOP.Payment.swapDigits ⟨j.val, hjlt⟩).val = _
      exact (tauRowNat_eq_swapDigits ⟨j.val, hjlt⟩).symm.trans (tauRowNat_eq_row j.val hjlt)
    have hrinc : core.ops.range.RangeInclusive.new 1#usize 7#usize =
        Result.ok { start := 1#usize, «end» := 7#usize, exhausted := false } := rfl
    obtain ⟨raw_m, hm_ok, hlenm, hrowm, hcanm, hatm⟩ :=
      tg_loop0_mid p zs hzs w hw j r_u hjlt hr_eq 7 1#usize le_rfl (by decide) raw hlen hrow hcan
    have hvalm : ∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw_m.val[r]'(by omega)).val[i]'(by rw [hrowm]; omega)) =
          if V2.ZK3.Concrete.row r < j1.val ∧ i < 35 then
            V2.ZK3.Concrete.baseEntry p (7 * (i % 5) + i / 5) (V2.ZK3.Concrete.row r)
          else 0 := by
      intro r hr i hi
      rw [hatm r hr i hi]
      by_cases hrr : r = r_u.val
      · have hrowr : V2.ZK3.Concrete.row r = j.val := by
          rw [hrr, hr_eq, concrete_row_involution j.val hjlt]
        by_cases hi35 : i < 35
        · rw [ite_eq_left ⟨hrr, by simp, hi35⟩, ite_eq_left ⟨by rw [hrowr]; change j.val < j.val + 1; omega, hi35⟩, hrowr]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), hval r hr i hi, ite_eq_right (by omega)]
      · have hrowr_ne : V2.ZK3.Concrete.row r ≠ j.val := by
          intro he; apply hrr
          rw [hr_eq, ← he, concrete_row_involution r hr]
        rw [ite_eq_right (by omega), hval r hr i hi]
        have hiff : (V2.ZK3.Concrete.row r < j.val ∧ i < 35) ↔ (V2.ZK3.Concrete.row r < j1.val ∧ i < 35) := by
          change _ ↔ (V2.ZK3.Concrete.row r < j.val + 1 ∧ i < 35); omega
        by_cases h : V2.ZK3.Concrete.row r < j.val ∧ i < 35
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    obtain ⟨raw1, hrest, hlen1, hrow1, hcan1, hval1⟩ :=
      ih j1 (by change j.val + 1 + rem = 1024; omega) raw_m hlenm hrowm hcanm hvalm
    refine ⟨raw1, ?_, hlen1, hrow1, hcan1, hval1⟩
    have hbody : f5w24_rank.trace_guard_w24_loop0.body w 7#usize { start := j, «end» := 1024#usize } raw =
        Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, raw_m)) := by
      unfold f5w24_rank.trace_guard_w24_loop0.body
      rw [hnext, prod_bind_ok]; dsimp only
      have hm_ok' : f5w24_rank.trace_guard_w24_loop0_loop0 { start := 1#usize, «end» := 7#usize, exhausted := false } w raw j r_u = Result.ok raw_m := hm_ok
      rw [hr_ok, bind_ok, hrinc, bind_ok, hm_ok', bind_ok]
    unfold f5w24_rank.trace_guard_w24_loop0; rw [loop]; dsimp only
    rw [hbody, bind_ok]; exact hrest

private theorem tg_loop1_s : ∀ (unit_cols : Array (Array M31 4#usize) 4#usize)
    (_huc_c : ∀ k s : Fin 4, CanonM31 ((unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).val[s.val]'(by rw [(unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).property]; exact s.isLt)))
    (off : Usize) (_hoff : 35 ≤ off.val ∧ off.val + 4 ≤ 119)
    (bj : M31) (_hbj : CanonM31 bj) (k_u r_u : Usize) (hklt : k_u.val < 4) (_hrlt : r_u.val < 1024)
    (rem : ℕ) (s : Usize) (_hs : s.val + rem = 4)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi)),
    ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0 { start := s, «end» := 4#usize }
        raw unit_cols off bj k_u r_u = Result.ok raw' ∧
      ∃ (hlen' : raw'.val.length = 1024)
        (hrow' : ∀ (r : ℕ) (hr : r < raw'.val.length), (raw'.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < raw'.val.length) (i : ℕ) (hi : i < (raw'.val[r]'hr).val.length),
        CanonM31 ((raw'.val[r]'hr).val[i]'hi)) ∧
      (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw'.val[r]'(by rw [hlen']; exact hr)).val[i]'(by rw [hrow' r (by rw [hlen']; exact hr)]; exact hi)) =
          if h : r = r_u.val ∧ off.val + s.val ≤ i ∧ i < off.val + 4 then
            absM31 bj * absM31 ((unit_cols.val[k_u.val]'(by rw [unit_cols.property]; exact hklt)).val[i - off.val]'(by rw [(unit_cols.val[k_u.val]'(by rw [unit_cols.property]; exact hklt)).property]; change i - off.val < 4; omega))
          else absM31 ((raw.val[r]'(by rw [hlen]; exact hr)).val[i]'(by rw [hrow r (by rw [hlen]; exact hr)]; exact hi))) := by
  intro unit_cols huc_c off hoff bj hbj k_u r_u hklt hrlt rem; induction rem with
  | zero =>
    intro s hs raw hlen hrow hcan
    refine ⟨raw, ?_, hlen, hrow, hcan, fun r hr i hi => by rw [dite_eq_right (by omega)]⟩
    unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body
    rw [usize_range_next_done _ _ (by change ¬ s.val < 4; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro s hs raw hlen hrow hcan
    have hslt : s.val < 4 := by omega
    let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt s 4#usize (by change s.val < 4; exact hslt)
    have hga := array_index_ok unit_cols k_u (by rw [unit_cols.property]; exact hklt)
    let uck := unit_cols.val[k_u.val]'(by rw [unit_cols.property]; exact hklt)
    have hgm := array_index_ok uck s (by rw [uck.property]; exact hslt)
    obtain ⟨m1, hm1, cm1, am1⟩ := m31_mul_refines bj (uck.val[s.val]'(by rw [uck.property]; exact hslt))
      hbj (huc_c ⟨k_u.val, hklt⟩ ⟨s.val, hslt⟩)
    obtain ⟨back_r, hbm_r, hbm_rv⟩ := vec_index_mut_ok raw r_u (by omega)
    let row_v := raw.val[r_u.val]'(by omega)
    let idx := Usize.wrapping_add off s
    have hidx : idx.val = off.val + s.val := usize_add_no_wrap off s (by omega)
    obtain ⟨back_i, hbm_i, hbm_iv⟩ := vec_index_mut_ok row_v idx (by rw [hrow]; omega)
    let v1 := back_i m1
    let raw_m := back_r v1
    have hrawm_v : raw_m.val = raw.val.set r_u.val v1 := hbm_rv v1
    have hv1_v : v1.val = row_v.val.set idx.val m1 := hbm_iv m1
    have hlenm : raw_m.val.length = 1024 := by rw [hrawm_v, List.length_set, hlen]
    have hrowm : ∀ (r : ℕ) (hr : r < raw_m.val.length), (raw_m.val[r]'hr).val.length = 119 := by
      intro r hr; simp only [hrawm_v]
      by_cases hrr : r = r_u.val
      · subst hrr; simp [hv1_v, hrow, row_v]
      · rw [List.getElem_set_ne (Ne.symm hrr) _]; exact hrow r (by omega)
    have hcanm : ∀ (r : ℕ) (hr : r < raw_m.val.length) (i : ℕ) (hi : i < (raw_m.val[r]'hr).val.length),
        CanonM31 ((raw_m.val[r]'hr).val[i]'hi) := by
      intro r hr i hi; simp only [hrawm_v] at hi ⊢
      by_cases hrr : r = r_u.val
      · subst hrr; simp only [List.getElem_set_self, hv1_v] at hi ⊢
        by_cases hii : i = idx.val
        · subst hii; simp [cm1]
        · rw [List.getElem_set_ne (Ne.symm hii) _]; exact hcan r_u.val (by omega) i (by rw [List.length_set] at hi; exact hi)
      · simp only [List.getElem_set_ne (Ne.symm hrr) _] at hi ⊢; exact hcan r (by omega) i hi
    obtain ⟨raw', hrest, hlen', hrow', hcan', hat'⟩ :=
      ih s1 (by change s.val + 1 + rem = 4; omega) raw_m hlenm hrowm hcanm
    refine ⟨raw', ?_, hlen', hrow', hcan', ?_⟩
    · have hbody : f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body unit_cols off bj k_u r_u
          { start := s, «end» := 4#usize } raw =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, raw_m)) := by
        unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hga, bind_ok, hgm, bind_ok, hm1, bind_ok, hbm_r, prod_bind_ok, bind_lift]
        dsimp only [idx] at hbm_i; rw [hbm_i, prod_bind_ok]
      unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
    · intro r hr i hi
      rw [hat' r hr i hi]
      by_cases h2 : r = r_u.val ∧ off.val + s1.val ≤ i ∧ i < off.val + 4
      · have h21 : off.val + (s.val + 1) ≤ i := h2.2.1
        rw [dite_eq_left h2, dite_eq_left ⟨h2.1, by omega, h2.2.2⟩]
      · rw [dite_eq_right h2]
        by_cases h3 : r = r_u.val ∧ i = off.val + s.val
        · rw [dite_eq_left ⟨h3.1, by omega, by omega⟩]
          simp only [hrawm_v, h3.1, List.getElem_set_self, hv1_v, h3.2, ← hidx, List.getElem_set_self, am1]
          have hi_eq : i - off.val = s.val := by omega
          have hidx_eq : idx.val - off.val = s.val := by rw [hidx]; omega
          congr 2; simp only [hidx_eq, uck]
        · have hnot4 : ¬ (r = r_u.val ∧ off.val + s.val ≤ i ∧ i < off.val + 4) := by
            intro h4; apply h2; refine ⟨h4.1, ?_, h4.2.2⟩
            change off.val + (s.val + 1) ≤ i
            have : i ≠ off.val + s.val := fun he => h3 ⟨h4.1, he⟩
            omega
          rw [dite_eq_right hnot4]
          simp only [hrawm_v]
          by_cases hrr : r = r_u.val
          · subst hrr; simp only [List.getElem_set_self, hv1_v]
            have hne : idx.val ≠ i := by rw [hidx]; intro he; exact h3 ⟨rfl, he.symm⟩
            rw [List.getElem_set_ne hne _]
          · simp only [List.getElem_set_ne (Ne.symm hrr) _]

private theorem tg_loop1_k : ∀ (unit_cols : Array (Array M31 4#usize) 4#usize)
    (_huc_c : ∀ k s : Fin 4, CanonM31 ((unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).val[s.val]'(by rw [(unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).property]; exact s.isLt)))
    (off : Usize) (_hoff : 35 ≤ off.val ∧ off.val + 4 ≤ 119)
    (j_u : Usize) (_hjlt : j_u.val < 256) (bj : M31) (_hbj : CanonM31 bj)
    (rem : ℕ) (k : Usize) (_hk : k.val + rem = 4)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi)),
    ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop1_loop0_loop0 { start := k, «end» := 4#usize }
        raw unit_cols off j_u bj = Result.ok raw' ∧
      ∃ (hlen' : raw'.val.length = 1024)
        (hrow' : ∀ (r : ℕ) (hr : r < raw'.val.length), (raw'.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < raw'.val.length) (i : ℕ) (hi : i < (raw'.val[r]'hr).val.length),
        CanonM31 ((raw'.val[r]'hr).val[i]'hi)) ∧
      (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw'.val[r]'(by rw [hlen']; exact hr)).val[i]'(by rw [hrow' r (by rw [hlen']; exact hr)]; exact hi)) =
          if h : V2.ZK3.Concrete.row r / 4 = j_u.val ∧ k.val ≤ V2.ZK3.Concrete.row r % 4 ∧
                 off.val ≤ i ∧ i < off.val + 4 then
            absM31 bj * absM31 ((unit_cols.val[V2.ZK3.Concrete.row r % 4]'(by rw [unit_cols.property]; exact Nat.mod_lt _ (by decide))).val[i - off.val]'(by rw [(unit_cols.val[V2.ZK3.Concrete.row r % 4]'(by rw [unit_cols.property]; exact Nat.mod_lt _ (by decide))).property]; change i - off.val < 4; omega))
          else absM31 ((raw.val[r]'(by rw [hlen]; exact hr)).val[i]'(by rw [hrow r (by rw [hlen]; exact hr)]; exact hi))) := by
  intro unit_cols huc_c off hoff j_u hjlt bj hbj rem; induction rem with
  | zero =>
    intro k hk raw hlen hrow hcan
    refine ⟨raw, ?_, hlen, hrow, hcan, fun r hr i hi => by rw [dite_eq_right (by omega)]⟩
    unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body
    rw [usize_range_next_done _ _ (by change ¬ k.val < 4; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro k hk raw hlen hrow hcan
    have hklt : k.val < 4 := by omega
    let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt k 4#usize (by change k.val < 4; exact hklt)
    let i0 := Usize.wrapping_mul 4#usize j_u
    have hi0 : i0.val = 4 * j_u.val := usize_mul_no_wrap 4#usize j_u (by have h4 : (4#usize).val = 4 := rfl; rw [h4]; have := usize_max_ge_big 1024 (by decide); omega)
    let i1 := Usize.wrapping_add i0 k
    have hi1 : i1.val = 4 * j_u.val + k.val := by rw [usize_add_no_wrap i0 k (by rw [hi0]; omega), hi0]
    let r_u : Usize := UScalar.ofNatCore (V2.Sound.IOP.Payment.swapDigits ⟨i1.val, by omega⟩).val (usize_lt_pow_big _ (by have := (V2.Sound.IOP.Payment.swapDigits ⟨i1.val, by omega⟩).isLt; omega))
    have hi1eq : UScalar.ofNatCore i1.val (usize_lt_pow_big _ (by omega)) = i1 := UScalar.val_eq_imp _ _ rfl
    have hr_ok : transport.Variant.row transport.Variant.S2 i1 = Result.ok r_u := by
      have h := variant_row_s2_refines ⟨i1.val, by omega⟩
      rw [hi1eq] at h; exact h
    have hr_eq : r_u.val = V2.ZK3.Concrete.row (4 * j_u.val + k.val) := by
      change (V2.Sound.IOP.Payment.swapDigits ⟨i1.val, by omega⟩).val = _
      rw [(tauRowNat_eq_swapDigits ⟨i1.val, by omega⟩).symm, tauRowNat_eq_row i1.val (by omega), hi1]
    have hrlt : r_u.val < 1024 := by rw [hr_eq]; exact concrete_row_lt _ (by omega)
    obtain ⟨raw_m, hm_ok, hlenm, hrowm, hcanm, hatm⟩ :=
      tg_loop1_s unit_cols huc_c off hoff bj hbj k r_u hklt hrlt 4 0#usize (by decide) raw hlen hrow hcan
    obtain ⟨raw', hrest, hlen', hrow', hcan', hat'⟩ :=
      ih k1 (by change k.val + 1 + rem = 4; omega) raw_m hlenm hrowm hcanm
    refine ⟨raw', ?_, hlen', hrow', hcan', ?_⟩
    · have hbody : f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body unit_cols off j_u bj
          { start := k, «end» := 4#usize } raw =
          Result.ok (ControlFlow.cont ({ start := k1, «end» := 4#usize }, raw_m)) := by
        unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, bind_lift]
        dsimp only [i1, i0] at hr_ok
        rw [hr_ok, bind_ok, hm_ok, bind_ok]
      unfold f5w24_rank.trace_guard_w24_loop1_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
    · intro r hr i hi
      rw [hat' r hr i hi]
      by_cases h2 : V2.ZK3.Concrete.row r / 4 = j_u.val ∧ k1.val ≤ V2.ZK3.Concrete.row r % 4 ∧
          off.val ≤ i ∧ i < off.val + 4
      · have h21 : k.val + 1 ≤ V2.ZK3.Concrete.row r % 4 := h2.2.1
        rw [dite_eq_left h2, dite_eq_left ⟨h2.1, by omega, h2.2.2⟩]
      · rw [dite_eq_right h2, hatm r hr i hi]
        have hr_iff : r = r_u.val ↔ V2.ZK3.Concrete.row r / 4 = j_u.val ∧ V2.ZK3.Concrete.row r % 4 = k.val := by
          constructor
          · intro h; rw [h, hr_eq, concrete_row_involution _ (by omega)]; omega
          · rintro ⟨hd, hm⟩
            have hrowr : V2.ZK3.Concrete.row r = 4 * j_u.val + k.val := by omega
            rw [hr_eq, ← hrowr, concrete_row_involution r hr]
        by_cases h3 : r = r_u.val ∧ off.val + (0#usize).val ≤ i ∧ i < off.val + 4
        · rw [dite_eq_left h3]
          have hdm := hr_iff.mp h3.1
          rw [dite_eq_left ⟨hdm.1, by omega, by simp at h3; exact h3.2.1, h3.2.2⟩]
          simp only [hdm.2]
        · rw [dite_eq_right h3, dite_eq_right]
          intro h4; apply h2
          refine ⟨h4.1, ?_, h4.2.2⟩
          change k.val + 1 ≤ V2.ZK3.Concrete.row r % 4
          have hne : V2.ZK3.Concrete.row r % 4 ≠ k.val := fun hm =>
            h3 ⟨hr_iff.mpr ⟨h4.1, hm⟩, by simp; exact h4.2.2.1, h4.2.2.2⟩
          omega

private theorem tg_loop1_j : ∀ (lbasis : alloc.vec.Vec M31) (hlb_l : lbasis.val.length = 256)
    (_hlb_c : ∀ (j : ℕ) (hj : j < lbasis.val.length), CanonM31 (lbasis.val[j]'hj))
    (unit_cols : Array (Array M31 4#usize) 4#usize)
    (_huc_c : ∀ k s : Fin 4, CanonM31 ((unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).val[s.val]'(by rw [(unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).property]; exact s.isLt)))
    (off : Usize) (_hoff : 35 ≤ off.val ∧ off.val + 4 ≤ 119)
    (rem : ℕ) (j : Usize) (_hj : j.val + rem = 256)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi)),
    ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop1_loop0 { start := j, «end» := 256#usize }
        raw lbasis unit_cols off = Result.ok raw' ∧
      ∃ (hlen' : raw'.val.length = 1024)
        (hrow' : ∀ (r : ℕ) (hr : r < raw'.val.length), (raw'.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < raw'.val.length) (i : ℕ) (hi : i < (raw'.val[r]'hr).val.length),
        CanonM31 ((raw'.val[r]'hr).val[i]'hi)) ∧
      (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw'.val[r]'(by rw [hlen']; exact hr)).val[i]'(by rw [hrow' r (by rw [hlen']; exact hr)]; exact hi)) =
          if h : j.val ≤ V2.ZK3.Concrete.row r / 4 ∧ off.val ≤ i ∧ i < off.val + 4 then
            absM31 (lbasis.val[V2.ZK3.Concrete.row r / 4]'(by have := concrete_row_lt r hr; omega)) *
              absM31 ((unit_cols.val[V2.ZK3.Concrete.row r % 4]'(by rw [unit_cols.property]; exact Nat.mod_lt _ (by decide))).val[i - off.val]'(by rw [(unit_cols.val[V2.ZK3.Concrete.row r % 4]'(by rw [unit_cols.property]; exact Nat.mod_lt _ (by decide))).property]; change i - off.val < 4; omega))
          else absM31 ((raw.val[r]'(by rw [hlen]; exact hr)).val[i]'(by rw [hrow r (by rw [hlen]; exact hr)]; exact hi))) := by
  intro lbasis hlb_l hlb_c unit_cols huc_c off hoff rem; induction rem with
  | zero =>
    intro j hj raw hlen hrow hcan
    refine ⟨raw, ?_, hlen, hrow, hcan, fun r hr i hi => by
      have := concrete_row_lt r hr; rw [dite_eq_right (by omega)]⟩
    unfold f5w24_rank.trace_guard_w24_loop1_loop0; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop1_loop0.body
    rw [usize_range_next_done _ _ (by change ¬ j.val < 256; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro j hj raw hlen hrow hcan
    have hjlt : j.val < 256 := by omega
    let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt j 256#usize (by change j.val < 256; exact hjlt)
    have hgb := vec_index_ok lbasis j (by omega)
    let bj := lbasis.val[j.val]'(by omega)
    obtain ⟨raw_m, hm_ok, hlenm, hrowm, hcanm, hatm⟩ :=
      tg_loop1_k unit_cols huc_c off hoff j hjlt bj (hlb_c j.val (by omega)) 4 0#usize (by decide) raw hlen hrow hcan
    obtain ⟨raw', hrest, hlen', hrow', hcan', hat'⟩ :=
      ih j1 (by change j.val + 1 + rem = 256; omega) raw_m hlenm hrowm hcanm
    refine ⟨raw', ?_, hlen', hrow', hcan', ?_⟩
    · have hbody : f5w24_rank.trace_guard_w24_loop1_loop0.body lbasis unit_cols off
          { start := j, «end» := 256#usize } raw =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 256#usize }, raw_m)) := by
        unfold f5w24_rank.trace_guard_w24_loop1_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgb, bind_ok, hm_ok, bind_ok]
      unfold f5w24_rank.trace_guard_w24_loop1_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
    · intro r hr i hi
      rw [hat' r hr i hi]
      by_cases h2 : j1.val ≤ V2.ZK3.Concrete.row r / 4 ∧ off.val ≤ i ∧ i < off.val + 4
      · have h21 : j.val + 1 ≤ V2.ZK3.Concrete.row r / 4 := h2.1
        rw [dite_eq_left h2, dite_eq_left ⟨by omega, h2.2⟩]
      · rw [dite_eq_right h2, hatm r hr i hi]
        by_cases h3 : V2.ZK3.Concrete.row r / 4 = j.val ∧ (0#usize).val ≤ V2.ZK3.Concrete.row r % 4 ∧
            off.val ≤ i ∧ i < off.val + 4
        · rw [dite_eq_left h3, dite_eq_left ⟨by omega, h3.2.2⟩]; simp only [h3.1, bj]
        · rw [dite_eq_right h3, dite_eq_right]
          intro h4; apply h2
          refine ⟨?_, h4.2⟩
          change j.val + 1 ≤ V2.ZK3.Concrete.row r / 4
          have hne : V2.ZK3.Concrete.row r / 4 ≠ j.val := fun he => h3 ⟨he, by simp, h4.2⟩
          omega
-- Loop 1 outer (`qi = 0..20`)

private theorem tg_loop1 (hrev : U32ReverseBitsExactSpec) (p : Points) (queries : Slice U32)
    (hqlen : queries.val.length = 21)
    (hqlt : ∀ qi : Fin 21, (queries.val[qi.val]'(by omega)).val < 2097152)
    (hqnode : ∀ qi : Fin 21, 2 * (V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val).1 ^ 2 - 1 = p.node qi)
    (pts : Fin 21 → M × M) (hpts_eq : pts = fun qi => V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val)
    (hpts_nz : ∀ qi : Fin 21, (pts qi).1 ≠ 0 ∧ (pts qi).2 ≠ 0) : ∀ (rem : ℕ) (qi : Usize) (_hqi : qi.val + rem = 21)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi))
    (_hval : ∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
      absM31 ((raw.val[r]'(by omega)).val[i]'(by rw [hrow]; omega)) =
        if i < 35 + 4 * qi.val then
          (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 => V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r)) ⟨i, hi⟩
        else 0),
    ∃ raw2 : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop1 queries 35#usize raw qi = Result.ok (raw2, 21#usize) ∧
      ∃ (hlen2 : raw2.val.length = 1024)
        (hrow2 : ∀ (r : ℕ) (hr : r < raw2.val.length), (raw2.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < raw2.val.length) (i : ℕ) (hi : i < (raw2.val[r]'hr).val.length),
        CanonM31 ((raw2.val[r]'hr).val[i]'hi)) ∧
      (∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw2.val[r]'(by rw [hlen2]; exact hr)).val[i]'(by rw [hrow2 r (by rw [hlen2]; exact hr)]; exact hi)) =
          (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 => V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r)) ⟨i, hi⟩) := by
  intro rem; induction rem with
  | zero =>
    intro qi hqi raw hlen hrow hcan hval
    have hqe : qi = 21#usize := UScalar.val_eq_imp _ _ (by change qi.val = 21; omega)
    subst hqe
    refine ⟨raw, ?_, hlen, hrow, hcan, fun r hr i hi => by
      rw [hval r hr i hi, ite_eq_left (by change i < 35 + 4 * 21; omega)]⟩
    unfold f5w24_rank.trace_guard_w24_loop1; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop1.body
    rw [ite_eq_right (by change ¬ (21#usize).val < queries.val.length; omega), bind_ok]
  | succ rem ih =>
    intro qi hqi raw hlen hrow hcan hval
    have hqlt_i : qi.val < 21 := by omega
    let qif : Fin 21 := ⟨qi.val, hqlt_i⟩
    have hgq := slice_index_ok queries qi (by omega)
    let u32 := queries.val[qi.val]'(by omega)
    let i1 := UScalar.cast .Usize u32
    have hu32_lt : u32.val < 2097152 := hqlt qif
    have hi1 : i1.val = u32.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by exact usize_lt_pow_big _ (by omega))
    let fi : aspis_core.r0.domain.FibreIndex := i1
    have hfi_ok : aspis_core.r0.domain.FibreIndex.new i1 = Result.ok (core.result.Result.Ok fi) :=
      fibre_index_new_ok i1 (by rw [hi1]; exact hqlt qif)
    have hfi_v : fi.val = i1.val := rfl
    obtain ⟨pt, hpt_ok, cpx, cpy, vpt⟩ := r0_fibre_point_m31_refines hrev fi (by rw [hfi_v, hi1]; exact hqlt qif)
    obtain ⟨ln, hln_ok, cln, aln⟩ := fast_domain_line_node_refines fi (by rw [hfi_v, hi1]; exact hqlt qif)
    have haln_node : absM31 ln = p.node qif := by
      rw [aln, hfi_v, hi1]; exact hqnode qif
    obtain ⟨lbasis, hlb_ok, hlb_l, hlb_c, hlb_a⟩ := basis_m31_refines ln cln
    have huc_call : ∀ k : Usize, (hk : k.val < 4) →
        ∃ a : Array M31 4#usize,
          f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut (pt.x, pt.y) k =
            Result.ok (a, (pt.x, pt.y)) ∧
          (∀ s : Fin 4, CanonM31 (a.val[s.val]'(by rw [a.property]; exact s.isLt))) ∧
          (∀ s : Fin 4, absM31 (a.val[s.val]'(by rw [a.property]; exact s.isLt)) =
            unitColsM (pts qif).1 (pts qif).2 ⟨k.val, hk⟩ s) := fun k hk => by
      obtain ⟨a, ha_ok, ha_c, ha_a⟩ := phi_inverse_unit_col_refines pt.x pt.y cpx cpy k hk
      have hptx : absM31 pt.x = (pts qif).1 := by
        have := congrArg Prod.fst vpt; rw [hpts_eq]; simpa [hfi_v, hi1] using this
      have hpty : absM31 pt.y = (pts qif).2 := by
        have := congrArg Prod.snd vpt; rw [hpts_eq]; simpa [hfi_v, hi1] using this
      exact ⟨a, ha_ok, ha_c, fun s => by rw [ha_a s, hptx, hpty]⟩
    choose ucf hucf_ok hucf_c hucf_a using fun k : Fin 4 => huc_call (UScalar.ofNatCore k.val (usize_lt_pow_big _ (by omega))) k.isLt
    obtain ⟨unit_cols, huc_ok, huc_at⟩ := array_from_fn_4_m31
      f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314
      (pt.x, pt.y) ucf (fun k hk => by
        have h := hucf_ok ⟨k.val, hk⟩
        have hk_eq : UScalar.ofNatCore k.val (usize_lt_pow_big _ (by omega)) = k := UScalar.val_eq_imp _ _ rfl
        rw [hk_eq] at h; exact h)
    have huc_c : ∀ k s : Fin 4,
        CanonM31 ((unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).val[s.val]'(by rw [(unit_cols.val[k.val]'(by rw [unit_cols.property]; exact k.isLt)).property]; exact s.isLt)) := by
      intro k s; simp only [huc_at k]; exact hucf_c k s
    let i2 := Usize.wrapping_mul 4#usize qi
    have hi2 : i2.val = 4 * qi.val := usize_mul_no_wrap 4#usize qi (by
      have h4 : (4#usize).val = 4 := rfl; rw [h4]; have := usize_max_ge_big 100 (by decide); omega)
    let off := Usize.wrapping_add 35#usize i2
    have hoff : off.val = 35 + 4 * qi.val := by
      rw [usize_add_no_wrap 35#usize i2 (by
        have h35 : (35#usize).val = 35 := rfl; rw [h35, hi2]; have := usize_max_ge_big 120 (by decide); omega), hi2]; rfl
    obtain ⟨raw_m, hm_ok, hlenm, hrowm, hcanm, hatm⟩ :=
      tg_loop1_j lbasis hlb_l hlb_c unit_cols huc_c off (by omega) 256 0#usize (by decide) raw hlen hrow hcan
    let qi1 := Usize.wrapping_add qi 1#usize
    have hqi1 : qi1.val = qi.val + 1 := usize_add_no_wrap qi 1#usize (by
      have h1 : (1#usize).val = 1 := rfl; rw [h1]; have := usize_max_ge_big 22 (by decide); omega)
    have hvalm : ∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
        absM31 ((raw_m.val[r]'(by omega)).val[i]'(by rw [hrowm]; omega)) =
          if i < 35 + 4 * qi1.val then
            (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 => V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r)) ⟨i, hi⟩
          else 0 := by
      intro r hr i hi
      rw [hatm r hr i hi]
      by_cases hband : off.val ≤ i ∧ i < off.val + 4
      · rw [dite_eq_left ⟨by simp, hband⟩, ite_eq_left (by omega)]
        have h35 : ¬ i < 35 := by omega
        change absM31 (lbasis.val[V2.ZK3.Concrete.row r / 4]'_) * _ = _
        rw [hlb_a _ _, haln_node]
        let kf : Fin 4 := ⟨V2.ZK3.Concrete.row r % 4, Nat.mod_lt _ (by decide)⟩
        let sf : Fin 4 := ⟨i - off.val, by omega⟩
        have huc_val : absM31 ((unit_cols.val[kf.val]'(by rw [unit_cols.property]; exact kf.isLt)).val[sf.val]'(by rw [(unit_cols.val[kf.val]'(by rw [unit_cols.property]; exact kf.isLt)).property]; exact sf.isLt)) =
            unitColsM (pts qif).1 (pts qif).2 kf sf := by
          simp only [huc_at kf]; exact hucf_a kf sf
        rw [huc_val]
        change V2.ZK3.Concrete.line (p.node qif) (V2.ZK3.Concrete.row r / 4) 8 *
            unitColsM (pts qif).1 (pts qif).2 kf sf =
          (traceObsEquiv pts hpts_nz (fun idx : Fin 119 => V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r))) ⟨i, hi⟩
        simp only [traceObsEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right h35]
        have hqi_id : (⟨(i - 35) / 4, by omega⟩ : Fin 21) = qif := Fin.ext (by simp [qif]; omega)
        have hs_id : (⟨(i - 35) % 4, by omega⟩ : Fin 4) = sf := Fin.ext (by simp [sf]; omega)
        have hq_val : (i - 35) / 4 = qif.val := congrArg Fin.val hqi_id
        rw [hqi_id, hs_id, Finset.sum_eq_single kf]
        · unfold V2.ZK3.Concrete.baseEntry V2.ZK3.Concrete.leaf
          rw [ite_eq_right (by omega)]
          simp only [hq_val]
          have h1 : (35 + 4 * qif.val + kf.val - 35) % 4 = kf.val := by omega
          have h2 : (35 + 4 * qif.val + kf.val - 35) / 4 % 21 = qif.val := by have := qif.isLt; omega
          have hkf_eq : (⟨(35 + 4 * qif.val + kf.val - 35) / 4 % 21, by omega⟩ : Fin 21) = qif := Fin.ext h2
          rw [h1, ite_eq_left rfl, hkf_eq, mul_comm]
        · intro k' _ hne
          unfold V2.ZK3.Concrete.baseEntry V2.ZK3.Concrete.leaf
          rw [ite_eq_right (by omega)]
          simp only [hq_val]
          have h1 : (35 + 4 * qif.val + k'.val - 35) % 4 = k'.val := by omega
          have hne' : V2.ZK3.Concrete.row r % 4 ≠ k'.val := fun he => hne (Fin.ext he.symm)
          rw [h1, ite_eq_right hne', mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ kf)).elim
      · rw [dite_eq_right (by intro h; exact hband h.2), hval r hr i hi]
        have hiff : i < 35 + 4 * qi.val ↔ i < 35 + 4 * qi1.val := by omega
        by_cases hlt : i < 35 + 4 * qi.val
        · rw [ite_eq_left hlt, ite_eq_left (hiff.mp hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hiff.mpr h))]
    obtain ⟨raw2, hrest, hlen2, hrow2, hcan2, hval2⟩ :=
      ih qi1 (by omega) raw_m hlenm hrowm hcanm hvalm
    refine ⟨raw2, ?_, hlen2, hrow2, hcan2, hval2⟩
    have hbody : f5w24_rank.trace_guard_w24_loop1.body queries 35#usize raw qi =
        Result.ok (ControlFlow.cont (raw_m, qi1)) := by
      unfold f5w24_rank.trace_guard_w24_loop1.body
      rw [ite_eq_left (by change qi.val < queries.val.length; omega), hgq, bind_ok, bind_lift]
      dsimp only [i1, u32] at hfi_ok
      dsimp only [fi] at hpt_ok hln_ok
      rw [hfi_ok, bind_ok]; dsimp only
      rw [hpt_ok, bind_ok, hln_ok, bind_ok, hlb_ok, bind_ok, huc_ok, bind_ok,
          bind_lift, bind_lift]
      dsimp only [off, i2] at hm_ok
      rw [hm_ok, bind_ok, bind_lift]
    unfold f5w24_rank.trace_guard_w24_loop1; rw [loop]; dsimp only
    rw [hbody, bind_ok]; exact hrest

private theorem tg_loop2_in (raw2 : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen2 : raw2.val.length = 1024)
    (hrow2 : ∀ (r : ℕ) (hr : r < raw2.val.length), (raw2.val[r]'hr).val.length = 119)
    (hcan2 : ∀ (r : ℕ) (hr : r < raw2.val.length) (i : ℕ) (hi : i < (raw2.val[r]'hr).val.length), CanonM31 ((raw2.val[r]'hr).val[i]'hi))
    (dep : alloc.vec.Vec M31)
    (hdep_v : dep.val = (raw2.val[1023]'(by rw [hlen2]; decide)).val) : ∀ (row_u : Usize) (_hrlt : row_u.val < 1023)
    (rem : ℕ) (i : Usize) (_hi : i.val + rem = 119)
    (bal : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : bal.val.length = 1023)
    (hrow : ∀ (r : ℕ) (hr : r < bal.val.length), (bal.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < bal.val.length) (k : ℕ) (hk : k < (bal.val[r]'hr).val.length),
      CanonM31 ((bal.val[r]'hr).val[k]'hk)),
    ∃ bal' : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop2_loop0 { start := i, «end» := 119#usize } raw2 dep bal row_u =
        Result.ok bal' ∧
      ∃ (hlen' : bal'.val.length = 1023)
        (hrow' : ∀ (r : ℕ) (hr : r < bal'.val.length), (bal'.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < bal'.val.length) (k : ℕ) (hk : k < (bal'.val[r]'hr).val.length),
        CanonM31 ((bal'.val[r]'hr).val[k]'hk)) ∧
      (∀ (r : ℕ) (hr : r < 1023) (k : ℕ) (hk : k < 119),
        absM31 ((bal'.val[r]'(by rw [hlen']; exact hr)).val[k]'(by rw [hrow' r (by rw [hlen']; exact hr)]; exact hk)) =
          if r = row_u.val ∧ i.val ≤ k then
            absM31 ((raw2.val[r]'(by omega)).val[k]'(by rw [hrow2]; omega)) -
              absM31 ((raw2.val[1023]'(by omega)).val[k]'(by rw [hrow2]; omega))
          else absM31 ((bal.val[r]'(by rw [hlen]; exact hr)).val[k]'(by rw [hrow r (by rw [hlen]; exact hr)]; exact hk))) := by
  intro row_u hrlt rem; induction rem with
  | zero =>
    intro i hi bal hlen hrow hcan
    refine ⟨bal, ?_, hlen, hrow, hcan, fun r hr k hk => by rw [ite_eq_right (by omega)]⟩
    unfold f5w24_rank.trace_guard_w24_loop2_loop0; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop2_loop0.body
    rw [usize_range_next_done _ _ (by change ¬ i.val < 119; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro i hi bal hlen hrow hcan
    have hilt : i.val < 119 := by omega
    let i1 : Usize := UScalar.ofNatCore (i.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt i 119#usize (by change i.val < 119; exact hilt)
    have hgr := vec_index_ok raw2 row_u (by omega)
    have hgm := vec_index_ok (raw2.val[row_u.val]'(by omega)) i (by rw [hrow2]; omega)
    have hgd := vec_index_ok dep i (by rw [hdep_v, hrow2]; omega)
    have hdep_at : dep.val[i.val]'(by rw [hdep_v, hrow2]; omega) =
        (raw2.val[1023]'(by omega)).val[i.val]'(by rw [hrow2]; omega) := by simp only [hdep_v]
    obtain ⟨m2, hm2, cm2, am2⟩ := m31_sub_refines
      ((raw2.val[row_u.val]'(by omega)).val[i.val]'(by rw [hrow2]; omega))
      (dep.val[i.val]'(by rw [hdep_v, hrow2]; omega))
      (hcan2 row_u.val (by omega) i.val (by rw [hrow2]; omega))
      (by rw [hdep_at]; exact hcan2 1023 (by omega) i.val (by rw [hrow2]; omega))
    obtain ⟨back_r, hbm_r, hbm_rv⟩ := vec_index_mut_ok bal row_u (by omega)
    let row_b := bal.val[row_u.val]'(by omega)
    obtain ⟨back_i, hbm_i, hbm_iv⟩ := vec_index_mut_ok row_b i (by rw [hrow]; omega)
    let v_new := back_i m2
    let bal_m := back_r v_new
    have hbalm_v : bal_m.val = bal.val.set row_u.val v_new := hbm_rv v_new
    have hvnew_v : v_new.val = row_b.val.set i.val m2 := hbm_iv m2
    have hlenm : bal_m.val.length = 1023 := by rw [hbalm_v, List.length_set, hlen]
    have hrowm : ∀ (r : ℕ) (hr : r < bal_m.val.length), (bal_m.val[r]'hr).val.length = 119 := by
      intro r hr; simp only [hbalm_v]
      by_cases hrr : r = row_u.val
      · subst hrr; simp [hvnew_v, hrow, row_b]
      · rw [List.getElem_set_ne (Ne.symm hrr) _]; exact hrow r (by omega)
    have hcanm : ∀ (r : ℕ) (hr : r < bal_m.val.length) (k : ℕ) (hk : k < (bal_m.val[r]'hr).val.length),
        CanonM31 ((bal_m.val[r]'hr).val[k]'hk) := by
      intro r hr k hk; simp only [hbalm_v] at hk ⊢
      by_cases hrr : r = row_u.val
      · subst hrr; simp only [List.getElem_set_self, hvnew_v] at hk ⊢
        by_cases hki : k = i.val
        · subst hki; simp [cm2]
        · rw [List.getElem_set_ne (Ne.symm hki) _]; exact hcan row_u.val (by omega) k (by rw [List.length_set] at hk; exact hk)
      · simp only [List.getElem_set_ne (Ne.symm hrr) _] at hk ⊢; exact hcan r (by omega) k hk
    obtain ⟨bal', hrest, hlen', hrow', hcan', hat'⟩ :=
      ih i1 (by change i.val + 1 + rem = 119; omega) bal_m hlenm hrowm hcanm
    refine ⟨bal', ?_, hlen', hrow', hcan', ?_⟩
    · have hbody : f5w24_rank.trace_guard_w24_loop2_loop0.body raw2 dep row_u
          { start := i, «end» := 119#usize } bal =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := 119#usize }, bal_m)) := by
        unfold f5w24_rank.trace_guard_w24_loop2_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgr, bind_ok, hgm, bind_ok, hgd, bind_ok, hm2, bind_ok, hbm_r, prod_bind_ok, hbm_i, prod_bind_ok]
      unfold f5w24_rank.trace_guard_w24_loop2_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
    · intro r hr k hk
      rw [hat' r hr k hk]
      by_cases h2 : r = row_u.val ∧ i1.val ≤ k
      · have h22 : i.val + 1 ≤ k := h2.2
        rw [ite_eq_left h2, ite_eq_left ⟨h2.1, by omega⟩]
      · rw [ite_eq_right h2]
        by_cases h3 : r = row_u.val ∧ k = i.val
        · rw [ite_eq_left ⟨h3.1, by omega⟩]
          simp only [hbalm_v, h3.1, List.getElem_set_self, hvnew_v, h3.2, List.getElem_set_self, am2, hdep_at]
        · rw [ite_eq_right (by intro h4; apply h2; exact ⟨h4.1, by change i.val + 1 ≤ k; omega⟩)]
          simp only [hbalm_v]
          by_cases hrr : r = row_u.val
          · subst hrr; simp only [List.getElem_set_self, hvnew_v]
            have hne : i.val ≠ k := fun he => h3 ⟨rfl, he.symm⟩
            rw [List.getElem_set_ne hne _]
          · simp only [List.getElem_set_ne (Ne.symm hrr) _]

private theorem tg_loop2 (p : Points) (pts : Fin 21 → M × M) (hpts_nz : ∀ qi : Fin 21, (pts qi).1 ≠ 0 ∧ (pts qi).2 ≠ 0)
    (raw2 : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen2 : raw2.val.length = 1024)
    (hrow2 : ∀ (r : ℕ) (hr : r < raw2.val.length), (raw2.val[r]'hr).val.length = 119)
    (hcan2 : ∀ (r : ℕ) (hr : r < raw2.val.length) (i : ℕ) (hi : i < (raw2.val[r]'hr).val.length), CanonM31 ((raw2.val[r]'hr).val[i]'hi))
    (hval2 : ∀ (r : ℕ) (hr : r < 1024) (i : ℕ) (hi : i < 119),
      absM31 ((raw2.val[r]'(by rw [hlen2]; exact hr)).val[i]'(by rw [hrow2 r (by rw [hlen2]; exact hr)]; exact hi)) =
        traceObsEquiv pts hpts_nz (fun idx : Fin 119 => V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r)) ⟨i, hi⟩)
    (dep : alloc.vec.Vec M31)
    (hdep_v : dep.val = (raw2.val[1023]'(by rw [hlen2]; decide)).val) : ∀ (rem : ℕ) (row_u : Usize) (hr : row_u.val + rem = 1023)
    (bal : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : bal.val.length = 1023)
    (hrow : ∀ (r : ℕ) (hr : r < bal.val.length), (bal.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < bal.val.length) (k : ℕ) (hk : k < (bal.val[r]'hr).val.length),
      CanonM31 ((bal.val[r]'hr).val[k]'hk))
    (_hval : ∀ (r : ℕ) (hr : r < row_u.val) (k : ℕ) (hk : k < 119),
      absM31 ((bal.val[r]'(by omega)).val[k]'(by rw [hrow]; omega)) =
        (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 =>
          V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r) -
            if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
              V2.ZK3.Concrete.baseEntry p idx.val 1023
            else 0) ⟨k, hk⟩),
    ∃ bal1 : alloc.vec.Vec (alloc.vec.Vec M31),
      f5w24_rank.trace_guard_w24_loop2 { start := row_u, «end» := 1023#usize } 119#usize raw2 dep bal =
        Result.ok bal1 ∧
      ∃ (hlen1 : bal1.val.length = 1023)
        (hrow1 : ∀ (r : ℕ) (hr : r < bal1.val.length), (bal1.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < bal1.val.length) (k : ℕ) (hk : k < (bal1.val[r]'hr).val.length),
        CanonM31 ((bal1.val[r]'hr).val[k]'hk)) ∧
      (∀ (r : ℕ) (hr : r < 1023) (k : ℕ) (hk : k < 119),
        absM31 ((bal1.val[r]'(by rw [hlen1]; exact hr)).val[k]'(by rw [hrow1 r (by rw [hlen1]; exact hr)]; exact hk)) =
          (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 =>
            V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r) -
              if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
                V2.ZK3.Concrete.baseEntry p idx.val 1023
              else 0) ⟨k, hk⟩) := by
  intro rem; induction rem with
  | zero =>
    intro row_u hr bal hlen hrow hcan hval
    refine ⟨bal, ?_, hlen, hrow, hcan, fun r hr' k hk => hval r (by omega) k hk⟩
    unfold f5w24_rank.trace_guard_w24_loop2; rw [loop]; dsimp only
    unfold f5w24_rank.trace_guard_w24_loop2.body
    rw [usize_range_next_done _ _ (by change ¬ row_u.val < 1023; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro row_u hr bal hlen hrow hcan hval
    have hrlt : row_u.val < 1023 := by omega
    let row1 : Usize := UScalar.ofNatCore (row_u.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt row_u 1023#usize (by change row_u.val < 1023; exact hrlt)
    -- Active bit test on row_u
    have hshr4 : (Usize.wrapping_shr row_u 4#u32).val = row_u.val / 16 := by
      have h4 : (4 : ℕ) < UScalarTy.Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] <;> decide
      change (row_u.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = row_u.val / 16
      rw [Nat.mod_eq_of_lt h4, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hdiv64 : row_u.val / 16 < 64 := by omega
    have h64v : (64#usize).val = 64 := rfl
    have hm_idx := array_index_ok aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
      (Usize.wrapping_shr row_u 4#u32) (by rw [aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, hshr4, h64v]; exact hdiv64)
    have hand15 : (row_u &&& 15#usize).val = row_u.val % 16 := by
      have h : (row_u &&& 15#usize).val = row_u.val &&& (15#usize).val := BitVec.toNat_and _ _
      rw [h, show (15#usize).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hcast32 : (UScalar.cast .U32 (row_u &&& 15#usize)).val = row_u.val % 16 := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hand15]; change row_u.val % 16 < 2 ^ 32; omega), hand15]
    have hshl16 : (U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))).val = 2 ^ (row_u.val % 16) := by
      change ((1#u16).bv <<< ((UScalar.cast .U32 (row_u &&& 15#usize)).val % 16)).toNat = _
      rw [hcast32, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have h1 : (1#u16).bv.toNat = 1 := rfl
      rw [h1, one_mul, Nat.mod_eq_of_lt (by change 2 ^ (row_u.val % 16) < 2 ^ 16; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mod_lt _ (by decide)))]
    let mask_w := aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val[row_u.val / 16]'(by
      rw [aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, h64v]; exact hdiv64)
    have hbit_eq : ((mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))) = 0#u16) ↔
        V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row row_u.val) = true := by
      have hisact := isActiveMask24_eq_not_inactive (V2.ZK3.Concrete.row row_u.val) (concrete_row_lt _ (by omega))
      rw [concrete_row_involution row_u.val (by omega)] at hisact
      have hand_val : (mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))).val =
          mask_w.val &&& 2 ^ (row_u.val % 16) := by
        have h : (mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))).val =
            mask_w.val &&& (U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))).val :=
          BitVec.toNat_and _ _
        rw [h, hshl16]
      -- Direct equivalence via `Nat.testBit`:
      have htest : ((mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))) = 0#u16) ↔
          isActiveMask24 row_u.val = false := by
        have h0_iff : (mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))) = 0#u16 ↔
            (mask_w.val &&& 2 ^ (row_u.val % 16)) = 0 := by
          constructor
          · intro h; rw [← hand_val, h]; rfl
          · intro h; apply UScalar.val_eq_imp; rw [hand_val, h]; rfl
        rw [h0_iff]
        unfold isActiveMask24; rw [dite_eq_left (show row_u.val / 16 < 64 by omega)]
        have hbit_and : (mask_w.val &&& 2 ^ (row_u.val % 16)) = 0 ↔ (mask_w.val / 2 ^ (row_u.val % 16)) % 2 = 0 := by
          constructor
          · intro h
            have htb := congrArg (fun n => n.testBit (row_u.val % 16)) h
            rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit, Nat.testBit_eq_decide_div_mod_eq] at htb
            simp only [decide_eq_false_iff_not] at htb
            have := Nat.mod_two_eq_zero_or_one (mask_w.val / 2 ^ (row_u.val % 16)); omega
          · intro h
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hb : row_u.val % 16 = b
            · subst hb; simp [Nat.testBit_eq_decide_div_mod_eq, h]
            · simp [hb]
        rw [hbit_and]
        have hmod_cases := Nat.mod_two_eq_zero_or_one (mask_w.val / 2 ^ (row_u.val % 16))
        simp only [Nat.shiftRight_eq_div_pow, mask_w]
        rcases hmod_cases with hz | ho
        · simp only [mask_w] at hz; simp [hz]
        · simp only [mask_w] at ho; simp [ho]
      rw [htest, hisact]; cases V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row row_u.val) <;> simp
    by_cases hinact : V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row row_u.val) = true
    · obtain ⟨bal_m, hm_ok, hlenm, hrowm, hcanm, hatm⟩ :=
        tg_loop2_in raw2 hlen2 hrow2 hcan2 dep hdep_v row_u hrlt 119 0#usize (by decide) bal hlen hrow hcan
      have hvalm : ∀ (r : ℕ) (hr' : r < row1.val) (k : ℕ) (hk : k < 119),
          absM31 ((bal_m.val[r]'(by rw [hlenm]; change r < row_u.val + 1 at hr'; omega)).val[k]'(by rw [hrowm r (by rw [hlenm]; change r < row_u.val + 1 at hr'; omega)]; exact hk)) =
            (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 =>
              V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r) -
                if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
                  V2.ZK3.Concrete.baseEntry p idx.val 1023
                else 0) ⟨k, hk⟩ := by
        intro r hr' k hk
        have hr1023 : r < 1023 := by change r < row_u.val + 1 at hr'; omega
        rw [hatm r hr1023 k hk]
        by_cases hrr : r = row_u.val
        · subst hrr
          rw [ite_eq_left ⟨rfl, by simp⟩, hval2 row_u.val (by omega) k hk, hval2 1023 (by decide) k hk,
              concrete_row_1023]
          rw [← Pi.sub_apply, ← map_sub]
          exact congrArg (fun f => (traceObsEquiv pts hpts_nz) f ⟨k, hk⟩) (funext fun idx => by simp [hinact])
        · rw [ite_eq_right (by omega)]; exact hval r (by change r < row_u.val + 1 at hr'; omega) k hk
      obtain ⟨bal1, hrest, hlen1, hrow1, hcan1, hval1⟩ :=
        ih row1 (by change row_u.val + 1 + rem = 1023; omega) bal_m hlenm hrowm hcanm hvalm
      refine ⟨bal1, ?_, hlen1, hrow1, hcan1, hval1⟩
      have hbody : f5w24_rank.trace_guard_w24_loop2.body 119#usize raw2 dep
          { start := row_u, «end» := 1023#usize } bal =
          Result.ok (ControlFlow.cont ({ start := row1, «end» := 1023#usize }, bal_m)) := by
        unfold f5w24_rank.trace_guard_w24_loop2.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_idx, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
        have hmw_eq : aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val[(Usize.wrapping_shr row_u 4#u32).val]'(by
            rw [aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, hshr4, h64v]; exact hdiv64) = mask_w := by
          simp only [mask_w, hshr4]
        rw [hmw_eq, ite_eq_left (hbit_eq.mpr hinact), hm_ok, bind_ok]
      unfold f5w24_rank.trace_guard_w24_loop2; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
    · have hinact_f : V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row row_u.val) = false :=
        Bool.eq_false_iff.mpr hinact
      obtain ⟨back_r, hbm_r, hbm_rv⟩ := vec_index_mut_ok bal row_u (by omega)
      have hgr := vec_index_ok raw2 row_u (by omega)
      let row_b := bal.val[row_u.val]'(by omega)
      let row_r := raw2.val[row_u.val]'(by omega)
      have hcp := slice_copy_from_slice_ok aspis_core.field.M31.Insts.CoreMarkerCopy
        (alloc.vec.Vec.deref_mut row_b).1 (alloc.vec.Vec.deref row_r) (by
          rw [vec_deref_mut_val_rg, vec_deref_val_rg, hrow row_u.val (by omega), hrow2 row_u.val (by omega)])
      let v_new := (alloc.vec.Vec.deref_mut row_b).2 (alloc.vec.Vec.deref row_r)
      have hvnew_v : v_new.val = row_r.val := Slice.from_val _ _
      let bal_m := back_r v_new
      have hbalm_v : bal_m.val = bal.val.set row_u.val v_new := hbm_rv v_new
      have hlenm : bal_m.val.length = 1023 := by rw [hbalm_v, List.length_set, hlen]
      have hrowm : ∀ (r : ℕ) (hr : r < bal_m.val.length), (bal_m.val[r]'hr).val.length = 119 := by
        intro r hr; simp only [hbalm_v]
        by_cases hrr : r = row_u.val
        · subst hrr; simp [hvnew_v, hrow2, row_r]
        · rw [List.getElem_set_ne (Ne.symm hrr) _]; exact hrow r (by rw [hlen]; omega)
      have hcanm : ∀ (r : ℕ) (hr : r < bal_m.val.length) (k : ℕ) (hk : k < (bal_m.val[r]'hr).val.length),
          CanonM31 ((bal_m.val[r]'hr).val[k]'hk) := by
        intro r hr k hk; simp only [hbalm_v] at hk ⊢
        by_cases hrr : r = row_u.val
        · subst hrr; simp only [List.getElem_set_self, hvnew_v] at hk ⊢
          exact hcan2 row_u.val (by omega) k hk
        · simp only [List.getElem_set_ne (Ne.symm hrr) _] at hk ⊢; exact hcan r (by omega) k hk
      have hvalm : ∀ (r : ℕ) (hr' : r < row1.val) (k : ℕ) (hk : k < 119),
          absM31 ((bal_m.val[r]'(by rw [hlenm]; change r < row_u.val + 1 at hr'; omega)).val[k]'(by rw [hrowm r (by rw [hlenm]; change r < row_u.val + 1 at hr'; omega)]; exact hk)) =
            (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 =>
              V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r) -
                if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
                  V2.ZK3.Concrete.baseEntry p idx.val 1023
                else 0) ⟨k, hk⟩ := by
        intro r hr' k hk
        simp only [hbalm_v]
        by_cases hrr : r = row_u.val
        · subst hrr
          simp only [List.getElem_set_self, hvnew_v, hinact_f, Bool.false_eq_true, ↓reduceIte, sub_zero]
          exact hval2 row_u.val (by omega) k hk
        · simp only [List.getElem_set_ne (Ne.symm hrr) _]
          exact hval r (by change r < row_u.val + 1 at hr'; omega) k hk
      obtain ⟨bal1, hrest, hlen1, hrow1, hcan1, hval1⟩ :=
        ih row1 (by change row_u.val + 1 + rem = 1023; omega) bal_m hlenm hrowm hcanm hvalm
      refine ⟨bal1, ?_, hlen1, hrow1, hcan1, hval1⟩
      have hbody : f5w24_rank.trace_guard_w24_loop2.body 119#usize raw2 dep
          { start := row_u, «end» := 1023#usize } bal =
          Result.ok (ControlFlow.cont ({ start := row1, «end» := 1023#usize }, bal_m)) := by
        unfold f5w24_rank.trace_guard_w24_loop2.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_idx, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
        have hmw_eq : aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val[(Usize.wrapping_shr row_u 4#u32).val]'(by
            rw [aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, hshr4, h64v]; exact hdiv64) = mask_w := by
          simp only [mask_w, hshr4]
        rw [hmw_eq, ite_eq_right (fun h => hinact (hbit_eq.mp h)), hbm_r, prod_bind_ok, bind_lift]
        refine bind_step_rg hgr ?_
        refine bind_step_rg hcp ?_
        rfl
      unfold f5w24_rank.trace_guard_w24_loop2; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest

theorem trace_guard_w24_refines (hrev : U32ReverseBitsExactSpec)
    (p : Points) (zs : Fin 3 → F × F)
    (hzs : ∀ k : Fin 3, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2)))
    (w : f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv p.x zs w)
    (queries : Slice U32) (hqlen : queries.val.length = 21)
    (hqlt : ∀ qi : Fin 21, (queries.val[qi.val]'(by omega)).val < 2097152)
    (hqnode : ∀ qi : Fin 21,
      2 * (V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val).1 ^ 2 - 1 = p.node qi) :
    (∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p) ∧
      (∃ (col_ranks : Array Usize 27#usize) (full : Usize),
        f5w24_rank.trace_guard_w24 w queries 3#usize = Result.ok (core.result.Result.Ok (col_ranks, full)) ∧
        (∀ col : Fin 27, (col_ranks.val[col.val]'(by rw [col_ranks.property]; exact col.isLt)).val =
          freeColTraceRank p col) ∧
        full.val = if (∀ col : Fin 27, freeColTraceRank p col = 119) then 119 else fullBalancedTraceRank p)
    ∨
    (∃ col : Fin 27, freeColTraceRank p col < fullBalancedTraceRank p) ∧
      f5w24_rank.trace_guard_w24 w queries 3#usize = Result.ok (core.result.Result.Err verifier.Error.Rejected) := by
  let pts : Fin 21 → M × M := fun qi =>
    V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val
  have hpts_nz : ∀ qi : Fin 21, (pts qi).1 ≠ 0 ∧ (pts qi).2 ≠ 0 := fun qi =>
    domain_factored_coords_ne_zero _
  let obsEquiv := traceObsEquiv pts hpts_nz
  have h0c : CanonM31 aspis_core.field.M31.ZERO := by unfold CanonM31 aspis_core.field.M31.ZERO; decide
  have h0a : absM31 aspis_core.field.M31.ZERO = 0 := by simp [absM31, aspis_core.field.M31.ZERO]
  -- Initial raw[1024][119] = 0
  obtain ⟨v0, hv0_ok, hv0_v⟩ := vec_from_elem_ok aspis_core.field.M31.Insts.CoreCloneClone
    aspis_core.field.M31.ZERO 119#usize (m31_clone_ok _)
  obtain ⟨raw0, hraw0_ok, hraw0_v⟩ := vec_from_elem_ok
    (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone) v0 1024#usize
    (by obtain ⟨v', hv', hvv'⟩ := vec_clone_ok aspis_core.field.M31.Insts.CoreCloneClone v0
          (fun _ _ => m31_clone_ok _)
        have : v' = v0 := vec_eq_of_val_eq hvv'
        rw [this] at hv'; exact hv')
  -- Loop 0: fill raw[row j][0..35) with 5 limbs of W(1..7, j)
  obtain ⟨raw1, hraw1_ok, hlen1, hrow1, hcan1, hval1⟩ :=
    tg_loop0 p zs hzs w hw 1024 0#usize (by decide) raw0
      (by rw [hraw0_v, List.length_replicate]; rfl)
      (fun r hr => by simp only [hraw0_v, List.getElem_replicate, hv0_v, List.length_replicate]; rfl)
      (fun r hr i hi => by simp only [hraw0_v, List.getElem_replicate, hv0_v]; exact h0c)
      (fun r hr i hi => by simp only [hraw0_v, List.getElem_replicate, hv0_v]; exact h0a)
  -- Loop 1: fill raw[row (4*j + k)][35 + 4*qi + s] = lbasis[j] * unit_cols[k][s] for qi = 0..20
  obtain ⟨raw2, hraw2_ok, hlen2, hrow2, hcan2, hval2⟩ :=
    tg_loop1 hrev p queries hqlen hqlt hqnode pts rfl hpts_nz 21 0#usize (by decide) raw1 hlen1 hrow1 hcan1 (fun r hr i hi => by
      rw [hval1 r hr i hi]
      have h35 : 35 + 4 * (0#usize).val = 35 := by decide
      rw [h35]
      by_cases hi35 : i < 35
      · rw [ite_eq_left hi35, ite_eq_left hi35]; unfold traceObsEquiv; simp [hi35]
      · rw [ite_eq_right hi35, ite_eq_right hi35])
  -- dep = raw2[1023].clone()
  have hgdep := vec_index_ok raw2 1023#usize (by rw [hlen2]; decide)
  let dep_src := raw2.val[1023]'(by rw [hlen2]; decide)
  obtain ⟨dep, hdep_ok, hdep_v⟩ := vec_clone_ok aspis_core.field.M31.Insts.CoreCloneClone dep_src
    (fun _ _ => m31_clone_ok _)
  obtain ⟨v2, hv2_ok, hv2_v⟩ := vec_from_elem_ok aspis_core.field.M31.Insts.CoreCloneClone
    aspis_core.field.M31.ZERO 119#usize (m31_clone_ok _)
  obtain ⟨bal0, hbal0_ok, hbal0_v⟩ := vec_from_elem_ok
    (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone) v2 1023#usize
    (by obtain ⟨v', hv', hvv'⟩ := vec_clone_ok aspis_core.field.M31.Insts.CoreCloneClone v2
          (fun _ _ => m31_clone_ok _)
        have : v' = v2 := vec_eq_of_val_eq hvv'
        rw [this] at hv'; exact hv')
  -- Loop 2: build balanced1[0..1023)[0..119)
  obtain ⟨bal1, hbal1_ok, hblen1, hbrow1, hbcan1, hbval1⟩ :=
    tg_loop2 p pts hpts_nz raw2 hlen2 hrow2 hcan2 hval2 dep hdep_v 1023 0#usize (by decide) bal0
      (by rw [hbal0_v, List.length_replicate]; rfl)
      (fun r hr => by simp only [hbal0_v, List.getElem_replicate, hv2_v, List.length_replicate]; rfl)
      (fun r hr k hk => by simp only [hbal0_v, List.getElem_replicate, hv2_v]; exact h0c)
      (fun r hr => by simp at hr)
  -- Connect m31_rank_subset on `bal1.deref` with `freeColTraceRank` and `fullBalancedTraceRank` via `obsEquiv`!
  have hrank_col : ∀ col_u : Usize, (hcol : col_u.val < 27) →
      ∃ rk : Usize,
        f5w24_rank.m31_rank_subset
          f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool
          (alloc.vec.Vec.deref bal1) 119#usize col_u = Result.ok rk ∧
        rk.val = freeColTraceRank p ⟨col_u.val, hcol⟩ := by
    intro col_u hcol
    obtain ⟨rk, hrk_ok, hrk_v⟩ := m31_rank_subset_refines
      f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool
      col_u (fun r => decide (27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ col_u.val))
      (fun r hr => is_free_base_cell_24_refines r col_u hr hcol)
      119 (by decide) 119#usize rfl (alloc.vec.Vec.deref bal1)
      (by rw [vec_deref_val_rg]; exact hblen1)
      (fun r hr => by simp only [vec_deref_val_rg] at hr ⊢; exact hbrow1 r hr)
      (fun r hr i hi => by simp only [vec_deref_val_rg] at hr hi ⊢; exact hbcan1 r hr i hi)
    refine ⟨rk, hrk_ok, ?_⟩
    rw [hrk_v, freeColTraceRank]
    have hmap : Submodule.span M
        { v : Fin 119 → M | ∃ (row : ℕ) (hrow : row < 1023),
          decide (27 - V2.ZK3.Concrete.width (row / 16) (row % 16) ≤ col_u.val) = true ∧
          v = m31ListToVec 119 ((alloc.vec.Vec.deref bal1).val[row]'(by rw [vec_deref_val_rg]; omega)).val
            (by simp only [vec_deref_val_rg]; exact hbrow1 row (by omega)) } =
        (Submodule.span M
          { v : Fin 119 → M | ∃ r < 1023,
            27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ col_u.val ∧
            v = fun obs : Fin 119 =>
              V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
                if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
                  V2.ZK3.Concrete.baseEntry p obs.val 1023
                else 0 }).map obsEquiv.toLinearMap := by
      rw [Submodule.map_span]
      congr 1; ext v; constructor
      · rintro ⟨row, hrow, hp, rfl⟩
        refine ⟨fun obs => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row row) -
          if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row row) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023 else 0,
          ⟨row, hrow, decide_eq_true_eq.mp hp, rfl⟩, ?_⟩
        funext k; symm; simp only [m31ListToVec, vec_deref_val_rg]
        exact hbval1 row hrow k.val k.isLt
      · rintro ⟨w, ⟨row, hrow, hp, rfl⟩, rfl⟩
        refine ⟨row, hrow, decide_eq_true hp, ?_⟩
        funext k; simp only [m31ListToVec, vec_deref_val_rg]
        exact (hbval1 row hrow k.val k.isLt).symm
    rw [hmap, LinearEquiv.finrank_map_eq]
  have hrank_full : ∃ rk : Usize,
      f5w24_rank.m31_rank_subset
        f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool
        (alloc.vec.Vec.deref bal1) 119#usize () = Result.ok rk ∧
      rk.val = fullBalancedTraceRank p := by
    obtain ⟨rk, hrk_ok, hrk_v⟩ := m31_rank_subset_refines
      f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool
      () (fun _ => true) (fun _ _ => rfl)
      119 (by decide) 119#usize rfl (alloc.vec.Vec.deref bal1)
      (by rw [vec_deref_val_rg]; exact hblen1)
      (fun r hr => by simp only [vec_deref_val_rg] at hr ⊢; exact hbrow1 r hr)
      (fun r hr i hi => by simp only [vec_deref_val_rg] at hr hi ⊢; exact hbcan1 r hr i hi)
    refine ⟨rk, hrk_ok, ?_⟩
    rw [hrk_v, fullBalancedTraceRank]
    have hmap : Submodule.span M
        { v : Fin 119 → M | ∃ (row : ℕ) (hrow : row < 1023),
          true = true ∧
          v = m31ListToVec 119 ((alloc.vec.Vec.deref bal1).val[row]'(by rw [vec_deref_val_rg]; omega)).val
            (by simp only [vec_deref_val_rg]; exact hbrow1 row (by omega)) } =
        (Submodule.span M
          { v : Fin 119 → M | ∃ r < 1023,
            v = fun obs : Fin 119 =>
              V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
                if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row r) then
                  V2.ZK3.Concrete.baseEntry p obs.val 1023
                else 0 }).map obsEquiv.toLinearMap := by
      rw [Submodule.map_span]
      congr 1; ext v; constructor
      · rintro ⟨row, hrow, _, rfl⟩
        refine ⟨fun obs => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row row) -
          if V2.ZK3.Concrete.inactive (V2.ZK3.Concrete.row row) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023 else 0,
          ⟨row, hrow, rfl⟩, ?_⟩
        funext k; symm; simp only [m31ListToVec, vec_deref_val_rg]
        exact hbval1 row hrow k.val k.isLt
      · rintro ⟨w, ⟨row, hrow, rfl⟩, rfl⟩
        refine ⟨row, hrow, rfl, ?_⟩
        funext k; simp only [m31ListToVec, vec_deref_val_rg]
        exact (hbval1 row hrow k.val k.isLt).symm
    rw [hmap, LinearEquiv.finrank_map_eq]
  obtain ⟨rk_full, hrk_full_ok, hrk_full_v⟩ := hrank_full
  -- Loop 3: check all 27 columns
  have hloop3 : ∀ (rem : ℕ) (col : Usize) (hcol : col.val + rem = 27)
      (full_u : Usize) (fc : Bool) (col_ranks : Array Usize 27#usize)
      (hfc_inv : if fc then full_u.val = fullBalancedTraceRank p else full_u.val = 119 ∧ ∀ c : Fin 27, c.val < col.val → freeColTraceRank p c = 119)
      (hcr_inv : ∀ c : Fin 27, c.val < col.val →
        (col_ranks.val[c.val]'(by rw [col_ranks.property]; exact c.isLt)).val = freeColTraceRank p c)
      (hprev_ok : ∀ c : Fin 27, c.val < col.val → freeColTraceRank p c = fullBalancedTraceRank p),
      ∃ (full_o : Usize) (cr_o : Array Usize 27#usize) (col_o : Usize),
        f5w24_rank.trace_guard_w24_loop3 119#usize bal1 full_u fc col_ranks col =
          Result.ok (full_o, cr_o, col_o) ∧
        ((∀ c : Fin 27, freeColTraceRank p c = fullBalancedTraceRank p) →
          col_o = 27#usize ∧
          (∀ c : Fin 27, (cr_o.val[c.val]'(by rw [cr_o.property]; exact c.isLt)).val = freeColTraceRank p c) ∧
          full_o.val = if (∀ c : Fin 27, freeColTraceRank p c = 119) then 119 else fullBalancedTraceRank p) ∧
        ((∃ c : Fin 27, freeColTraceRank p c < fullBalancedTraceRank p) → col_o.val < 27) := by
    intro rem; induction rem with
    | zero =>
      intro col hcol full_u fc col_ranks hfc_inv hcr_inv hprev_ok
      have hce : col = 27#usize := UScalar.val_eq_imp _ _ (by change col.val = 27; omega)
      subst hce
      refine ⟨full_u, col_ranks, 27#usize, ?_, ?_, ?_⟩
      · unfold f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
        unfold f5w24_rank.trace_guard_w24_loop3.body
        rw [ite_eq_right (by decide), bind_ok]
      · intro _
        refine ⟨rfl, fun c => hcr_inv c c.isLt, ?_⟩
        cases fc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hfc_inv
          rw [ite_eq_left (fun c => hfc_inv.2 c c.isLt), hfc_inv.1]
        · simp only [↓reduceIte] at hfc_inv
          by_cases hall119 : ∀ c : Fin 27, freeColTraceRank p c = 119
          · have h119 := hall119 0
            have heq0 := hprev_ok 0 (by decide)
            rw [ite_eq_left hall119, hfc_inv]; omega
          · rw [ite_eq_right hall119, hfc_inv]
      · rintro ⟨c, hc⟩
        have := hprev_ok c c.isLt; omega
    | succ rem ih =>
      intro col hcol full_u fc col_ranks hfc_inv hcr_inv hprev_ok
      have hclt : col.val < 27 := by omega
      let cf : Fin 27 := ⟨col.val, hclt⟩
      obtain ⟨rk, hrk_ok, hrk_v⟩ := hrank_col col hclt
      have hmut : Array.index_mut_usize col_ranks col =
          Result.ok (col_ranks.val[col.val]'(by rw [col_ranks.property]; exact hclt),
                     fun x => Aeneas.Std.Array.set col_ranks col x) := by
        unfold Array.index_mut_usize
        rw [array_index_ok col_ranks col (by rw [col_ranks.property]; exact hclt)]; exact bind_ok _ _
      let cr1 := Aeneas.Std.Array.set col_ranks col rk
      have hcr1_at : ∀ c : Fin 27,
          (cr1.val[c.val]'(by rw [cr1.property]; exact c.isLt)).val =
            if c.val = col.val then freeColTraceRank p cf
            else (col_ranks.val[c.val]'(by rw [col_ranks.property]; exact c.isLt)).val := by
        intro c; simp only [cr1, Aeneas.Std.Array.set_val_eq]
        by_cases hcc : c.val = col.val
        · rw [ite_eq_left hcc]; simp only [hcc, List.getElem_set_self, hrk_v]; rfl
        · rw [ite_eq_right hcc, List.getElem_set_ne (Ne.symm hcc) _]
      obtain ⟨_, _, hle_bal, hle_raw, hle_119⟩ := trace_rank_decomposition p
      have hbal_le_119 : fullBalancedTraceRank p ≤ 119 := le_trans hle_raw hle_119
      have hrk_le_bal : freeColTraceRank p cf ≤ fullBalancedTraceRank p := hle_bal cf
      let col1 := Usize.wrapping_add col 1#usize
      have hcol1 : col1.val = col.val + 1 := usize_add_no_wrap col 1#usize (by
        have h1 : (1#usize).val = 1 := rfl; rw [h1]; have := usize_max_ge_big 28 (by decide); omega)
      by_cases hlt119 : rk.val < 119
      · let full1 := if fc then full_u else rk_full
        have hfull1_v : full1.val = fullBalancedTraceRank p := by
          cases fc
          · simp [full1, hrk_full_v]
          · simp [full1]; exact hfc_inv
        have hfull_step : (if fc then Result.ok (full_u, fc)
            else do let full2 ← f5w24_rank.m31_rank_subset
                      f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool
                      (alloc.vec.Vec.deref bal1) 119#usize ()
                    Result.ok (full2, true)) = Result.ok (full1, true) := by
          cases fc
          · simp only [Bool.false_eq_true, ↓reduceIte, full1]; rw [hrk_full_ok, bind_ok]
          · simp [full1]
        by_cases hne_f : rk ≠ full1
        · have hrk_lt_bal : freeColTraceRank p cf < fullBalancedTraceRank p := by
            have hne_v : rk.val ≠ full1.val := fun h => hne_f (UScalar.val_eq_imp _ _ h)
            have hrk_eq : rk.val = freeColTraceRank p cf := hrk_v
            omega
          refine ⟨full1, cr1, col, ?_, fun hall => by have := hall cf; omega, fun _ => hclt⟩
          unfold f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
          unfold f5w24_rank.trace_guard_w24_loop3.body
          rw [ite_eq_left (show col < 27#usize from hclt)]; dsimp only
          rw [hrk_ok, bind_ok, hmut, prod_bind_ok,
              ite_eq_left (show rk < 119#usize from hlt119), hfull_step, prod_bind_ok,
              ite_eq_left (by simpa [bne_iff_ne] using hne_f), bind_ok]
        · have hrk_eq_bal : freeColTraceRank p cf = fullBalancedTraceRank p := by
            push Not at hne_f; rw [← hrk_v, hne_f, hfull1_v]
          obtain ⟨full_o, cr_o, col_o, hrest, hok_o, hbad_o⟩ :=
            ih col1 (by omega) full1 true cr1 (by simp [hfull1_v])
              (fun c hc => by
                rw [hcr1_at c]
                by_cases hcc : c.val = col.val
                · rw [ite_eq_left hcc]; exact congrArg (freeColTraceRank p) (Fin.ext hcc.symm)
                · rw [ite_eq_right hcc]; exact hcr_inv c (by omega))
              (fun c hc => by
                by_cases hcc : c.val = col.val
                · have : c = cf := Fin.ext hcc; subst this; exact hrk_eq_bal
                · exact hprev_ok c (by omega))
          refine ⟨full_o, cr_o, col_o, ?_, hok_o, hbad_o⟩
          have hbody : f5w24_rank.trace_guard_w24_loop3.body 119#usize bal1 full_u fc col_ranks col =
              Result.ok (ControlFlow.cont (full1, true, cr1, col1)) := by
            unfold f5w24_rank.trace_guard_w24_loop3.body
            rw [ite_eq_left (show col < 27#usize from hclt)]; dsimp only
            rw [hrk_ok, bind_ok, hmut, prod_bind_ok,
                ite_eq_left (show rk < 119#usize from hlt119), hfull_step, prod_bind_ok,
                ite_eq_right (by simpa [bne_iff_ne] using hne_f), bind_lift]
          unfold f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
      · have hrk_119 : freeColTraceRank p cf = 119 := by
          have : rk.val = freeColTraceRank p cf := hrk_v; omega
        have hbal_119 : fullBalancedTraceRank p = 119 := by omega
        obtain ⟨full_o, cr_o, col_o, hrest, hok_o, hbad_o⟩ :=
          ih col1 (by omega) full_u fc cr1
            (by cases fc
                · simp only [Bool.false_eq_true, ↓reduceIte] at hfc_inv ⊢
                  refine ⟨hfc_inv.1, fun c hc => ?_⟩
                  by_cases hcc : c.val = col.val
                  · have : c = cf := Fin.ext hcc; subst this; exact hrk_119
                  · exact hfc_inv.2 c (by omega)
                · exact hfc_inv)
            (fun c hc => by
              rw [hcr1_at c]
              by_cases hcc : c.val = col.val
              · rw [ite_eq_left hcc]; exact congrArg (freeColTraceRank p) (Fin.ext hcc.symm)
              · rw [ite_eq_right hcc]; exact hcr_inv c (by omega))
            (fun c hc => by
              by_cases hcc : c.val = col.val
              · have : c = cf := Fin.ext hcc; subst this; omega
              · exact hprev_ok c (by omega))
        refine ⟨full_o, cr_o, col_o, ?_, hok_o, hbad_o⟩
        have hbody : f5w24_rank.trace_guard_w24_loop3.body 119#usize bal1 full_u fc col_ranks col =
            Result.ok (ControlFlow.cont (full_u, fc, cr1, col1)) := by
          unfold f5w24_rank.trace_guard_w24_loop3.body
          rw [ite_eq_left (show col < 27#usize from hclt)]; dsimp only
          rw [hrk_ok, bind_ok, hmut, prod_bind_ok,
              ite_eq_right (show ¬ rk < 119#usize from hlt119), bind_lift]
        unfold f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
  obtain ⟨full_o, cr_o, col_o, hloop3_ok, hok_o, hbad_o⟩ :=
    hloop3 27 0#usize (by decide) 119#usize false (Array.repeat 27#usize 0#usize)
      (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h)
  have htrace_eq : f5w24_rank.trace_guard_w24 w queries 3#usize =
      if col_o != 27#usize then Result.ok (core.result.Result.Err verifier.Error.Rejected)
      else Result.ok (core.result.Result.Ok (cr_o, full_o)) := by
    unfold f5w24_rank.trace_guard_w24
    have hq_len_eq : Slice.len queries = f5w24_format.QUERIES :=
      UScalar.val_eq_imp _ _ (by rw [f5w24_format.QUERIES]; exact hqlen)
    have hm_q : massert (Slice.len queries = f5w24_format.QUERIES) = Result.ok () := by
      unfold massert; simp only [hq_len_eq, ↓reduceIte]
    dsimp only; rw [hm_q, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
    have h7 : Usize.wrapping_add 4#usize 3#usize = 7#usize := UScalar.val_eq_imp _ _ (usize_add_no_wrap _ _ (by decide))
    have h35 : Usize.wrapping_mul 5#usize 7#usize = 35#usize := UScalar.val_eq_imp _ _ (usize_mul_no_wrap _ _ (by decide))
    have h84 : Usize.wrapping_mul 4#usize (Slice.len queries) = 84#usize := UScalar.val_eq_imp _ _ (by
      rw [usize_mul_no_wrap _ _ (by change 4 * queries.val.length ≤ _; omega)]; change 4 * queries.val.length = 84; omega)
    have h119 : Usize.wrapping_add 35#usize 84#usize = 119#usize := UScalar.val_eq_imp _ _ (usize_add_no_wrap _ _ (by decide))
    rw [h7, h35, h84, h119, hv0_ok, bind_ok, hraw0_ok, bind_ok, hraw1_ok, bind_ok, hraw2_ok, prod_bind_ok]
    have hne_q : (21#usize != Slice.len queries) = false := by
      simp [hq_len_eq, f5w24_format.QUERIES]
    rw [hne_q]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hgdep, bind_ok]
    have hdep_ok' : alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone
        (raw2.val[(1023#usize).val]'(by rw [hlen2]; decide)) = Result.ok dep := hdep_ok
    have hv2_eq : v2 = v0 := by
      have hspec : Result.ok v2 ⦃ x => x = v2 ⦄ := (Aeneas.Std.WP.spec_ok v2).mpr rfl
      rw [hv2_ok.symm.trans hv0_ok] at hspec
      exact ((Aeneas.Std.WP.spec_ok v0).mp hspec).symm
    rw [hv2_eq] at hbal0_ok
    rw [hdep_ok', bind_ok, bind_ok, hbal0_ok, bind_ok, hbal1_ok, bind_ok, hloop3_ok, prod_bind_ok]; rfl
  by_cases hall : ∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p
  · obtain ⟨hcol27, hcr_spec, hfull_spec⟩ := hok_o hall
    left; refine ⟨hall, cr_o, full_o, ?_, hcr_spec, hfull_spec⟩
    rw [htrace_eq, hcol27]; simp
  · push Not at hall
    obtain ⟨c0, hc0⟩ := hall
    have hlt0 : freeColTraceRank p c0 < fullBalancedTraceRank p :=
      lt_of_le_of_ne ((trace_rank_decomposition p).2.2.1 c0) hc0
    have hcol_lt := hbad_o ⟨c0, hlt0⟩
    right; refine ⟨⟨c0, hlt0⟩, ?_⟩
    rw [htrace_eq, ite_eq_left (by simp [bne_iff_ne]; intro h; rw [h] at hcol_lt; exact absurd hcol_lt (by decide))]

#print axioms selected_refines
#print axioms basis_m31_refines
#print axioms phi_inverse_unit_col_refines
#print axioms m31_rank_subset_refines
#print axioms trace_guard_iff_strict_trace
#print axioms trace_guard_w24_refines

end
end V2.ProverRefine4
