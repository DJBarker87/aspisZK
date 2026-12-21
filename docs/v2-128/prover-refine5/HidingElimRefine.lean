import Prover4Base
import FastDomainRefine
import OpeningAndFoldRefine
import RankGuardsRefine
import Priv3.Priv.P11.Guard
import Priv3.Priv.P11.Rank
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

/-! ## Hiding Rank Guard Refinement (`HidingRankRefine`)

Directly against `AspisV2Prover/Funs.lean` (`4dced9af`), this module refines:
1. Quintic Gaussian elimination (`subtract_f5`, `normalise_f5`, `pivot_f5`,
   `eliminate_groups_flat_f5`) to exact cumulative column-group `Module.finrank F` over `V2.Sound.F`.
2. Row-assembly helpers (`push_indiv`, `push_batch_f`, `push_batch_g`) of `ranks_joint_g`.
3. `f5w24_rank.ranks_joint_g` to the exact four cumulative `Module.finrank F` values of
   `V2.ZK3.StrictRank.spareD (blocks p)`, `V2.ZK3.StrictRank.allD (blocks p)`, `range (blocks p).random`,
   and `range (blocks p).whole`.
4. `f5w24_rank.hiding_rank_f5` to exact `StrictRank.basis` (via determinant test) and
   `V2.ZK3.StrictRank.four (blocks p)`.
-/

theorem usize_range_next_lt' (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2 ^ 30) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e } =
      Result.ok (some s, { start := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega)), «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt_ok : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact h
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  have hle_max : s.val + (1#usize).val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalar.max, hb] <;> omega
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize =
      Result.ok (some (UScalar.ofNatCore (s.val + 1) (usize_lt_pow_big _ (by omega)))) := by
    unfold core.iter.range.UScalarStep.forward_checked
    refine Eq.trans (dite_eq_left hle_max) ?_
    exact congrArg (Result.ok ∘ some) (UScalar.val_eq_imp _ _ rfl)
  rw [hlt_ok, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]

theorem usize_range_next_eq' (e : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := e, «end» := e } = Result.ok (none, { start := e, «end» := e }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt e e = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem sl_idx' {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok (s.val[i.val]'hi) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

theorem sl_upd' {α : Type} (s : Slice α) (i : Usize) (x : α) (hi : i.val < s.val.length) :
    ∃ s' : Slice α, Slice.update s i x = Result.ok s' ∧ s'.val = s.val.set i.val x :=
  ⟨Slice.setAtNat s i.val x, by simp [Slice.update, Slice.setAtNat, List.getElem?_eq_getElem hi], by simp [Slice.setAtNat]⟩

theorem arr_idx' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'hi) := by
  simp [Array.index_usize, List.getElem?_eq_getElem hi]

theorem arr_upd' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (hi : i.val < a.val.length) :
    ∃ a' : Array α n, Array.update a i x = Result.ok a' ∧ a'.val = a.val.set i.val x :=
  ⟨Aeneas.Std.Array.set a i x, by simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hi], by simp⟩

theorem vec_idx' {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (v.val[i.val]'hi) := by
  have hsv : v.slice.val = v.val := rfl
  simp [alloc.vec.Vec.index, Slice.index_usize, hsv, List.getElem?_eq_getElem hi]

theorem vec_idx_mut' {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok (v.val[i.val]'hi, fun x => alloc.vec.Vec.set v i x) := by
  unfold alloc.vec.Vec.index_mut
  dsimp only [core.slice.index.SliceIndexUsizeSlice]
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize Slice.index_usize alloc.vec.Vec.set
  rw [show v.slice[i]? = some (v.val[i.val]'hi) from List.getElem?_eq_getElem hi]
  simp only [Bind.bind, Pure.pure, bind_ok]
  refine congrArg (fun f => Result.ok (v.val[i.val]'hi, f)) (funext fun y => ?_)
  cases v; dsimp only [alloc.vec.Vec.from, Slice.set, Slice.setAtNat]; congr 1

theorem vec_push' {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 30) :
    ∃ v' : alloc.vec.Vec T, alloc.vec.Vec.push v x = Result.ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.val.length < Usize.max := by
    have := usize_max_ge_big (2 ^ 30) le_rfl; omega
  refine ⟨alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega), ?_, by simp⟩
  unfold alloc.vec.Vec.push; simp [show v.length < Usize.max from hlt]

theorem rbind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

theorem spec_elim_hr {α : Type} {x : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec x P) : ∃ a, x = Result.ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
  | vis _ _ => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

theorem result_ok_inj_hr {α : Type} {a b : α} (h : Result.ok a = Result.ok b) : a = b := by
  have hs : Aeneas.Std.WP.spec (Result.ok a) (fun x => x = a) := (Aeneas.Std.WP.spec_ok a).mpr rfl
  rw [h] at hs
  exact ((Aeneas.Std.WP.spec_ok b).mp hs).symm

theorem list_mapM_with_length_const' {T : Type} (l : List T) (f : T → Result T) (v : T)
    (hf : ∀ x, f x = Result.ok v) :
    List.mapM_with_length f l = Result.ok ⟨List.replicate l.length v, List.length_replicate⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold List.mapM_with_length
    rw [ih, rbind_ok]; dsimp only; rw [hf x, rbind_ok]
    exact congrArg Result.ok (Subtype.ext (by simp [List.replicate_succ]))

theorem vec_from_elem_ok' {T : Type} (c : core.clone.Clone T)
    (hc : ∀ x, c.clone x = Result.ok x) (x : T) (n : Usize) (_hn : n.val ≤ 2 ^ 30) :
    ∃ v : alloc.vec.Vec T, alloc.vec.from_elem c x n = Result.ok v ∧
      v.val = List.replicate n.val x := by
  obtain ⟨out, hout, hv, _⟩ := spec_elim_hr (alloc.vec.from_elem_spec c x n (hc x))
  exact ⟨out, hout, hv⟩

theorem slice_fill_ok' {T : Type} (c : core.clone.Clone T)
    (hc : ∀ x, c.clone x = Result.ok x) (s : Slice T) (x : T) (_hs : s.val.length ≤ 2 ^ 30) :
    ∃ s1 : Slice T, core.slice.Slice.fill c s x = Result.ok s1 ∧
      s1.val = List.replicate s.val.length x := by
  unfold core.slice.Slice.fill
  rw [list_mapM_with_length_const' s.val (fun _ => c.clone x) x (fun _ => hc x), rbind_ok]
  exact ⟨_, rfl, by simp⟩

theorem slice_swap_ok' {T : Type} (s : Slice T) (i j : Usize)
    (hi : i.val < s.val.length) (hj : j.val < s.val.length) :
    ∃ s1 : Slice T, core.slice.Slice.swap s i j = Result.ok s1 ∧
      ∃ hlen1 : s1.val.length = s.val.length,
      ∀ k (hk : k < s.val.length),
        s1.val[k]'(by rw [hlen1]; exact hk) =
          if k = i.val then s.val[j.val]'hj
          else if k = j.val then s.val[i.val]'hi
          else s.val[k]'hk := by
  obtain ⟨s1, hup1, hs1⟩ := sl_upd' s i (s.val[j.val]'hj) hi
  obtain ⟨s2, hup2, hs2⟩ := sl_upd' s1 j (s.val[i.val]'hi) (by rw [hs1, List.length_set]; exact hj)
  refine ⟨s2, ?_, by rw [hs2, List.length_set, hs1, List.length_set], fun k hk => ?_⟩
  · unfold core.slice.Slice.swap
    rw [sl_idx' s i hi]
    refine (bind_ok _ _).trans ?_
    rw [sl_idx' s j hj]
    refine (bind_ok _ _).trans ?_
    rw [hup1]
    refine (bind_ok s1 _).trans ?_
    rw [hup2]
  by_cases hkj : k = j.val
  · subst hkj
    by_cases hji : j.val = i.val
    · rw [ite_eq_left hji]; simp only [hs2, List.getElem_set_self]; congr 1; exact hji.symm
    · rw [ite_eq_right hji, ite_eq_left rfl]; simp [hs2]
  · have hlen2 : s2.val.length = s.val.length := by rw [hs2, List.length_set, hs1, List.length_set]
    have hlen1 : s1.val.length = s.val.length := by rw [hs1, List.length_set]
    rw [show s2.val[k]'(by rw [hlen2]; exact hk) =
          s1.val[k]'(by rw [hlen1]; exact hk) from by
        simp only [hs2]; exact List.getElem_set_ne (Ne.symm hkj) _]
    by_cases hki : k = i.val
    · rw [ite_eq_left hki]; simp [hs1, hki]
    · rw [ite_eq_right hki, ite_eq_right hkj]; simp only [hs1]; exact List.getElem_set_ne (Ne.symm hki) _

theorem slice_index_mut_range_ok' {T : Type} (s : Slice T) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ (sub : Slice T) (back : Slice T → Slice T),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } =
        Result.ok (sub, back) ∧
      sub.val = (s.val.drop a.val).take (b.val - a.val) ∧
      ∀ (sub' : Slice T) (hlen' : sub'.val.length = b.val - a.val),
        ∃ (hblen : (back sub').val.length = s.val.length),
        ∀ k (hk : k < s.val.length),
          (back sub').val[k]'(by rw [hblen]; exact hk) =
            if h : a.val ≤ k ∧ k < b.val then sub'.val[k - a.val]'(by omega) else s.val[k]'hk := by
  have hcond : a ≤ b ∧ b ≤ s.length := ⟨hab, hb⟩
  unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  dsimp only
  rw [ite_eq_left hcond]
  refine ⟨_, _, rfl, ?_, fun sub' hlen' => ?_⟩
  · simp [List.slice]
  · have hlen : (List.setSlice! s.val a.val sub'.val).length = s.val.length := by
      simp [List.setSlice!, List.length_take, List.length_drop, hlen']; omega
    refine ⟨by simp [hlen], fun idx hidx => ?_⟩
    let outSlice : Slice T := Slice.from (List.setSlice! s.val a.val sub'.val) (by rw [hlen]; exact s.property)
    have hval : outSlice.val =
        s.val.take a.val ++ sub'.val.take (min sub'.val.length (s.val.length - a.val)) ++
          s.val.drop (a.val + min sub'.val.length (s.val.length - a.val)) := by
      simp [outSlice, List.setSlice!]
    have hm : min sub'.val.length (s.val.length - a.val) = b.val - a.val := by omega
    have hval' : outSlice.val =
        s.val.take a.val ++ sub'.val.take (b.val - a.val) ++ s.val.drop b.val := by
      rw [hval, hm, show a.val + (b.val - a.val) = b.val by omega]
    change outSlice.val[idx]'(by simp [outSlice, hlen]; exact hidx) = _
    have hget_eq : outSlice.val[idx]'(by simp [outSlice, hlen]; exact hidx) =
        (s.val.take a.val ++ sub'.val.take (b.val - a.val) ++ s.val.drop b.val)[idx]'(by
          rw [← hval']; simp [outSlice, hlen]; exact hidx) := by simp only [hval']
    rw [hget_eq]
    by_cases h : a.val ≤ idx ∧ idx < b.val
    · rw [dite_eq_left h]
      have h1 : (s.val.take a.val).length = a.val := by rw [List.length_take]; omega
      rw [List.getElem_append_left (by rw [List.length_append, h1, List.length_take, hlen']; omega)]
      rw [List.getElem_append_right (by rw [h1]; omega)]
      simp only [h1, List.getElem_take]
    · rw [dite_eq_right h]
      by_cases hlt : idx < a.val
      · rw [List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_take, hlen']; omega)]
        rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      · have hge : b.val ≤ idx := by omega
        have h1 : (s.val.take a.val).length = a.val := by rw [List.length_take]; omega
        have h2 : (sub'.val.take (b.val - a.val)).length = b.val - a.val := by
          rw [List.length_take, hlen']; omega
        rw [List.getElem_append_right (by rw [List.length_append, h1, h2]; omega)]
        simp only [List.length_append, h1, h2, List.getElem_drop]
        congr 1; omega

theorem slice_copy_from_slice_ok' {T : Type} (c : core.marker.Copy T) (dst src : Slice T)
    (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice c dst src = Result.ok src := by
  unfold core.slice.Slice.copy_from_slice
  have heq : dst.len = src.len := UScalar.val_eq_imp _ _ hlen
  simp [heq]

theorem h1024u_val : (1024#usize).val = 1024 := rfl
theorem h2048u_val : (2048#usize).val = 2048 := rfl
theorem h3072u_val : (3072#usize).val = 3072 := rfl

theorem usize_add_ok' (a b : Usize) (h : a.val + b.val ≤ 2 ^ 30) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

theorem usize_mul_ok' (a b : Usize) (h : a.val * b.val ≤ 2 ^ 30) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (usize_lt_pow_big _ h)

theorem usize_sub_ok' (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have hlt : a.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hBounds a
  have heq : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = 2 ^ UScalarTy.Usize.numBits + (a.val - b.val) := by omega
  change (a.val + (2 ^ UScalarTy.Usize.numBits - b.val)) % 2 ^ UScalarTy.Usize.numBits = a.val - b.val
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem usize_div_ok' (a b : Usize) (hb : b.val ≠ 0) :
    ∃ q : Usize, (a / b : Result Usize) = Result.ok q ∧ q.val = a.val / b.val :=
  usize_div_ok a b hb

theorem usize_rem_ok' (a b : Usize) (hb : b.val ≠ 0) :
    ∃ r : Usize, (a % b : Result Usize) = Result.ok r ∧ r.val = a.val % b.val :=
  usize_mod_ok a b hb

theorem decic_ne_refines (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic x y =
      Result.ok (decide (absG x ≠ absG y)) := by
  have heq : Decic.Insts.CoreCmpPartialEqDecic.eq x y = Result.ok (decide (absG x = absG y)) := by
    unfold Decic.Insts.CoreCmpPartialEqDecic.eq
    rw [quintic_eq_refines x.lo y.lo hx.1 hy.1, bind_ok]
    by_cases hlo : absF x.lo = absF y.lo
    · rw [decide_eq_true hlo, ite_eq_left rfl, quintic_eq_refines x.hi y.hi hx.2 hy.2]
      congr 1; apply decide_eq_decide.mpr
      constructor
      · intro hhi; simp [absG, hlo, hhi]
      · intro hg
        have hsub : AdjoinRoot.root (quadratic F) * algebraMap F G (absF x.hi - absF y.hi) = 0 := by
          have := sub_eq_zero.mpr hg
          simp only [absG, hlo, map_sub] at this ⊢; linear_combination this
        rcases mul_eq_zero.mp hsub with hr | hd
        · exfalso
          have hsq : (AdjoinRoot.root (quadratic F)) ^ 2 = algebraMap F G (-1) := by
            have hev := AdjoinRoot.eval₂_root (quadratic F)
            change Polynomial.eval₂ (AdjoinRoot.of (quadratic F)) (AdjoinRoot.root (quadratic F)) (Polynomial.X ^ 2 - Polynomial.C (-1)) = 0 at hev
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
            exact sub_eq_zero.mp (by simpa only [AdjoinRoot.algebraMap_eq] using hev)
          have h10 : algebraMap F G (-1) = 0 := by rw [← hsq, hr]; ring
          have h1f : (-1 : F) = 0 := (algebraMap F G).injective (by simp at h10)
          exact one_ne_zero (neg_eq_zero.mp h1f)
        · exact sub_eq_zero.mp ((algebraMap F G).injective (by simpa using hd))
    · rw [decide_eq_false hlo, ite_eq_right (by decide : ¬ (false = true))]
      congr 1; symm; apply decide_eq_false
      intro hg
      have h0 : coord field_tower.1.ne_zero (absG x) 0 = coord field_tower.1.ne_zero (absG y) 0 := congrArg (fun z => coord field_tower.1.ne_zero z 0) hg
      have hcoord : ∀ d : Decic, coord field_tower.1.ne_zero (absG d) 0 = absF d.lo := by
        intro d
        let hpb := AdjoinRoot.powerBasis field_tower.1.ne_zero
        have hdim : hpb.dim = 2 := by
          rw [AdjoinRoot.powerBasis_dim, quadratic]; compute_degree!
        have hrepr : hpb.basis.repr (absG d) = Finsupp.equivFunOnFinite.symm
            (fun i : Fin hpb.dim => if i.val = 0 then absF d.lo else absF d.hi) := by
          apply hpb.basis.repr.symm.injective; rw [LinearEquiv.symm_apply_apply]
          rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
              Finsupp.sum_fintype _ _ (fun _ => by rw [zero_smul])]
          have hsum2 : ∑ i : Fin hpb.dim, (if i.val = 0 then absF d.lo else absF d.hi) • hpb.basis i =
              absF d.lo • hpb.basis ⟨0, by omega⟩ + absF d.hi • hpb.basis ⟨1, by omega⟩ := by
            let e : Fin 2 ≃ Fin hpb.dim := finCongr hdim.symm
            rw [← e.sum_comp, Fin.sum_univ_two]
            simp [e]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          rw [hsum2, PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
          simp only [Algebra.smul_def, pow_zero, mul_one, pow_one, absG, hpb, AdjoinRoot.powerBasis_gen]
          ring
        unfold coord; dsimp only; rw [dite_eq_left (by omega : 0 < hpb.dim)]
        change (hpb.basis.repr (absG d)) ⟨0, _⟩ = absF d.lo
        rw [hrepr]; simp
      rw [hcoord x, hcoord y] at h0; exact hlo h0
  unfold core.cmp.PartialEq.ne.trait_default; dsimp only
  change (do let b ← Decic.Insts.CoreCmpPartialEqDecic.eq x y; Result.ok (!b)) = _
  rw [heq]
  refine (bind_ok _ _).trans ?_
  simp

theorem coord_absG_eq (d : Decic) :
    coord field_tower.1.ne_zero (absG d) 0 = absF d.lo ∧
    coord field_tower.1.ne_zero (absG d) 1 = absF d.hi := by
  let hpb := AdjoinRoot.powerBasis field_tower.1.ne_zero
  have hdim : hpb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, quadratic]; compute_degree!
  have hrepr : hpb.basis.repr (absG d) = Finsupp.equivFunOnFinite.symm
      (fun i : Fin hpb.dim => if i.val = 0 then absF d.lo else absF d.hi) := by
    apply hpb.basis.repr.symm.injective; rw [LinearEquiv.symm_apply_apply]
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun _ => by rw [zero_smul])]
    have hsum2 : ∑ i : Fin hpb.dim, (if i.val = 0 then absF d.lo else absF d.hi) • hpb.basis i =
        absF d.lo • hpb.basis ⟨0, by omega⟩ + absF d.hi • hpb.basis ⟨1, by omega⟩ := by
      let e : Fin 2 ≃ Fin hpb.dim := finCongr hdim.symm
      rw [← e.sum_comp, Fin.sum_univ_two]; simp [e]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [hsum2, PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow]
    simp only [Algebra.smul_def, pow_zero, mul_one, pow_one, absG, hpb, AdjoinRoot.powerBasis_gen]
    ring
  constructor
  · unfold coord; dsimp only; rw [dite_eq_left (by omega : 0 < hpb.dim)]
    change (hpb.basis.repr (absG d)) ⟨0, _⟩ = absF d.lo; rw [hrepr]; simp
  · unfold coord; dsimp only; rw [dite_eq_left (by omega : 1 < hpb.dim)]
    change (hpb.basis.repr (absG d)) ⟨1, _⟩ = absF d.hi; rw [hrepr]; simp

theorem coord_zero (k : ℕ) : coord field_tower.1.ne_zero 0 k = 0 := by
  unfold coord; dsimp only; split_ifs <;> simp

/-! ### 1. Quintic Gaussian elimination (`subtract_f5`, `normalise_f5`, `pivot_f5`, `eliminate_groups_flat_f5`) -/

theorem row_col_inj {R C : ℕ} (r1 r2 : Fin R) (c1 c2 : Fin C)
    (h : r1.val * C + c1.val = r2.val * C + c2.val) : r1 = r2 ∧ c1 = c2 := by
  have hC : 0 < C := Nat.pos_of_ne_zero (fun h0 => by have := c1.isLt; omega)
  have hd : r1.val = r2.val := by
    have h' := congrArg (· / C) h
    rw [Nat.mul_comm r1.val C, Nat.mul_comm r2.val C,
        Nat.mul_add_div hC, Nat.mul_add_div hC,
        Nat.div_eq_of_lt c1.isLt, Nat.div_eq_of_lt c2.isLt, add_zero, add_zero] at h'
    exact h'
  refine ⟨Fin.ext hd, Fin.ext ?_⟩
  rw [hd] at h; omega

def flatMat (R C : ℕ) (m : List Quintic) (hm : m.length = R * C) : Matrix (Fin R) (Fin C) F :=
  fun r c => absF (m[r.val * C + c.val]'(by
    have hr : r.val + 1 ≤ R := r.isLt
    have h1 : r.val * C + c.val < (r.val + 1) * C := by rw [Nat.succ_mul]; omega
    have h2 : (r.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C hr
    omega))

def rowSwapEquiv {R : ℕ} (r i : Fin R) : (Fin R → F) ≃ₗ[F] (Fin R → F) :=
  LinearEquiv.piCongrLeft' F (fun _ => F) (Equiv.swap r i)

def rowScaleEquiv {R : ℕ} (r : Fin R) (c : F) (hc : c ≠ 0) : (Fin R → F) ≃ₗ[F] (Fin R → F) where
  toFun v k := if k = r then c * v k else v k
  invFun v k := if k = r then c⁻¹ * v k else v k
  map_add' v w := by funext k; dsimp; split_ifs <;> ring
  map_smul' a v := by funext k; dsimp; split_ifs <;> ring
  left_inv v := by funext k; dsimp; split_ifs with h <;> [simp [← mul_assoc, inv_mul_cancel₀ hc]; rfl]
  right_inv v := by funext k; dsimp; split_ifs with h <;> [simp [← mul_assoc, mul_inv_cancel₀ hc]; rfl]

def rowSubEquiv {R : ℕ} (r r' : Fin R) (hne : r' ≠ r) (x : F) : (Fin R → F) ≃ₗ[F] (Fin R → F) where
  toFun v k := if k = r' then v k - x * v r else v k
  invFun v k := if k = r' then v k + x * v r else v k
  map_add' v w := by funext k; dsimp; split_ifs <;> ring
  map_smul' a v := by funext k; dsimp; split_ifs <;> ring
  left_inv v := by
    funext k; dsimp
    by_cases h : k = r'
    · subst h; simp [hne.symm]
    · simp [h]
  right_inv v := by
    funext k; dsimp
    by_cases h : k = r'
    · subst h; simp [hne.symm]
    · simp [h]

/-- Row-echelon invariant for `eliminate_groups_flat_f5`: `M` is related to initial matrix `A`
by an invertible row equivalence `E`, has `rank` upper-triangular pivot columns inside `processed`,
and vanishes below row `rank` on every column in `processed`. -/
structure F5ElimInv (R C : ℕ) (A M : Matrix (Fin R) (Fin C) F)
    (processed : Finset (Fin C)) (rank : ℕ) : Prop where
  hrank_le : rank ≤ R
  hrow_equiv : ∃ E : (Fin R → F) ≃ₗ[F] (Fin R → F), ∀ j : Fin C, M.col j = E (A.col j)
  hpiv : ∃ piv : Fin rank → Fin C,
    (∀ r : Fin rank, piv r ∈ processed) ∧
    (∀ r : Fin rank, M ⟨r.val, by omega⟩ (piv r) = 1) ∧
    (∀ (r r' : Fin rank), r.val < r'.val → M ⟨r'.val, by omega⟩ (piv r) = 0)
  hzero_below : ∀ (r : Fin R), rank ≤ r.val → ∀ j ∈ processed, M r j = 0

theorem f5_elim_finrank_eq {R C : ℕ} (A M : Matrix (Fin R) (Fin C) F)
    (processed : Finset (Fin C)) (rank : ℕ) (hinv : F5ElimInv R C A M processed rank) :
    Module.finrank F (Submodule.span F { v : Fin R → F | ∃ j ∈ processed, v = A.col j }) = rank := by
  obtain ⟨E, hE⟩ := hinv.hrow_equiv
  obtain ⟨piv, hpiv_mem, hpiv_one, hpiv_zero⟩ := hinv.hpiv
  let SA : Submodule F (Fin R → F) := Submodule.span F { v | ∃ j ∈ processed, v = A.col j }
  let SM : Submodule F (Fin R → F) := Submodule.span F { v | ∃ j ∈ processed, v = M.col j }
  have hmap : Submodule.map E.toLinearMap SA = SM := by
    rw [Submodule.map_span]; congr 1; ext w; constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, (hE j).symm⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨A.col j, ⟨j, hj, rfl⟩, (hE j).symm⟩
  have hdim_eq : Module.finrank F SA = Module.finrank F SM := by
    rw [← hmap]; exact (LinearEquiv.finrank_map_eq E SA).symm
  rw [hdim_eq]
  -- Upper bound: SM ≤ top-`rank` subspace
  let Top : Submodule F (Fin R → F) :=
    { carrier := { v | ∀ r : Fin R, rank ≤ r.val → v r = 0 }
      add_mem' := fun ha hb r hr => by simp [ha r hr, hb r hr]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ ha r hr => by simp [ha r hr] }
  have hSM_le : SM ≤ Top := Submodule.span_le.mpr (by
    rintro _ ⟨j, hj, rfl⟩ r hr; exact hinv.hzero_below r hr j hj)
  have hTop_dim : Module.finrank F Top = rank := by
    let e : (Fin rank → F) ≃ₗ[F] Top :=
      { toFun := fun u => ⟨fun r => if h : r.val < rank then u ⟨r.val, h⟩ else 0,
            fun r hr => by dsimp only; rw [dite_eq_right (by omega)]⟩
        invFun := fun v r => v.1 ⟨r.val, lt_of_lt_of_le r.isLt hinv.hrank_le⟩
        map_add' := fun u w => by ext r; dsimp; split_ifs <;> simp
        map_smul' := fun c u => by ext r; dsimp; split_ifs <;> simp
        left_inv := fun u => by funext r; simp [r.isLt]
        right_inv := fun v => by
          ext r; dsimp; by_cases hr : r.val < rank
          · simp [hr]
          · simp [hr]; exact (v.2 r (by omega)).symm }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_fin]
  have hle : Module.finrank F SM ≤ rank := hTop_dim ▸ Submodule.finrank_mono hSM_le
  -- Lower bound: `rank` pivot columns are lower-triangular (0 below pivot), hence F-linearly independent in SM
  have hli : LinearIndependent F (fun r : Fin rank => M.col (piv r)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    suffices ∀ k : ℕ, (hk : k < rank) → c ⟨k, hk⟩ = 0 from fun r => this r.val r.isLt
    intro k hk
    have hdown : ∀ (d : ℕ), ∀ (m : ℕ) (hm : m < rank), m + d = rank - 1 → c ⟨m, hm⟩ = 0 := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        intro m hm hmd
        have hrow := congrFun hc ⟨m, lt_of_lt_of_le hm hinv.hrank_le⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
        have hsingle : ∑ r : Fin rank, c r * M ⟨m, lt_of_lt_of_le hm hinv.hrank_le⟩ (piv r) = c ⟨m, hm⟩ := by
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · rw [hpiv_one ⟨m, hm⟩, mul_one]
          · intro r _ hne
            by_cases hlt : r.val < m
            · rw [hpiv_zero r ⟨m, hm⟩ hlt, mul_zero]
            · have hgt : m < r.val := by have : r.val ≠ m := fun h => hne (Fin.ext h); omega
              have hcr0 : c r = 0 := ih (rank - 1 - r.val) (by omega) r.val r.isLt (by omega)
              rw [hcr0, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        exact hsingle.symm.trans hrow
    exact hdown (rank - 1 - k) k hk (by omega)
  have hge : rank ≤ Module.finrank F SM := by
    have hsp : Submodule.span F (Set.range (fun r : Fin rank => M.col (piv r))) ≤ SM :=
      Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨piv r, hpiv_mem r, rfl⟩)
    have hfd := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hfd
    rw [← hfd]; exact Submodule.finrank_mono hsp
  omega

theorem subtract_f5_refines (R C : ℕ) (hRC : R * C ≤ 2 ^ 30)
    (m : Slice Quintic) (hm_len : m.val.length = R * C)
    (hm_c : ∀ idx (hidx : idx < m.val.length), CanonF (m.val[idx]'hidx))
    (base off : Usize) (r_b r_o : Fin R) (hne : r_o ≠ r_b)
    (hbase : base.val = r_b.val * C) (hoff : off.val = r_o.val * C)
    (x : Quintic) (hx : CanonF x)
    (nz : Slice Usize)
    (hnz_lt : ∀ t (ht : t < nz.val.length), (nz.val[t]'ht).val < C)
    (hnz_nodup : nz.val.Nodup)
    (hnz_cover : ∀ c : Fin C, flatMat R C m.val hm_len r_b c ≠ 0 →
      ∃ (t : ℕ) (ht : t < nz.val.length), (nz.val[t]'ht).val = c.val) :
    ∃ m1 : Slice Quintic,
      f5w24_rank.subtract_f5 m base off x nz = Result.ok m1 ∧
      ∃ hm1_l : m1.val.length = R * C,
      (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
      ∀ (r : Fin R) (c : Fin C),
        flatMat R C m1.val hm1_l r c =
          if r = r_o then flatMat R C m.val hm_len r c - absF x * flatMat R C m.val hm_len r_b c
          else flatMat R C m.val hm_len r c := by
  have hlen_nz : nz.val.length ≤ C := by
    have hsub : nz.val.map UScalar.val ⊆ List.range C := fun y hy => by
      rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
      rcases List.mem_iff_getElem.mp hu with ⟨t, ht, rfl⟩
      exact List.mem_range.mpr (hnz_lt t ht)
    have hnd : (nz.val.map UScalar.val).Nodup :=
      hnz_nodup.map (fun _ _ h => UScalar.val_eq_imp _ _ h)
    have hle : (nz.val.map UScalar.val).toFinset.card ≤ (Finset.range C).card :=
      Finset.card_le_card (Finset.subset_iff.mpr fun y hy =>
        Finset.mem_range.mpr (List.mem_range.mp (hsub (List.mem_toFinset.mp hy))))
    rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at hle
    exact hle
  have hRC_C : C ≤ 2 ^ 30 := by
    have hpos : 0 < R := Nat.pos_of_ne_zero (fun h => by have := r_b.isLt; omega)
    have : C ≤ R * C := Nat.le_mul_of_pos_left C hpos; omega
  have hloop : ∀ (rem : ℕ) (t : Usize) (_ : t.val + rem = nz.val.length)
      (cur : Slice Quintic) (hcur_l : cur.val.length = R * C)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (hcur_v : ∀ (r : Fin R) (c : Fin C),
        flatMat R C cur.val hcur_l r c =
          if r = r_o ∧ ∃ (u : ℕ) (hu : u < t.val), (nz.val[u]'(by omega)).val = c.val
          then flatMat R C m.val hm_len r c - absF x * flatMat R C m.val hm_len r_b c
          else flatMat R C m.val hm_len r c),
      ∃ m1 : Slice Quintic,
        f5w24_rank.subtract_f5_loop { start := t, «end» := Slice.len nz } cur base off x nz = Result.ok m1 ∧
        ∃ hm1_l : m1.val.length = R * C,
        (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
        ∀ (r : Fin R) (c : Fin C),
          flatMat R C m1.val hm1_l r c =
            if r = r_o then flatMat R C m.val hm_len r c - absF x * flatMat R C m.val hm_len r_b c
            else flatMat R C m.val hm_len r c := by
    intro rem; induction rem with
    | zero =>
      intro t ht cur hcur_l hcur_c hcur_v
      have hte : t = Slice.len nz := UScalar.val_eq_imp _ _ (by change t.val = nz.val.length; omega)
      subst hte
      refine ⟨cur, ?_, hcur_l, hcur_c, fun r c => ?_⟩
      · unfold f5w24_rank.subtract_f5_loop; rw [loop]; dsimp only
        unfold f5w24_rank.subtract_f5_loop.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      · rw [hcur_v r c]
        by_cases hro : r = r_o
        · subst hro
          by_cases hmem : ∃ (u : ℕ) (hu : u < nz.val.length), (nz.val[u]'hu).val = c.val
          · rw [ite_eq_left ⟨rfl, hmem⟩, ite_eq_left rfl]
          · rw [ite_eq_right (fun h => hmem h.2), ite_eq_left rfl]
            have h0 : flatMat R C m.val hm_len r_b c = 0 := by
              by_contra hne0; exact hmem (hnz_cover c hne0)
            rw [h0, mul_zero, sub_zero]
        · rw [ite_eq_right (fun h => hro h.1), ite_eq_right hro]
    | succ rem ih =>
      intro t ht cur hcur_l hcur_c hcur_v
      have htlt : t.val < nz.val.length := by omega
      let t1 : Usize := UScalar.ofNatCore (t.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' t (Slice.len nz) (by change t.val < nz.val.length; exact htlt)
        (by change nz.val.length ≤ 2 ^ 30; omega)
      have hgk := sl_idx' nz t htlt
      let k := nz.val[t.val]'htlt
      have hk_lt : k.val < C := hnz_lt t.val htlt
      have hio_lt : r_o.val * C + k.val < R * C := by
        have h1 : r_o.val * C + k.val < (r_o.val + 1) * C := by rw [Nat.succ_mul]; omega
        have h2 : (r_o.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C r_o.isLt
        omega
      have hib_lt : r_b.val * C + k.val < R * C := by
        have h1 : r_b.val * C + k.val < (r_b.val + 1) * C := by rw [Nat.succ_mul]; omega
        have h2 : (r_b.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C r_b.isLt
        omega
      let io := Usize.wrapping_add off k
      have hio_v : io.val = r_o.val * C + k.val := by rw [usize_add_ok' off k (by omega), hoff]
      let ib := Usize.wrapping_add base k
      have hib_v : ib.val = r_b.val * C + k.val := by rw [usize_add_ok' base k (by omega), hbase]
      have hgq := sl_idx' cur io (by omega)
      have hgq1 := sl_idx' cur ib (by omega)
      obtain ⟨q2, hq2, cq2, aq2⟩ := f_mul x (cur.val[ib.val]'(by omega)) hx (hcur_c ib.val (by omega))
      obtain ⟨q3, hq3, cq3, aq3⟩ := f_sub (cur.val[io.val]'(by omega)) q2 (hcur_c io.val (by omega)) cq2
      obtain ⟨cur1, hup, hcur1_v⟩ := sl_upd' cur io q3 (by omega)
      have hcur1_l : cur1.val.length = R * C := by rw [hcur1_v, List.length_set, hcur_l]
      have hcur1_c : ∀ idx (hidx : idx < cur1.val.length), CanonF (cur1.val[idx]'hidx) := fun idx hidx => by
        simp only [hcur1_v]; by_cases hi : idx = io.val
        · subst hi; simp [cq3]
        · rw [List.getElem_set_ne (Ne.symm hi) _]; exact hcur_c idx (by omega)
      have hnodup_t : ∀ u (hu : u < t.val), (nz.val[u]'(by omega)).val ≠ k.val := fun u hu heq => by
        have hne_ut : u ≠ t.val := by omega
        have heq_u : nz.val[u]'(by omega) = nz.val[t.val]'htlt := UScalar.val_eq_imp _ _ heq
        exact hne_ut (by have h := (List.nodup_iff_injective_getElem.mp hnz_nodup) (a₁ := ⟨u, by omega⟩) (a₂ := ⟨t.val, htlt⟩) heq_u; exact congrArg Fin.val h)
      have hcur_k_orig : flatMat R C cur.val hcur_l r_o ⟨k.val, hk_lt⟩ = flatMat R C m.val hm_len r_o ⟨k.val, hk_lt⟩ := by
        rw [hcur_v r_o ⟨k.val, hk_lt⟩, ite_eq_right (fun h => by rcases h.2 with ⟨u, hu, heq⟩; exact hnodup_t u hu heq)]
      have hcur_b_orig : flatMat R C cur.val hcur_l r_b ⟨k.val, hk_lt⟩ = flatMat R C m.val hm_len r_b ⟨k.val, hk_lt⟩ := by
        rw [hcur_v r_b ⟨k.val, hk_lt⟩, ite_eq_right (fun h => hne h.1.symm)]
      have hcur1_mat : ∀ (r : Fin R) (c : Fin C),
          flatMat R C cur1.val hcur1_l r c =
            if r = r_o ∧ ∃ (u : ℕ) (hu : u < t1.val), (nz.val[u]'(by change u < t.val + 1 at hu; omega)).val = c.val
            then flatMat R C m.val hm_len r c - absF x * flatMat R C m.val hm_len r_b c
            else flatMat R C m.val hm_len r c := fun r c => by
        by_cases hrc : r = r_o ∧ c.val = k.val
        · rcases hrc with ⟨rfl, hck⟩
          have hc_eq : c = ⟨k.val, hk_lt⟩ := Fin.ext hck; subst hc_eq
          have hidx_eq : r.val * C + k.val = io.val := hio_v.symm
          have hval : flatMat R C cur1.val hcur1_l r ⟨k.val, hk_lt⟩ = absF q3 := by
            unfold flatMat; simp only [hcur1_v, hidx_eq, List.getElem_set_self]
          rw [hval, aq3, aq2, ite_eq_left ⟨rfl, ⟨t.val, by change t.val < t.val + 1; omega, rfl⟩⟩]
          have h1 : absF (cur.val[io.val]'(by omega)) = flatMat R C cur.val hcur_l r ⟨k.val, hk_lt⟩ := by
            unfold flatMat; simp only [hio_v]
          have h2 : absF (cur.val[ib.val]'(by omega)) = flatMat R C cur.val hcur_l r_b ⟨k.val, hk_lt⟩ := by
            unfold flatMat; simp only [hib_v]
          rw [h1, h2, hcur_k_orig, hcur_b_orig]
        · have hidx_ne : r.val * C + c.val ≠ io.val := by
            rw [hio_v]; intro heq
            obtain ⟨h1, h2⟩ := row_col_inj r r_o c ⟨k.val, hk_lt⟩ heq
            exact hrc ⟨h1, congrArg Fin.val h2⟩
          have hsame : flatMat R C cur1.val hcur1_l r c = flatMat R C cur.val hcur_l r c := by
            unfold flatMat; simp only [hcur1_v]; rw [List.getElem_set_ne (Ne.symm hidx_ne) _]
          rw [hsame, hcur_v r c]
          by_cases hro : r = r_o
          · subst hro
            have hne_c : c.val ≠ k.val := fun h => hrc ⟨rfl, h⟩
            have hiff : (∃ (u : ℕ) (hu : u < t.val), (nz.val[u]'(by omega)).val = c.val) ↔
                (∃ (u : ℕ) (hu : u < t1.val), (nz.val[u]'(by change u < t.val + 1 at hu; omega)).val = c.val) := by
              constructor
              · rintro ⟨u, hu, he⟩; exact ⟨u, by change u < t.val + 1; omega, he⟩
              · rintro ⟨u, hu, he⟩
                have hlt1 : u < t.val + 1 := hu
                by_cases hut : u = t.val
                · subst hut; exact absurd he.symm hne_c
                · exact ⟨u, by omega, he⟩
            by_cases hm : ∃ (u : ℕ) (hu : u < t.val), (nz.val[u]'(by omega)).val = c.val
            · rw [ite_eq_left ⟨rfl, hm⟩, ite_eq_left ⟨rfl, hiff.mp hm⟩]
            · rw [ite_eq_right (fun h => hm h.2), ite_eq_right (fun h => hm (hiff.mpr h.2))]
          · rw [ite_eq_right (fun h => hro h.1), ite_eq_right (fun h => hro h.1)]
      obtain ⟨m1, hrest, hm1_l, hm1_c, hm1_v⟩ := ih t1 (by change t.val + 1 + rem = nz.val.length; omega)
        cur1 hcur1_l hcur1_c hcur1_mat
      refine ⟨m1, ?_, hm1_l, hm1_c, hm1_v⟩
      have hbody : f5w24_rank.subtract_f5_loop.body base off x nz { start := t, «end» := Slice.len nz } cur =
          Result.ok (ControlFlow.cont ({ start := t1, «end» := Slice.len nz }, cur1)) := by
        unfold f5w24_rank.subtract_f5_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgk, bind_ok, bind_lift]
        rw [hgq, bind_ok, bind_lift, hgq1, bind_ok, hq2, bind_ok, hq3, bind_ok, bind_lift, hup, bind_ok]
      unfold f5w24_rank.subtract_f5_loop; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  unfold f5w24_rank.subtract_f5
  exact hloop nz.val.length 0#usize (by simp) m hm_len hm_c (fun r c => by
    rw [ite_eq_right (fun h => by rcases h.2 with ⟨u, hu, _⟩; simp at hu)])

theorem normalise_f5_refines (hclr : VecClearSpec) (R C : ℕ) (hRC : R * C ≤ 2 ^ 30)
    (m : Slice Quintic) (hm_len : m.val.length = R * C)
    (hm_c : ∀ idx (hidx : idx < m.val.length), CanonF (m.val[idx]'hidx))
    (base cols : Usize) (r_b : Fin R)
    (hbase : base.val = r_b.val * C) (hcols : cols.val = C)
    (inv : Quintic) (hinv : CanonF inv) (_hinv_ne : absF inv ≠ 0)
    (nz : alloc.vec.Vec Usize) :
    ∃ (m1 : Slice Quintic) (nz1 : alloc.vec.Vec Usize),
      f5w24_rank.normalise_f5 m base cols inv nz = Result.ok (m1, nz1) ∧
      ∃ hm1_l : m1.val.length = R * C,
      (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
      (∀ (r : Fin R) (c : Fin C),
        flatMat R C m1.val hm1_l r c =
          if r = r_b then absF inv * flatMat R C m.val hm_len r c
          else flatMat R C m.val hm_len r c) ∧
      (∀ t (ht : t < nz1.val.length), (nz1.val[t]'ht).val < C) ∧
      nz1.val.Nodup ∧
      ∀ c : Fin C, flatMat R C m1.val hm1_l r_b c ≠ 0 →
        ∃ (t : ℕ) (ht : t < nz1.val.length), (nz1.val[t]'ht).val = c.val := by
  have hC_le : C ≤ 2 ^ 30 := by
    have hpos : 0 < R := Nat.pos_of_ne_zero (fun h => by have := r_b.isLt; omega)
    have : C ≤ R * C := Nat.le_mul_of_pos_left C hpos; omega
  have hloop : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = C)
      (cur : Slice Quintic) (hcur_l : cur.val.length = R * C)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (hcur_v : ∀ (r : Fin R) (c : Fin C),
        flatMat R C cur.val hcur_l r c =
          if r = r_b ∧ c.val < k.val then absF inv * flatMat R C m.val hm_len r c
          else flatMat R C m.val hm_len r c)
      (nz_cur : alloc.vec.Vec Usize)
      (hnz_lt : ∀ t (ht : t < nz_cur.val.length), (nz_cur.val[t]'ht).val < k.val)
      (hnz_nd : nz_cur.val.Nodup)
      (hnz_cov : ∀ c : Fin C, c.val < k.val → flatMat R C m.val hm_len r_b c ≠ 0 →
        ∃ (t : ℕ) (ht : t < nz_cur.val.length), (nz_cur.val[t]'ht).val = c.val),
      ∃ (m1 : Slice Quintic) (nz1 : alloc.vec.Vec Usize),
        f5w24_rank.normalise_f5_loop { start := k, «end» := cols } cur base inv nz_cur = Result.ok (m1, nz1) ∧
        ∃ hm1_l : m1.val.length = R * C,
        (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
        (∀ (r : Fin R) (c : Fin C),
          flatMat R C m1.val hm1_l r c =
            if r = r_b then absF inv * flatMat R C m.val hm_len r c
            else flatMat R C m.val hm_len r c) ∧
        (∀ t (ht : t < nz1.val.length), (nz1.val[t]'ht).val < C) ∧
        nz1.val.Nodup ∧
        ∀ c : Fin C, flatMat R C m1.val hm1_l r_b c ≠ 0 →
          ∃ (t : ℕ) (ht : t < nz1.val.length), (nz1.val[t]'ht).val = c.val := by
    intro rem; induction rem with
    | zero =>
      intro k hk cur hcur_l hcur_c hcur_v nz_cur hnz_lt hnz_nd hnz_cov
      have hke : k = cols := UScalar.val_eq_imp _ _ (by omega)
      subst hke
      refine ⟨cur, nz_cur, ?_, hcur_l, hcur_c,
        fun r c => by rw [hcur_v r c]; simp [hcols, c.isLt],
        fun t ht => by have := hnz_lt t ht; omega,
        hnz_nd,
        fun c hne => by
          apply hnz_cov c (by omega)
          intro h0; apply hne; rw [hcur_v r_b c, ite_eq_left ⟨rfl, by omega⟩, h0, mul_zero]⟩
      unfold f5w24_rank.normalise_f5_loop; rw [loop]; dsimp only
      unfold f5w24_rank.normalise_f5_loop.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro k hk cur hcur_l hcur_c hcur_v nz_cur hnz_lt hnz_nd hnz_cov
      have hklt : k.val < C := by omega
      let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' k cols (by omega) (by omega)
      have hib_lt : r_b.val * C + k.val < R * C := by
        have h1 : r_b.val * C + k.val < (r_b.val + 1) * C := by rw [Nat.succ_mul]; omega
        have h2 : (r_b.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C r_b.isLt
        omega
      let ib := Usize.wrapping_add base k
      have hib_v : ib.val = r_b.val * C + k.val := by rw [usize_add_ok' base k (by omega), hbase]
      have hgy := sl_idx' cur ib (by omega)
      let y := cur.val[ib.val]'(by omega)
      have cy : CanonF y := hcur_c ib.val (by omega)
      have hy_val : absF y = flatMat R C m.val hm_len r_b ⟨k.val, hklt⟩ := by
        have h1 : absF y = flatMat R C cur.val hcur_l r_b ⟨k.val, hklt⟩ := by
          unfold flatMat y; simp only [hib_v]
        rw [h1, hcur_v r_b ⟨k.val, hklt⟩, ite_eq_right (fun h => Nat.lt_irrefl _ h.2)]
      have hne_r := quintic_ne_refines y Quintic.ZERO cy quintic_zero_canon
      rw [quintic_zero_abs] at hne_r
      have hnz_len_le : nz_cur.val.length ≤ k.val := by
        have hsub : nz_cur.val.map UScalar.val ⊆ List.range k.val := fun z hz => by
          rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
          rcases List.mem_iff_getElem.mp hu with ⟨t, ht, rfl⟩
          exact List.mem_range.mpr (hnz_lt t ht)
        have hnd : (nz_cur.val.map UScalar.val).Nodup :=
          hnz_nd.map (fun _ _ h => UScalar.val_eq_imp _ _ h)
        have hle : (nz_cur.val.map UScalar.val).toFinset.card ≤ (Finset.range k.val).card :=
          Finset.card_le_card (Finset.subset_iff.mpr fun z hz =>
            Finset.mem_range.mpr (List.mem_range.mp (hsub (List.mem_toFinset.mp hz))))
        rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at hle
        exact hle
      by_cases hy0 : absF y = 0
      · obtain ⟨m1, nz1, hrest, hm1_l, hm1_c, hm1_v, h1, h2, h3⟩ :=
          ih k1 (by change k.val + 1 + rem = C; omega) cur hcur_l hcur_c
            (fun r c => by
              rw [hcur_v r c]
              by_cases hrc : r = r_b ∧ c.val = k.val
              · rcases hrc with ⟨rfl, hck⟩
                have hc_eq : c = ⟨k.val, hklt⟩ := Fin.ext hck; subst hc_eq
                rw [ite_eq_right (fun h => Nat.lt_irrefl _ h.2), ite_eq_left ⟨rfl, by change k.val < k.val + 1; omega⟩,
                    ← hy_val, hy0, mul_zero]
              · have hiff : (r = r_b ∧ c.val < k.val) ↔ (r = r_b ∧ c.val < k1.val) := by
                  change (r = r_b ∧ c.val < k.val) ↔ (r = r_b ∧ c.val < k.val + 1)
                  constructor
                  · rintro ⟨hr, hc⟩; exact ⟨hr, by omega⟩
                  · rintro ⟨hr, hc⟩; exact ⟨hr, by have : c.val ≠ k.val := fun h => hrc ⟨hr, h⟩; omega⟩
                by_cases h : r = r_b ∧ c.val < k.val
                · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))])
            nz_cur (fun t ht => by have := hnz_lt t ht; change (nz_cur.val[t]'ht).val < k.val + 1; omega)
            hnz_nd
            (fun c hc hne => by
              have hlt1 : c.val < k.val + 1 := hc
              by_cases hck : c.val = k.val
              · exfalso; apply hne; have : c = ⟨k.val, hklt⟩ := Fin.ext hck; subst this; rw [← hy_val, hy0]
              · exact hnz_cov c (by omega) hne)
        refine ⟨m1, nz1, ?_, hm1_l, hm1_c, hm1_v, h1, h2, h3⟩
        have hbody : f5w24_rank.normalise_f5_loop.body base inv { start := k, «end» := cols } cur nz_cur =
            Result.ok (ControlFlow.cont ({ start := k1, «end» := cols }, cur, nz_cur)) := by
          unfold f5w24_rank.normalise_f5_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift]; dsimp only [ib] at hgy
          rw [hgy, bind_ok]; dsimp only [y] at hne_r hy0
          rw [hne_r, bind_ok]; simp only [hy0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
        unfold f5w24_rank.normalise_f5_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · obtain ⟨q, hq_ok, cq, aq⟩ := f_mul y inv cy hinv
        obtain ⟨cur1, hup, hcur1_v⟩ := sl_upd' cur ib q (by omega)
        obtain ⟨nz_m, hpush, hnz_mv⟩ := vec_push' nz_cur k (by omega)
        have hcur1_l : cur1.val.length = R * C := by rw [hcur1_v, List.length_set, hcur_l]
        have hcur1_c : ∀ idx (hidx : idx < cur1.val.length), CanonF (cur1.val[idx]'hidx) := fun idx hidx => by
          simp only [hcur1_v]; by_cases hi : idx = ib.val
          · subst hi; simp [cq]
          · rw [List.getElem_set_ne (Ne.symm hi) _]; exact hcur_c idx (by omega)
        have hcur1_mat : ∀ (r : Fin R) (c : Fin C),
            flatMat R C cur1.val hcur1_l r c =
              if r = r_b ∧ c.val < k1.val then absF inv * flatMat R C m.val hm_len r c
              else flatMat R C m.val hm_len r c := fun r c => by
          by_cases hrc : r = r_b ∧ c.val = k.val
          · rcases hrc with ⟨rfl, hck⟩
            have hc_eq : c = ⟨k.val, hklt⟩ := Fin.ext hck; subst hc_eq
            have hidx_eq : r.val * C + k.val = ib.val := hib_v.symm
            have hval : flatMat R C cur1.val hcur1_l r ⟨k.val, hklt⟩ = absF q := by
              unfold flatMat; simp only [hcur1_v, hidx_eq, List.getElem_set_self]
            rw [hval, aq, hy_val, mul_comm, ite_eq_left ⟨rfl, by change k.val < k.val + 1; omega⟩]
          · have hidx_ne : r.val * C + c.val ≠ ib.val := by
              rw [hib_v]; intro heq
              obtain ⟨h1, h2⟩ := row_col_inj r r_b c ⟨k.val, hklt⟩ heq
              exact hrc ⟨h1, congrArg Fin.val h2⟩
            have hsame : flatMat R C cur1.val hcur1_l r c = flatMat R C cur.val hcur_l r c := by
              unfold flatMat; simp only [hcur1_v]; rw [List.getElem_set_ne (Ne.symm hidx_ne) _]
            rw [hsame, hcur_v r c]
            have hiff : (r = r_b ∧ c.val < k.val) ↔ (r = r_b ∧ c.val < k1.val) := by
              change (r = r_b ∧ c.val < k.val) ↔ (r = r_b ∧ c.val < k.val + 1)
              constructor
              · rintro ⟨hr, hc⟩; exact ⟨hr, by omega⟩
              · rintro ⟨hr, hc⟩; exact ⟨hr, by have : c.val ≠ k.val := fun h => hrc ⟨hr, h⟩; omega⟩
            by_cases h : r = r_b ∧ c.val < k.val
            · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
            · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
        have hnz_m_lt : ∀ t (ht : t < nz_m.val.length), (nz_m.val[t]'ht).val < k1.val := fun t ht => by
          simp only [hnz_mv] at ht ⊢
          by_cases ht' : t < nz_cur.val.length
          · rw [List.getElem_append_left ht']; have := hnz_lt t ht'; change _ < k.val + 1; omega
          · have hte : t = nz_cur.val.length := by simp at ht; omega
            subst hte; simp; change k.val < k.val + 1; omega
        have hnz_m_nd : nz_m.val.Nodup := by
          rw [hnz_mv, List.nodup_append]
          refine ⟨hnz_nd, List.nodup_singleton k, fun a ha b hb heq => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb; subst heq
          rcases List.mem_iff_getElem.mp ha with ⟨t, ht, htk⟩
          have := hnz_lt t ht; rw [htk] at this; exact Nat.lt_irrefl _ this
        have hnz_m_cov : ∀ c : Fin C, c.val < k1.val → flatMat R C m.val hm_len r_b c ≠ 0 →
            ∃ (t : ℕ) (ht : t < nz_m.val.length), (nz_m.val[t]'ht).val = c.val := fun c hc hne => by
          have hlt1 : c.val < k.val + 1 := hc
          by_cases hck : c.val = k.val
          · refine ⟨nz_cur.val.length, by simp [hnz_mv], ?_⟩
            simp [hnz_mv, hck]
          · obtain ⟨t, ht, htv⟩ := hnz_cov c (by omega) hne
            refine ⟨t, by simp [hnz_mv]; omega, ?_⟩
            simp only [hnz_mv, List.getElem_append_left ht, htv]
        obtain ⟨m1, nz1, hrest, hm1_l, hm1_c, hm1_v, h1, h2, h3⟩ :=
          ih k1 (by change k.val + 1 + rem = C; omega) cur1 hcur1_l hcur1_c hcur1_mat
            nz_m hnz_m_lt hnz_m_nd hnz_m_cov
        refine ⟨m1, nz1, ?_, hm1_l, hm1_c, hm1_v, h1, h2, h3⟩
        have hbody : f5w24_rank.normalise_f5_loop.body base inv { start := k, «end» := cols } cur nz_cur =
            Result.ok (ControlFlow.cont ({ start := k1, «end» := cols }, cur1, nz_m)) := by
          unfold f5w24_rank.normalise_f5_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift]; dsimp only [ib] at hgy hup
          rw [hgy, bind_ok]; dsimp only [y] at hne_r hq_ok
          rw [hne_r, bind_ok, decide_eq_true hy0, ite_eq_left rfl, hq_ok, bind_ok, bind_lift, hup, bind_ok, hpush, bind_ok]
        unfold f5w24_rank.normalise_f5_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
  have hclr_ok := hclr nz
  unfold f5w24_rank.normalise_f5
  rw [hclr_ok, bind_ok]
  exact hloop C 0#usize (by simp) m hm_len hm_c (fun r c => by simp) (alloc.vec.Vec.new Usize)
    (fun t ht => by simp [alloc.vec.Vec.new] at ht) (by simp [alloc.vec.Vec.new]) (fun _ h => by simp at h)

theorem pivot_f5_refines (hclr : VecClearSpec) (R C : ℕ) (hRC : R * C ≤ 2 ^ 30)
    (A : Matrix (Fin R) (Fin C) F) (processed : Finset (Fin C))
    (m : Slice Quintic) (hm_len : m.val.length = R * C)
    (hm_c : ∀ idx (hidx : idx < m.val.length), CanonF (m.val[idx]'hidx))
    (rows cols j rank : Usize) (hrows : rows.val = R) (hcols : cols.val = C) (hj : j.val < C)
    (hinv : F5ElimInv R C A (flatMat R C m.val hm_len) processed rank.val)
    (nz : alloc.vec.Vec Usize) :
    ∃ (rank1 : Usize) (m1 : Slice Quintic) (nz1 : alloc.vec.Vec Usize),
      f5w24_rank.pivot_f5 m rows cols j rank nz = Result.ok (rank1, m1, nz1) ∧
      ∃ hm1_l : m1.val.length = R * C,
      (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
      F5ElimInv R C A (flatMat R C m1.val hm1_l) (insert ⟨j.val, hj⟩ processed) rank1.val := by
  have hR_le : R ≤ 2 ^ 30 := by
    have hpos : 0 < C := Nat.pos_of_ne_zero (fun h => by omega)
    have : R ≤ R * C := Nat.le_mul_of_pos_right R hpos; omega
  -- hC_le derived below inside the non-empty branch where `rank.val < R`
  let jf : Fin C := ⟨j.val, hj⟩
  -- Loop 0: find first i in [rank, R) with M[i, j] ≠ 0
  have hloop0 : ∀ (rem : ℕ) (i : Usize) (_ : i.val + rem = R) (_ : rank.val ≤ i.val)
      (hzero_so_far : ∀ r : Fin R, rank.val ≤ r.val → r.val < i.val → flatMat R C m.val hm_len r jf = 0),
      ∃ ip : Usize,
        f5w24_rank.pivot_f5_loop0 m rows cols j i = Result.ok ip ∧
        rank.val ≤ ip.val ∧ ip.val ≤ R ∧
        (∀ r : Fin R, rank.val ≤ r.val → r.val < ip.val → flatMat R C m.val hm_len r jf = 0) ∧
        (∀ hip : ip.val < R, flatMat R C m.val hm_len ⟨ip.val, hip⟩ jf ≠ 0) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hge hz
      refine ⟨i, ?_, hge, by omega, hz, fun h => by omega⟩
      unfold f5w24_rank.pivot_f5_loop0; rw [loop]
      unfold f5w24_rank.pivot_f5_loop0.body
      rw [ite_eq_right (show ¬ i < rows from by change ¬ i.val < rows.val; omega), bind_ok]
    | succ rem ih =>
      intro i hi hge hz
      have hilt : i.val < R := by omega
      have hidx_lt : i.val * C + j.val < R * C := by
        have h1 : i.val * C + j.val < (i.val + 1) * C := by rw [Nat.succ_mul]; omega
        have h2 : (i.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C hilt
        omega
      let idx := Usize.wrapping_add (Usize.wrapping_mul i cols) j
      have hidx_v : idx.val = i.val * C + j.val := by
        have h1 : (Usize.wrapping_mul i cols).val = i.val * C := by rw [usize_mul_ok' i cols (by rw [hcols]; omega), hcols]
        rw [usize_add_ok' _ j (by omega), h1]
      have hgq := sl_idx' m idx (by omega)
      let q := m.val[idx.val]'(by omega)
      have cq : CanonF q := hm_c idx.val (by omega)
      have hq_val : absF q = flatMat R C m.val hm_len ⟨i.val, hilt⟩ jf := by
        unfold flatMat q jf; simp only [hidx_v]
      have heq0 := quintic_eq_refines q Quintic.ZERO cq quintic_zero_canon
      rw [quintic_zero_abs, hq_val] at heq0
      by_cases h0 : flatMat R C m.val hm_len ⟨i.val, hilt⟩ jf = 0
      · let i1 := Usize.wrapping_add i 1#usize
        have hi1 : i1.val = i.val + 1 := by dsimp only [i1]; rw [usize_add_ok' i 1#usize (by change i.val + 1 ≤ _; omega)]; rfl
        obtain ⟨ip, hrest, h1, h2, h3, h4⟩ := ih i1 (by omega) (by omega) (fun r hr1 hr2 => by
          by_cases hri : r.val = i.val
          · have : r = ⟨i.val, hilt⟩ := Fin.ext hri; subst this; exact h0
          · exact hz r hr1 (by omega))
        refine ⟨ip, ?_, h1, h2, h3, h4⟩
        have hbody : f5w24_rank.pivot_f5_loop0.body m rows cols j i = Result.ok (ControlFlow.cont i1) := by
          unfold f5w24_rank.pivot_f5_loop0.body
          rw [ite_eq_left (show i < rows from by change i.val < rows.val; omega), bind_lift, bind_lift]
          dsimp only [idx] at hgq; rw [hgq, bind_ok]; dsimp only [q] at heq0
          rw [heq0, bind_ok, decide_eq_true h0, ite_eq_left rfl, bind_lift]
        unfold f5w24_rank.pivot_f5_loop0; rw [loop]
        rw [hbody, bind_ok]; exact hrest
      · refine ⟨i, ?_, hge, by omega, hz, fun _ => h0⟩
        have hbody : f5w24_rank.pivot_f5_loop0.body m rows cols j i = Result.ok (ControlFlow.done i) := by
          unfold f5w24_rank.pivot_f5_loop0.body
          rw [ite_eq_left (show i < rows from by change i.val < rows.val; omega), bind_lift, bind_lift]
          dsimp only [idx] at hgq; rw [hgq, bind_ok]; dsimp only [q] at heq0
          rw [heq0, bind_ok, decide_eq_false h0, ite_eq_right (by decide : ¬ (false = true))]
        unfold f5w24_rank.pivot_f5_loop0; rw [loop]
        rw [hbody, bind_ok]
  obtain ⟨ip, hloop0_ok, hip_ge, hip_le, hip_zero, hip_ne⟩ :=
    hloop0 (R - rank.val) rank (by have := hinv.hrank_le; omega) le_rfl (fun _ h1 h2 => by omega)
  by_cases hip_end : ip.val = R
  · -- No pivot in column j: rank unchanged, j added to processed!
    have hipe : ip = rows := UScalar.val_eq_imp _ _ (by omega)
    refine ⟨rank, m, nz, ?_, hm_len, hm_c, ?_⟩
    · unfold f5w24_rank.pivot_f5
      rw [hloop0_ok, bind_ok, ite_eq_left hipe]
    · obtain ⟨piv, hp1, hp2, hp3⟩ := hinv.hpiv
      refine ⟨hinv.hrank_le, hinv.hrow_equiv, ⟨piv, fun r => Finset.mem_insert_of_mem (hp1 r), hp2, hp3⟩, ?_⟩
      intro r hr c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hip_zero r hr (by omega)
      · exact hinv.hzero_below r hr c hc'
  · -- Pivot found at row `ip` with `rank ≤ ip < R`
    have hip_lt : ip.val < R := by omega
    have hrank_lt : rank.val < R := by omega
    let rf : Fin R := ⟨rank.val, hrank_lt⟩
    let ipf : Fin R := ⟨ip.val, hip_lt⟩
    -- Step 1: optionally swap row `rank` and row `ip`
    have hswap_step : ∃ m1 : Slice Quintic,
        (if ip != rank then do
            let r_off ← lift (Usize.wrapping_mul rank cols)
            let i_off ← lift (Usize.wrapping_mul ip cols)
            f5w24_rank.pivot_f5_loop1 { start := 0#usize, «end» := cols } m r_off i_off
         else Result.ok m) = Result.ok m1 ∧
        ∃ hm1_l : m1.val.length = R * C,
        (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
        ∀ (r : Fin R) (c : Fin C),
          flatMat R C m1.val hm1_l r c =
            flatMat R C m.val hm_len (Equiv.swap rf ipf r) c := by
      by_cases hne_ir : ip ≠ rank
      · have hne_v : ip.val ≠ rank.val := fun h => hne_ir (UScalar.val_eq_imp _ _ h)
        let r_off := Usize.wrapping_mul rank cols
        let i_off := Usize.wrapping_mul ip cols
        have hr_off : r_off.val = rank.val * C := by rw [usize_mul_ok' rank cols (by rw [hcols]; have := Nat.mul_le_mul_right C (le_of_lt hrank_lt); omega), hcols]
        have hi_off : i_off.val = ip.val * C := by rw [usize_mul_ok' ip cols (by rw [hcols]; have := Nat.mul_le_mul_right C (le_of_lt hip_lt); omega), hcols]
        have hsw : ∀ (rem : ℕ) (k : Usize) (_ : k.val + rem = C)
            (cur : Slice Quintic) (hcur_l : cur.val.length = R * C)
            (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
            (hcur_v : ∀ (r : Fin R) (c : Fin C),
              flatMat R C cur.val hcur_l r c =
                if c.val < k.val then flatMat R C m.val hm_len (Equiv.swap rf ipf r) c
                else flatMat R C m.val hm_len r c),
            ∃ m1 : Slice Quintic,
              f5w24_rank.pivot_f5_loop1 { start := k, «end» := cols } cur r_off i_off = Result.ok m1 ∧
              ∃ hm1_l : m1.val.length = R * C,
              (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
              ∀ (r : Fin R) (c : Fin C),
                flatMat R C m1.val hm1_l r c =
                  flatMat R C m.val hm_len (Equiv.swap rf ipf r) c := by
          intro rem; induction rem with
          | zero =>
            intro k hk cur hcur_l hcur_c hcur_v
            have hke : k = cols := UScalar.val_eq_imp _ _ (by omega)
            subst hke
            refine ⟨cur, ?_, hcur_l, hcur_c, fun r c => by rw [hcur_v r c, ite_eq_left (by omega)]⟩
            unfold f5w24_rank.pivot_f5_loop1; rw [loop]; dsimp only
            unfold f5w24_rank.pivot_f5_loop1.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
          | succ rem ih =>
            intro k hk cur hcur_l hcur_c hcur_v
            have hklt : k.val < C := by omega
            have hC_le_p : C ≤ 2 ^ 30 := by
              have hpos : 0 < R := Nat.pos_of_ne_zero (fun h => by omega)
              have := Nat.le_mul_of_pos_left C hpos; omega
            let k1 : Usize := UScalar.ofNatCore (k.val + 1) (usize_lt_pow_big _ (by omega))
            have hnext := usize_range_next_lt' k cols (by omega) (by omega)
            have hir_lt : rank.val * C + k.val < R * C := by
              have h1 : rank.val * C + k.val < (rank.val + 1) * C := by rw [Nat.succ_mul]; omega
              have h2 : (rank.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C hrank_lt
              omega
            have hii_lt : ip.val * C + k.val < R * C := by
              have h1 : ip.val * C + k.val < (ip.val + 1) * C := by rw [Nat.succ_mul]; omega
              have h2 : (ip.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C hip_lt
              omega
            let p1 := Usize.wrapping_add r_off k
            let p2 := Usize.wrapping_add i_off k
            have hp1_v : p1.val = rank.val * C + k.val := by rw [usize_add_ok' r_off k (by omega), hr_off]
            have hp2_v : p2.val = ip.val * C + k.val := by rw [usize_add_ok' i_off k (by omega), hi_off]
            obtain ⟨cur1, hsw_ok, hcur1_l', hcur1_at⟩ := slice_swap_ok' cur p1 p2 (by omega) (by omega)
            have hcur1_l : cur1.val.length = R * C := by omega
            have hcur1_c : ∀ idx (hidx : idx < cur1.val.length), CanonF (cur1.val[idx]'hidx) := fun idx hidx => by
              rw [hcur1_at idx (by omega)]; split_ifs <;> exact hcur_c _ _
            have hcur1_v : ∀ (r : Fin R) (c : Fin C),
                flatMat R C cur1.val hcur1_l r c =
                  if c.val < k1.val then flatMat R C m.val hm_len (Equiv.swap rf ipf r) c
                  else flatMat R C m.val hm_len r c := fun r c => by
              have hat : flatMat R C cur1.val hcur1_l r c =
                  if r.val * C + c.val = p1.val then flatMat R C cur.val hcur_l ipf ⟨k.val, hklt⟩
                  else if r.val * C + c.val = p2.val then flatMat R C cur.val hcur_l rf ⟨k.val, hklt⟩
                  else flatMat R C cur.val hcur_l r c := by
                have hrc_lt : r.val * C + c.val < R * C := by
                  have h1 : r.val * C + c.val < (r.val + 1) * C := by rw [Nat.succ_mul]; omega
                  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right C r.isLt)
                unfold flatMat; rw [hcur1_at (r.val * C + c.val) (by rw [hcur_l]; exact hrc_lt)]
                split_ifs with h1 h2
                · simp only [hp2_v]; rfl
                · simp only [hp1_v]; rfl
                · rfl
              rw [hat]
              have hCpos : 0 < C := Nat.pos_of_ne_zero (fun h => by omega)
              have hiff1 : r.val * C + c.val = p1.val ↔ r = rf ∧ c.val = k.val := by
                rw [hp1_v]; constructor
                · intro heq; obtain ⟨h1, h2⟩ := row_col_inj r rf c ⟨k.val, hklt⟩ heq; exact ⟨h1, congrArg Fin.val h2⟩
                · rintro ⟨rfl, hc⟩; rw [hc]
              have hiff2 : r.val * C + c.val = p2.val ↔ r = ipf ∧ c.val = k.val := by
                rw [hp2_v]; constructor
                · intro heq; obtain ⟨h1, h2⟩ := row_col_inj r ipf c ⟨k.val, hklt⟩ heq; exact ⟨h1, congrArg Fin.val h2⟩
                · rintro ⟨rfl, hc⟩; rw [hc]
              by_cases hck : c.val = k.val
              · have hc_eq : c = ⟨k.val, hklt⟩ := Fin.ext hck; subst hc_eq
                rw [ite_eq_left (show (⟨k.val, hklt⟩ : Fin C).val < k1.val by change k.val < k.val + 1; omega)]
                by_cases hrr : r = rf
                · subst hrr; rw [ite_eq_left (hiff1.mpr ⟨rfl, rfl⟩), hcur_v ipf ⟨k.val, hklt⟩,
                      ite_eq_right (Nat.lt_irrefl _), Equiv.swap_apply_left]
                · by_cases hri : r = ipf
                  · subst hri; rw [ite_eq_right (fun h => hrr (hiff1.mp h).1), ite_eq_left (hiff2.mpr ⟨rfl, rfl⟩),
                        hcur_v rf ⟨k.val, hklt⟩, ite_eq_right (Nat.lt_irrefl _), Equiv.swap_apply_right]
                  · rw [ite_eq_right (fun h => hrr (hiff1.mp h).1), ite_eq_right (fun h => hri (hiff2.mp h).1),
                        hcur_v r ⟨k.val, hklt⟩, ite_eq_right (Nat.lt_irrefl _), Equiv.swap_apply_of_ne_of_ne hrr hri]
              · rw [ite_eq_right (fun h => hck (hiff1.mp h).2), ite_eq_right (fun h => hck (hiff2.mp h).2), hcur_v r c]
                have hiff_lt : c.val < k.val ↔ c.val < k1.val := by change c.val < k.val ↔ c.val < k.val + 1; omega
                by_cases hlt : c.val < k.val
                · rw [ite_eq_left hlt, ite_eq_left (hiff_lt.mp hlt)]
                · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hiff_lt.mpr h))]
            obtain ⟨m1, hrest, hm1_l, hm1_c, hm1_v⟩ := ih k1 (by change k.val + 1 + rem = C; omega) cur1 hcur1_l hcur1_c hcur1_v
            refine ⟨m1, ?_, hm1_l, hm1_c, hm1_v⟩
            have hbody : f5w24_rank.pivot_f5_loop1.body r_off i_off { start := k, «end» := cols } cur =
                Result.ok (ControlFlow.cont ({ start := k1, «end» := cols }, cur1)) := by
              unfold f5w24_rank.pivot_f5_loop1.body
              rw [hnext, prod_bind_ok]; dsimp only
              rw [bind_lift, bind_lift]; dsimp only [p1, p2] at hsw_ok; rw [hsw_ok, bind_ok]
            unfold f5w24_rank.pivot_f5_loop1; rw [loop]; dsimp only
            rw [hbody, bind_ok]; exact hrest
        obtain ⟨m1, hm1_ok, hm1_l, hm1_c, hm1_v⟩ := hsw C 0#usize (by simp) m hm_len hm_c (fun r c => by simp)
        refine ⟨m1, ?_, hm1_l, hm1_c, hm1_v⟩
        rw [ite_eq_left (by simpa [bne_iff_ne] using hne_ir), bind_lift, bind_lift]; exact hm1_ok
      · push Not at hne_ir
        have hrf_eq : rf = ipf := Fin.ext (congrArg UScalar.val hne_ir.symm)
        refine ⟨m, ?_, hm_len, hm_c, fun r c => by rw [hrf_eq, Equiv.swap_self]; rfl⟩
        rw [ite_eq_right (by simp [hne_ir])]
    obtain ⟨m1, hsw_res, hm1_l, hm1_c, hm1_v⟩ := hswap_step
    -- Step 2: invert m1[rank, j] and normalise row `rank`
    let base := Usize.wrapping_mul rank cols
    have hbase_v : base.val = rank.val * C := by rw [usize_mul_ok' rank cols (by rw [hcols]; have := Nat.mul_le_mul_right C (le_of_lt hrank_lt); omega), hcols]
    let piv_idx := Usize.wrapping_add base j
    have hpiv_idx_v : piv_idx.val = rank.val * C + j.val := by
      have h1 : rank.val * C + j.val < (rank.val + 1) * C := by rw [Nat.succ_mul]; omega
      have h2 : (rank.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C hrank_lt
      rw [usize_add_ok' base j (by omega), hbase_v]
    have hpiv_idx_lt : piv_idx.val < R * C := by
      have h1 : rank.val * C + j.val < (rank.val + 1) * C := by rw [Nat.succ_mul]; omega
      have h2 : (rank.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C hrank_lt
      omega
    have hgq := sl_idx' m1 piv_idx (by omega)
    let q := m1.val[piv_idx.val]'(by omega)
    have cq : CanonF q := hm1_c piv_idx.val (by omega)
    have hq_val : absF q = flatMat R C m.val hm_len ipf jf := by
      have h1 : absF q = flatMat R C m1.val hm1_l rf jf := by unfold flatMat q rf jf; simp only [hpiv_idx_v]
      rw [h1, hm1_v rf jf, Equiv.swap_apply_left]
    have hq_ne0 : absF q ≠ 0 := by rw [hq_val]; exact hip_ne hip_lt
    obtain ⟨opt_inv, htry_ok, htry_map, htry_c⟩ := f_try_inv q cq
    rw [ite_eq_right hq_ne0] at htry_map
    cases opt_inv with
    | none => simp at htry_map
    | some inv =>
      simp only [Option.map_some, Option.some.injEq] at htry_map
      have cinv : CanonF inv := htry_c inv rfl
      have hinv_ne0 : absF inv ≠ 0 := by rw [htry_map]; exact inv_ne_zero hq_ne0
      obtain ⟨m2, nz1, hnorm_ok, hm2_l, hm2_c, hm2_v, hnz1_lt, hnz1_nd, hnz1_cov⟩ :=
        normalise_f5_refines hclr R C hRC m1 hm1_l hm1_c base cols rf hbase_v hcols inv cinv hinv_ne0 nz
      have hm2_piv1 : flatMat R C m2.val hm2_l rf jf = 1 := by
        rw [hm2_v rf jf, ite_eq_left rfl, htry_map, hm1_v rf jf, Equiv.swap_apply_left, ← hq_val, inv_mul_cancel₀ hq_ne0]
      -- Step 3: eliminate rows `rank + 1 .. R - 1` (both `loop2` and `loop3` have identical bodies!)
      let r1 := Usize.wrapping_add rank 1#usize
      have hr1_v : r1.val = rank.val + 1 := by dsimp only [r1]; rw [usize_add_ok' rank 1#usize (by have : rank.val + 1 ≤ R := hrank_lt; have : R ≤ 2 ^ 30 := hR_le; change rank.val + 1 ≤ _; omega)]; rfl
      have helim_tail : ∀ (which : Bool),
          ∃ m3 : Slice Quintic,
            (if which then f5w24_rank.pivot_f5_loop2 { start := r1, «end» := rows } m2 cols j nz1 base
             else f5w24_rank.pivot_f5_loop3 { start := r1, «end» := rows } m2 cols j nz1 base) = Result.ok m3 ∧
            ∃ hm3_l : m3.val.length = R * C,
            (∀ idx (hidx : idx < m3.val.length), CanonF (m3.val[idx]'hidx)) ∧
            ∀ (r : Fin R) (c : Fin C),
              flatMat R C m3.val hm3_l r c =
                if rank.val < r.val then
                  flatMat R C m2.val hm2_l r c - flatMat R C m2.val hm2_l r jf * flatMat R C m2.val hm2_l rf c
                else flatMat R C m2.val hm2_l r c := by
        intro which
        have hloop_e : ∀ (rem : ℕ) (r : Usize) (_ : r.val + rem = R) (_ : rank.val + 1 ≤ r.val)
            (cur : Slice Quintic) (hcur_l : cur.val.length = R * C)
            (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
            (hcur_v : ∀ (r' : Fin R) (c : Fin C),
              flatMat R C cur.val hcur_l r' c =
                if rank.val < r'.val ∧ r'.val < r.val then
                  flatMat R C m2.val hm2_l r' c - flatMat R C m2.val hm2_l r' jf * flatMat R C m2.val hm2_l rf c
                else flatMat R C m2.val hm2_l r' c),
            ∃ m3 : Slice Quintic,
              (if which then f5w24_rank.pivot_f5_loop2 { start := r, «end» := rows } cur cols j nz1 base
               else f5w24_rank.pivot_f5_loop3 { start := r, «end» := rows } cur cols j nz1 base) = Result.ok m3 ∧
              ∃ hm3_l : m3.val.length = R * C,
              (∀ idx (hidx : idx < m3.val.length), CanonF (m3.val[idx]'hidx)) ∧
              ∀ (r' : Fin R) (c : Fin C),
                flatMat R C m3.val hm3_l r' c =
                  if rank.val < r'.val then
                    flatMat R C m2.val hm2_l r' c - flatMat R C m2.val hm2_l r' jf * flatMat R C m2.val hm2_l rf c
                  else flatMat R C m2.val hm2_l r' c := by
          intro rem; induction rem with
          | zero =>
            intro r hr _ cur hcur_l hcur_c hcur_v
            have hre : r = rows := UScalar.val_eq_imp _ _ (by omega)
            subst hre
            refine ⟨cur, ?_, hcur_l, hcur_c, fun r' c => by rw [hcur_v r' c]; simp [hrows, r'.isLt]⟩
            cases which
            · simp only [Bool.false_eq_true, ↓reduceIte]
              unfold f5w24_rank.pivot_f5_loop3; rw [loop]; dsimp only
              unfold f5w24_rank.pivot_f5_loop3.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
            · simp only [↓reduceIte]
              unfold f5w24_rank.pivot_f5_loop2; rw [loop]; dsimp only
              unfold f5w24_rank.pivot_f5_loop2.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
          | succ rem ih =>
            intro r hr hge cur hcur_l hcur_c hcur_v
            have hrlt : r.val < R := by omega
            let r_next : Usize := UScalar.ofNatCore (r.val + 1) (usize_lt_pow_big _ (by omega))
            have hnext := usize_range_next_lt' r rows (by omega) (by omega)
            let off := Usize.wrapping_mul r cols
            have hoff_v : off.val = r.val * C := by rw [usize_mul_ok' r cols (by rw [hcols]; have := Nat.mul_le_mul_right C (le_of_lt hrlt); omega), hcols]
            let idx_j := Usize.wrapping_add off j
            have hidx_j_lt : r.val * C + j.val < R * C := by
              have h1 : r.val * C + j.val < (r.val + 1) * C := by rw [Nat.succ_mul]; omega
              have h2 : (r.val + 1) * C ≤ R * C := Nat.mul_le_mul_right C hrlt
              omega
            have hidx_j_v : idx_j.val = r.val * C + j.val := by rw [usize_add_ok' off j (by omega), hoff_v]
            have hgx := sl_idx' cur idx_j (by omega)
            let x := cur.val[idx_j.val]'(by omega)
            have cx : CanonF x := hcur_c idx_j.val (by omega)
            have hx_val : absF x = flatMat R C m2.val hm2_l ⟨r.val, hrlt⟩ jf := by
              have h1 : absF x = flatMat R C cur.val hcur_l ⟨r.val, hrlt⟩ jf := by unfold flatMat x jf; simp only [hidx_j_v]
              rw [h1, hcur_v ⟨r.val, hrlt⟩ jf, ite_eq_right (fun h => Nat.lt_irrefl _ h.2)]
            have hne_x := quintic_ne_refines x Quintic.ZERO cx quintic_zero_canon
            rw [quintic_zero_abs] at hne_x
            have hcur_rf : ∀ c : Fin C, flatMat R C cur.val hcur_l rf c = flatMat R C m2.val hm2_l rf c := fun c => by
              rw [hcur_v rf c, ite_eq_right (fun h => Nat.lt_irrefl _ h.1)]
            have hstep : ∃ cur1 : Slice Quintic,
                (if decide (absF x ≠ 0) then f5w24_rank.subtract_f5 cur base off x (alloc.vec.Vec.deref nz1) else Result.ok cur) = Result.ok cur1 ∧
                ∃ hcur1_l : cur1.val.length = R * C,
                (∀ idx (hidx : idx < cur1.val.length), CanonF (cur1.val[idx]'hidx)) ∧
                ∀ (r' : Fin R) (c : Fin C),
                  flatMat R C cur1.val hcur1_l r' c =
                    if rank.val < r'.val ∧ r'.val < r_next.val then
                      flatMat R C m2.val hm2_l r' c - flatMat R C m2.val hm2_l r' jf * flatMat R C m2.val hm2_l rf c
                    else flatMat R C m2.val hm2_l r' c := by
              by_cases hx0 : absF x = 0
              · refine ⟨cur, by rw [decide_eq_false (by simp [hx0]), ite_eq_right (by decide : ¬ (false = true))],
                  hcur_l, hcur_c, fun r' c => ?_⟩
                rw [hcur_v r' c]
                by_cases hrr : r'.val = r.val
                · have hre : r' = ⟨r.val, hrlt⟩ := Fin.ext hrr; subst hre
                  rw [ite_eq_right (fun h => Nat.lt_irrefl _ h.2),
                      ite_eq_left ⟨by change rank.val < r.val; omega, by change r.val < r.val + 1; omega⟩, ← hx_val, hx0, zero_mul, sub_zero]
                · have hiff : (rank.val < r'.val ∧ r'.val < r.val) ↔ (rank.val < r'.val ∧ r'.val < r_next.val) := by
                    change (rank.val < r'.val ∧ r'.val < r.val) ↔ (rank.val < r'.val ∧ r'.val < r.val + 1); omega
                  by_cases h : rank.val < r'.val ∧ r'.val < r.val
                  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
              · have hne_rrf : (⟨r.val, hrlt⟩ : Fin R) ≠ rf := fun h => by have := congrArg Fin.val h; dsimp [rf] at this; omega
                obtain ⟨cur1, hsub_ok, hcur1_l, hcur1_c, hcur1_v⟩ :=
                  subtract_f5_refines R C hRC cur hcur_l hcur_c base off rf ⟨r.val, hrlt⟩ hne_rrf hbase_v hoff_v x cx
                    (alloc.vec.Vec.deref nz1)
                    (fun t ht => by
                      have ht' : t < nz1.val.length := by simpa [alloc.vec.Vec.deref] using ht
                      simpa [alloc.vec.Vec.deref] using hnz1_lt t ht')
                    (by simpa [alloc.vec.Vec.deref] using hnz1_nd)
                    (fun c hc => by
                      rw [hcur_rf c] at hc
                      obtain ⟨t, ht, htv⟩ := hnz1_cov c hc
                      exact ⟨t, by simpa [alloc.vec.Vec.deref] using ht, by simpa [alloc.vec.Vec.deref] using htv⟩)
                refine ⟨cur1, by rw [decide_eq_true hx0, ite_eq_left rfl, hsub_ok], hcur1_l, hcur1_c, fun r' c => ?_⟩
                rw [hcur1_v r' c]
                by_cases hrr : r' = ⟨r.val, hrlt⟩
                · subst hrr
                  rw [ite_eq_left rfl, ite_eq_left ⟨by change rank.val < r.val; omega, by change r.val < r.val + 1; omega⟩,
                      hcur_v ⟨r.val, hrlt⟩ c, ite_eq_right (fun h => Nat.lt_irrefl _ h.2), hcur_rf c, hx_val]
                · rw [ite_eq_right hrr, hcur_v r' c]
                  have hne_v : r'.val ≠ r.val := fun h => hrr (Fin.ext h)
                  have hiff : (rank.val < r'.val ∧ r'.val < r.val) ↔ (rank.val < r'.val ∧ r'.val < r_next.val) := by
                    change (rank.val < r'.val ∧ r'.val < r.val) ↔ (rank.val < r'.val ∧ r'.val < r.val + 1); omega
                  by_cases h : rank.val < r'.val ∧ r'.val < r.val
                  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
            obtain ⟨cur1, hstep_ok, hcur1_l, hcur1_c, hcur1_v⟩ := hstep
            obtain ⟨m3, hrest, hm3_l, hm3_c, hm3_v⟩ := ih r_next (by change r.val + 1 + rem = R; omega)
              (by change rank.val + 1 ≤ r.val + 1; omega) cur1 hcur1_l hcur1_c hcur1_v
            refine ⟨m3, ?_, hm3_l, hm3_c, hm3_v⟩
            cases which
            · simp only [Bool.false_eq_true, ↓reduceIte] at hrest ⊢
              have hbody : f5w24_rank.pivot_f5_loop3.body cols j nz1 base { start := r, «end» := rows } cur =
                  Result.ok (ControlFlow.cont ({ start := r_next, «end» := rows }, cur1)) := by
                unfold f5w24_rank.pivot_f5_loop3.body
                rw [hnext, prod_bind_ok]; dsimp only
                rw [bind_lift, bind_lift]; dsimp only [off, idx_j] at hgx hstep_ok
                rw [hgx, bind_ok]; dsimp only [x] at hne_x
                rw [hne_x, bind_ok]
                by_cases hdec : decide (absF x ≠ 0) = true
                · dsimp only [x] at hdec hstep_ok
                  rw [ite_eq_left hdec] at hstep_ok
                  rw [hstep_ok]
                  have hre : ∀ (pf), UScalar.ofNatCore (r.val + 1) pf = r_next := fun _ => UScalar.val_eq_imp _ _ rfl
                  simp only [hre, hdec, ↓reduceIte, bind_ok]
                · rw [ite_eq_right hdec] at hstep_ok
                  dsimp only [x] at hdec
                  rw [ite_eq_right hdec]
                  have hce := result_ok_inj_hr hstep_ok; rw [hce]
              unfold f5w24_rank.pivot_f5_loop3; rw [loop]; dsimp only
              rw [hbody, bind_ok]; exact hrest
            · simp only [↓reduceIte] at hrest ⊢
              have hbody : f5w24_rank.pivot_f5_loop2.body cols j nz1 base { start := r, «end» := rows } cur =
                  Result.ok (ControlFlow.cont ({ start := r_next, «end» := rows }, cur1)) := by
                unfold f5w24_rank.pivot_f5_loop2.body
                rw [hnext, prod_bind_ok]; dsimp only
                rw [bind_lift, bind_lift]; dsimp only [off, idx_j] at hgx hstep_ok
                rw [hgx, bind_ok]; dsimp only [x] at hne_x
                rw [hne_x, bind_ok]
                by_cases hdec : decide (absF x ≠ 0) = true
                · dsimp only [x] at hdec hstep_ok
                  rw [ite_eq_left hdec] at hstep_ok
                  rw [hstep_ok]
                  have hre : ∀ (pf), UScalar.ofNatCore (r.val + 1) pf = r_next := fun _ => UScalar.val_eq_imp _ _ rfl
                  simp only [hre, hdec, ↓reduceIte, bind_ok]
                · rw [ite_eq_right hdec] at hstep_ok
                  dsimp only [x] at hdec
                  rw [ite_eq_right hdec]
                  have hce := result_ok_inj_hr hstep_ok; rw [hce]
              unfold f5w24_rank.pivot_f5_loop2; rw [loop]; dsimp only
              rw [hbody, bind_ok]; exact hrest
        exact hloop_e (R - r1.val) r1 (by omega) (by omega) m2 hm2_l hm2_c
          (fun r' c => by rw [ite_eq_right (fun h => by omega)])
      -- Combine the two identical branches `ip != rank` and `ip = rank`
      obtain ⟨m3, hm3_ok, hm3_l, hm3_c, hm3_v⟩ := helim_tail (ip != rank)
      -- Construct the updated F5ElimInv for `m3`, `insert jf processed`, `rank + 1`
      have hinv3 : F5ElimInv R C A (flatMat R C m3.val hm3_l) (insert jf processed) r1.val := by
        obtain ⟨E0, hE0⟩ := hinv.hrow_equiv
        obtain ⟨piv0, hpiv0_m, hpiv0_1, hpiv0_0⟩ := hinv.hpiv
        -- Row equivalence E_step: swap(rf, ipf), scale(rf, absF inv), then subtract rows r > rank
        let E1 : (Fin R → F) ≃ₗ[F] (Fin R → F) := rowSwapEquiv rf ipf
        let E2 : (Fin R → F) ≃ₗ[F] (Fin R → F) := rowScaleEquiv rf (absF inv) hinv_ne0
        let E3 : (Fin R → F) ≃ₗ[F] (Fin R → F) :=
          { toFun := fun v r => if rank.val < r.val then v r - flatMat R C m2.val hm2_l r jf * v rf else v r
            invFun := fun v r => if rank.val < r.val then v r + flatMat R C m2.val hm2_l r jf * v rf else v r
            map_add' := fun v w => by funext r; dsimp; split_ifs <;> ring
            map_smul' := fun a v => by funext r; dsimp; split_ifs <;> ring
            left_inv := fun v => by
              funext r; dsimp
              have hnr : ¬ rank.val < rf.val := by change ¬ rank.val < rank.val; omega
              by_cases h : rank.val < r.val
              · simp [h, hnr]
              · simp [h]
            right_inv := fun v => by
              funext r; dsimp
              have hnr : ¬ rank.val < rf.val := by change ¬ rank.val < rank.val; omega
              by_cases h : rank.val < r.val
              · simp [h, hnr]
              · simp [h] }
        have hE_all : ∀ c : Fin C, (flatMat R C m3.val hm3_l).col c = E3 (E2 (E1 (E0 (A.col c)))) := fun c => by
          funext r
          change flatMat R C m3.val hm3_l r c = _
          rw [hm3_v r c]
          have h21 : ∀ r' : Fin R, flatMat R C m2.val hm2_l r' c = E2 (E1 (E0 (A.col c))) r' := fun r' => by
            rw [hm2_v r' c, hm1_v r' c]
            have hE0' := congrFun (hE0 c) (Equiv.swap rf ipf r')
            change flatMat R C m.val hm_len (Equiv.swap rf ipf r') c = E0 (A.col c) (Equiv.swap rf ipf r') at hE0'
            rw [hE0']; dsimp [E2, E1, rowScaleEquiv, rowSwapEquiv]; split_ifs <;> rfl
          dsimp [E3]; rw [h21 r, h21 rf]
        -- Note that rows `< rank` were UNTOUCHED by swap(rf, ipf), scale(rf), and sub(r > rank)!
        have htop_same : ∀ (r : Fin R), r.val < rank.val → ∀ c : Fin C,
            flatMat R C m3.val hm3_l r c = flatMat R C m.val hm_len r c := fun r hr c => by
          rw [hm3_v r c, ite_eq_right (by omega), hm2_v r c, ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [rf] at this; omega),
              hm1_v r c, Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; dsimp [rf] at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp [ipf] at this; omega)]
        -- Also for any c ∈ processed, rows `≥ rank` in m are 0, so rows `≥ rank` in m1, m2, m3 are 0!
        have hproc_zero : ∀ (r : Fin R), rank.val ≤ r.val → ∀ c ∈ processed,
            flatMat R C m3.val hm3_l r c = 0 := fun r hr c hc => by
          have hm1_z : ∀ r' : Fin R, rank.val ≤ r'.val → flatMat R C m1.val hm1_l r' c = 0 := fun r' hr' => by
            rw [hm1_v r' c]
            have hsw_ge : rank.val ≤ (Equiv.swap rf ipf r').val := by
              by_cases h1 : r' = rf
              · rw [h1, Equiv.swap_apply_left]; exact hip_ge
              · by_cases h2 : r' = ipf
                · rw [h2, Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hr'
            exact hinv.hzero_below _ hsw_ge c hc
          have hm2_z : ∀ r' : Fin R, rank.val ≤ r'.val → flatMat R C m2.val hm2_l r' c = 0 := fun r' hr' => by
            rw [hm2_v r' c]; split_ifs <;> simp [hm1_z r' hr']
          rw [hm3_v r c]; split_ifs <;> simp [hm2_z r hr, hm2_z rf le_rfl]
        refine ⟨by omega, ⟨E0.trans (E1.trans (E2.trans E3)), hE_all⟩, ?_, ?_⟩
        · let piv1 : Fin r1.val → Fin C := fun r =>
            if h : r.val < rank.val then piv0 ⟨r.val, h⟩ else jf
          refine ⟨piv1, ?_, ?_, ?_⟩
          · intro r; dsimp [piv1]; split_ifs with h
            · exact Finset.mem_insert_of_mem (hpiv0_m ⟨r.val, h⟩)
            · exact Finset.mem_insert_self jf processed
          · intro r; dsimp [piv1]; split_ifs with h
            · rw [htop_same ⟨r.val, by omega⟩ h]; exact hpiv0_1 ⟨r.val, h⟩
            · have hre : r.val = rank.val := by omega
              have hrf' : (⟨r.val, by omega⟩ : Fin R) = rf := Fin.ext hre
              rw [hrf', hm3_v rf jf, ite_eq_right (Nat.lt_irrefl _), hm2_piv1]
          · intro r r' hrr; dsimp [piv1]
            have hr_lt : r.val < rank.val := by omega
            rw [dite_eq_left hr_lt]
            by_cases hr'_lt : r'.val < rank.val
            · rw [htop_same ⟨r'.val, by omega⟩ hr'_lt]; exact hpiv0_0 ⟨r.val, hr_lt⟩ ⟨r'.val, hr'_lt⟩ hrr
            · exact hproc_zero ⟨r'.val, by have := hinv.hrank_le; have : r'.val < rank.val + 1 := hr1_v ▸ r'.isLt; omega⟩ (by dsimp only; omega) (piv0 ⟨r.val, hr_lt⟩) (hpiv0_m ⟨r.val, hr_lt⟩)
        · intro r hr c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · rw [hm3_v r jf, ite_eq_left (by omega), hm2_piv1, mul_one, sub_self]
          · exact hproc_zero r (by omega) c hc'
      refine ⟨r1, m3, nz1, ?_, hm3_l, hm3_c, hinv3⟩
      unfold f5w24_rank.pivot_f5
      rw [hloop0_ok, bind_ok, ite_eq_right (fun h => hip_end (by rw [h, hrows]))]
      by_cases hne_ir : ip ≠ rank
      · have hbt : (ip != rank) = true := by simpa [bne_iff_ne] using hne_ir
        rw [hbt] at hsw_res hm3_ok
        simp only [↓reduceIte] at hsw_res hm3_ok
        rw [ite_eq_left hbt, bind_lift, bind_lift]
        dsimp only [base, piv_idx] at hgq hnorm_ok hm3_ok
        rw [show f5w24_rank.pivot_f5_loop1 { start := 0#usize, «end» := cols } m (Usize.wrapping_mul rank cols) (Usize.wrapping_mul ip cols) = Result.ok m1 from by
              simpa [bind_lift] using hsw_res]
        rw [bind_ok, bind_lift, bind_lift, hgq, bind_ok]
        dsimp only [q] at htry_ok
        rw [htry_ok, bind_ok]
        have hunw : core.option.Option.unwrap (some inv) = Result.ok inv := rfl
        rw [hunw, bind_ok, hnorm_ok, prod_bind_ok, bind_lift, hm3_ok, bind_ok, bind_lift]
      · have hbf : (ip != rank) = false := by push Not at hne_ir; simp [hne_ir]
        rw [hbf] at hsw_res hm3_ok
        simp only [Bool.false_eq_true, ↓reduceIte] at hsw_res hm3_ok
        have hm1_eq : m = m1 := result_ok_inj_hr hsw_res
        subst hm1_eq
        rw [ite_eq_right (by simp [hbf]), bind_lift, bind_lift]
        dsimp only [base, piv_idx] at hgq hnorm_ok hm3_ok
        rw [hgq, bind_ok]
        dsimp only [q] at htry_ok
        rw [htry_ok, bind_ok]
        have hunw : core.option.Option.unwrap (some inv) = Result.ok inv := rfl
        rw [hunw, bind_ok, hnorm_ok, prod_bind_ok, bind_lift, hm3_ok, bind_ok, bind_lift]

/-- **Headline `f5w24_rank.eliminate_groups_flat_f5` refinement**: for any `R × C` canonical
`Quintic` flat matrix and column class labels `classes : Fin C → ℕ`, returns `out[g]` equal
to the exact `F`-dimension of the column span of `{ j : Fin C | classes[j] ≤ g }`. -/
theorem eliminate_groups_flat_f5_refines (hclr : VecClearSpec)
    (R C G_num : ℕ) (hRC : R * C ≤ 2 ^ 30) (hC_le : C ≤ 2 ^ 30) (hG : G_num ≤ 16)
    (m : Slice Quintic) (hm_len : m.val.length = R * C)
    (hm_c : ∀ idx (hidx : idx < m.val.length), CanonF (m.val[idx]'hidx))
    (rows cols num_groups : Usize) (hrows : rows.val = R) (hcols : cols.val = C) (hng : num_groups.val = G_num)
    (classes : Slice U8) (hcl_len : classes.val.length = C) :
    let A := flatMat R C m.val hm_len
    ∃ (out : alloc.vec.Vec Usize) (m_out : Slice Quintic),
      f5w24_rank.eliminate_groups_flat_f5 m rows cols classes num_groups = Result.ok (out, m_out) ∧
      ∃ hout_l : out.val.length = G_num,
      ∀ g : Fin G_num,
        (out.val[g.val]'(by rw [hout_l]; exact g.isLt)).val =
          Module.finrank F (Submodule.span F
            { v : Fin R → F | ∃ j : Fin C, (classes.val[j.val]'(by omega)).val ≤ g.val ∧ v = A.col j }) := by
  dsimp only
  let A := flatMat R C m.val hm_len
  let grpSet (g : ℕ) : Finset (Fin C) :=
    Finset.univ.filter (fun j : Fin C => (classes.val[j.val]'(by omega)).val < g)
  let stepSet (g k : ℕ) : Finset (Fin C) :=
    Finset.univ.filter (fun j : Fin C =>
      (classes.val[j.val]'(by omega)).val < g ∨
      ((classes.val[j.val]'(by omega)).val = g ∧ j.val < k))
  have hinner : ∀ (group : Usize) (hg : group.val < G_num) (rem : ℕ) (j : Usize) (_ : j.val + rem = C)
      (cur : Slice Quintic) (hcur_l : cur.val.length = R * C)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (rank : Usize) (hinv : F5ElimInv R C A (flatMat R C cur.val hcur_l) (stepSet group.val j.val) rank.val)
      (nz : alloc.vec.Vec Usize),
      ∃ (cur1 : Slice Quintic) (rank1 : Usize) (nz1 : alloc.vec.Vec Usize),
        f5w24_rank.eliminate_groups_flat_f5_loop0_loop0 { start := j, «end» := cols } cur rows cols classes rank nz group =
          Result.ok (cur1, rank1, nz1) ∧
        ∃ hc1_l : cur1.val.length = R * C,
        (∀ idx (hidx : idx < cur1.val.length), CanonF (cur1.val[idx]'hidx)) ∧
        F5ElimInv R C A (flatMat R C cur1.val hc1_l) (grpSet (group.val + 1)) rank1.val := by
    intro group hg rem; induction rem with
    | zero =>
      intro j hj cur hcur_l hcur_c rank hinv nz
      have hje : j = cols := UScalar.val_eq_imp _ _ (by omega)
      subst hje
      have hset_eq : stepSet group.val j.val = grpSet (group.val + 1) := by
        ext c; simp only [stepSet, grpSet, Finset.mem_filter, Finset.mem_univ, true_and, hcols, c.isLt, and_true]
        omega
      refine ⟨cur, rank, nz, ?_, hcur_l, hcur_c, hset_eq ▸ hinv⟩
      unfold f5w24_rank.eliminate_groups_flat_f5_loop0_loop0; rw [loop]; dsimp only
      unfold f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro j hj cur hcur_l hcur_c rank hinv nz
      have hjlt : j.val < C := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j cols (by omega) (by omega)
      have hgc := sl_idx' classes j (by omega)
      let cl_u8 := classes.val[j.val]'(by omega)
      let cl_u := UScalar.cast .Usize cl_u8
      have hcl_v : cl_u.val = cl_u8.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_big _ (by have : cl_u8.val < 256 := cl_u8.bv.isLt; omega))
      by_cases hmatch : cl_u8.val = group.val
      · have heq_u : cl_u = group := UScalar.val_eq_imp _ _ (by omega)
        obtain ⟨rank_m, cur_m, nz_m, hpiv_ok, hcm_l, hcm_c, hcm_inv⟩ :=
          pivot_f5_refines hclr R C hRC A (stepSet group.val j.val) cur hcur_l hcur_c rows cols j rank hrows hcols hjlt hinv nz
        have hset_ins : insert (⟨j.val, hjlt⟩ : Fin C) (stepSet group.val j.val) = stepSet group.val j1.val := by
          ext c; simp only [Finset.mem_insert, stepSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change c = ⟨j.val, hjlt⟩ ∨ _ ↔ _ ∨ (_ ∧ c.val < j.val + 1)
          constructor
          · rintro (rfl | h)
            · right; exact ⟨hmatch, Nat.lt_succ_self _⟩
            · rcases h with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h2, by omega⟩
          · rintro (h1 | ⟨h2, h3⟩)
            · exact Or.inr (Or.inl h1)
            · by_cases hcj : c.val = j.val
              · exact Or.inl (Fin.ext hcj)
              · exact Or.inr (Or.inr ⟨h2, by omega⟩)
        obtain ⟨cur1, rank1, nz1, hrest, hc1_l, hc1_c, hc1_inv⟩ :=
          ih j1 (by change j.val + 1 + rem = C; omega) cur_m hcm_l hcm_c rank_m (hset_ins ▸ hcm_inv) nz_m
        refine ⟨cur1, rank1, nz1, ?_, hc1_l, hc1_c, hc1_inv⟩
        have hbody : f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body rows cols classes group
            { start := j, «end» := cols } cur rank nz =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := cols }, cur_m, rank_m, nz_m)) := by
          unfold f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgc, bind_ok, bind_lift]
          have hbf : (cl_u != group) = false := by simp [heq_u]
          dsimp only [cl_u, cl_u8] at hbf
          rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hpiv_ok, prod_bind_ok]; rfl
        unfold f5w24_rank.eliminate_groups_flat_f5_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · have hne_u : cl_u ≠ group := fun h => hmatch (by have := congrArg UScalar.val h; omega)
        have hset_same : stepSet group.val j.val = stepSet group.val j1.val := by
          ext c; simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change _ ∨ (_ ∧ c.val < j.val) ↔ _ ∨ (_ ∧ c.val < j.val + 1)
          constructor
          · rintro (h1 | ⟨h2, h3⟩)
            · exact Or.inl h1
            · exact Or.inr ⟨h2, by omega⟩
          · rintro (h1 | ⟨h2, h3⟩)
            · exact Or.inl h1
            · by_cases hcj : c.val = j.val
              · exfalso; apply hmatch
                have : cl_u8 = classes.val[c.val]'(by omega) := by simp [cl_u8, hcj]
                rw [this]; exact h2
              · exact Or.inr ⟨h2, by omega⟩
        obtain ⟨cur1, rank1, nz1, hrest, hc1_l, hc1_c, hc1_inv⟩ :=
          ih j1 (by change j.val + 1 + rem = C; omega) cur hcur_l hcur_c rank (hset_same ▸ hinv) nz
        refine ⟨cur1, rank1, nz1, ?_, hc1_l, hc1_c, hc1_inv⟩
        have hbody : f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body rows cols classes group
            { start := j, «end» := cols } cur rank nz =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := cols }, cur, rank, nz)) := by
          unfold f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgc, bind_ok, bind_lift]
          have hbt : (cl_u != group) = true := by simpa [bne_iff_ne] using hne_u
          dsimp only [cl_u, cl_u8] at hbt
          rw [hbt]; simp only [↓reduceIte]; rfl
        unfold f5w24_rank.eliminate_groups_flat_f5_loop0_loop0; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
  have houter : ∀ (rem : ℕ) (group : Usize) (_ : group.val + rem = G_num)
      (cur : Slice Quintic) (hcur_l : cur.val.length = R * C)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (rank : Usize) (hinv : F5ElimInv R C A (flatMat R C cur.val hcur_l) (grpSet group.val) rank.val)
      (out : alloc.vec.Vec Usize) (hout_l : out.val.length = G_num)
      (hout_v : ∀ g : Fin G_num, g.val < group.val →
        (out.val[g.val]'(by omega)).val =
          Module.finrank F (Submodule.span F
            { v : Fin R → F | ∃ j : Fin C, (classes.val[j.val]'(by omega)).val ≤ g.val ∧ v = A.col j }))
      (nz : alloc.vec.Vec Usize),
      ∃ (out1 : alloc.vec.Vec Usize) (m_out : Slice Quintic),
        f5w24_rank.eliminate_groups_flat_f5_loop0 { start := group, «end» := num_groups }
          cur rows cols classes rank out nz = Result.ok (out1, m_out) ∧
        ∃ ho1_l : out1.val.length = G_num,
        ∀ g : Fin G_num,
          (out1.val[g.val]'(by rw [ho1_l]; exact g.isLt)).val =
            Module.finrank F (Submodule.span F
              { v : Fin R → F | ∃ j : Fin C, (classes.val[j.val]'(by omega)).val ≤ g.val ∧ v = A.col j }) := by
    intro rem; induction rem with
    | zero =>
      intro group hgrp cur _ _ _ _ out hout_l hout_v nz
      have hge : group = num_groups := UScalar.val_eq_imp _ _ (by omega)
      subst hge
      refine ⟨out, cur, ?_, hout_l, fun g => hout_v g (by omega)⟩
      unfold f5w24_rank.eliminate_groups_flat_f5_loop0; rw [loop]; dsimp only
      unfold f5w24_rank.eliminate_groups_flat_f5_loop0.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
    | succ rem ih =>
      intro group hgrp cur hcur_l hcur_c rank hinv out hout_l hout_v nz
      have hglt : group.val < G_num := by omega
      let grp1 : Usize := UScalar.ofNatCore (group.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' group num_groups (by omega) (by omega)
      have hstep0 : stepSet group.val (0#usize).val = grpSet group.val := by
        ext c; simp [stepSet, grpSet]
      obtain ⟨cur1, rank1, nz1, hin_ok, hc1_l, hc1_c, hc1_inv⟩ :=
        hinner group hglt C 0#usize (by simp) cur hcur_l hcur_c rank (hstep0.symm ▸ hinv) nz
      have hmut := vec_idx_mut' out group (by omega)
      let out_m := alloc.vec.Vec.set out group rank1
      have hout_ml : out_m.val.length = G_num := by simp [out_m, hout_l]
      have hdim_g : rank1.val = Module.finrank F (Submodule.span F
          { v : Fin R → F | ∃ j : Fin C, (classes.val[j.val]'(by omega)).val ≤ group.val ∧ v = A.col j }) := by
        have hf := (f5_elim_finrank_eq A (flatMat R C cur1.val hc1_l) (grpSet (group.val + 1)) rank1.val hc1_inv).symm
        refine hf.trans (congrArg (fun S => Module.finrank F ↥(Submodule.span F S)) ?_)
        ext v; simp [grpSet]
      obtain ⟨out1, m_out, hrest, ho1_l, ho1_v⟩ :=
        ih grp1 (by change group.val + 1 + rem = G_num; omega) cur1 hc1_l hc1_c rank1 hc1_inv out_m hout_ml
          (fun g hg => by
            simp only [out_m, alloc.vec.Vec.set_val_eq]
            by_cases hgg : g.val = group.val
            · simp only [hgg, List.getElem_set_self, hdim_g]
              rw [hgg]
            · rw [List.getElem_set_ne (Ne.symm hgg) _]; exact hout_v g (by change g.val < group.val + 1 at hg; omega))
          nz1
      refine ⟨out1, m_out, ?_, ho1_l, ho1_v⟩
      have hbody : f5w24_rank.eliminate_groups_flat_f5_loop0.body rows cols classes { start := group, «end» := num_groups }
          cur rank out nz = Result.ok (ControlFlow.cont ({ start := grp1, «end» := num_groups }, cur1, rank1, out_m, nz1)) := by
        unfold f5w24_rank.eliminate_groups_flat_f5_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hin_ok, bind_ok, hmut]
        simp only [bind_ok]; rfl
      unfold f5w24_rank.eliminate_groups_flat_f5_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
  obtain ⟨out0, hout0_ok, hout0_v⟩ := vec_from_elem_ok' core.clone.CloneUsize (fun _ => rfl) 0#usize num_groups (by omega)
  have hinv0 : F5ElimInv R C A (flatMat R C m.val hm_len) (grpSet (0#usize).val) (0#usize).val := by
    have hempty : grpSet (0#usize).val = ∅ := by ext c; simp [grpSet]
    refine ⟨Nat.zero_le R, ⟨LinearEquiv.refl F _, fun _ => rfl⟩,
      ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩,
      fun _ _ j hj => by rw [hempty] at hj; exact absurd hj (Finset.notMem_empty j)⟩
  obtain ⟨out1, m_out, hloop_ok, ho1_l, ho1_v⟩ :=
    houter G_num 0#usize (by simp) m hm_len hm_c 0#usize hinv0 out0
      (by rw [hout0_v, List.length_replicate, hng]) (fun _ h => by simp at h)
      (alloc.vec.Vec.with_capacity Usize cols)
  refine ⟨out1, m_out, ?_, ho1_l, ho1_v⟩
  unfold f5w24_rank.eliminate_groups_flat_f5
  rw [hout0_ok, bind_ok, hloop_ok]

/-! ### 2. `push_indiv`, `push_batch_f`, `push_batch_g` refinements -/

theorem push_indiv_refines
    (m : Slice Quintic) (hm_len : m.val.length = 600 * 3072)
    (hm_c : ∀ idx (hidx : idx < m.val.length), CanonF (m.val[idx]'hidx))
    (row_idx : Usize) (hrow_le : row_idx.val + 3 ≤ 600)
    (hzero_rows : ∀ (r : Fin 600), row_idx.val ≤ r.val → r.val < row_idx.val + 3 →
      ∀ c : Fin 3072, flatMat 600 3072 m.val hm_len r c = 0)
    (buf : Array Quintic 1024#usize) (hbuf_c : ∀ j : Fin 1024, CanonF (buf.val[j.val]'(by rw [buf.property]; exact j.isLt))) :
    ∃ (m1 : Slice Quintic) (row_idx1 : Usize),
      f5w24_rank.ranks_joint_g.push_indiv m row_idx buf = Result.ok (m1, row_idx1) ∧
      row_idx1.val = row_idx.val + 3 ∧
      ∃ hm1_l : m1.val.length = 600 * 3072,
      (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
      ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 m1.val hm1_l r c =
          if _ : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 3 then
            if c.val / 1024 = r.val - row_idx.val then
              absF (buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide)))
            else 0
          else flatMat 600 3072 m.val hm_len r c := by
  have hcopy_step : ∀ (cur : Slice Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (r_u : Usize) (hr : r_u.val < 600) (block : ℕ) (hblk : block < 3)
      (s_u e_u : Usize) (hs_u : s_u.val = r_u.val * 3072 + 1024 * block) (he_u : e_u.val = s_u.val + 1024),
      ∃ (sub : Slice Quintic) (back : Slice Quintic → Slice Quintic),
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Quintic) cur { start := s_u, «end» := e_u } =
          Result.ok (sub, back) ∧
        core.slice.Slice.copy_from_slice Quintic.Insts.CoreMarkerCopy sub (Array.to_slice buf) = Result.ok (Array.to_slice buf) ∧
        ∃ hbl_ : (back (Array.to_slice buf)).val.length = 600 * 3072,
        (∀ idx (hidx : idx < (back (Array.to_slice buf)).val.length), CanonF ((back (Array.to_slice buf)).val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 (back (Array.to_slice buf)).val hbl_ r c =
            if r.val = r_u.val ∧ c.val / 1024 = block then
              absF (buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide)))
            else flatMat 600 3072 cur.val hcur_l r c := by
    intro cur hcur_l hcur_c r_u hr block hblk s_u e_u hs_u he_u
    obtain ⟨sub, back, hmut, hsub_v, hback_p⟩ := slice_index_mut_range_ok' cur s_u e_u (by omega) (by omega)
    have hbuflen : (Array.to_slice buf).val.length = 1024 := by rw [Array.val_to_slice, buf.property]; rfl
    have hsub_l : sub.val.length = (Array.to_slice buf).val.length := by
      rw [hsub_v, hbuflen, List.length_take, List.length_drop, hcur_l]; omega
    have hcp := slice_copy_from_slice_ok' Quintic.Insts.CoreMarkerCopy sub (Array.to_slice buf) hsub_l
    obtain ⟨hblen, hbat⟩ := hback_p (Array.to_slice buf) (by rw [hbuflen]; omega)
    refine ⟨sub, back, hmut, hcp, by omega, fun idx hidx => ?_, fun r c => ?_⟩
    · rw [hbat idx (by omega)]; split_ifs with h
      · simp only [Array.val_to_slice]; exact hbuf_c ⟨idx - s_u.val, by omega⟩
      · exact hcur_c idx (by omega)
    · unfold flatMat; rw [hbat (r.val * 3072 + c.val) (by omega)]
      have hiff : (s_u.val ≤ r.val * 3072 + c.val ∧ r.val * 3072 + c.val < e_u.val) ↔
          (r.val = r_u.val ∧ c.val / 1024 = block) := by
        rw [he_u, hs_u]; constructor <;> intro h <;> omega
      by_cases hc : r.val = r_u.val ∧ c.val / 1024 = block
      · rw [dite_eq_left (hiff.mpr hc), ite_eq_left hc]
        simp only [Array.val_to_slice]
        congr 2; omega
      · rw [dite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
  have hnc : f5w24_rank.ranks_joint_g.NCOLS = 3072#usize := by unfold f5w24_rank.ranks_joint_g.NCOLS; rfl
  let r0 := row_idx
  let r1 := Usize.wrapping_add row_idx 1#usize
  let r2 := Usize.wrapping_add r1 1#usize
  let r3 := Usize.wrapping_add r2 1#usize
  have hr1 : r1.val = row_idx.val + 1 := by dsimp only [r1]; rw [usize_add_ok' _ _ (by change row_idx.val + 1 ≤ _; omega)]; rfl
  have hr2 : r2.val = row_idx.val + 2 := by dsimp only [r2]; rw [usize_add_ok' _ _ (by change r1.val + 1 ≤ _; omega), hr1]; rfl
  have hr3 : r3.val = row_idx.val + 3 := by dsimp only [r3]; rw [usize_add_ok' _ _ (by change r2.val + 1 ≤ _; omega), hr2]; rfl
  let i0 := Usize.wrapping_mul r0 f5w24_rank.ranks_joint_g.NCOLS
  let i2 := Usize.wrapping_add i0 1024#usize
  have hi0 : i0.val = row_idx.val * 3072 := by dsimp only [i0, r0]; rw [hnc, usize_mul_ok' _ _ (by rw [h3072u_val]; omega), h3072u_val]
  have hi2 : i2.val = i0.val + 1024 := by dsimp only [i2]; rw [usize_add_ok' _ _ (by rw [hi0, h1024u_val]; omega), h1024u_val]
  obtain ⟨s0, b0, hm0, hcp0, hl0, hc0, hv0⟩ := hcopy_step m hm_len hm_c r0 (by change row_idx.val < 600; omega) 0 (by decide) i0 i2 (by rw [hi0]; change row_idx.val * 3072 = row_idx.val * 3072 + 0; omega) hi2
  let m1 := b0 (Array.to_slice buf)
  let i3 := Usize.wrapping_mul r1 f5w24_rank.ranks_joint_g.NCOLS
  let i4 := Usize.wrapping_add i3 1024#usize
  let i6 := Usize.wrapping_add i3 2048#usize
  have hi3 : i3.val = r1.val * 3072 := by dsimp only [i3]; rw [hnc, usize_mul_ok' _ _ (by rw [h3072u_val]; omega), h3072u_val]
  have hi4 : i4.val = r1.val * 3072 + 1024 := by dsimp only [i4]; rw [usize_add_ok' _ _ (by rw [hi3, h1024u_val]; omega), hi3, h1024u_val]
  have hi6 : i6.val = i4.val + 1024 := by dsimp only [i6]; rw [usize_add_ok' _ _ (by rw [hi3, h2048u_val]; omega), hi3, hi4, h2048u_val]
  obtain ⟨s3, b1, hm1, hcp1, hl1, hc1, hv1⟩ := hcopy_step m1 hl0 hc0 r1 (by omega) 1 (by decide) i4 i6 (by omega) hi6
  let m2 := b1 (Array.to_slice buf)
  let i7 := Usize.wrapping_mul r2 f5w24_rank.ranks_joint_g.NCOLS
  let i8 := Usize.wrapping_add i7 2048#usize
  let i10 := Usize.wrapping_add i7 3072#usize
  have hi7 : i7.val = r2.val * 3072 := by dsimp only [i7]; rw [hnc, usize_mul_ok' _ _ (by rw [h3072u_val]; omega), h3072u_val]
  have hi8 : i8.val = r2.val * 3072 + 2048 := by dsimp only [i8]; rw [usize_add_ok' _ _ (by rw [hi7, h2048u_val]; omega), hi7, h2048u_val]
  have hi10 : i10.val = i8.val + 1024 := by dsimp only [i10]; rw [usize_add_ok' _ _ (by rw [hi7, h3072u_val]; omega), hi7, hi8, h3072u_val]
  obtain ⟨s6, b2, hm2, hcp2, hl2, hc2, hv2⟩ := hcopy_step m2 hl1 hc1 r2 (by omega) 2 (by decide) i8 i10 (by omega) hi10
  let m3 := b2 (Array.to_slice buf)
  refine ⟨m3, r3, ?_, hr3, hl2, hc2, fun r c => ?_⟩
  · unfold f5w24_rank.ranks_joint_g.push_indiv
    rw [bind_lift, bind_lift, bind_lift]
    dsimp only [i0, i2, r0] at hm0; rw [hm0, prod_bind_ok, bind_lift, hcp0, bind_ok, bind_lift]
    dsimp only [m1, i3, i4, i6, r1] at hm1; rw [bind_lift, bind_lift, bind_lift, bind_lift, hm1, prod_bind_ok, bind_lift, hcp1, bind_ok, bind_lift]
    dsimp only [m2, i7, i8, i10, r2] at hm2; rw [bind_lift, bind_lift, bind_lift, bind_lift, hm2, prod_bind_ok, bind_lift, hcp2, bind_ok, bind_lift]
  · rw [hv2 r c]; by_cases hr2c : r.val = row_idx.val + 2
    · rw [dite_eq_left ⟨by omega, by omega⟩, show r.val - row_idx.val = 2 by omega]
      by_cases hb : c.val / 1024 = 2
      · rw [ite_eq_left ⟨by omega, hb⟩, ite_eq_left hb]
      · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb, hv1 r c, ite_eq_right (fun h => by omega),
            hv0 r c, ite_eq_right (fun h => by have := h.1; change r.val = row_idx.val at this; omega), hzero_rows r (by omega) (by omega) c]
    · rw [ite_eq_right (fun h => hr2c (by omega)), hv1 r c]
      by_cases hr1c : r.val = row_idx.val + 1
      · rw [dite_eq_left ⟨by omega, by omega⟩, show r.val - row_idx.val = 1 by omega]
        by_cases hb : c.val / 1024 = 1
        · rw [ite_eq_left ⟨by omega, hb⟩, ite_eq_left hb]
        · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb, hv0 r c, ite_eq_right (fun h => by have := h.1; change r.val = row_idx.val at this; omega),
              hzero_rows r (by omega) (by omega) c]
      · rw [ite_eq_right (fun h => hr1c (by omega)), hv0 r c]
        by_cases hr0c : r.val = row_idx.val
        · rw [dite_eq_left ⟨by omega, by omega⟩, show r.val - row_idx.val = 0 by omega]
          by_cases hb : c.val / 1024 = 0
          · rw [ite_eq_left ⟨by omega, hb⟩, ite_eq_left hb]
          · rw [ite_eq_right (fun h => hb h.2), ite_eq_right hb, hzero_rows r (by omega) (by omega) c]
        · rw [ite_eq_right (fun h => hr0c h.1), dite_eq_right (by omega)]

theorem batch_idx_eq (row_idx r c j dr dc : ℕ) (hc : c < 3072) (hj : j < 1024)
    (hdc : dc < 3) :
    (r * 3072 + c = (row_idx + dr) * 3072 + 1024 * dc + j) ↔
      (r = row_idx + dr ∧ c / 1024 = dc ∧ c % 1024 = j) := by
  omega

theorem push_batch_f_refines
    (m : Slice Quintic) (hm_len : m.val.length = 600 * 3072)
    (hm_c : ∀ idx (hidx : idx < m.val.length), CanonF (m.val[idx]'hidx))
    (row_idx : Usize) (hrow_le : row_idx.val + 2 ≤ 600)
    (hzero_rows : ∀ (r : Fin 600), row_idx.val ≤ r.val → r.val < row_idx.val + 2 →
      ∀ c : Fin 3072, flatMat 600 3072 m.val hm_len r c = 0)
    (buf : Array Quintic 1024#usize) (hbuf_c : ∀ j : Fin 1024, CanonF (buf.val[j.val]'(by rw [buf.property]; exact j.isLt)))
    (g_ext : Array Decic 3#usize) (hg_c : ∀ k : Fin 3, CanonG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt))) :
    ∃ (m1 : Slice Quintic) (row_idx1 : Usize),
      f5w24_rank.ranks_joint_g.push_batch_f m row_idx buf g_ext = Result.ok (m1, row_idx1) ∧
      row_idx1.val = row_idx.val + 2 ∧
      ∃ hm1_l : m1.val.length = 600 * 3072,
      (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
      ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 m1.val hm1_l r c =
          if _ : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 then
            let col : Fin 3 := ⟨c.val / 1024, by omega⟩
            let j : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
            coord field_tower.1.ne_zero
              (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                algebraMap F G (absF (buf.val[j.val]'(by rw [buf.property]; exact j.isLt))))
              (r.val - row_idx.val)
          else flatMat 600 3072 m.val hm_len r c := by
  have hnc : f5w24_rank.ranks_joint_g.NCOLS = 3072#usize := by unfold f5w24_rank.ranks_joint_g.NCOLS; rfl
  let base_lo := Usize.wrapping_mul row_idx f5w24_rank.ranks_joint_g.NCOLS
  let r1 := Usize.wrapping_add row_idx 1#usize
  let base_hi := Usize.wrapping_mul r1 f5w24_rank.ranks_joint_g.NCOLS
  let r2 := Usize.wrapping_add row_idx 2#usize
  have hblo : base_lo.val = row_idx.val * 3072 := by dsimp only [base_lo]; rw [hnc, usize_mul_ok' _ _ (by rw [h3072u_val]; omega), h3072u_val]
  have hr1 : r1.val = row_idx.val + 1 := by dsimp only [r1]; rw [usize_add_ok' _ _ (by change row_idx.val + 1 ≤ _; omega)]; rfl
  have hbhi : base_hi.val = (row_idx.val + 1) * 3072 := by dsimp only [base_hi]; rw [hnc, usize_mul_ok' _ _ (by rw [h3072u_val, hr1]; omega), h3072u_val, hr1]
  have hr2 : r2.val = row_idx.val + 2 := by dsimp only [r2]; rw [usize_add_ok' _ _ (by change row_idx.val + 2 ≤ _; omega)]; rfl
  have hloop : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024)
      (cur : Slice Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c =
          if h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val then
            let col : Fin 3 := ⟨c.val / 1024, by omega⟩
            let jf : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
            coord field_tower.1.ne_zero
              (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                algebraMap F G (absF (buf.val[jf.val]'(by rw [buf.property]; exact jf.isLt))))
              (r.val - row_idx.val)
          else flatMat 600 3072 m.val hm_len r c),
      ∃ m1 : Slice Quintic,
        f5w24_rank.ranks_joint_g.push_batch_f_loop { start := j, «end» := 1024#usize } cur buf g_ext base_lo base_hi = Result.ok m1 ∧
        ∃ hm1_l : m1.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m1.val hm1_l r c =
            if _ : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 then
              let col : Fin 3 := ⟨c.val / 1024, by omega⟩
              let jf : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
              coord field_tower.1.ne_zero
                (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                  algebraMap F G (absF (buf.val[jf.val]'(by rw [buf.property]; exact jf.isLt))))
                (r.val - row_idx.val)
            else flatMat 600 3072 m.val hm_len r c := by
    intro rem; induction rem with
    | zero =>
      intro j hj cur hcur_l hcur_c hcur_v
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje
      refine ⟨cur, ?_, hcur_l, hcur_c, fun r c => ?_⟩
      · unfold f5w24_rank.ranks_joint_g.push_batch_f_loop; rw [loop]; dsimp only
        unfold f5w24_rank.ranks_joint_g.push_batch_f_loop.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      · rw [hcur_v r c]; have hm_lt : c.val % 1024 < (1024#usize).val := Nat.mod_lt _ (by decide)
        by_cases hr : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2
        · rw [dite_eq_left ⟨hr.1, hr.2, hm_lt⟩, dite_eq_left hr]
        · rw [dite_eq_right (fun h => hr ⟨h.1, h.2.1⟩), dite_eq_right hr]
    | succ rem ih =>
      intro j hj cur hcur_l hcur_c hcur_v
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      have hgx := arr_idx' buf j (by rw [buf.property]; exact hjlt)
      let x := buf.val[j.val]'(by rw [buf.property]; exact hjlt)
      have cx : CanonF x := hbuf_c ⟨j.val, hjlt⟩
      have hne_x := quintic_ne_refines x Quintic.ZERO cx quintic_zero_canon
      rw [quintic_zero_abs] at hne_x
      by_cases hx0 : absF x = 0
      · obtain ⟨m1, hrest, hm1_l, hm1_c, hm1_v⟩ :=
          ih j1 (by change j.val + 1 + rem = 1024; omega) cur hcur_l hcur_c (fun r c => by
            rw [hcur_v r c]
            by_cases hhit : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 = j.val
            · rw [dite_eq_right (by omega), dite_eq_left ⟨hhit.1, hhit.2.1, by change c.val % 1024 < j.val + 1; omega⟩]
              rw [hzero_rows r hhit.1 hhit.2.1 c]
              have hbv0 : absF (buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide))) = 0 := by
                have : buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide)) = x := by simp [x, hhit.2.2]
                rw [this, hx0]
              dsimp only; rw [hbv0, map_zero, mul_zero, coord_zero]
            · have hiff : (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val) ↔
                  (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j1.val) := by
                change _ ↔ (_ ∧ _ ∧ c.val % 1024 < j.val + 1); omega
              by_cases h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val
              · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
              · rw [dite_eq_right h, dite_eq_right (fun h' => h (hiff.mpr h'))])
        refine ⟨m1, ?_, hm1_l, hm1_c, hm1_v⟩
        have hbody : f5w24_rank.ranks_joint_g.push_batch_f_loop.body buf g_ext base_lo base_hi { start := j, «end» := 1024#usize } cur =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, cur)) := by
          unfold f5w24_rank.ranks_joint_g.push_batch_f_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgx, bind_ok]; dsimp only [x] at hne_x
          rw [hne_x, bind_ok]; simp only [x, hx0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hje : ∀ (pf), UScalar.ofNatCore (j.val + 1) pf = j1 := fun _ => UScalar.val_eq_imp _ _ rfl
          simp only [hje]
        unfold f5w24_rank.ranks_joint_g.push_batch_f_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · have hg0 := arr_idx' g_ext 0#usize (by rw [g_ext.property]; decide)
        have hg1 := arr_idx' g_ext 1#usize (by rw [g_ext.property]; decide)
        have hg2 := arr_idx' g_ext 2#usize (by rw [g_ext.property]; decide)
        obtain ⟨c0, hc0_ok, cc0, ac0⟩ := g_mul_f _ x (hg_c 0) cx
        obtain ⟨c1, hc1_ok, cc1, ac1⟩ := g_mul_f _ x (hg_c 1) cx
        obtain ⟨c2, hc2_ok, cc2, ac2⟩ := g_mul_f _ x (hg_c 2) cx
        let p0 := Usize.wrapping_add base_lo j
        let p1 := Usize.wrapping_add (Usize.wrapping_add base_lo 1024#usize) j
        let p2 := Usize.wrapping_add (Usize.wrapping_add base_lo 2048#usize) j
        let p3 := Usize.wrapping_add base_hi j
        let p4 := Usize.wrapping_add (Usize.wrapping_add base_hi 1024#usize) j
        let p5 := Usize.wrapping_add (Usize.wrapping_add base_hi 2048#usize) j
        have hbl1 : (Usize.wrapping_add base_lo 1024#usize).val = row_idx.val * 3072 + 1024 := by
          rw [usize_add_ok' _ _ (by rw [hblo, h1024u_val]; omega), hblo, h1024u_val]
        have hbl2 : (Usize.wrapping_add base_lo 2048#usize).val = row_idx.val * 3072 + 2048 := by
          rw [usize_add_ok' _ _ (by rw [hblo, h2048u_val]; omega), hblo, h2048u_val]
        have hbh1 : (Usize.wrapping_add base_hi 1024#usize).val = (row_idx.val + 1) * 3072 + 1024 := by
          rw [usize_add_ok' _ _ (by rw [hbhi, h1024u_val]; omega), hbhi, h1024u_val]
        have hbh2 : (Usize.wrapping_add base_hi 2048#usize).val = (row_idx.val + 1) * 3072 + 2048 := by
          rw [usize_add_ok' _ _ (by rw [hbhi, h2048u_val]; omega), hbhi, h2048u_val]
        have hp0 : p0.val = row_idx.val * 3072 + j.val := by rw [usize_add_ok' _ _ (by rw [hblo]; omega), hblo]
        have hp1 : p1.val = row_idx.val * 3072 + 1024 + j.val := by rw [usize_add_ok' _ _ (by rw [hbl1]; omega), hbl1]
        have hp2 : p2.val = row_idx.val * 3072 + 2048 + j.val := by rw [usize_add_ok' _ _ (by rw [hbl2]; omega), hbl2]
        have hp3 : p3.val = (row_idx.val + 1) * 3072 + j.val := by rw [usize_add_ok' _ _ (by rw [hbhi]; omega), hbhi]
        have hp4 : p4.val = (row_idx.val + 1) * 3072 + 1024 + j.val := by rw [usize_add_ok' _ _ (by rw [hbh1]; omega), hbh1]
        have hp5 : p5.val = (row_idx.val + 1) * 3072 + 2048 + j.val := by rw [usize_add_ok' _ _ (by rw [hbh2]; omega), hbh2]
        obtain ⟨s1, hu1, hs1⟩ := sl_upd' cur p0 c0.lo (by omega)
        obtain ⟨s2, hu2, hs2⟩ := sl_upd' s1 p1 c1.lo (by rw [hs1, List.length_set]; omega)
        obtain ⟨s3, hu3, hs3⟩ := sl_upd' s2 p2 c2.lo (by rw [hs2, List.length_set, hs1, List.length_set]; omega)
        obtain ⟨s4, hu4, hs4⟩ := sl_upd' s3 p3 c0.hi (by rw [hs3, List.length_set, hs2, List.length_set, hs1, List.length_set]; omega)
        obtain ⟨s5, hu5, hs5⟩ := sl_upd' s4 p4 c1.hi (by rw [hs4, List.length_set, hs3, List.length_set, hs2, List.length_set, hs1, List.length_set]; omega)
        obtain ⟨s6, hu6, hs6⟩ := sl_upd' s5 p5 c2.hi (by rw [hs5, List.length_set, hs4, List.length_set, hs3, List.length_set, hs2, List.length_set, hs1, List.length_set]; omega)
        have hs6_l : s6.val.length = 600 * 3072 := by
          rw [hs6, List.length_set, hs5, List.length_set, hs4, List.length_set, hs3, List.length_set, hs2, List.length_set, hs1, List.length_set, hcur_l]
        have hs6_at : ∀ idx (hidx : idx < 600 * 3072),
            s6.val[idx]'(by omega) =
              if idx = p5.val then c2.hi else if idx = p4.val then c1.hi else if idx = p3.val then c0.hi
              else if idx = p2.val then c2.lo else if idx = p1.val then c1.lo else if idx = p0.val then c0.lo
              else cur.val[idx]'(by omega) := fun idx hidx => by
          by_cases h5 : idx = p5.val; · subst h5; simp [hs6]
          · rw [ite_eq_right h5, show s6.val[idx]'(by omega) = s5.val[idx]'(by simp [hs5, hs4, hs3, hs2, hs1, hcur_l]; exact hidx) from by simp only [hs6]; exact List.getElem_set_ne (Ne.symm h5) _]
            by_cases h4 : idx = p4.val; · subst h4; simp [hs5]
            · rw [ite_eq_right h4, show s5.val[idx]'(by simp [hs5, hs4, hs3, hs2, hs1, hcur_l]; exact hidx) = s4.val[idx]'(by simp [hs4, hs3, hs2, hs1, hcur_l]; exact hidx) from by simp only [hs5]; exact List.getElem_set_ne (Ne.symm h4) _]
              by_cases h3 : idx = p3.val; · subst h3; simp [hs4]
              · rw [ite_eq_right h3, show s4.val[idx]'(by simp [hs4, hs3, hs2, hs1, hcur_l]; exact hidx) = s3.val[idx]'(by simp [hs3, hs2, hs1, hcur_l]; exact hidx) from by simp only [hs4]; exact List.getElem_set_ne (Ne.symm h3) _]
                by_cases h2 : idx = p2.val; · subst h2; simp [hs3]
                · rw [ite_eq_right h2, show s3.val[idx]'(by simp [hs3, hs2, hs1, hcur_l]; exact hidx) = s2.val[idx]'(by simp [hs2, hs1, hcur_l]; exact hidx) from by simp only [hs3]; exact List.getElem_set_ne (Ne.symm h2) _]
                  by_cases h1 : idx = p1.val; · subst h1; simp [hs2]
                  · rw [ite_eq_right h1, show s2.val[idx]'(by simp [hs2, hs1, hcur_l]; exact hidx) = s1.val[idx]'(by simp [hs1, hcur_l]; exact hidx) from by simp only [hs2]; exact List.getElem_set_ne (Ne.symm h1) _]
                    by_cases h0 : idx = p0.val; · subst h0; simp [hs1]
                    · rw [ite_eq_right h0]; simp only [hs1]; exact List.getElem_set_ne (Ne.symm h0) _
        have hs6_c : ∀ idx (hidx : idx < s6.val.length), CanonF (s6.val[idx]'hidx) := fun idx hidx => by
          rw [hs6_at idx (by omega)]; split_ifs <;> [exact cc2.2; exact cc1.2; exact cc0.2; exact cc2.1; exact cc1.1; exact cc0.1; exact hcur_c idx (by omega)]
        have hs6_v : ∀ (r : Fin 600) (c : Fin 3072),
            flatMat 600 3072 s6.val hs6_l r c =
              if h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j1.val then
                let col : Fin 3 := ⟨c.val / 1024, by omega⟩
                let jf : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
                coord field_tower.1.ne_zero
                  (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                    algebraMap F G (absF (buf.val[jf.val]'(by rw [buf.property]; exact jf.isLt))))
                  (r.val - row_idx.val)
              else flatMat 600 3072 m.val hm_len r c := fun r c => by
          unfold flatMat
          rw [hs6_at (r.val * 3072 + c.val) (by omega)]
          by_cases hhit : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 = j.val
          · rw [dite_eq_left ⟨hhit.1, hhit.2.1, by change c.val % 1024 < j.val + 1; omega⟩]
            have hcol_cases : c.val / 1024 = 0 ∨ c.val / 1024 = 1 ∨ c.val / 1024 = 2 := by omega
            have hr_cases : r.val = row_idx.val ∨ r.val = row_idx.val + 1 := by omega
            have hbx : buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide)) = x := by simp [x, hhit.2.2]
            have he0 : (r.val * 3072 + c.val = p0.val) ↔ (r.val = row_idx.val ∧ c.val / 1024 = 0 ∧ c.val % 1024 = j.val) := by
              simpa [hp0] using batch_idx_eq row_idx.val r.val c.val j.val 0 0 c.isLt hjlt (by decide)
            have he1 : (r.val * 3072 + c.val = p1.val) ↔ (r.val = row_idx.val ∧ c.val / 1024 = 1 ∧ c.val % 1024 = j.val) := by
              simpa [hp1] using batch_idx_eq row_idx.val r.val c.val j.val 0 1 c.isLt hjlt (by decide)
            have he2 : (r.val * 3072 + c.val = p2.val) ↔ (r.val = row_idx.val ∧ c.val / 1024 = 2 ∧ c.val % 1024 = j.val) := by
              simpa [hp2] using batch_idx_eq row_idx.val r.val c.val j.val 0 2 c.isLt hjlt (by decide)
            have he3 : (r.val * 3072 + c.val = p3.val) ↔ (r.val = row_idx.val + 1 ∧ c.val / 1024 = 0 ∧ c.val % 1024 = j.val) := by
              simpa [hp3] using batch_idx_eq row_idx.val r.val c.val j.val 1 0 c.isLt hjlt (by decide)
            have he4 : (r.val * 3072 + c.val = p4.val) ↔ (r.val = row_idx.val + 1 ∧ c.val / 1024 = 1 ∧ c.val % 1024 = j.val) := by
              simpa [hp4] using batch_idx_eq row_idx.val r.val c.val j.val 1 1 c.isLt hjlt (by decide)
            have he5 : (r.val * 3072 + c.val = p5.val) ↔ (r.val = row_idx.val + 1 ∧ c.val / 1024 = 2 ∧ c.val % 1024 = j.val) := by
              simpa [hp5] using batch_idx_eq row_idx.val r.val c.val j.val 1 2 c.isLt hjlt (by decide)
            simp only [he0, he1, he2, he3, he4, he5, hhit.2.2, and_true]
            rcases hr_cases with hr0 | hr1' <;> rcases hcol_cases with hc0' | hc1' | hc2'
            · simp [hr0, hc0', ← (coord_absG_eq c0).1, ac0, x]
            · simp [hr0, hc1', ← (coord_absG_eq c1).1, ac1, x]
            · simp [hr0, hc2', ← (coord_absG_eq c2).1, ac2, x]
            · simp [hr1', hc0', ← (coord_absG_eq c0).2, ac0, x]
            · simp [hr1', hc1', ← (coord_absG_eq c1).2, ac1, x]
            · simp [hr1', hc2', ← (coord_absG_eq c2).2, ac2, x]
          · have hne0 : r.val * 3072 + c.val ≠ p0.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 0 0 c.isLt hjlt (by decide)).mp (by simpa [hp0] using h); omega)
            have hne1 : r.val * 3072 + c.val ≠ p1.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 0 1 c.isLt hjlt (by decide)).mp (by simpa [hp1] using h); omega)
            have hne2 : r.val * 3072 + c.val ≠ p2.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 0 2 c.isLt hjlt (by decide)).mp (by simpa [hp2] using h); omega)
            have hne3 : r.val * 3072 + c.val ≠ p3.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 1 0 c.isLt hjlt (by decide)).mp (by simpa [hp3] using h); omega)
            have hne4 : r.val * 3072 + c.val ≠ p4.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 1 1 c.isLt hjlt (by decide)).mp (by simpa [hp4] using h); omega)
            have hne5 : r.val * 3072 + c.val ≠ p5.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 1 2 c.isLt hjlt (by decide)).mp (by simpa [hp5] using h); omega)
            simp only [hne0, hne1, hne2, hne3, hne4, hne5, ↓reduceIte]
            change flatMat 600 3072 cur.val hcur_l r c = _
            rw [hcur_v r c]
            have hiff : (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val) ↔
                (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j1.val) := by
              change _ ↔ (_ ∧ _ ∧ c.val % 1024 < j.val + 1); omega
            by_cases h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val
            · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
            · rw [dite_eq_right h, dite_eq_right (fun h' => h (hiff.mpr h'))]; rfl
        obtain ⟨m1, hrest, hm1_l, hm1_c, hm1_v⟩ :=
          ih j1 (by change j.val + 1 + rem = 1024; omega) s6 hs6_l hs6_c hs6_v
        refine ⟨m1, ?_, hm1_l, hm1_c, hm1_v⟩
        have hbody : f5w24_rank.ranks_joint_g.push_batch_f_loop.body buf g_ext base_lo base_hi { start := j, «end» := 1024#usize } cur =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, s6)) := by
          unfold f5w24_rank.ranks_joint_g.push_batch_f_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgx, bind_ok]; dsimp only [x] at hne_x hc0_ok hc1_ok hc2_ok
          rw [hne_x, bind_ok, decide_eq_true hx0, ite_eq_left rfl,
              hg0, bind_ok]
          have hc0' : (g_ext.val[(0#usize).val]'(by rw [g_ext.property]; decide)).mul_f (buf.val[j.val]'(by rw [buf.property]; exact hjlt)) = Result.ok c0 := hc0_ok
          have hc1' : (g_ext.val[(1#usize).val]'(by rw [g_ext.property]; decide)).mul_f (buf.val[j.val]'(by rw [buf.property]; exact hjlt)) = Result.ok c1 := hc1_ok
          have hc2' : (g_ext.val[(2#usize).val]'(by rw [g_ext.property]; decide)).mul_f (buf.val[j.val]'(by rw [buf.property]; exact hjlt)) = Result.ok c2 := hc2_ok
          rw [hc0', bind_ok, hg1, bind_ok, hc1', bind_ok, hg2, bind_ok, hc2', bind_ok]
          rw [bind_lift]; dsimp only [p0, p1, p2, p3, p4, p5] at hu1 hu2 hu3 hu4 hu5 hu6
          rw [hu1, bind_ok, bind_lift, bind_lift, hu2, bind_ok, bind_lift, bind_lift, hu3, bind_ok,
              bind_lift, hu4, bind_ok, bind_lift, bind_lift, hu5, bind_ok, bind_lift, bind_lift, hu6, bind_ok]
        unfold f5w24_rank.ranks_joint_g.push_batch_f_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
  obtain ⟨m1, hm1_ok, hm1_l, hm1_c, hm1_v⟩ :=
    hloop 1024 0#usize (by decide) m hm_len hm_c (fun r c => by rw [dite_eq_right (by simp)])
  refine ⟨m1, r2, ?_, hr2, hm1_l, hm1_c, hm1_v⟩
  unfold f5w24_rank.ranks_joint_g.push_batch_f
  rw [bind_lift, bind_lift, bind_lift]
  dsimp only [base_lo, base_hi, r1] at hm1_ok
  rw [hm1_ok, bind_ok, bind_lift]

theorem push_batch_g_refines
    (m : Slice Quintic) (hm_len : m.val.length = 600 * 3072)
    (hm_c : ∀ idx (hidx : idx < m.val.length), CanonF (m.val[idx]'hidx))
    (row_idx : Usize) (hrow_le : row_idx.val + 2 ≤ 600)
    (hzero_rows : ∀ (r : Fin 600), row_idx.val ≤ r.val → r.val < row_idx.val + 2 →
      ∀ c : Fin 3072, flatMat 600 3072 m.val hm_len r c = 0)
    (buf : Array Decic 1024#usize) (hbuf_c : ∀ j : Fin 1024, CanonG (buf.val[j.val]'(by rw [buf.property]; exact j.isLt)))
    (g_ext : Array Decic 3#usize) (hg_c : ∀ k : Fin 3, CanonG (g_ext.val[k.val]'(by rw [g_ext.property]; exact k.isLt))) :
    ∃ (m1 : Slice Quintic) (row_idx1 : Usize),
      f5w24_rank.ranks_joint_g.push_batch_g m row_idx buf g_ext = Result.ok (m1, row_idx1) ∧
      row_idx1.val = row_idx.val + 2 ∧
      ∃ hm1_l : m1.val.length = 600 * 3072,
      (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
      ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 m1.val hm1_l r c =
          if _ : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 then
            let col : Fin 3 := ⟨c.val / 1024, by omega⟩
            let j : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
            coord field_tower.1.ne_zero
              (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                absG (buf.val[j.val]'(by rw [buf.property]; exact j.isLt)))
              (r.val - row_idx.val)
          else flatMat 600 3072 m.val hm_len r c := by
  have hnc : f5w24_rank.ranks_joint_g.NCOLS = 3072#usize := by unfold f5w24_rank.ranks_joint_g.NCOLS; rfl
  let base_lo := Usize.wrapping_mul row_idx f5w24_rank.ranks_joint_g.NCOLS
  let r1 := Usize.wrapping_add row_idx 1#usize
  let base_hi := Usize.wrapping_mul r1 f5w24_rank.ranks_joint_g.NCOLS
  let r2 := Usize.wrapping_add row_idx 2#usize
  have hblo : base_lo.val = row_idx.val * 3072 := by dsimp only [base_lo]; rw [hnc, usize_mul_ok' _ _ (by rw [h3072u_val]; omega), h3072u_val]
  have hr1 : r1.val = row_idx.val + 1 := by dsimp only [r1]; rw [usize_add_ok' _ _ (by change row_idx.val + 1 ≤ _; omega)]; rfl
  have hbhi : base_hi.val = (row_idx.val + 1) * 3072 := by dsimp only [base_hi]; rw [hnc, usize_mul_ok' _ _ (by rw [h3072u_val, hr1]; omega), h3072u_val, hr1]
  have hr2 : r2.val = row_idx.val + 2 := by dsimp only [r2]; rw [usize_add_ok' _ _ (by change row_idx.val + 2 ≤ _; omega)]; rfl
  have hloop : ∀ (rem : ℕ) (j : Usize) (_ : j.val + rem = 1024)
      (cur : Slice Quintic) (hcur_l : cur.val.length = 600 * 3072)
      (hcur_c : ∀ idx (hidx : idx < cur.val.length), CanonF (cur.val[idx]'hidx))
      (hcur_v : ∀ (r : Fin 600) (c : Fin 3072),
        flatMat 600 3072 cur.val hcur_l r c =
          if h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val then
            let col : Fin 3 := ⟨c.val / 1024, by omega⟩
            let jf : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
            coord field_tower.1.ne_zero
              (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                absG (buf.val[jf.val]'(by rw [buf.property]; exact jf.isLt)))
              (r.val - row_idx.val)
          else flatMat 600 3072 m.val hm_len r c),
      ∃ m1 : Slice Quintic,
        f5w24_rank.ranks_joint_g.push_batch_g_loop { start := j, «end» := 1024#usize } cur buf g_ext base_lo base_hi = Result.ok m1 ∧
        ∃ hm1_l : m1.val.length = 600 * 3072,
        (∀ idx (hidx : idx < m1.val.length), CanonF (m1.val[idx]'hidx)) ∧
        ∀ (r : Fin 600) (c : Fin 3072),
          flatMat 600 3072 m1.val hm1_l r c =
            if _ : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 then
              let col : Fin 3 := ⟨c.val / 1024, by omega⟩
              let jf : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
              coord field_tower.1.ne_zero
                (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                  absG (buf.val[jf.val]'(by rw [buf.property]; exact jf.isLt)))
                (r.val - row_idx.val)
            else flatMat 600 3072 m.val hm_len r c := by
    intro rem; induction rem with
    | zero =>
      intro j hj cur hcur_l hcur_c hcur_v
      have hje : j = 1024#usize := UScalar.val_eq_imp _ _ (by change j.val = 1024; omega)
      subst hje
      refine ⟨cur, ?_, hcur_l, hcur_c, fun r c => ?_⟩
      · unfold f5w24_rank.ranks_joint_g.push_batch_g_loop; rw [loop]; dsimp only
        unfold f5w24_rank.ranks_joint_g.push_batch_g_loop.body; rw [usize_range_next_eq', prod_bind_ok, bind_ok]
      · rw [hcur_v r c]; have hm_lt : c.val % 1024 < (1024#usize).val := Nat.mod_lt _ (by decide)
        by_cases hr : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2
        · rw [dite_eq_left ⟨hr.1, hr.2, hm_lt⟩, dite_eq_left hr]
        · rw [dite_eq_right (fun h => hr ⟨h.1, h.2.1⟩), dite_eq_right hr]
    | succ rem ih =>
      intro j hj cur hcur_l hcur_c hcur_v
      have hjlt : j.val < 1024 := by omega
      let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
      have hnext := usize_range_next_lt' j 1024#usize (by change j.val < 1024; exact hjlt) (by decide)
      have hgx := arr_idx' buf j (by rw [buf.property]; exact hjlt)
      let x := buf.val[j.val]'(by rw [buf.property]; exact hjlt)
      have cx : CanonG x := hbuf_c ⟨j.val, hjlt⟩
      have hne_x := decic_ne_refines x Decic.ZERO cx g_zero_canon
      rw [g_zero_abs] at hne_x
      by_cases hx0 : absG x = 0
      · obtain ⟨m1, hrest, hm1_l, hm1_c, hm1_v⟩ :=
          ih j1 (by change j.val + 1 + rem = 1024; omega) cur hcur_l hcur_c (fun r c => by
            rw [hcur_v r c]
            by_cases hhit : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 = j.val
            · rw [dite_eq_right (by omega), dite_eq_left ⟨hhit.1, hhit.2.1, by change c.val % 1024 < j.val + 1; omega⟩]
              rw [hzero_rows r hhit.1 hhit.2.1 c]
              have hbv0 : absG (buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide))) = 0 := by
                have : buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide)) = x := by simp [x, hhit.2.2]
                rw [this, hx0]
              dsimp only; rw [hbv0, mul_zero, coord_zero]
            · have hiff : (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val) ↔
                  (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j1.val) := by
                change _ ↔ (_ ∧ _ ∧ c.val % 1024 < j.val + 1); omega
              by_cases h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val
              · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
              · rw [dite_eq_right h, dite_eq_right (fun h' => h (hiff.mpr h'))])
        refine ⟨m1, ?_, hm1_l, hm1_c, hm1_v⟩
        have hbody : f5w24_rank.ranks_joint_g.push_batch_g_loop.body buf g_ext base_lo base_hi { start := j, «end» := 1024#usize } cur =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, cur)) := by
          unfold f5w24_rank.ranks_joint_g.push_batch_g_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgx, bind_ok]; dsimp only [x] at hne_x
          rw [hne_x, bind_ok]; simp only [x, hx0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
        unfold f5w24_rank.ranks_joint_g.push_batch_g_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
      · have hg0 := arr_idx' g_ext 0#usize (by rw [g_ext.property]; decide)
        have hg1 := arr_idx' g_ext 1#usize (by rw [g_ext.property]; decide)
        have hg2 := arr_idx' g_ext 2#usize (by rw [g_ext.property]; decide)
        obtain ⟨c0, hc0_ok, cc0, ac0⟩ := g_mul x _ cx (hg_c 0)
        obtain ⟨c1, hc1_ok, cc1, ac1⟩ := g_mul x _ cx (hg_c 1)
        obtain ⟨c2, hc2_ok, cc2, ac2⟩ := g_mul x _ cx (hg_c 2)
        let p0 := Usize.wrapping_add base_lo j
        let p1 := Usize.wrapping_add (Usize.wrapping_add base_lo 1024#usize) j
        let p2 := Usize.wrapping_add (Usize.wrapping_add base_lo 2048#usize) j
        let p3 := Usize.wrapping_add base_hi j
        let p4 := Usize.wrapping_add (Usize.wrapping_add base_hi 1024#usize) j
        let p5 := Usize.wrapping_add (Usize.wrapping_add base_hi 2048#usize) j
        have hbl1 : (Usize.wrapping_add base_lo 1024#usize).val = row_idx.val * 3072 + 1024 := by
          rw [usize_add_ok' _ _ (by rw [hblo, h1024u_val]; omega), hblo, h1024u_val]
        have hbl2 : (Usize.wrapping_add base_lo 2048#usize).val = row_idx.val * 3072 + 2048 := by
          rw [usize_add_ok' _ _ (by rw [hblo, h2048u_val]; omega), hblo, h2048u_val]
        have hbh1 : (Usize.wrapping_add base_hi 1024#usize).val = (row_idx.val + 1) * 3072 + 1024 := by
          rw [usize_add_ok' _ _ (by rw [hbhi, h1024u_val]; omega), hbhi, h1024u_val]
        have hbh2 : (Usize.wrapping_add base_hi 2048#usize).val = (row_idx.val + 1) * 3072 + 2048 := by
          rw [usize_add_ok' _ _ (by rw [hbhi, h2048u_val]; omega), hbhi, h2048u_val]
        have hp0 : p0.val = row_idx.val * 3072 + j.val := by rw [usize_add_ok' _ _ (by rw [hblo]; omega), hblo]
        have hp1 : p1.val = row_idx.val * 3072 + 1024 + j.val := by rw [usize_add_ok' _ _ (by rw [hbl1]; omega), hbl1]
        have hp2 : p2.val = row_idx.val * 3072 + 2048 + j.val := by rw [usize_add_ok' _ _ (by rw [hbl2]; omega), hbl2]
        have hp3 : p3.val = (row_idx.val + 1) * 3072 + j.val := by rw [usize_add_ok' _ _ (by rw [hbhi]; omega), hbhi]
        have hp4 : p4.val = (row_idx.val + 1) * 3072 + 1024 + j.val := by rw [usize_add_ok' _ _ (by rw [hbh1]; omega), hbh1]
        have hp5 : p5.val = (row_idx.val + 1) * 3072 + 2048 + j.val := by rw [usize_add_ok' _ _ (by rw [hbh2]; omega), hbh2]
        obtain ⟨s1, hu1, hs1⟩ := sl_upd' cur p0 c0.lo (by omega)
        obtain ⟨s2, hu2, hs2⟩ := sl_upd' s1 p1 c1.lo (by rw [hs1, List.length_set]; omega)
        obtain ⟨s3, hu3, hs3⟩ := sl_upd' s2 p2 c2.lo (by rw [hs2, List.length_set, hs1, List.length_set]; omega)
        obtain ⟨s4, hu4, hs4⟩ := sl_upd' s3 p3 c0.hi (by rw [hs3, List.length_set, hs2, List.length_set, hs1, List.length_set]; omega)
        obtain ⟨s5, hu5, hs5⟩ := sl_upd' s4 p4 c1.hi (by rw [hs4, List.length_set, hs3, List.length_set, hs2, List.length_set, hs1, List.length_set]; omega)
        obtain ⟨s6, hu6, hs6⟩ := sl_upd' s5 p5 c2.hi (by rw [hs5, List.length_set, hs4, List.length_set, hs3, List.length_set, hs2, List.length_set, hs1, List.length_set]; omega)
        have hs6_l : s6.val.length = 600 * 3072 := by
          rw [hs6, List.length_set, hs5, List.length_set, hs4, List.length_set, hs3, List.length_set, hs2, List.length_set, hs1, List.length_set, hcur_l]
        have hs6_at : ∀ idx (hidx : idx < 600 * 3072),
            s6.val[idx]'(by omega) =
              if idx = p5.val then c2.hi else if idx = p4.val then c1.hi else if idx = p3.val then c0.hi
              else if idx = p2.val then c2.lo else if idx = p1.val then c1.lo else if idx = p0.val then c0.lo
              else cur.val[idx]'(by omega) := fun idx hidx => by
          by_cases h5 : idx = p5.val; · subst h5; simp [hs6]
          · rw [ite_eq_right h5, show s6.val[idx]'(by omega) = s5.val[idx]'(by simp [hs5, hs4, hs3, hs2, hs1, hcur_l]; exact hidx) from by simp only [hs6]; exact List.getElem_set_ne (Ne.symm h5) _]
            by_cases h4 : idx = p4.val; · subst h4; simp [hs5]
            · rw [ite_eq_right h4, show s5.val[idx]'(by simp [hs5, hs4, hs3, hs2, hs1, hcur_l]; exact hidx) = s4.val[idx]'(by simp [hs4, hs3, hs2, hs1, hcur_l]; exact hidx) from by simp only [hs5]; exact List.getElem_set_ne (Ne.symm h4) _]
              by_cases h3 : idx = p3.val; · subst h3; simp [hs4]
              · rw [ite_eq_right h3, show s4.val[idx]'(by simp [hs4, hs3, hs2, hs1, hcur_l]; exact hidx) = s3.val[idx]'(by simp [hs3, hs2, hs1, hcur_l]; exact hidx) from by simp only [hs4]; exact List.getElem_set_ne (Ne.symm h3) _]
                by_cases h2 : idx = p2.val; · subst h2; simp [hs3]
                · rw [ite_eq_right h2, show s3.val[idx]'(by simp [hs3, hs2, hs1, hcur_l]; exact hidx) = s2.val[idx]'(by simp [hs2, hs1, hcur_l]; exact hidx) from by simp only [hs3]; exact List.getElem_set_ne (Ne.symm h2) _]
                  by_cases h1 : idx = p1.val; · subst h1; simp [hs2]
                  · rw [ite_eq_right h1, show s2.val[idx]'(by simp [hs2, hs1, hcur_l]; exact hidx) = s1.val[idx]'(by simp [hs1, hcur_l]; exact hidx) from by simp only [hs2]; exact List.getElem_set_ne (Ne.symm h1) _]
                    by_cases h0 : idx = p0.val; · subst h0; simp [hs1]
                    · rw [ite_eq_right h0]; simp only [hs1]; exact List.getElem_set_ne (Ne.symm h0) _
        have hs6_c : ∀ idx (hidx : idx < s6.val.length), CanonF (s6.val[idx]'hidx) := fun idx hidx => by
          rw [hs6_at idx (by omega)]; split_ifs <;> [exact cc2.2; exact cc1.2; exact cc0.2; exact cc2.1; exact cc1.1; exact cc0.1; exact hcur_c idx (by omega)]
        have hs6_v : ∀ (r : Fin 600) (c : Fin 3072),
            flatMat 600 3072 s6.val hs6_l r c =
              if h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j1.val then
                let col : Fin 3 := ⟨c.val / 1024, by omega⟩
                let jf : Fin 1024 := ⟨c.val % 1024, Nat.mod_lt _ (by decide)⟩
                coord field_tower.1.ne_zero
                  (absG (g_ext.val[col.val]'(by rw [g_ext.property]; exact col.isLt)) *
                    absG (buf.val[jf.val]'(by rw [buf.property]; exact jf.isLt)))
                  (r.val - row_idx.val)
              else flatMat 600 3072 m.val hm_len r c := fun r c => by
          unfold flatMat
          rw [hs6_at (r.val * 3072 + c.val) (by omega)]
          by_cases hhit : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 = j.val
          · rw [dite_eq_left ⟨hhit.1, hhit.2.1, by change c.val % 1024 < j.val + 1; omega⟩]
            have hcol_cases : c.val / 1024 = 0 ∨ c.val / 1024 = 1 ∨ c.val / 1024 = 2 := by omega
            have hr_cases : r.val = row_idx.val ∨ r.val = row_idx.val + 1 := by omega
            have hbx : buf.val[c.val % 1024]'(by rw [buf.property]; exact Nat.mod_lt _ (by decide)) = x := by simp [x, hhit.2.2]
            have he0 : (r.val * 3072 + c.val = p0.val) ↔ (r.val = row_idx.val ∧ c.val / 1024 = 0 ∧ c.val % 1024 = j.val) := by
              simpa [hp0] using batch_idx_eq row_idx.val r.val c.val j.val 0 0 c.isLt hjlt (by decide)
            have he1 : (r.val * 3072 + c.val = p1.val) ↔ (r.val = row_idx.val ∧ c.val / 1024 = 1 ∧ c.val % 1024 = j.val) := by
              simpa [hp1] using batch_idx_eq row_idx.val r.val c.val j.val 0 1 c.isLt hjlt (by decide)
            have he2 : (r.val * 3072 + c.val = p2.val) ↔ (r.val = row_idx.val ∧ c.val / 1024 = 2 ∧ c.val % 1024 = j.val) := by
              simpa [hp2] using batch_idx_eq row_idx.val r.val c.val j.val 0 2 c.isLt hjlt (by decide)
            have he3 : (r.val * 3072 + c.val = p3.val) ↔ (r.val = row_idx.val + 1 ∧ c.val / 1024 = 0 ∧ c.val % 1024 = j.val) := by
              simpa [hp3] using batch_idx_eq row_idx.val r.val c.val j.val 1 0 c.isLt hjlt (by decide)
            have he4 : (r.val * 3072 + c.val = p4.val) ↔ (r.val = row_idx.val + 1 ∧ c.val / 1024 = 1 ∧ c.val % 1024 = j.val) := by
              simpa [hp4] using batch_idx_eq row_idx.val r.val c.val j.val 1 1 c.isLt hjlt (by decide)
            have he5 : (r.val * 3072 + c.val = p5.val) ↔ (r.val = row_idx.val + 1 ∧ c.val / 1024 = 2 ∧ c.val % 1024 = j.val) := by
              simpa [hp5] using batch_idx_eq row_idx.val r.val c.val j.val 1 2 c.isLt hjlt (by decide)
            simp only [he0, he1, he2, he3, he4, he5, hhit.2.2, and_true]
            rcases hr_cases with hr0 | hr1' <;> rcases hcol_cases with hc0' | hc1' | hc2'
            · simp [hr0, hc0', ← (coord_absG_eq c0).1, ac0]; rw [mul_comm]
            · simp [hr0, hc1', ← (coord_absG_eq c1).1, ac1]; rw [mul_comm]
            · simp [hr0, hc2', ← (coord_absG_eq c2).1, ac2]; rw [mul_comm]
            · simp [hr1', hc0', ← (coord_absG_eq c0).2, ac0]; rw [mul_comm]
            · simp [hr1', hc1', ← (coord_absG_eq c1).2, ac1]; rw [mul_comm]
            · simp [hr1', hc2', ← (coord_absG_eq c2).2, ac2]; rw [mul_comm]
          · have hne0 : r.val * 3072 + c.val ≠ p0.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 0 0 c.isLt hjlt (by decide)).mp (by simpa [hp0] using h); omega)
            have hne1 : r.val * 3072 + c.val ≠ p1.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 0 1 c.isLt hjlt (by decide)).mp (by simpa [hp1] using h); omega)
            have hne2 : r.val * 3072 + c.val ≠ p2.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 0 2 c.isLt hjlt (by decide)).mp (by simpa [hp2] using h); omega)
            have hne3 : r.val * 3072 + c.val ≠ p3.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 1 0 c.isLt hjlt (by decide)).mp (by simpa [hp3] using h); omega)
            have hne4 : r.val * 3072 + c.val ≠ p4.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 1 1 c.isLt hjlt (by decide)).mp (by simpa [hp4] using h); omega)
            have hne5 : r.val * 3072 + c.val ≠ p5.val := fun h => hhit (by have := (batch_idx_eq row_idx.val r.val c.val j.val 1 2 c.isLt hjlt (by decide)).mp (by simpa [hp5] using h); omega)
            simp only [hne0, hne1, hne2, hne3, hne4, hne5, ↓reduceIte]
            change flatMat 600 3072 cur.val hcur_l r c = _
            rw [hcur_v r c]
            have hiff : (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val) ↔
                (row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j1.val) := by
              change _ ↔ (_ ∧ _ ∧ c.val % 1024 < j.val + 1); omega
            by_cases h : row_idx.val ≤ r.val ∧ r.val < row_idx.val + 2 ∧ c.val % 1024 < j.val
            · rw [dite_eq_left h, dite_eq_left (hiff.mp h)]
            · rw [dite_eq_right h, dite_eq_right (fun h' => h (hiff.mpr h'))]; rfl
        obtain ⟨m1, hrest, hm1_l, hm1_c, hm1_v⟩ :=
          ih j1 (by change j.val + 1 + rem = 1024; omega) s6 hs6_l hs6_c hs6_v
        refine ⟨m1, ?_, hm1_l, hm1_c, hm1_v⟩
        have hbody : f5w24_rank.ranks_joint_g.push_batch_g_loop.body buf g_ext base_lo base_hi { start := j, «end» := 1024#usize } cur =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, s6)) := by
          unfold f5w24_rank.ranks_joint_g.push_batch_g_loop.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hgx, bind_ok]; dsimp only [x] at hne_x hc0_ok hc1_ok hc2_ok
          rw [hne_x, bind_ok, decide_eq_true hx0, ite_eq_left rfl,
              hg0, bind_ok]
          have hc0' : (buf.val[j.val]'(by rw [buf.property]; exact hjlt)).mul (g_ext.val[(0#usize).val]'(by rw [g_ext.property]; decide)) = Result.ok c0 := hc0_ok
          have hc1' : (buf.val[j.val]'(by rw [buf.property]; exact hjlt)).mul (g_ext.val[(1#usize).val]'(by rw [g_ext.property]; decide)) = Result.ok c1 := hc1_ok
          have hc2' : (buf.val[j.val]'(by rw [buf.property]; exact hjlt)).mul (g_ext.val[(2#usize).val]'(by rw [g_ext.property]; decide)) = Result.ok c2 := hc2_ok
          rw [hc0', bind_ok, hg1, bind_ok, hc1', bind_ok, hg2, bind_ok, hc2', bind_ok]
          rw [bind_lift]; dsimp only [p0, p1, p2, p3, p4, p5] at hu1 hu2 hu3 hu4 hu5 hu6
          rw [hu1, bind_ok, bind_lift, bind_lift, hu2, bind_ok, bind_lift, bind_lift, hu3, bind_ok,
              bind_lift, hu4, bind_ok, bind_lift, bind_lift, hu5, bind_ok, bind_lift, bind_lift, hu6, bind_ok]
        unfold f5w24_rank.ranks_joint_g.push_batch_g_loop; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
  obtain ⟨m1, hm1_ok, hm1_l, hm1_c, hm1_v⟩ :=
    hloop 1024 0#usize (by decide) m hm_len hm_c (fun r c => by rw [dite_eq_right (by simp)])
  refine ⟨m1, r2, ?_, hr2, hm1_l, hm1_c, hm1_v⟩
  unfold f5w24_rank.ranks_joint_g.push_batch_g
  rw [bind_lift, bind_lift, bind_lift]
  dsimp only [base_lo, base_hi, r1] at hm1_ok
  rw [hm1_ok, bind_ok, bind_lift]

/-! ### 3. `ranks_joint_g` refinement to `StrictRank.{spareD, allD}` and `(blocks p).{random, whole}` -/

def jointRowPerm : Equiv.Perm (Fin 600) where
  toFun r :=
    if h : r.val < 276 then ⟨92 * (r.val % 3) + r.val / 3, by omega⟩ else r
  invFun i :=
    if h : i.val < 276 then ⟨3 * (i.val % 92) + i.val / 92, by omega⟩ else i
  left_inv r := by
    apply Fin.ext; dsimp only
    by_cases h1 : r.val < 276
    · simp only [h1, ↓reduceDIte, show 92 * (r.val % 3) + r.val / 3 < 276 by omega]; omega
    · simp only [h1, ↓reduceDIte]
  right_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : i.val < 276
    · simp only [h1, ↓reduceDIte, show 3 * (i.val % 92) + i.val / 92 < 276 by omega]; omega
    · simp only [h1, ↓reduceDIte]

def jointRowScale (r : Fin 600) : F :=
  if 572 ≤ r.val then 4 else 1

theorem jointRowScale_ne_zero (r : Fin 600) : jointRowScale r ≠ 0 := by
  unfold jointRowScale; split_ifs
  · intro h
    have h4 : algebraMap M F 4 = 0 := by simpa only [map_ofNat] using h
    have hm : (4 : M) = 0 := (algebraMap M F).injective (by simpa using h4)
    exact absurd hm (by decide)
  · exact one_ne_zero

theorem four_inv_mul_four_g : (4 : G) * (4 : G)⁻¹ = 1 := by
  apply mul_inv_cancel₀
  intro h
  have h4g : algebraMap F G 4 = 0 := by simpa only [map_ofNat] using h
  have hf : (4 : F) = 0 := (algebraMap F G).injective (by simpa using h4g)
  have h4f : algebraMap M F 4 = 0 := by simpa only [map_ofNat] using hf
  have hm : (4 : M) = 0 := (algebraMap M F).injective (by simpa using h4f)
  exact absurd hm (by decide)

theorem coord_smul_four (z : G) (k : ℕ) :
    coord field_tower.1.ne_zero (algebraMap F G 4 * z) k = 4 * coord field_tower.1.ne_zero z k := by
  unfold coord; dsimp only
  split_ifs with h
  · rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · ring

theorem perm_sum_unique (a d : ℕ) (ha : a < 4) (hd : d < 7) :
    (∀ t : ℕ, t < 4 → (a + (4 - t) % 4 = d ↔ a ≤ d ∧ d < a + 4 ∧ t = (a + 8 - d) % 4)) := by
  intro t ht
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;>
  omega

theorem ranks_joint_g_rows_eq : f5w24_rank.ranks_joint_g.ROWS = Result.ok 600#usize := by
  unfold f5w24_rank.ranks_joint_g.ROWS f5w24_format.QUERIES
  have h1 : (20#usize * 21#usize : Result Usize) = Result.ok 420#usize := by
    rcases System.Platform.numBits_eq with hb | hb <;>
    (simp [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, UScalarTy.numBits, hb];
     simp only [show Mul.mul 20 21 = 420 from rfl];
     rw [dite_eq_left (by decide)])
  have h2 : (180#usize + 420#usize : Result Usize) = Result.ok 600#usize := by
    rcases System.Platform.numBits_eq with hb | hb <;>
    (simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalarTy.numBits, hb];
     simp only [show Add.add 180 420 = 600 from rfl];
     rw [dite_eq_left (by decide)])
  rw [h1, bind_ok, h2]

theorem rank_subspace_eq_of_row_equiv {R C : ℕ}
    (M A : Matrix (Fin R) (Fin C) F)
    (perm : Equiv.Perm (Fin R)) (sc : Fin R → F) (hsc : ∀ r, sc r ≠ 0)
    (hMA : ∀ r c, M r c = sc r * A (perm r) c)
    (S : Set (Fin C)) :
    Module.finrank F (Submodule.span F { v : Fin R → F | ∃ j ∈ S, v = M.col j }) =
      Module.finrank F (Submodule.span F { v : Fin R → F | ∃ j ∈ S, v = A.col j }) := by
  let E : (Fin R → F) ≃ₗ[F] (Fin R → F) :=
    { toFun := fun v r => sc r * v (perm r)
      invFun := fun v r => (sc (perm.symm r))⁻¹ * v (perm.symm r)
      map_add' := fun v w => by funext r; dsimp; ring
      map_smul' := fun a v => by funext r; dsimp; ring
      left_inv := fun v => by
        funext r; dsimp; rw [Equiv.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ (hsc _), one_mul]
      right_inv := fun v => by
        funext r; dsimp; rw [Equiv.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ (hsc _), one_mul] }
  have hmap : Submodule.map E.toLinearMap (Submodule.span F { v | ∃ j ∈ S, v = A.col j }) =
      Submodule.span F { v | ∃ j ∈ S, v = M.col j } := by
    rw [Submodule.map_span]; congr 1; ext w; constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, funext fun r => (hMA r j).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨A.col j, ⟨j, hj, rfl⟩, funext fun r => (hMA r j).symm⟩
  rw [← hmap]; exact LinearEquiv.finrank_map_eq E _

/-- Exact characterization of the 4 column-class subsets of `ranks_joint_g_loop7` in terms of
`V2.ZK3.Concrete.blocks p`. -/
theorem list_len_filter_compl {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem concrete_joint_col_classes (p : Points) :
    let cls (c : Fin 3072) : ℕ :=
      if c.val < 2048 then (if inactive (c.val % 1024) = false then 3 else 2)
      else (if V2.ZK3.Concrete.selected (c.val - 2048) = true then 1 else 0)
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 0 ∧ v = (jointMatrix p).col c } =
      V2.ZK3.StrictRank.spareD (blocks p)) ∧
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 1 ∧ v = (jointMatrix p).col c } =
      V2.ZK3.StrictRank.allD (blocks p)) ∧
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 2 ∧ v = (jointMatrix p).col c } =
      LinearMap.range (blocks p).random) ∧
    (Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 3 ∧ v = (jointMatrix p).col c } =
      LinearMap.range (blocks p).whole) := by
  dsimp only
  let cls (c : Fin 3072) : ℕ :=
    if c.val < 2048 then (if inactive (c.val % 1024) = false then 3 else 2)
    else (if V2.ZK3.Concrete.selected (c.val - 2048) = true then 1 else 0)
  -- Helper: column(keep) enumerates exact filter of range 1024
  have hcol_iff : ∀ (keep : ℕ → Bool) (n : ℕ) (hcard : ((List.range 1024).filter keep).length = n) (j : ℕ),
      (j < 1024 ∧ keep j = true) ↔ ∃ i : Fin n, column keep i.val = j := by
    intro keep n hcard j; constructor
    · rintro ⟨hj, hk⟩
      have hmem : j ∈ (List.range 1024).filter keep := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hk⟩
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hij⟩
      refine ⟨⟨i, by omega⟩, ?_⟩
      unfold column; rw [List.getElem?_eq_getElem hi]; exact hij
    · rintro ⟨i, rfl⟩
      have hi : i.val < ((List.range 1024).filter keep).length := by omega
      have hget : column keep i.val = ((List.range 1024).filter keep)[i.val]'hi := by
        unfold column; rw [List.getElem?_eq_getElem hi]; rfl
      rw [hget]
      have hmem := List.mem_filter.mp (List.getElem_mem hi)
      exact ⟨List.mem_range.mp hmem.1, hmem.2⟩
  have hcard_inact : ((List.range 1024).filter inactive).length = 811 := by
    have hact : ((List.range 1024).filter (fun j => !inactive j)).length = 213 := concrete_inactive_count_active
    have htot := list_len_filter_compl inactive (List.range 1024)
    simp only [List.length_range] at htot; omega
  have hcard_act : ((List.range 1024).filter (fun j => !inactive j)).length = 213 := concrete_inactive_count_active
  have hcard_sel : ((List.range 1024).filter V2.ZK3.Concrete.selected).length = 280 := concrete_selected_count
  have hcard_unsel : ((List.range 1024).filter (fun j => !V2.ZK3.Concrete.selected j)).length = 744 := by
    have htot := list_len_filter_compl V2.ZK3.Concrete.selected (List.range 1024)
    simp only [List.length_range, hcard_sel] at htot; omega
  -- 1. spareD = span of cls ≤ 0 (columns ≥ 2048 with !selected(c - 2048))
  have hspareD_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 0 ∧ v = (jointMatrix p).col c } =
      V2.ZK3.StrictRank.spareD (blocks p) := by
    -- spareD = range ((blocks p).spare.domRestrict (ker helpers))
    -- A vector y : Fin 2366 → F is in ker helpers iff ∀ i < 1622, y i = 0, so it is supported on indices 1622..2377
    -- where spareCol k = 2048 + spareIndex (k - 1622), ranging over {2048 + j | j < 1024 ∧ !V2.ZK3.Concrete.selected j}!
    have hsp_img : ∀ c : Fin 3072, cls c ≤ 0 ↔ ∃ i : Fin 744, spareCol ⟨1622 + i.val, by omega⟩ = c := by
      intro c
      have hcls0 : cls c ≤ 0 ↔ 2048 ≤ c.val ∧ V2.ZK3.Concrete.selected (c.val - 2048) = false := by
        unfold cls; split_ifs with h1 h2 h3 <;> simp_all
      rw [hcls0]; constructor
      · rintro ⟨hge, hns⟩
        have hlt : c.val - 2048 < 1024 := by omega
        have hiff := (hcol_iff (fun t => !V2.ZK3.Concrete.selected t) 744 hcard_unsel (c.val - 2048)).mp ⟨hlt, by simp [hns]⟩
        rcases hiff with ⟨i, hi⟩
        refine ⟨i, Fin.ext ?_⟩
        simp only [spareCol, show ¬ (1622 + i.val < 1622) by omega, ↓reduceDIte, show 1622 + i.val - 1622 = i.val by omega]
        change 2048 + column (fun t => !V2.ZK3.Concrete.selected t) i.val = c.val
        rw [hi]; omega
      · rintro ⟨i, rfl⟩
        simp only [spareCol, show ¬ (1622 + i.val < 1622) by omega, ↓reduceDIte, show 1622 + i.val - 1622 = i.val by omega]
        have hmem := (hcol_iff (fun t => !V2.ZK3.Concrete.selected t) 744 hcard_unsel (column (fun t => !V2.ZK3.Concrete.selected t) i.val)).mpr ⟨i, rfl⟩
        change 2048 ≤ 2048 + column (fun t => !V2.ZK3.Concrete.selected t) i.val ∧ V2.ZK3.Concrete.selected (2048 + column (fun t => !V2.ZK3.Concrete.selected t) i.val - 2048) = false
        simp only [Nat.add_sub_cancel_left]; exact ⟨by omega, by simpa using hmem.2⟩
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨c, hc, rfl⟩
      obtain ⟨i, rfl⟩ := (hsp_img c).mp hc
      refine ⟨⟨Pi.single (⟨1622 + i.val, by omega⟩ : Fin 2366) 1, ?_⟩, ?_⟩
      · change V2.ZK3.StrictRank.helpers (Pi.single (⟨1622 + i.val, by omega⟩ : Fin 2366) (1 : F)) = 0
        funext k; simp only [V2.ZK3.StrictRank.helpers, LinearMap.pi_apply, LinearMap.proj_apply, Pi.zero_apply]
        rw [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · change (restrictCols p spareCol).mulVecLin (Pi.single (⟨1622 + i.val, by omega⟩ : Fin 2366) 1) = _
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      have hy0 : ∀ k : Fin 2366, k.val < 1622 → y k = 0 := fun k hk => by
        have := congrFun hy ⟨k.val, hk⟩
        simpa [V2.ZK3.StrictRank.helpers] using this
      have hy_sum : y = ∑ i : Fin 744, y ⟨1622 + i.val, by omega⟩ • Pi.single (⟨1622 + i.val, by omega⟩ : Fin 2366) 1 := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hk : k.val < 1622
        · rw [hy0 k hk]; symm; apply Finset.sum_eq_zero; intro i _
          rw [ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega), mul_zero]
        · rw [Finset.sum_eq_single (⟨k.val - 1622, by omega⟩ : Fin 744)]
          · have hke : k = ⟨1622 + (k.val - 1622), by omega⟩ := Fin.ext (by simp only; omega)
            rw [ite_eq_left hke, mul_one]; exact congrArg y (Fin.ext (by change k.val = 1622 + (k.val - 1622); omega))
          · intro i _ hne
            have hne' : ¬ k = ⟨1622 + i.val, by omega⟩ := fun h => hne (Fin.ext (by
              have hv : k.val = 1622 + i.val := congrArg Fin.val h
              change i.val = k.val - 1622
              omega))
            rw [ite_eq_right hne', mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
      change (blocks p).spare y ∈ _
      rw [hy_sum, map_sum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨spareCol ⟨1622 + i.val, by omega⟩, (hsp_img _).mpr ⟨i, rfl⟩, ?_⟩
      change (restrictCols p spareCol).mulVecLin (Pi.single _ 1) = _
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl
  -- Helper for maskCol image = {2048 + j | j < 1024 ∧ selected j}
  have hmask_img : ∀ c : Fin 3072, (2048 ≤ c.val ∧ V2.ZK3.Concrete.selected (c.val - 2048) = true) ↔ ∃ k : Fin 280, maskCol k = c := by
    intro c
    have hinj : Function.Injective maskCol := by
      intro k1 k2 heq
      have hval := congrArg Fin.val heq
      simp only [maskCol] at hval
      let i1 : Fin 10 := ⟨if k1.val < 270 then k1.val / 27 else k1.val - 270, by split <;> omega⟩
      let j1 : Fin 28 := ⟨if k1.val < 270 then k1.val % 27 + 1 else 0, by split <;> omega⟩
      let i2 : Fin 10 := ⟨if k2.val < 270 then k2.val / 27 else k2.val - 270, by split <;> omega⟩
      let j2 : Fin 28 := ⟨if k2.val < 270 then k2.val % 27 + 1 else 0, by split <;> omega⟩
      have hm : maskIndex i1.val j1.val = maskIndex i2.val j2.val := by dsimp only [i1, j1, i2, j2]; omega
      have hij : i1 = i2 ∧ j1 = j2 := by
        unfold maskIndex at hm
        have hi : i1.val = i2.val := by split_ifs at hm <;> omega
        have hj : j1.val = j2.val := by rw [hi] at hm; omega
        exact ⟨Fin.ext hi, Fin.ext hj⟩
      have hi_v := congrArg Fin.val hij.1
      have hj_v := congrArg Fin.val hij.2
      dsimp only [i1, i2, j1, j2] at hi_v hj_v
      ext; split_ifs at hi_v hj_v <;> omega
    have hsub : ∀ k : Fin 280, 2048 ≤ (maskCol k).val ∧ V2.ZK3.Concrete.selected ((maskCol k).val - 2048) = true := fun k => by
      simp only [maskCol]
      have hmi : ∀ (i : Fin 10) (j : Fin 28), V2.ZK3.Concrete.selected (maskIndex i.val j.val) = true := fun i j => by
        have hi := i.isLt; have hj := j.isLt
        unfold V2.ZK3.Concrete.selected maskIndex
        exact decide_eq_true (by split_ifs <;> omega)
      have hsel := hmi ⟨if k.val < 270 then k.val / 27 else k.val - 270, by split <;> omega⟩
        ⟨if k.val < 270 then k.val % 27 + 1 else 0, by split <;> omega⟩
      exact ⟨by omega, by simpa only [Nat.add_sub_cancel_left] using hsel⟩
    let S_sel : Finset (Fin 3072) := Finset.univ.filter (fun x : Fin 3072 => 2048 ≤ x.val ∧ V2.ZK3.Concrete.selected (x.val - 2048) = true)
    have hcard_S : S_sel.card = 280 := by
      have hbij : S_sel.card = ((List.range 1024).filter V2.ZK3.Concrete.selected).length := by
        have hnd : ((List.range 1024).filter V2.ZK3.Concrete.selected).Nodup := List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun x _ => x.val - 2048) ?_ ?_ ?_
        · intro x hx; simp only [S_sel, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hx.2⟩)
        · intro x1 hx1 x2 hx2 heq
          simp only [S_sel, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact Fin.ext (by omega)
        · intro y hy; rcases List.mem_filter.mp (List.mem_toFinset.mp hy) with ⟨hy1, hy2⟩
          have hylt := List.mem_range.mp hy1
          refine ⟨⟨2048 + y, by omega⟩, ?_, by simp⟩
          simp [S_sel, hy2]
      rw [hbij, hcard_sel]
    have himg_eq : Finset.image maskCol Finset.univ = S_sel := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        simp only [S_sel, Finset.mem_filter, Finset.mem_univ, true_and]; exact hsub k
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard_S]
    have hmem : c ∈ S_sel ↔ c ∈ Finset.image maskCol Finset.univ := by rw [himg_eq]
    simpa [S_sel] using hmem
  -- 2. allD = span of cls ≤ 1 (columns ≥ 2048)
  have hallD_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 1 ∧ v = (jointMatrix p).col c } =
      V2.ZK3.StrictRank.allD (blocks p) := by
    rw [V2.ZK3.StrictRank.allD, ← hspareD_eq]
    have hsel_eq : LinearMap.range (blocks p).selected =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c = 1 ∧ v = (jointMatrix p).col c } := by
      change LinearMap.range (restrictCols p maskCol).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩
        have hmk := (hmask_img (maskCol k)).mpr ⟨k, rfl⟩
        refine ⟨maskCol k, ?_, rfl⟩
        unfold cls; rw [ite_eq_right (by omega), ite_eq_left hmk.2]
      · rintro ⟨c, hc, rfl⟩
        have hsel : 2048 ≤ c.val ∧ V2.ZK3.Concrete.selected (c.val - 2048) = true := by
          unfold cls at hc; split_ifs at hc with h1 h2 h3 <;> simp_all
        obtain ⟨k, rfl⟩ := (hmask_img c).mp hsel
        exact ⟨k, rfl⟩
    rw [hsel_eq, ← Submodule.span_union]; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      by_cases h0 : cls c = 0
      · exact Or.inl ⟨c, by omega, rfl⟩
      · exact Or.inr ⟨c, by omega, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;> exact ⟨c, by omega, rfl⟩
  -- 3. range (blocks p).random = span of cls ≤ 2
  have hrand_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 2 ∧ v = (jointMatrix p).col c } =
      LinearMap.range (blocks p).random := by
    rw [V2.ZK3.Blocks.random, LinearMap.range_coprod]
    have hsp_full : LinearMap.range (blocks p).spare =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, (cls c = 0 ∨ cls c = 2) ∧ v = (jointMatrix p).col c } := by
      change LinearMap.range (restrictCols p spareCol).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩
        refine ⟨spareCol k, ?_, rfl⟩
        unfold spareCol
        by_cases hk : k.val < 1622
        · rw [dite_eq_left hk]; dsimp only
          have hmem := (hcol_iff inactive 811 hcard_inact (column inactive (k.val % 811))).mpr ⟨⟨k.val % 811, Nat.mod_lt _ (by decide)⟩, rfl⟩
          right; unfold cls
          have hlt2048 : 1024 * (k.val / 811) + column inactive (k.val % 811) < 2048 := by omega
          rw [ite_eq_left hlt2048]
          have hmod : (1024 * (k.val / 811) + column inactive (k.val % 811)) % 1024 = column inactive (k.val % 811) := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmem.1]
          rw [hmod, ite_eq_right (by simp [hmem.2])]
        · rw [dite_eq_right hk]
          left; unfold cls
          rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right 2048 _))]
          simp only [Nat.add_sub_cancel_left]
          rw [ite_eq_right (by rw [V2.ZK3.Concrete.unselected]; decide)]
      · rintro ⟨c, hc, rfl⟩
        rcases hc with h0 | h2
        · have hge : 2048 ≤ c.val ∧ V2.ZK3.Concrete.selected (c.val - 2048) = false := by
            unfold cls at h0; split_ifs at h0; all_goals simp_all
          obtain ⟨i, hi⟩ := (hcol_iff (fun t => !V2.ZK3.Concrete.selected t) 744 hcard_unsel (c.val - 2048)).mp ⟨by omega, by simp [hge.2]⟩
          refine ⟨⟨1622 + i.val, by omega⟩, ?_⟩
          have hsc : spareCol ⟨1622 + i.val, by omega⟩ = c := by
            ext; simp only [spareCol, show ¬ (1622 + i.val < 1622) by omega, ↓reduceDIte, show 1622 + i.val - 1622 = i.val by omega]
            change 2048 + column (fun t => !V2.ZK3.Concrete.selected t) i.val = c.val; rw [hi]; omega
          change (jointMatrix p).col _ = (jointMatrix p).col c; rw [hsc]
        · have hlt : c.val < 2048 ∧ inactive (c.val % 1024) = true := by
            unfold cls at h2; split_ifs at h2 with h1 h3 <;> simp_all
          obtain ⟨i, hi⟩ := (hcol_iff inactive 811 hcard_inact (c.val % 1024)).mp ⟨Nat.mod_lt _ (by decide), hlt.2⟩
          refine ⟨⟨811 * (c.val / 1024) + i.val, by omega⟩, ?_⟩
          have hsc : spareCol ⟨811 * (c.val / 1024) + i.val, by omega⟩ = c := by
            ext; simp only [spareCol, show 811 * (c.val / 1024) + i.val < 1622 by omega, ↓reduceDIte]
            have hd : (811 * (c.val / 1024) + i.val) / 811 = c.val / 1024 := by
              rw [Nat.mul_add_div (by decide : 0 < 811), Nat.div_eq_of_lt i.isLt, add_zero]
            have hm : (811 * (c.val / 1024) + i.val) % 811 = i.val := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
            rw [hd, hm, hi]; omega
          change (jointMatrix p).col (spareCol _) = (jointMatrix p).col c; rw [hsc]
    have hsel_eq : LinearMap.range (blocks p).selected =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c = 1 ∧ v = (jointMatrix p).col c } := by
      change LinearMap.range (restrictCols p maskCol).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩; have hmk := (hmask_img (maskCol k)).mpr ⟨k, rfl⟩
        exact ⟨maskCol k, by unfold cls; rw [ite_eq_right (by omega), ite_eq_left hmk.2], rfl⟩
      · rintro ⟨c, hc, rfl⟩
        have hsel : 2048 ≤ c.val ∧ V2.ZK3.Concrete.selected (c.val - 2048) = true := by
          unfold cls at hc; split_ifs at hc <;> simp_all
        obtain ⟨k, rfl⟩ := (hmask_img c).mp hsel; exact ⟨k, rfl⟩
    rw [hsp_full, hsel_eq, ← Submodule.span_union]; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      by_cases h1 : cls c = 1
      · exact Or.inr ⟨c, h1, rfl⟩
      · exact Or.inl ⟨c, by omega, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;> exact ⟨c, by omega, rfl⟩
  -- 4. range (blocks p).whole = span of cls ≤ 3 (all 3072 columns)
  have hwhole_eq : Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c ≤ 3 ∧ v = (jointMatrix p).col c } =
      LinearMap.range (blocks p).whole := by
    rw [V2.ZK3.Blocks.whole, LinearMap.range_coprod, ← hrand_eq]
    have hact_eq : LinearMap.range (blocks p).active =
        Submodule.span F { v : Fin 600 → F | ∃ c : Fin 3072, cls c = 3 ∧ v = (jointMatrix p).col c } := by
      change LinearMap.range (restrictCols p activeCol).mulVecLin = _
      rw [Matrix.range_mulVecLin]; congr 1; ext v; constructor
      · rintro ⟨k, rfl⟩
        have hmem := (hcol_iff (fun j => !inactive j) 213 hcard_act (column (fun j => !inactive j) (k.val % 213))).mpr
          ⟨⟨k.val % 213, Nat.mod_lt _ (by decide)⟩, rfl⟩
        refine ⟨activeCol k, ?_, rfl⟩
        unfold cls activeCol; dsimp only
        have hlt2048 : 1024 * (k.val / 213) + column (fun j => !inactive j) (k.val % 213) < 2048 := by omega
        rw [ite_eq_left hlt2048]
        have hmod : (1024 * (k.val / 213) + column (fun j => !inactive j) (k.val % 213)) % 1024 =
            column (fun j => !inactive j) (k.val % 213) := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmem.1]
        rw [hmod, ite_eq_left (by simpa using hmem.2)]
      · rintro ⟨c, hc, rfl⟩
        have hact : c.val < 2048 ∧ inactive (c.val % 1024) = false := by
          unfold cls at hc; split_ifs at hc <;> simp_all
        obtain ⟨i, hi⟩ := (hcol_iff (fun j => !inactive j) 213 hcard_act (c.val % 1024)).mp ⟨Nat.mod_lt _ (by decide), by simp [hact.2]⟩
        refine ⟨⟨213 * (c.val / 1024) + i.val, by omega⟩, ?_⟩
        have hac : activeCol ⟨213 * (c.val / 1024) + i.val, by omega⟩ = c := by
          ext; simp only [activeCol]
          have hd : (213 * (c.val / 1024) + i.val) / 213 = c.val / 1024 := by
            rw [Nat.mul_add_div (by decide : 0 < 213), Nat.div_eq_of_lt i.isLt, add_zero]
          have hm : (213 * (c.val / 1024) + i.val) % 213 = i.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
          rw [hd, hm, hi]; omega
        change (jointMatrix p).col _ = (jointMatrix p).col c; rw [hac]
    rw [hact_eq, ← Submodule.span_union]; congr 1; ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      by_cases h3 : cls c = 3
      · exact Or.inr ⟨c, h3, rfl⟩
      · exact Or.inl ⟨c, by omega, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;> exact ⟨c, by omega, rfl⟩
  exact ⟨hspareD_eq, hallD_eq, hrand_eq, hwhole_eq⟩

#print axioms coord_absG_eq
#print axioms eliminate_groups_flat_f5_refines

end
end V2.ProverRefine4
