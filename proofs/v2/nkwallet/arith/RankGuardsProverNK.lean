import nkwallet.arith.PointWeightsProverNK
import nkwallet.arith.ArithNoiseNK
import RankGuardsRefine

/-!
# V2-PIN-8 Trace-Guard Refinement (`RankGuardsProverNK`)

Refines `AspisV2ProverPin8.f5w24_rank.trace_guard_w24` onto the V2-PIN-8 balanced
trace-rank predicates `freeColTraceRankNK` and `fullBalancedTraceRankNK` (using
`V2Model.NK.Rank.inactiveBoolNK` and `V2.NKWallet.Arith.freeMapNK`).

All unchanged inner loops (`trace_guard_w24_loop0_loop0_loop0`, `loop1`, `loop2_loop0`,
`loop3`, `m31_rank_subset`, `basis_m31`, `phi_inverse`) are transported from
`AspisV2ProverPin8` to `AspisV2Prover` via `V2.NKWallet.Arith.ProverLeaf`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.NKWallet.Arith.ProverLeaf
open V2.ZK3.Concrete
open V2Model.NK.Rank
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

attribute [local irreducible] V2.ZK3.Concrete.freeMap

/-- Single free-draw basis vector balanced at row `1023` over the `809` NKSPLIT inactive rows. -/
def dirNK (x : V2.ZK3.Concrete.Free) : V2.Sound.IOP.Witness M :=
  V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (V2.ZK3.Concrete.coeff x) -
    if inactiveBoolNK (V2.ZK3.Concrete.coeff x).val then
      V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (1023 : Fin 1024)
    else 0

private theorem swapDigits_1023_rg :
    V2.Sound.IOP.Payment.swapDigits (1023 : Fin 1024) = (1023 : Fin 1024) := by
  decide

private theorem swapDigits_invol_rg (r : Fin 1024) :
    V2.Sound.IOP.Payment.swapDigits (V2.Sound.IOP.Payment.swapDigits r) = r := by
  exact (show ∀ x : Fin 1024, V2.Sound.IOP.Payment.swapDigits (V2.Sound.IOP.Payment.swapDigits x) = x by decide) r

private theorem rowOrder_eq_number_symm_swapDigits (r : Fin 1024) :
    V2.Sound.IOP.Payment.rowOrder r =
      V2.Sound.IOP.Payment.number.symm (V2.Sound.IOP.Payment.swapDigits r) := by
  simp [V2.Sound.IOP.Payment.rowOrder, V2.Sound.IOP.Payment.perm]

private theorem isActiveMask24NK_eq_not_inactiveNK (j : ℕ) (hj : j < 1024) :
    isActiveMask24NK (V2.ZK3.Concrete.row j) = !inactiveBoolNK j := by
  have h1 := inactivePhysNK_eq_not_active (V2.Sound.IOP.Payment.swapDigits ⟨j, hj⟩)
  have h2 : inactivePhysNK (V2.Sound.IOP.Payment.swapDigits ⟨j, hj⟩) = inactiveBoolNK j := by
    unfold inactivePhysNK; rw [swapDigits_invol_rg]
  have h3 : (V2.Sound.IOP.Payment.swapDigits ⟨j, hj⟩).val = V2.ZK3.Concrete.row j :=
    (V2.ProverRefine3.tauRowNat_eq_swapDigits ⟨j, hj⟩).symm.trans (tauRowNat_eq_row j hj)
  rw [h2, h3] at h1
  cases hin : inactiveBoolNK j <;> cases ha : isActiveMask24NK (V2.ZK3.Concrete.row j) <;>
    simp_all

private theorem free_row_lt1023 (x : V2.ZK3.Concrete.Free) :
    (finProdFinEquiv x.1).val < 1023 := by
  have hne : (finProdFinEquiv x.1).val ≠ 1023 := by
    intro h1023
    have h63 : x.1 = (⟨63, by decide⟩, ⟨15, by decide⟩) := by
      apply finProdFinEquiv.injective; apply Fin.ext
      simpa [finProdFinEquiv] using h1023
    have hw0 : V2.ZK3.Concrete.width x.1.1.val x.1.2.val = 0 := by rw [h63]; decide
    have hlt := x.2.isLt; omega
  have := (finProdFinEquiv x.1).isLt; omega

private theorem coeff_eq_swapDigits (x : V2.ZK3.Concrete.Free) :
    V2.ZK3.Concrete.coeff x = V2.Sound.IOP.Payment.swapDigits (finProdFinEquiv x.1) := rfl

private theorem rebalNK_dir (x : V2.ZK3.Concrete.Free) :
    rebalNK (V2.ZK3.Concrete.dir x) = dirNK x := by
  funext c j
  let r0 : Fin 1023 := ⟨(finProdFinEquiv x.1).val, free_row_lt1023 x⟩
  have hr0_eq : r0.castSucc = finProdFinEquiv x.1 := Fin.ext rfl
  have hunit_at : ∀ (k r : Fin 1024),
      V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) k c (V2.Sound.IOP.Payment.rowOrder r) =
        if c = V2.ZK3.Concrete.col x ∧ V2.Sound.IOP.Payment.swapDigits r = k then 1 else 0 := by
    intro k r
    unfold V2.ZK3.Concrete.unit
    rw [rowOrder_eq_number_symm_swapDigits]
    by_cases hc : c = V2.ZK3.Concrete.col x
    · subst hc
      simp only [true_and, ↓reduceIte, Equiv.apply_eq_iff_eq]
      by_cases hk : V2.Sound.IOP.Payment.swapDigits r = k
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · simp [hc, Ne.symm hc]
  have hlast_zero : ∀ (r : Fin 1023),
      V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (1023 : Fin 1024) c (V2.Sound.IOP.Payment.rowOrder r.castSucc) = 0 := by
    intro r
    rw [hunit_at]
    have hne : V2.Sound.IOP.Payment.swapDigits r.castSucc ≠ (1023 : Fin 1024) := by
      intro h
      have h1 := congrArg V2.Sound.IOP.Payment.swapDigits h
      rw [swapDigits_invol_rg, swapDigits_1023_rg] at h1
      have hval : r.castSucc.val = (1023 : Fin 1024).val := congrArg Fin.val h1
      have h1023v : (1023 : Fin 1024).val = 1023 := rfl
      have hrlt := r.isLt
      simp only [Fin.val_castSucc, h1023v] at hval; omega
    simp [hne]
  have hdir_lt : ∀ (r : Fin 1023),
      V2.ZK3.Concrete.dir x c (V2.Sound.IOP.Payment.rowOrder r.castSucc) =
        V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (V2.ZK3.Concrete.coeff x) c (V2.Sound.IOP.Payment.rowOrder r.castSucc) := by
    intro r
    unfold V2.ZK3.Concrete.dir
    simp only [Pi.sub_apply]
    split_ifs <;> simp [hlast_zero r]
  let rj := V2.Sound.IOP.Payment.rowOrder.symm j
  have hj_eq : j = V2.Sound.IOP.Payment.rowOrder rj := (Equiv.apply_symm_apply _ _).symm
  rw [hj_eq]
  unfold rebalNK
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  by_cases hlt : rj.val < 1023
  · rw [ite_eq_left hlt]
    let rj' : Fin 1023 := ⟨rj.val, hlt⟩
    have hrj_eq : rj = rj'.castSucc := Fin.ext rfl
    rw [hrj_eq, hdir_lt rj']
    unfold dirNK
    simp only [Pi.sub_apply]
    split_ifs <;> simp [hlast_zero rj']
  · rw [ite_eq_right hlt]
    have hrj_last : rj = (1023 : Fin 1024) := Fin.ext (by
      have := rj.isLt; change rj.val = 1023; omega)
    rw [hrj_last]
    have hsum : (∑ i : Fin 1023, if inactivePhysNK i.castSucc then V2.ZK3.Concrete.dir x c (V2.Sound.IOP.Payment.rowOrder i.castSucc) else 0) =
        if c = V2.ZK3.Concrete.col x ∧ inactivePhysNK r0.castSucc then 1 else 0 := by
      rw [Finset.sum_eq_single r0]
      · rw [hdir_lt r0, hunit_at, hr0_eq, coeff_eq_swapDigits]
        by_cases hc : c = V2.ZK3.Concrete.col x <;> by_cases hi : inactivePhysNK (finProdFinEquiv x.1) <;> simp [hc, hi]
      · intro i _ hne
        rw [hdir_lt i, hunit_at, coeff_eq_swapDigits]
        have hneq : V2.Sound.IOP.Payment.swapDigits i.castSucc ≠ V2.Sound.IOP.Payment.swapDigits (finProdFinEquiv x.1) := by
          intro h
          apply hne; apply Fin.ext
          have h1 := congrArg V2.Sound.IOP.Payment.swapDigits h
          rw [swapDigits_invol_rg, swapDigits_invol_rg] at h1
          have hval : i.castSucc.val = (finProdFinEquiv x.1).val := congrArg Fin.val h1
          exact hval
        simp [hneq]
      · intro h; exact (h (Finset.mem_univ r0)).elim
    rw [hsum]
    have hin_eq : inactivePhysNK r0.castSucc = inactiveBoolNK (V2.ZK3.Concrete.coeff x).val := by
      rw [hr0_eq, coeff_eq_swapDigits]; rfl
    rw [hin_eq]
    unfold dirNK
    simp only [Pi.sub_apply]
    have hcoeff_ne : V2.Sound.IOP.Payment.swapDigits (1023 : Fin 1024) ≠ V2.ZK3.Concrete.coeff x := by
      rw [swapDigits_1023_rg, coeff_eq_swapDigits]
      intro h
      have h1 := congrArg V2.Sound.IOP.Payment.swapDigits h
      rw [swapDigits_1023_rg, swapDigits_invol_rg] at h1
      have hval : (1023 : Fin 1024).val = (finProdFinEquiv x.1).val := congrArg Fin.val h1
      have h1023v : (1023 : Fin 1024).val = 1023 := rfl
      have hltx := free_row_lt1023 x
      omega
    have h0_first : V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (V2.ZK3.Concrete.coeff x) c (V2.Sound.IOP.Payment.rowOrder (1023 : Fin 1024)) = 0 := by
      rw [hunit_at]; simp [hcoeff_ne]
    have h1_last : V2.ZK3.Concrete.unit (V2.ZK3.Concrete.col x) (1023 : Fin 1024) c (V2.Sound.IOP.Payment.rowOrder (1023 : Fin 1024)) =
        if c = V2.ZK3.Concrete.col x then 1 else 0 := by
      rw [hunit_at, swapDigits_1023_rg]; simp
    rw [h0_first]
    by_cases hi : inactiveBoolNK (V2.ZK3.Concrete.coeff x).val = true
    · simp only [hi, ite_true, and_true, h1_last]
      by_cases hc : c = V2.ZK3.Concrete.col x <;> simp [hc]
    · simp [hi]

theorem freeMapNK_eq_sum_dirNK (z : V2.ZK.V M 8246) :
    freeMapNK z = ∑ x : V2.ZK3.Concrete.Free, z (V2.ZK3.Concrete.source x) • dirNK x := by
  change rebalNK (V2.ZK3.Concrete.freeMap z) = _
  rw [V2.ZK3.Concrete.freeMap, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.smulRight_apply, LinearMap.proj_apply, map_smul, rebalNK_dir]

theorem basisFreeNK (x : V2.ZK3.Concrete.Free) :
    freeMapNK (Pi.single (V2.ZK3.Concrete.source x) 1) = dirNK x := by
  change rebalNK (V2.ZK3.Concrete.freeMap (Pi.single (V2.ZK3.Concrete.source x) 1)) = dirNK x
  rw [V2.ZK3.Concrete.basisFree, rebalNK_dir]

/-- Per-column balanced trace rank on all free rows of column `col` under `inactiveBoolNK`. -/
def freeColTraceRankNK (p : Points) (col : Fin 27) : ℕ :=
  Module.finrank M (Submodule.span M
    { v : Fin 119 → M | ∃ (r : ℕ), r < 1023 ∧
      27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ col.val ∧
      v = fun obs : Fin 119 =>
        V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if inactiveBoolNK (V2.ZK3.Concrete.row r) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023
          else 0 })

/-- Full balanced trace rank on all 1,023 balanced vectors under `inactiveBoolNK`. -/
def fullBalancedTraceRankNK (p : Points) : ℕ :=
  Module.finrank M (Submodule.span M
    { v : Fin 119 → M | ∃ (r : ℕ), r < 1023 ∧
      v = fun obs : Fin 119 =>
        V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if inactiveBoolNK (V2.ZK3.Concrete.row r) then
            V2.ZK3.Concrete.baseEntry p obs.val 1023
          else 0 })

private theorem vec_deref_val_rg {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
private theorem vec_deref_mut_val_rg {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref_mut v).1.val = v.val := rfl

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
    AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone.clone x = Result.ok x := rfl

private theorem quintic_clone_ok (x : Quintic) :
    AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone x = Result.ok x := rfl

private theorem decic_clone_ok (x : AspisV2Prover.aspis_core.field.decic.Decic) :
    AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCloneClone.clone x = Result.ok x := rfl

theorem trace_rank_decomposition_nk (p : Points) :
    Module.finrank M (LinearMap.range ((V2.ZK3.Concrete.full p).comp freeMapNK)) =
      ∑ col : Fin 27, freeColTraceRankNK p col ∧
    Module.finrank M (LinearMap.range (V2.ZK3.Concrete.full p)) =
      27 * fullRawTraceRank p ∧
    (∀ col : Fin 27, freeColTraceRankNK p col ≤ fullBalancedTraceRankNK p) ∧
    fullBalancedTraceRankNK p ≤ fullRawTraceRank p ∧
    fullRawTraceRank p ≤ 119 := by
  let balVec (r : ℕ) : Fin 119 → M := fun obs =>
    V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
      if inactiveBoolNK (V2.ZK3.Concrete.row r) then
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
  have hrange_free : LinearMap.range ((V2.ZK3.Concrete.full p).comp freeMapNK) =
      Submodule.pi Set.univ colSub := by
    apply le_antisymm
    · rintro y ⟨z, rfl⟩ c _
      change (V2.ZK3.Concrete.full p (freeMapNK z)) c ∈ colSub c
      rw [freeMapNK_eq_sum_dirNK, map_sum, Finset.sum_apply]
      refine Submodule.sum_mem (colSub c) fun x _ => ?_
      rw [map_smul]
      refine (colSub c).smul_mem _ ?_
      change (V2.ZK3.Concrete.full p (dirNK x)) c ∈ colSub c
      by_cases hc : V2.ZK3.Concrete.col x = c
      · have hval : (V2.ZK3.Concrete.full p (dirNK x)) c =
            balVec (finProdFinEquiv x.1).val := by
          funext obs
          simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            dirNK, map_sub, V2.ZK3.Concrete.observed, hc, ↓reduceIte, balVec]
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
      · have hzero : (V2.ZK3.Concrete.full p (dirNK x)) c = 0 := by
          funext obs
          simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            dirNK, map_sub, V2.ZK3.Concrete.observed, ite_eq_right (Ne.symm hc), Pi.zero_apply]
          split_ifs <;> simp [V2.ZK3.Concrete.observed, Ne.symm hc]
        rw [hzero]; exact (colSub c).zero_mem
    · intro y hy
      have hcoord : ∀ c : Fin 27, ∃ z : V2.ZK3.V M 8246,
          (V2.ZK3.Concrete.full p (freeMapNK z)) = Pi.single c (y c) := by
        intro c
        have hyc : y c ∈ colSub c := hy c trivial
        refine Submodule.span_induction (p := fun w _ => ∃ z : V2.ZK3.V M 8246,
            V2.ZK3.Concrete.full p (freeMapNK z) = Pi.single c w) ?_ ?_ ?_ ?_ hyc
        · rintro _ ⟨r, hr, hwc, rfl⟩
          let pair : Fin 64 × Fin 16 := ⟨⟨r / 16, by omega⟩, ⟨r % 16, by omega⟩⟩
          let w := V2.ZK3.Concrete.width (r / 16) (r % 16)
          have hwcap : w ≤ 27 := V2.ZK3.Concrete.widthCap (r / 16) (r % 16)
          have hcw : c.val - (27 - w) < w := by
            have := c.isLt; have hle : 27 - w ≤ c.val := hwc; omega
          let x : V2.ZK3.Concrete.Free := ⟨pair, ⟨c.val - (27 - w), hcw⟩⟩
          refine ⟨Pi.single (V2.ZK3.Concrete.source x) 1, ?_⟩
          rw [basisFreeNK]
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
              dirNK, map_sub, V2.ZK3.Concrete.observed, hcolx, ↓reduceIte, hcoeff, balVec]
            split_ifs <;> simp [V2.ZK3.Concrete.observed]
          · rw [Pi.single_eq_of_ne hdc]
            simp only [V2.ZK3.Concrete.full, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
              dirNK, map_sub, V2.ZK3.Concrete.observed, hcolx, ite_eq_right hdc]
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
    by_cases hin : inactiveBoolNK (V2.ZK3.Concrete.row r) = true
    · have heq : (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if inactiveBoolNK (V2.ZK3.Concrete.row r) = true then V2.ZK3.Concrete.baseEntry p obs.val 1023 else 0) =
          (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r)) -
          (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val 1023) := by
        funext obs; simp [hin]
      rw [heq]; exact rawSub.sub_mem h1 h2
    · have heq : (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
          if inactiveBoolNK (V2.ZK3.Concrete.row r) = true then V2.ZK3.Concrete.baseEntry p obs.val 1023 else 0) =
          (fun obs : Fin 119 => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r)) := by
        funext obs; simp [hin]
      rw [heq]; exact h1
  · unfold fullRawTraceRank
    have hle := Submodule.finrank_le rawSub
    simpa [Module.finrank_pi] using hle

/-- **Exact equivalence between `trace_guard_w24`'s balanced rank check and `StrictRank.check`'s
full trace-rank equality**:
- Unconditionally: `finrank (range (full ∘ freeMap)) = finrank (range full)` iff
  `(∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p) ∧ fullBalancedTraceRankNK p = fullRawTraceRank p`.
- In particular, whenever `∀ col : Fin 27, freeColTraceRankNK p col = 119` (equivalently `full = 119`,
  covering the entire generic case `(traceMatrix p).rank = 119`), both conditions hold simultaneously. -/
theorem trace_guard_iff_strict_trace_nk (p : Points) :
    (Module.finrank M (LinearMap.range ((V2.ZK3.Concrete.full p).comp freeMapNK)) =
      Module.finrank M (LinearMap.range (V2.ZK3.Concrete.full p))) ↔
    ((∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p) ∧
      fullBalancedTraceRankNK p = fullRawTraceRank p) := by
  obtain ⟨hfree, hfull, hle1, hle2, _⟩ := trace_rank_decomposition_nk p
  rw [hfree, hfull]
  constructor
  · intro heq
    have hsum_le : ∑ col : Fin 27, freeColTraceRankNK p col ≤ 27 * fullBalancedTraceRankNK p := by
      calc ∑ col : Fin 27, freeColTraceRankNK p col
          ≤ ∑ _col : Fin 27, fullBalancedTraceRankNK p := Finset.sum_le_sum (fun c _ => hle1 c)
        _ = 27 * fullBalancedTraceRankNK p := by simp
    have hbal_eq : fullBalancedTraceRankNK p = fullRawTraceRank p := by omega
    refine ⟨fun col => ?_, hbal_eq⟩
    by_contra hne
    have hlt : freeColTraceRankNK p col < fullBalancedTraceRankNK p := lt_of_le_of_ne (hle1 col) hne
    have hsum_lt : ∑ c : Fin 27, freeColTraceRankNK p c < ∑ _c : Fin 27, fullBalancedTraceRankNK p :=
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

/-- **Headline `AspisV2ProverPin8.f5w24_rank.trace_guard_w24` refinement**:
Given `PointWeightsInv p.x zs w` (with `zs` from `p.t`) and 21 valid fibre indices `queries`
whose line nodes match `p.node`, `trace_guard_w24 w queries 3#usize`:
- Never returns `Err Query`;
- Returns `Ok (col_ranks, full)` iff `∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p`,
  with `col_ranks[col] = freeColTraceRankNK p col` and `full = 119` (if all columns have full rank `119`)
  or `full = fullBalancedTraceRankNK p` (otherwise);
- Returns `Err Rejected` iff `∃ col : Fin 27, freeColTraceRankNK p col < fullBalancedTraceRankNK p`. -/
private theorem tg_loop0_inner2 : ∀ (r_u off : Usize) (_hr_lt : r_u.val < 1024) (_hoff : off.val + 5 ≤ 119)
    (val : Quintic) (_hval : CanonF val)
    (rem : ℕ) (limb : Usize) (_hlimb : limb.val + rem = 5)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi)),
    ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
      AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0 { start := limb, «end» := 5#usize } raw r_u val off =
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
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0; rw [loop]; dsimp only
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body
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
    · have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body r_u off
          { start := limb, «end» := 5#usize } raw val =
          Result.ok (ControlFlow.cont ({ start := limb1, «end» := 5#usize }, raw1, val)) := by
        unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgv, bind_ok, hbm_r, prod_bind_ok, bind_lift]
        dsimp only [idx] at hbm_i
        rw [hbm_i, prod_bind_ok]
      unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0; rw [loop]; dsimp only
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

private theorem tg_loop0_mid (p : Points) (zs : Fin 3 → F × F) (hzs : ∀ k : Fin 3, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2))) (w : AspisV2Prover.f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv p.x zs w) : ∀ (j r_u : Usize) (_hj : j.val < 1024) (_hr_eq : r_u.val = V2.ZK3.Concrete.row j.val)
    (rem : ℕ) (kind : Usize) (_hk1 : 1 ≤ kind.val) (_hkr : kind.val + rem = 8)
    (raw : alloc.vec.Vec (alloc.vec.Vec M31))
    (hlen : raw.val.length = 1024)
    (hrow : ∀ (r : ℕ) (hr : r < raw.val.length), (raw.val[r]'hr).val.length = 119)
    (_hcan : ∀ (r : ℕ) (hr : r < raw.val.length) (i : ℕ) (hi : i < (raw.val[r]'hr).val.length),
      CanonM31 ((raw.val[r]'hr).val[i]'hi)),
    ∃ raw' : alloc.vec.Vec (alloc.vec.Vec M31),
      AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0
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
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body; simp only [eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0]
    simp only [decide_true]
    rw [usize_range_incl_next_exhausted, prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro kind hk1 hkr raw hlen hrow hcan
    have hkle : kind.val ≤ 7 := by omega
    have hnext := usize_range_incl_next_le kind 7#usize (by decide) (by change kind.val ≤ 7; exact hkle)
    obtain ⟨val, hraw_ok, cval, aval⟩ := point_weights_raw_nk_refines p.x zs w hw kind j (by omega) hj
    have aval : absF val = rawWeightF p.x zs kind.val j.val := by
      rw [aval]; unfold rawWeightFNK; rw [ite_eq_right (by omega)]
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
          AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0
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
      have hbody : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body w j r_u
          { start := kind, «end» := 7#usize, exhausted := false } raw =
          Result.ok (ControlFlow.cont ({ start := kind, «end» := 7#usize, exhausted := true }, raw1)) := by
        unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body; simp only [eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0]
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hraw_ok, bind_ok, bind_lift, bind_lift]
        dsimp only [off, i_sub] at h1_ok
        rw [h1_ok, bind_ok, ite_eq_left (show kind.val = (7#usize).val from hk7)]
      have hdone : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0
          { start := kind, «end» := 7#usize, exhausted := true } w raw1 j r_u = Result.ok raw1 := by
        unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
        unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body; simp only [eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0]
        rw [usize_range_incl_next_exhausted, prod_bind_ok, bind_ok]
      refine ⟨raw1, ?_, hlen1, hrow1, hcan1, ?_⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
        unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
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
      have hbody : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body w j r_u
          { start := kind, «end» := 7#usize, exhausted := false } raw =
          Result.ok (ControlFlow.cont ({ start := next_k, «end» := 7#usize, exhausted := decide (rem = 0) }, raw1)) := by
        unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0.body; simp only [eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0]
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hraw_ok, bind_ok, bind_lift, bind_lift]
        dsimp only [off, i_sub] at h1_ok
        rw [h1_ok, bind_ok, hnext_iter]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
      unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
-- Loop 0 outer (`j = 0..1024`)

private theorem tg_loop0 (p : Points) (zs : Fin 3 → F × F) (hzs : ∀ k : Fin 3, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2))) (w : AspisV2Prover.f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv p.x zs w) : ∀ (rem : ℕ) (j : Usize) (_hj : j.val + rem = 1024)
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
      AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0 { start := j, «end» := 1024#usize } w 7#usize raw = Result.ok raw1 ∧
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
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0; rw [loop]; dsimp only
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0.body; simp only [eq_transport_Variant_row]
    rw [usize_range_next_done _ _ (by change ¬ j.val < 1024; omega), prod_bind_ok, bind_ok]
  | succ rem ih =>
    intro j hj raw hlen hrow hcan hval
    have hjlt : j.val < 1024 := by omega
    let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_big _ (by omega))
    have hnext := usize_range_next_lt j 1024#usize (by change j.val < 1024; exact hjlt)
    let r_u : Usize := UScalar.ofNatCore (V2.Sound.IOP.Payment.swapDigits ⟨j.val, hjlt⟩).val (usize_lt_pow_big _ (by have := (V2.Sound.IOP.Payment.swapDigits ⟨j.val, hjlt⟩).isLt; omega))
    have hjeq : UScalar.ofNatCore j.val (usize_lt_pow_big _ (by omega)) = j := UScalar.val_eq_imp _ _ rfl
    have hr_ok : AspisV2Prover.transport.Variant.row AspisV2Prover.transport.Variant.S2 j = Result.ok r_u := by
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
    have hbody : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0.body w 7#usize { start := j, «end» := 1024#usize } raw =
        Result.ok (ControlFlow.cont ({ start := j1, «end» := 1024#usize }, raw_m)) := by
      unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0.body; simp only [eq_transport_Variant_row]
      rw [hnext, prod_bind_ok]; dsimp only
      have hm_ok' : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0 { start := 1#usize, «end» := 7#usize, exhausted := false } w raw j r_u = Result.ok raw_m := hm_ok
      rw [hr_ok, bind_ok, hrinc, bind_ok, hm_ok', bind_ok]
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0; rw [loop]; dsimp only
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
      AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0 { start := s, «end» := 4#usize }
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
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0; rw [loop]; dsimp only
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body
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
    · have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body unit_cols off bj k_u r_u
          { start := s, «end» := 4#usize } raw =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, raw_m)) := by
        unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hga, bind_ok, hgm, bind_ok, hm1, bind_ok, hbm_r, prod_bind_ok, bind_lift]
        dsimp only [idx] at hbm_i; rw [hbm_i, prod_bind_ok]
      unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0; rw [loop]; dsimp only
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
      AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0 { start := k, «end» := 4#usize }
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
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0; rw [loop]; dsimp only
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body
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
    have hr_ok : AspisV2Prover.transport.Variant.row AspisV2Prover.transport.Variant.S2 i1 = Result.ok r_u := by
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
    · have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body unit_cols off j_u bj
          { start := k, «end» := 4#usize } raw =
          Result.ok (ControlFlow.cont ({ start := k1, «end» := 4#usize }, raw_m)) := by
        unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, bind_lift]
        dsimp only [i1, i0] at hr_ok
        rw [hr_ok, bind_ok, hm_ok, bind_ok]
      unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0; rw [loop]; dsimp only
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
      AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0 { start := j, «end» := 256#usize }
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
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0; rw [loop]; dsimp only
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0.body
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
    · have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0.body lbasis unit_cols off
          { start := j, «end» := 256#usize } raw =
          Result.ok (ControlFlow.cont ({ start := j1, «end» := 256#usize }, raw_m)) := by
        unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgb, bind_ok, hm_ok, bind_ok]
      unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0; rw [loop]; dsimp only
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
      AspisV2Prover.f5w24_rank.trace_guard_w24_loop1 queries 35#usize raw qi = Result.ok (raw2, 21#usize) ∧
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
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1; rw [loop]; dsimp only
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1.body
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
    let fi : AspisV2Prover.aspis_core.r0.domain.FibreIndex := i1
    have hfi_ok : AspisV2Prover.aspis_core.r0.domain.FibreIndex.new i1 = Result.ok (core.result.Result.Ok fi) :=
      V2.ProverRefine4.fibre_index_new_ok i1 (by rw [hi1]; exact hqlt qif)
    have hfi_v : fi.val = i1.val := rfl
    obtain ⟨pt, hpt_ok, cpx, cpy, vpt⟩ := r0_fibre_point_m31_refines hrev fi (by rw [hfi_v, hi1]; exact hqlt qif)
    obtain ⟨ln, hln_ok, cln, aln⟩ := fast_domain_line_node_refines fi (by rw [hfi_v, hi1]; exact hqlt qif)
    have haln_node : absM31 ln = p.node qif := by
      rw [aln, hfi_v, hi1]; exact hqnode qif
    obtain ⟨lbasis, hlb_ok, hlb_l, hlb_c, hlb_a⟩ := basis_m31_refines ln cln
    have huc_call : ∀ k : Usize, (hk : k.val < 4) →
        ∃ a : Array M31 4#usize,
          AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut (pt.x, pt.y) k =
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
      AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314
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
    have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop1.body queries 35#usize raw qi =
        Result.ok (ControlFlow.cont (raw_m, qi1)) := by
      unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1.body
      rw [ite_eq_left (by change qi.val < queries.val.length; omega), hgq, bind_ok, bind_lift]
      dsimp only [i1, u32] at hfi_ok
      dsimp only [fi] at hpt_ok hln_ok
      rw [hfi_ok, bind_ok]; dsimp only
      rw [hpt_ok, bind_ok, hln_ok, bind_ok, hlb_ok, bind_ok, huc_ok, bind_ok,
          bind_lift, bind_lift]
      dsimp only [off, i2] at hm_ok
      rw [hm_ok, bind_ok, bind_lift]
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop1; rw [loop]; dsimp only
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
      AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0 { start := i, «end» := 119#usize } raw2 dep bal row_u =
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
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0; rw [loop]; dsimp only
    unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0.body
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
    · have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0.body raw2 dep row_u
          { start := i, «end» := 119#usize } bal =
          Result.ok (ControlFlow.cont ({ start := i1, «end» := 119#usize }, bal_m)) := by
        unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hgr, bind_ok, hgm, bind_ok, hgd, bind_ok, hm2, bind_ok, hbm_r, prod_bind_ok, hbm_i, prod_bind_ok]
      unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0; rw [loop]; dsimp only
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
            if inactiveBoolNK (V2.ZK3.Concrete.row r) then
              V2.ZK3.Concrete.baseEntry p idx.val 1023
            else 0) ⟨k, hk⟩),
    ∃ bal1 : alloc.vec.Vec (alloc.vec.Vec M31),
      AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2 { start := row_u, «end» := 1023#usize } 119#usize raw2 dep bal =
        Result.ok bal1 ∧
      ∃ (hlen1 : bal1.val.length = 1023)
        (hrow1 : ∀ (r : ℕ) (hr : r < bal1.val.length), (bal1.val[r]'hr).val.length = 119),
      (∀ (r : ℕ) (hr : r < bal1.val.length) (k : ℕ) (hk : k < (bal1.val[r]'hr).val.length),
        CanonM31 ((bal1.val[r]'hr).val[k]'hk)) ∧
      (∀ (r : ℕ) (hr : r < 1023) (k : ℕ) (hk : k < 119),
        absM31 ((bal1.val[r]'(by rw [hlen1]; exact hr)).val[k]'(by rw [hrow1 r (by rw [hlen1]; exact hr)]; exact hk)) =
          (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 =>
            V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r) -
              if inactiveBoolNK (V2.ZK3.Concrete.row r) then
                V2.ZK3.Concrete.baseEntry p idx.val 1023
              else 0) ⟨k, hk⟩) := by
  intro rem; induction rem with
  | zero =>
    intro row_u hr bal hlen hrow hcan hval
    refine ⟨bal, ?_, hlen, hrow, hcan, fun r hr' k hk => hval r (by omega) k hk⟩
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2; rw [loop]; dsimp only
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2.body; simp only [eq_f5w24_rank_trace_guard_w24_loop2_loop0]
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
    have hm_idx := array_index_ok AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
      (Usize.wrapping_shr row_u 4#u32) (by rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, hshr4, h64v]; exact hdiv64)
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
    let mask_w := AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val[row_u.val / 16]'(by
      rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, h64v]; exact hdiv64)
    have hbit_eq : ((mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))) = 0#u16) ↔
        inactiveBoolNK (V2.ZK3.Concrete.row row_u.val) = true := by
      have hisact := isActiveMask24NK_eq_not_inactiveNK (V2.ZK3.Concrete.row row_u.val) (concrete_row_lt _ (by omega))
      rw [concrete_row_involution row_u.val (by omega)] at hisact
      have hand_val : (mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))).val =
          mask_w.val &&& 2 ^ (row_u.val % 16) := by
        have h : (mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))).val =
            mask_w.val &&& (U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))).val :=
          BitVec.toNat_and _ _
        rw [h, hshl16]
      -- Direct equivalence via `Nat.testBit`:
      have htest : ((mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))) = 0#u16) ↔
          isActiveMask24NK row_u.val = false := by
        have h0_iff : (mask_w &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (row_u &&& 15#usize))) = 0#u16 ↔
            (mask_w.val &&& 2 ^ (row_u.val % 16)) = 0 := by
          constructor
          · intro h; rw [← hand_val, h]; rfl
          · intro h; apply UScalar.val_eq_imp; rw [hand_val, h]; rfl
        rw [h0_iff]
        unfold isActiveMask24NK; rw [dite_eq_left (show row_u.val / 16 < 64 by omega)]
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
      rw [htest, hisact]; cases inactiveBoolNK (V2.ZK3.Concrete.row row_u.val) <;> simp
    by_cases hinact : inactiveBoolNK (V2.ZK3.Concrete.row row_u.val) = true
    · obtain ⟨bal_m, hm_ok, hlenm, hrowm, hcanm, hatm⟩ :=
        tg_loop2_in raw2 hlen2 hrow2 hcan2 dep hdep_v row_u hrlt 119 0#usize (by decide) bal hlen hrow hcan
      have hvalm : ∀ (r : ℕ) (hr' : r < row1.val) (k : ℕ) (hk : k < 119),
          absM31 ((bal_m.val[r]'(by rw [hlenm]; change r < row_u.val + 1 at hr'; omega)).val[k]'(by rw [hrowm r (by rw [hlenm]; change r < row_u.val + 1 at hr'; omega)]; exact hk)) =
            (traceObsEquiv pts hpts_nz) (fun idx : Fin 119 =>
              V2.ZK3.Concrete.baseEntry p idx.val (V2.ZK3.Concrete.row r) -
                if inactiveBoolNK (V2.ZK3.Concrete.row r) then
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
      have hbody : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2.body 119#usize raw2 dep
          { start := row_u, «end» := 1023#usize } bal =
          Result.ok (ControlFlow.cont ({ start := row1, «end» := 1023#usize }, bal_m)) := by
        unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2.body; simp only [eq_f5w24_rank_trace_guard_w24_loop2_loop0]
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_idx, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
        have hmw_eq : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val[(Usize.wrapping_shr row_u 4#u32).val]'(by
            rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, hshr4, h64v]; exact hdiv64) = mask_w := by
          simp only [mask_w, hshr4]
        rw [hmw_eq, ite_eq_left (hbit_eq.mpr hinact), hm_ok, bind_ok]
      unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest
    · have hinact_f : inactiveBoolNK (V2.ZK3.Concrete.row row_u.val) = false :=
        Bool.eq_false_iff.mpr hinact
      obtain ⟨back_r, hbm_r, hbm_rv⟩ := vec_index_mut_ok bal row_u (by omega)
      have hgr := vec_index_ok raw2 row_u (by omega)
      let row_b := bal.val[row_u.val]'(by omega)
      let row_r := raw2.val[row_u.val]'(by omega)
      have hcp := slice_copy_from_slice_ok AspisV2Prover.aspis_core.field.M31.Insts.CoreMarkerCopy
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
                if inactiveBoolNK (V2.ZK3.Concrete.row r) then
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
      have hbody : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2.body 119#usize raw2 dep
          { start := row_u, «end» := 1023#usize } bal =
          Result.ok (ControlFlow.cont ({ start := row1, «end» := 1023#usize }, bal_m)) := by
        unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2.body; simp only [eq_f5w24_rank_trace_guard_w24_loop2_loop0]
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hm_idx, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
        have hmw_eq : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.val[(Usize.wrapping_shr row_u 4#u32).val]'(by
            rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24.property, hshr4, h64v]; exact hdiv64) = mask_w := by
          simp only [mask_w, hshr4]
        rw [hmw_eq, ite_eq_right (fun h => hinact (hbit_eq.mp h)), hbm_r, prod_bind_ok, bind_lift]
        refine bind_step_rg hgr ?_
        refine bind_step_rg hcp ?_
        rfl
      unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2; rw [loop]; dsimp only
      rw [hbody, bind_ok]; exact hrest

theorem trace_guard_w24_nk_refines (hrev : U32ReverseBitsExactSpec)
    (p : Points) (zs : Fin 3 → F × F)
    (hzs : ∀ k : Fin 3, zs k = ((1 - p.t k ^ 2) / (1 + p.t k ^ 2), 2 * p.t k / (1 + p.t k ^ 2)))
    (w : AspisV2Prover.f5w24_weights.PointWeightsF5W24) (hw : PointWeightsInv p.x zs w)
    (queries : Slice U32) (hqlen : queries.val.length = 21)
    (hqlt : ∀ qi : Fin 21, (queries.val[qi.val]'(by omega)).val < 2097152)
    (hqnode : ∀ qi : Fin 21,
      2 * (V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val).1 ^ 2 - 1 = p.node qi) :
    (∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p) ∧
      (∃ (col_ranks : Array Usize 27#usize) (full : Usize),
        AspisV2ProverPin8.f5w24_rank.trace_guard_w24 w queries 3#usize = Result.ok (core.result.Result.Ok (col_ranks, full)) ∧
        (∀ col : Fin 27, (col_ranks.val[col.val]'(by rw [col_ranks.property]; exact col.isLt)).val =
          freeColTraceRankNK p col) ∧
        full.val = if (∀ col : Fin 27, freeColTraceRankNK p col = 119) then 119 else fullBalancedTraceRankNK p)
    ∨
    (∃ col : Fin 27, freeColTraceRankNK p col < fullBalancedTraceRankNK p) ∧
      AspisV2ProverPin8.f5w24_rank.trace_guard_w24 w queries 3#usize = Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Rejected) := by
  let pts : Fin 21 → M × M := fun qi =>
    V2.ZK3.Honest.Trial.Domain.factored (queries.val[qi.val]'(by omega)).val
  have hpts_nz : ∀ qi : Fin 21, (pts qi).1 ≠ 0 ∧ (pts qi).2 ≠ 0 := fun qi =>
    domain_factored_coords_ne_zero _
  let obsEquiv := traceObsEquiv pts hpts_nz
  have h0c : CanonM31 AspisV2Prover.aspis_core.field.M31.ZERO := by unfold CanonM31 AspisV2Prover.aspis_core.field.M31.ZERO; decide
  have h0a : absM31 AspisV2Prover.aspis_core.field.M31.ZERO = 0 := by simp [absM31, AspisV2Prover.aspis_core.field.M31.ZERO]
  -- Initial raw[1024][119] = 0
  obtain ⟨v0, hv0_ok, hv0_v⟩ := vec_from_elem_ok AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone
    AspisV2Prover.aspis_core.field.M31.ZERO 119#usize (m31_clone_ok _)
  obtain ⟨raw0, hraw0_ok, hraw0_v⟩ := vec_from_elem_ok
    (core.clone.CloneallocvecVec AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone) v0 1024#usize
    (by obtain ⟨v', hv', hvv'⟩ := vec_clone_ok AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone v0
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
  obtain ⟨dep, hdep_ok, hdep_v⟩ := vec_clone_ok AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone dep_src
    (fun _ _ => m31_clone_ok _)
  obtain ⟨v2, hv2_ok, hv2_v⟩ := vec_from_elem_ok AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone
    AspisV2Prover.aspis_core.field.M31.ZERO 119#usize (m31_clone_ok _)
  obtain ⟨bal0, hbal0_ok, hbal0_v⟩ := vec_from_elem_ok
    (core.clone.CloneallocvecVec AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone) v2 1023#usize
    (by obtain ⟨v', hv', hvv'⟩ := vec_clone_ok AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone v2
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
  -- Connect m31_rank_subset on `bal1.deref` with `freeColTraceRankNK` and `fullBalancedTraceRankNK` via `obsEquiv`!
  have hrank_col : ∀ col_u : Usize, (hcol : col_u.val < 27) →
      ∃ rk : Usize,
        AspisV2Prover.f5w24_rank.m31_rank_subset
          AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool
          (alloc.vec.Vec.deref bal1) 119#usize col_u = Result.ok rk ∧
        rk.val = freeColTraceRankNK p ⟨col_u.val, hcol⟩ := by
    intro col_u hcol
    obtain ⟨rk, hrk_ok, hrk_v⟩ := m31_rank_subset_refines
      AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool
      col_u (fun r => decide (27 - V2.ZK3.Concrete.width (r / 16) (r % 16) ≤ col_u.val))
      (fun r hr => is_free_base_cell_24_refines r col_u hr hcol)
      119 (by decide) 119#usize rfl (alloc.vec.Vec.deref bal1)
      (by rw [vec_deref_val_rg]; exact hblen1)
      (fun r hr => by simp only [vec_deref_val_rg] at hr ⊢; exact hbrow1 r hr)
      (fun r hr i hi => by simp only [vec_deref_val_rg] at hr hi ⊢; exact hbcan1 r hr i hi)
    refine ⟨rk, hrk_ok, ?_⟩
    rw [hrk_v, freeColTraceRankNK]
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
                if inactiveBoolNK (V2.ZK3.Concrete.row r) then
                  V2.ZK3.Concrete.baseEntry p obs.val 1023
                else 0 }).map obsEquiv.toLinearMap := by
      rw [Submodule.map_span]
      congr 1; ext v; constructor
      · rintro ⟨row, hrow, hp, rfl⟩
        refine ⟨fun obs => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row row) -
          if inactiveBoolNK (V2.ZK3.Concrete.row row) then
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
      AspisV2Prover.f5w24_rank.m31_rank_subset
        AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool
        (alloc.vec.Vec.deref bal1) 119#usize () = Result.ok rk ∧
      rk.val = fullBalancedTraceRankNK p := by
    obtain ⟨rk, hrk_ok, hrk_v⟩ := m31_rank_subset_refines
      AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool
      () (fun _ => true) (fun _ _ => rfl)
      119 (by decide) 119#usize rfl (alloc.vec.Vec.deref bal1)
      (by rw [vec_deref_val_rg]; exact hblen1)
      (fun r hr => by simp only [vec_deref_val_rg] at hr ⊢; exact hbrow1 r hr)
      (fun r hr i hi => by simp only [vec_deref_val_rg] at hr hi ⊢; exact hbcan1 r hr i hi)
    refine ⟨rk, hrk_ok, ?_⟩
    rw [hrk_v, fullBalancedTraceRankNK]
    have hmap : Submodule.span M
        { v : Fin 119 → M | ∃ (row : ℕ) (hrow : row < 1023),
          true = true ∧
          v = m31ListToVec 119 ((alloc.vec.Vec.deref bal1).val[row]'(by rw [vec_deref_val_rg]; omega)).val
            (by simp only [vec_deref_val_rg]; exact hbrow1 row (by omega)) } =
        (Submodule.span M
          { v : Fin 119 → M | ∃ r < 1023,
            v = fun obs : Fin 119 =>
              V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row r) -
                if inactiveBoolNK (V2.ZK3.Concrete.row r) then
                  V2.ZK3.Concrete.baseEntry p obs.val 1023
                else 0 }).map obsEquiv.toLinearMap := by
      rw [Submodule.map_span]
      congr 1; ext v; constructor
      · rintro ⟨row, hrow, _, rfl⟩
        refine ⟨fun obs => V2.ZK3.Concrete.baseEntry p obs.val (V2.ZK3.Concrete.row row) -
          if inactiveBoolNK (V2.ZK3.Concrete.row row) then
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
      (hfc_inv : if fc then full_u.val = fullBalancedTraceRankNK p else full_u.val = 119 ∧ ∀ c : Fin 27, c.val < col.val → freeColTraceRankNK p c = 119)
      (hcr_inv : ∀ c : Fin 27, c.val < col.val →
        (col_ranks.val[c.val]'(by rw [col_ranks.property]; exact c.isLt)).val = freeColTraceRankNK p c)
      (hprev_ok : ∀ c : Fin 27, c.val < col.val → freeColTraceRankNK p c = fullBalancedTraceRankNK p),
      ∃ (full_o : Usize) (cr_o : Array Usize 27#usize) (col_o : Usize),
        AspisV2Prover.f5w24_rank.trace_guard_w24_loop3 119#usize bal1 full_u fc col_ranks col =
          Result.ok (full_o, cr_o, col_o) ∧
        ((∀ c : Fin 27, freeColTraceRankNK p c = fullBalancedTraceRankNK p) →
          col_o = 27#usize ∧
          (∀ c : Fin 27, (cr_o.val[c.val]'(by rw [cr_o.property]; exact c.isLt)).val = freeColTraceRankNK p c) ∧
          full_o.val = if (∀ c : Fin 27, freeColTraceRankNK p c = 119) then 119 else fullBalancedTraceRankNK p) ∧
        ((∃ c : Fin 27, freeColTraceRankNK p c < fullBalancedTraceRankNK p) → col_o.val < 27) := by
    intro rem; induction rem with
    | zero =>
      intro col hcol full_u fc col_ranks hfc_inv hcr_inv hprev_ok
      have hce : col = 27#usize := UScalar.val_eq_imp _ _ (by change col.val = 27; omega)
      subst hce
      refine ⟨full_u, col_ranks, 27#usize, ?_, ?_, ?_⟩
      · unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
        unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body
        rw [ite_eq_right (by decide), bind_ok]
      · intro _
        refine ⟨rfl, fun c => hcr_inv c c.isLt, ?_⟩
        cases fc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hfc_inv
          rw [ite_eq_left (fun c => hfc_inv.2 c c.isLt), hfc_inv.1]
        · simp only [↓reduceIte] at hfc_inv
          by_cases hall119 : ∀ c : Fin 27, freeColTraceRankNK p c = 119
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
            if c.val = col.val then freeColTraceRankNK p cf
            else (col_ranks.val[c.val]'(by rw [col_ranks.property]; exact c.isLt)).val := by
        intro c; simp only [cr1, Aeneas.Std.Array.set_val_eq]
        by_cases hcc : c.val = col.val
        · rw [ite_eq_left hcc]; simp only [hcc, List.getElem_set_self, hrk_v]; rfl
        · rw [ite_eq_right hcc, List.getElem_set_ne (Ne.symm hcc) _]
      obtain ⟨_, _, hle_bal, hle_raw, hle_119⟩ := trace_rank_decomposition_nk p
      have hbal_le_119 : fullBalancedTraceRankNK p ≤ 119 := le_trans hle_raw hle_119
      have hrk_le_bal : freeColTraceRankNK p cf ≤ fullBalancedTraceRankNK p := hle_bal cf
      let col1 := Usize.wrapping_add col 1#usize
      have hcol1 : col1.val = col.val + 1 := usize_add_no_wrap col 1#usize (by
        have h1 : (1#usize).val = 1 := rfl; rw [h1]; have := usize_max_ge_big 28 (by decide); omega)
      by_cases hlt119 : rk.val < 119
      · let full1 := if fc then full_u else rk_full
        have hfull1_v : full1.val = fullBalancedTraceRankNK p := by
          cases fc
          · simp [full1, hrk_full_v]
          · simp [full1]; exact hfc_inv
        have hfull_step : (if fc then Result.ok (full_u, fc)
            else do let full2 ← AspisV2Prover.f5w24_rank.m31_rank_subset
                      AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool
                      (alloc.vec.Vec.deref bal1) 119#usize ()
                    Result.ok (full2, true)) = Result.ok (full1, true) := by
          cases fc
          · simp only [Bool.false_eq_true, ↓reduceIte, full1]; rw [hrk_full_ok, bind_ok]
          · simp [full1]
        by_cases hne_f : rk ≠ full1
        · have hrk_lt_bal : freeColTraceRankNK p cf < fullBalancedTraceRankNK p := by
            have hne_v : rk.val ≠ full1.val := fun h => hne_f (UScalar.val_eq_imp _ _ h)
            have hrk_eq : rk.val = freeColTraceRankNK p cf := hrk_v
            omega
          refine ⟨full1, cr1, col, ?_, fun hall => by have := hall cf; omega, fun _ => hclt⟩
          unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
          unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body
          rw [ite_eq_left (show col < 27#usize from hclt)]; dsimp only
          rw [hrk_ok, bind_ok, hmut, prod_bind_ok,
              ite_eq_left (show rk < 119#usize from hlt119), hfull_step, prod_bind_ok,
              ite_eq_left (by simpa [bne_iff_ne] using hne_f), bind_ok]
        · have hrk_eq_bal : freeColTraceRankNK p cf = fullBalancedTraceRankNK p := by
            push Not at hne_f; rw [← hrk_v, hne_f, hfull1_v]
          obtain ⟨full_o, cr_o, col_o, hrest, hok_o, hbad_o⟩ :=
            ih col1 (by omega) full1 true cr1 (by simp [hfull1_v])
              (fun c hc => by
                rw [hcr1_at c]
                by_cases hcc : c.val = col.val
                · rw [ite_eq_left hcc]; exact congrArg (freeColTraceRankNK p) (Fin.ext hcc.symm)
                · rw [ite_eq_right hcc]; exact hcr_inv c (by omega))
              (fun c hc => by
                by_cases hcc : c.val = col.val
                · have : c = cf := Fin.ext hcc; subst this; exact hrk_eq_bal
                · exact hprev_ok c (by omega))
          refine ⟨full_o, cr_o, col_o, ?_, hok_o, hbad_o⟩
          have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body 119#usize bal1 full_u fc col_ranks col =
              Result.ok (ControlFlow.cont (full1, true, cr1, col1)) := by
            unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body
            rw [ite_eq_left (show col < 27#usize from hclt)]; dsimp only
            rw [hrk_ok, bind_ok, hmut, prod_bind_ok,
                ite_eq_left (show rk < 119#usize from hlt119), hfull_step, prod_bind_ok,
                ite_eq_right (by simpa [bne_iff_ne] using hne_f), bind_lift]
          unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
          rw [hbody, bind_ok]; exact hrest
      · have hrk_119 : freeColTraceRankNK p cf = 119 := by
          have : rk.val = freeColTraceRankNK p cf := hrk_v; omega
        have hbal_119 : fullBalancedTraceRankNK p = 119 := by omega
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
              · rw [ite_eq_left hcc]; exact congrArg (freeColTraceRankNK p) (Fin.ext hcc.symm)
              · rw [ite_eq_right hcc]; exact hcr_inv c (by omega))
            (fun c hc => by
              by_cases hcc : c.val = col.val
              · have : c = cf := Fin.ext hcc; subst this; omega
              · exact hprev_ok c (by omega))
        refine ⟨full_o, cr_o, col_o, ?_, hok_o, hbad_o⟩
        have hbody : AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body 119#usize bal1 full_u fc col_ranks col =
            Result.ok (ControlFlow.cont (full_u, fc, cr1, col1)) := by
          unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body
          rw [ite_eq_left (show col < 27#usize from hclt)]; dsimp only
          rw [hrk_ok, bind_ok, hmut, prod_bind_ok,
              ite_eq_right (show ¬ rk < 119#usize from hlt119), bind_lift]
        unfold AspisV2Prover.f5w24_rank.trace_guard_w24_loop3; rw [loop]; dsimp only
        rw [hbody, bind_ok]; exact hrest
  obtain ⟨full_o, cr_o, col_o, hloop3_ok, hok_o, hbad_o⟩ :=
    hloop3 27 0#usize (by decide) 119#usize false (Array.repeat 27#usize 0#usize)
      (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h)
  have htrace_eq : AspisV2ProverPin8.f5w24_rank.trace_guard_w24 w queries 3#usize =
      if col_o != 27#usize then Result.ok (core.result.Result.Err AspisV2Prover.verifier.Error.Rejected)
      else Result.ok (core.result.Result.Ok (cr_o, full_o)) := by
    unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24
    simp only [eq_f5w24_format_QUERIES, eq_aspis_core_field_M31_ZERO,
      eq_aspis_core_field_M31_Insts_CoreCloneClone,
      eq_f5w24_rank_trace_guard_w24_loop1, eq_f5w24_rank_trace_guard_w24_loop3]
    have hq_len_eq : Slice.len queries = AspisV2Prover.f5w24_format.QUERIES :=
      UScalar.val_eq_imp _ _ (by rw [AspisV2Prover.f5w24_format.QUERIES]; exact hqlen)
    have hm_q : massert (Slice.len queries = AspisV2Prover.f5w24_format.QUERIES) = Result.ok () := by
      unfold massert; simp only [hq_len_eq, ↓reduceIte]
    rw [hm_q, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
    have h7 : Usize.wrapping_add 4#usize 3#usize = 7#usize := UScalar.val_eq_imp _ _ (usize_add_no_wrap _ _ (by decide))
    have h35 : Usize.wrapping_mul 5#usize 7#usize = 35#usize := UScalar.val_eq_imp _ _ (usize_mul_no_wrap _ _ (by decide))
    have h84 : Usize.wrapping_mul 4#usize (Slice.len queries) = 84#usize := UScalar.val_eq_imp _ _ (by
      rw [usize_mul_no_wrap _ _ (by change 4 * queries.val.length ≤ _; omega)]; change 4 * queries.val.length = 84; omega)
    have h119 : Usize.wrapping_add 35#usize 84#usize = 119#usize := UScalar.val_eq_imp _ _ (usize_add_no_wrap _ _ (by decide))
    rw [h7, h35, h84, h119, hv0_ok, bind_ok, hraw0_ok, bind_ok, hraw1_ok, bind_ok, hraw2_ok, prod_bind_ok]
    have hne_q : (21#usize != Slice.len queries) = false := by
      simp [hq_len_eq, AspisV2Prover.f5w24_format.QUERIES]
    rw [hne_q]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hgdep, bind_ok]
    have hdep_ok' : alloc.vec.CloneVec.clone AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone
        (raw2.val[(1023#usize).val]'(by rw [hlen2]; decide)) = Result.ok dep := hdep_ok
    have hv2_eq : v2 = v0 := by
      have hspec : Result.ok v2 ⦃ x => x = v2 ⦄ := (Aeneas.Std.WP.spec_ok v2).mpr rfl
      rw [hv2_ok.symm.trans hv0_ok] at hspec
      exact ((Aeneas.Std.WP.spec_ok v0).mp hspec).symm
    rw [hv2_eq] at hbal0_ok
    rw [hdep_ok', bind_ok, bind_ok, hbal0_ok, bind_ok, hbal1_ok, bind_ok, hloop3_ok, prod_bind_ok]; rfl
  by_cases hall : ∀ col : Fin 27, freeColTraceRankNK p col = fullBalancedTraceRankNK p
  · obtain ⟨hcol27, hcr_spec, hfull_spec⟩ := hok_o hall
    left; refine ⟨hall, cr_o, full_o, ?_, hcr_spec, hfull_spec⟩
    rw [htrace_eq, hcol27]; simp
  · push Not at hall
    obtain ⟨c0, hc0⟩ := hall
    have hlt0 : freeColTraceRankNK p c0 < fullBalancedTraceRankNK p :=
      lt_of_le_of_ne ((trace_rank_decomposition_nk p).2.2.1 c0) hc0
    have hcol_lt := hbad_o ⟨c0, hlt0⟩
    right; refine ⟨⟨c0, hlt0⟩, ?_⟩
    rw [htrace_eq, ite_eq_left (by simp [bne_iff_ne]; intro h; rw [h] at hcol_lt; exact absurd hcol_lt (by decide))]

#print axioms freeMapNK_eq_sum_dirNK
#print axioms trace_rank_decomposition_nk
#print axioms trace_guard_iff_strict_trace_nk
#print axioms trace_guard_w24_nk_refines

end V2.NKWallet.Arith
