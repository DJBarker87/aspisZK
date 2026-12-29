import nkwallet.arith.ArithBalancedNK
import ArithNoise

/-!
# V2-PIN-8 Trace Hiding Noise Refinement (`ArithNoiseNK`)

Ports `ArithNoise.lean` to `AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24`
(raw SHA-256 `4c82b27d`). In V2-PIN-8, the inner draw loop `apply_hiding_noise_24_loop0_loop0`
(`8,246` free cells under `is_free_base_cell_24`) is unchanged (`ProverLeafNK`), while the
balance loop `apply_hiding_noise_24_loop0_loop1` sums over the `809` inactive rows of
`activeMasksPin8` (omitting newly active logical rows `0` and `59`, keeping row `1023` inactive):

1. `inactivePhysNK`, `cleanRowsNK`, and `freeMapNK := rebalNK.comp ZK3.Concrete.freeMap`.
2. `apply_hiding_noise_24_full_refines_nk`: proved by lockstep outer-loop simulation against
   `AspisV2Prover.apply_hiding_noise_24` (`TraceNoiseFull.apply_hiding_noise_24_full_refines`).
3. `apply_hiding_noise_matches_freeMap_nk` and `liveTrace_of_ok_nk`: exact cell-by-cell
   agreement between `AspisV2ProverPin8`'s `apply_hiding_noise_24` and
   `coeffWitness (logicalRows (cleanRowsNK (rawRows tr))) + freeMapNK (Wire.Joint.X _)`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => Cost2.v2EquivF_comp
attribute [local irreducible] V2.ZK3.Concrete.freeMap

/-! ## 1. NKSPLIT physical inactivity, `cleanRowsNK`, and `freeMapNK` -/

/-- Logical-row inactivity predicate for NKSPLIT (`809` inactive rows, `215` active rows;
logical rows `0` and `59` active, row `1023` inactive). -/
def inactivePhysNK (i : Fin 1024) : Bool :=
  V2Model.NK.Rank.inactiveBoolNK (Payment.swapDigits i).val

theorem inactivePhysNK_eq_not_active (i : Fin 1024) :
    inactivePhysNK i = !isActiveMask24NK i.val := by
  exact (show ∀ i : Fin 1024, inactivePhysNK i = !isActiveMask24NK i.val by decide +kernel) i

theorem inactivePhysNK_last : inactivePhysNK (Fin.last 1023) = true := by decide

/-- Cleaned trace rows balanced over the `809` NKSPLIT inactive rows (`inactivePhysNK`). -/
def cleanRowsNK (a : TraceRows) : TraceRows := fun c r =>
  let b := fun i : Fin 1024 => if isFreeCell i.val c.val then 0 else a c i
  if r.val < 1023 then b r else
    -(∑ i : Fin 1023, if inactivePhysNK i.castSucc then b i.castSucc else 0)

theorem cleanRowsNK_balance (a : TraceRows) (c : Fin 27) :
    (∑ r : Fin 1024, if inactivePhysNK r then cleanRowsNK a c r else 0) = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [cleanRowsNK, inactivePhysNK_last, Fin.val_last, Fin.val_castSucc, Fin.isLt,
    lt_self_iff_false, ite_true, ite_false, add_neg_cancel]

/-- Linear rebalancing operator sending row `1023` of every column to minus the sum over
all `r < 1023` with `inactivePhysNK r = true`, leaving every row `r < 1023` unchanged. -/
def rebalNK : IOP.Witness M →ₗ[M] IOP.Witness M where
  toFun w c j :=
    if (Payment.rowOrder.symm j).val < 1023 then w c j
    else -(∑ i : Fin 1023, if inactivePhysNK i.castSucc then w c (Payment.rowOrder i.castSucc) else 0)
  map_add' w₁ w₂ := by
    funext c j
    by_cases h : (Payment.rowOrder.symm j).val < 1023
    · simp [h]
    · simp only [h, ↓reduceIte, Pi.add_apply, ← neg_add, ← Finset.sum_add_distrib]
      apply congrArg Neg.neg; apply Finset.sum_congr rfl; intro i _
      cases inactivePhysNK i.castSucc <;> simp
  map_smul' a w := by
    funext c j
    by_cases h : (Payment.rowOrder.symm j).val < 1023
    · simp [h]
    · simp only [h, ↓reduceIte, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_neg, Finset.mul_sum]
      apply congrArg Neg.neg; apply Finset.sum_congr rfl; intro i _
      cases inactivePhysNK i.castSucc <;> simp

/-- NKSPLIT `8,246`-draw free-cell linear map `V M 8246 →ₗ[M] IOP.Witness M`: agrees with
`ZK3.Concrete.freeMap` on all rows `r < 1023` and balances row `1023` over the `809`
NKSPLIT inactive rows (`inactivePhysNK`). -/
def freeMapNK : V2.ZK.V M 8246 →ₗ[M] IOP.Witness M :=
  rebalNK.comp V2.ZK3.Concrete.freeMap

theorem freeMapNK_lt1023 (x : V2.ZK.V M 8246) (c : Fin 27) (r : Fin 1023) :
    freeMapNK x c (Payment.rowOrder r.castSucc) =
      V2.ZK3.Concrete.freeMap x c (Payment.rowOrder r.castSucc) := by
  simp only [freeMapNK, LinearMap.comp_apply, rebalNK, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, Fin.val_castSucc, r.isLt, ↓reduceIte]

theorem freeMapNK_last (x : V2.ZK.V M 8246) (c : Fin 27) :
    freeMapNK x c (Payment.rowOrder (Fin.last 1023)) =
      -(∑ i : Fin 1023, if inactivePhysNK i.castSucc then
          V2.ZK3.Concrete.freeMap x c (Payment.rowOrder i.castSucc) else 0) := by
  simp only [freeMapNK, LinearMap.comp_apply, rebalNK, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte]

/-! ## 2. Monad, shape, cell read/write, and loop helpers -/

private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {v : β}
    (h : (do let a ← x; f a) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  refine Result.cases (motive := fun x => (do let a ← x; f a) = .ok v → ∃ a, x = .ok a ∧ f a = .ok v)
    x ?_ ?_ ?_ h
  · intro a ha; rw [bind_tc_ok] at ha; exact ⟨a, rfl, ha⟩
  · intro e k hk
    cases e with
    | fail err =>
      have heq : Result.vis (.fail err) k = Result.fail err := by
        unfold Result.fail; congr 1; funext x; exact x.elim
      rw [heq, bind_tc_fail] at hk; simp at hk
  · intro hd; rw [bind_tc_div] at hd; simp at hd

private def Trace24Shape (tr : Trace24) : Prop :=
  (∀ c (hc : c < 24), (tr.state.val[c]'(by rw [tr.state.property]; exact hc)).val.length = 1024) ∧
  (∀ c (hc : c < 3), (tr.aux.val[c]'(by rw [tr.aux.property]; exact hc)).val.length = 1024)

private theorem shape_of_wf {tr : Trace24} (h : Trace24WF tr) : Trace24Shape tr :=
  ⟨h.1, h.2.1⟩

private theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (v.val[i.val]'hi) := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) =
    Result.ok (v.val[i.val]'hi)
  rw [List.getElem?_eq_getElem hi]

private theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      Result.ok (v.val[i.val]'hi, v.set i) := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize]
  change (do
    let x ← match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x
    Result.ok (x, v.set i)) = Result.ok (v.val[i.val]'hi, v.set i)
  rw [List.getElem?_eq_getElem hi, bind_ok]

private theorem iter_next_lt_bound (s b : Usize) (hlt : s.val < b.val) (hb : b.val ≤ 1024) :
    ∃ s1 : Usize, s1.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := s, «end» := b } =
        Result.ok (some s, { start := s1, «end» := b }) := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (by
    have : 2048 < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    omega)
  refine ⟨s1, rfl, ?_⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
    core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt' : liftFun2 core.cmp.impls.PartialOrdUsize.lt s b = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact hlt
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt', bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hle : s.val + 1 ≤ UScalar.max .Usize := by
      have hd : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
        simp [UScalar.max, UScalarTy.numBits]
      rw [hd]; rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega
    simp [hle, s1]
  rw [hfc, bind_ok]

private theorem iter_next_done_bound (s b : Usize) (hge : ¬ s.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := b } =
      Result.ok (none, { start := s, «end» := b }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
    core.iter.range.UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s b = Result.ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; omega
  rw [hlt, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem read_cell_ok (tr : Trace24) (hsh : Trace24Shape tr)
    (col row : Usize) (hcol : col.val < 27) (hrow : row.val < 1024) :
    (if col < STATE_COLS_24 then do
        let v1 ← Array.index_usize tr.state col
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v1 row
      else do
        let i6 ← lift (Usize.wrapping_sub col STATE_COLS_24)
        let v1 ← Array.index_usize tr.aux i6
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v1 row) =
      Result.ok (traceCell tr col.val row.val) := by
  by_cases hlt24 : col < STATE_COLS_24
  · have hc24 : col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
    have hlen := hsh.1 col.val hc24
    simp only [hlt24, ↓reduceIte]
    have hidx : Array.index_usize tr.state col =
        Result.ok (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)) := by
      simp [Array.index_usize, List.getElem?_eq_getElem (by rw [tr.state.property]; exact hc24)]
    rw [hidx, bind_ok, vec_index_ok _ row (by omega)]
    congr 1; unfold traceCell
    simp only [hc24, ↓reduceDIte,
      List.getElem?_eq_getElem (by omega : row.val < (tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)).val.length),
      Option.getD_some]
  · have hc24 : ¬ col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
    let i6 := Usize.wrapping_sub col STATE_COLS_24
    have hi6_val : i6.val = col.val - 24 := by
      unfold i6 STATE_COLS_24
      rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
      have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      have h24 : (24#usize).val = 24 := rfl
      rw [h24, show col.val + (2 ^ UScalarTy.Usize.numBits - 24) = (col.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hi3 : i6.val < 3 := by omega
    have hlen := hsh.2 i6.val hi3
    simp only [hlt24, ↓reduceIte, bind_lift]
    have hidx : Array.index_usize tr.aux i6 =
        Result.ok (tr.aux.val[i6.val]'(by rw [tr.aux.property]; exact hi3)) := by
      simp [Array.index_usize, List.getElem?_eq_getElem (by rw [tr.aux.property]; exact hi3)]
    rw [show Usize.wrapping_sub col STATE_COLS_24 = i6 from rfl, hidx, bind_ok, vec_index_ok _ row (by omega)]
    congr 1; unfold traceCell
    simp only [hc24, hcol, ↓reduceDIte]
    have haux_len : tr.aux.val.length = 3 := tr.aux.property
    have heq_v : tr.aux.val[i6.val]'(by omega) =
        tr.aux.val[col.val - 24]'(by omega) := by simp [hi6_val]
    rw [← heq_v, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem write_cell_shape (tr : Trace24) (hsh : Trace24Shape tr)
    (col row : Usize) (hcol : col.val < 27) (hrow : row.val < 1024) (v : M31) :
    ∃ tr' : Trace24,
      (if col < STATE_COLS_24 then do
          let (v1, back) ← Array.index_mut_usize tr.state col
          let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
          Result.ok { tr with state := back (back1 v) }
        else do
          let i ← lift (Usize.wrapping_sub col STATE_COLS_24)
          let (v1, back) ← Array.index_mut_usize tr.aux i
          let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
          Result.ok { tr with aux := back (back1 v) }) = Result.ok tr' ∧
      Trace24Shape tr' ∧
      (∀ c r, c < 27 → r < 1024 →
        traceCell tr' c r = if c = col.val ∧ r = row.val then v else traceCell tr c r) := by
  by_cases hlt24 : col < STATE_COLS_24
  · have hc24 : col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
    have hlen := hsh.1 col.val hc24
    let v1 := tr.state.val[col.val]'(by rw [tr.state.property]; exact hc24)
    have hv1_len : v1.val.length = 1024 := hlen
    let tr' : Trace24 := { tr with state := tr.state.set col (v1.set row v) }
    have hidx : Array.index_mut_usize tr.state col = Result.ok (v1, tr.state.set col) := by
      simp [Array.index_mut_usize, Array.index_usize, v1,
        List.getElem?_eq_getElem (by rw [tr.state.property]; exact hc24)]
    have hvmut := vec_index_mut_ok v1 row (by omega)
    have hcell : ∀ c r, c < 27 → r < 1024 →
        traceCell tr' c r = if c = col.val ∧ r = row.val then v else traceCell tr c r := by
      intro c r hc hr
      unfold traceCell
      by_cases hc' : c < 24
      · simp only [hc', ↓reduceDIte, tr']
        by_cases hceq : c = col.val
        · subst hceq
          have hset : (tr.state.set col (v1.set row v)).val[col.val]'(by rw [(tr.state.set col _).property]; exact hc') =
              v1.set row v := by
            simp [Aeneas.Std.Array.set, List.getElem_set_self]
          rw [hset]
          by_cases hreq : r = row.val
          · subst hreq
            simp [alloc.vec.Vec.set, List.getElem?_set_self (by omega : row.val < v1.val.length)]
          · simp [alloc.vec.Vec.set, List.getElem?_set_ne (Ne.symm hreq), hreq, v1]
        · have hset : (tr.state.set col (v1.set row v)).val[c]'(by rw [(tr.state.set col _).property]; exact hc') =
              tr.state.val[c]'(by rw [tr.state.property]; exact hc') := by
            simp [Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hceq)]
          rw [hset, ite_eq_right (by intro h; exact hceq h.1)]
      · have hne : c ≠ col.val := by omega
        have hnot : ¬ (c = col.val ∧ r = row.val) := fun h => hne h.1
        simp only [hc', hc, ↓reduceDIte, tr', ite_eq_right hnot]
    refine ⟨tr', ?_, ⟨?_, hsh.2⟩, hcell⟩
    · simp only [hlt24, ↓reduceIte]
      rw [hidx, prod_bind_ok, hvmut, prod_bind_ok]
    · intro c hc
      by_cases hceq : c = col.val
      · subst hceq
        have hset : (tr'.state.val[col.val]'(by rw [tr'.state.property]; exact hc)) = v1.set row v := by
          simp [tr', Aeneas.Std.Array.set, List.getElem_set_self]
        rw [hset]; simp [alloc.vec.Vec.set, hv1_len]
      · have hset : (tr'.state.val[c]'(by rw [tr'.state.property]; exact hc)) =
            tr.state.val[c]'(by rw [tr.state.property]; exact hc) := by
          simp [tr', Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hceq)]
        rw [hset]; exact hsh.1 c hc
  · have hc24 : ¬ col.val < 24 := by unfold STATE_COLS_24 at hlt24; exact hlt24
    let i := Usize.wrapping_sub col STATE_COLS_24
    have hi_val : i.val = col.val - 24 := by
      unfold i STATE_COLS_24
      rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
      have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      have h24 : (24#usize).val = 24 := rfl
      rw [h24, show col.val + (2 ^ UScalarTy.Usize.numBits - 24) = (col.val - 24) + 2 ^ UScalarTy.Usize.numBits by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hi3 : i.val < 3 := by omega
    have hlen := hsh.2 i.val hi3
    let v1 := tr.aux.val[i.val]'(by rw [tr.aux.property]; exact hi3)
    have hv1_len : v1.val.length = 1024 := hlen
    let tr' : Trace24 := { tr with aux := tr.aux.set i (v1.set row v) }
    have hidx : Array.index_mut_usize tr.aux i = Result.ok (v1, tr.aux.set i) := by
      simp [Array.index_mut_usize, Array.index_usize, v1,
        List.getElem?_eq_getElem (by rw [tr.aux.property]; exact hi3)]
    have hvmut := vec_index_mut_ok v1 row (by omega)
    have hcell : ∀ c r, c < 27 → r < 1024 →
        traceCell tr' c r = if c = col.val ∧ r = row.val then v else traceCell tr c r := by
      intro c r hc hr
      unfold traceCell
      by_cases hc' : c < 24
      · have hne : c ≠ col.val := by omega
        have hnot : ¬ (c = col.val ∧ r = row.val) := fun h => hne h.1
        simp only [hc', ↓reduceDIte, tr', ite_eq_right hnot]
      · simp only [hc', hc, ↓reduceDIte, tr']
        have haux_len : tr.aux.val.length = 3 := tr.aux.property
        have haux_set_len : (tr.aux.set i (v1.set row v)).val.length = 3 := (tr.aux.set i _).property
        by_cases hceq : c = col.val
        · subst hceq
          have hsub : col.val - 24 = i.val := hi_val.symm
          have hset : (tr.aux.set i (v1.set row v)).val[col.val - 24]'(by omega) =
              v1.set row v := by
            simp [Aeneas.Std.Array.set, hsub, List.getElem_set_self]
          rw [hset]
          by_cases hreq : r = row.val
          · subst hreq
            simp [alloc.vec.Vec.set, List.getElem?_set_self (by omega : row.val < v1.val.length)]
          · simp [alloc.vec.Vec.set, List.getElem?_set_ne (Ne.symm hreq), hreq, v1, hsub]
        · have hne_i : c - 24 ≠ i.val := by omega
          have hset : (tr.aux.set i (v1.set row v)).val[c - 24]'(by omega) =
              tr.aux.val[c - 24]'(by omega) := by
            simp [Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hne_i)]
          rw [hset, ite_eq_right (fun h : c = col.val ∧ r = row.val => hceq h.1)]
    refine ⟨tr', ?_, ⟨hsh.1, ?_⟩, hcell⟩
    · simp only [hlt24, ↓reduceIte, bind_lift]
      rw [show Usize.wrapping_sub col STATE_COLS_24 = i from rfl, hidx, prod_bind_ok, hvmut, prod_bind_ok]
    · intro c hc
      by_cases hceq : c = i.val
      · subst hceq
        have hset : (tr'.aux.val[i.val]'(by rw [tr'.aux.property]; exact hc)) = v1.set row v := by
          simp [tr', Aeneas.Std.Array.set, List.getElem_set_self]
        rw [hset]; simp [alloc.vec.Vec.set, hv1_len]
      · have hset : (tr'.aux.val[c]'(by rw [tr'.aux.property]; exact hc)) =
            tr.aux.val[c]'(by rw [tr.aux.property]; exact hc) := by
          simp [tr', Aeneas.Std.Array.set, List.getElem_set_ne (Ne.symm hceq)]
        rw [hset]; exact hsh.2 c hc

private theorem mask_bit_eval_nk' (s : Usize) (hlt : s.val < 1024) :
    ∃ m : U16, Array.index_usize activeMasksPin8 (Usize.wrapping_shr s 4#u32) = Result.ok m ∧
      ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) = 0#u16 ↔
        isActiveMask24NK s.val = false) := by
  have hshr : (Usize.wrapping_shr s 4#u32).val = s.val / 16 := by
    have hnb : 4 < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    change (s.bv >>> (4 % UScalarTy.Usize.numBits)).toNat = s.val / 16
    rw [Nat.mod_eq_of_lt hnb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hdiv : s.val / 16 < 64 := by omega
  have hlen64 : activeMasksPin8.val.length = 64 := activeMasksPin8.property
  let m := activeMasksPin8.val[s.val / 16]'(by omega)
  refine ⟨m, by
    simp [Array.index_usize, hshr,
      List.getElem?_eq_getElem (by omega : s.val / 16 < activeMasksPin8.val.length), m], ?_⟩
  have hand : (s &&& 15#usize).val = s.val % 16 := by
    rw [UScalar.val_and, show (15#usize).val = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hcast : (UScalar.cast .U32 (s &&& 15#usize)).val = s.val % 16 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      change (s &&& 15#usize).val < 2 ^ 32
      rw [hand]; have := Nat.mod_lt s.val (by decide : 0 < 16); omega)]
    exact hand
  have hshl : (U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))).val = 2 ^ (s.val % 16) := by
    have hm16 : s.val % 16 < 16 := Nat.mod_lt _ (by decide)
    change ((1#u16).bv <<< ((UScalar.cast .U32 (s &&& 15#usize)).val % 16)).toNat = 2 ^ (s.val % 16)
    rw [hcast, Nat.mod_eq_of_lt hm16, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (1 * 2 ^ (s.val % 16)) % 2 ^ 16 = 2 ^ (s.val % 16)
    rw [one_mul]
    exact Nat.mod_eq_of_lt (by
      have : 2 ^ (s.val % 16) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
  have hval_zero : ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) = 0#u16) ↔
      ((m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))).val = 0) :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_eq_imp _ _ h⟩
  rw [hval_zero, UScalar.val_and, hshl, Nat.and_two_pow]
  unfold isActiveMask24NK
  rw [dite_eq_left hdiv]
  dsimp only
  have htb : m.val.testBit (s.val % 16) = (((m.val >>> (s.val % 16)) % 2) == 1) := by
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
    cases h2 : (m.val >>> (s.val % 16)) % 2 with
    | zero => rfl
    | succ k =>
      have : (m.val >>> (s.val % 16)) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hk : k = 0 := by omega
      subst hk; rfl
  rw [htb]
  cases hmod : (m.val >>> (s.val % 16)) % 2 with
  | zero => simp
  | succ k =>
    have : (m.val >>> (s.val % 16)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; simp

private theorem write_cell_cont {α : Type} (tr tr_n : Trace24) (col row : Usize) (v : M31)
    (wrap : Trace24 → α)
    (hw : (if col < STATE_COLS_24 then do
        let (v1, back) ← Array.index_mut_usize tr.state col
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
        Result.ok { tr with state := back (back1 v) }
      else do
        let i ← lift (Usize.wrapping_sub col STATE_COLS_24)
        let (v1, back) ← Array.index_mut_usize tr.aux i
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
        Result.ok { tr with aux := back (back1 v) }) = Result.ok tr_n) :
    (if col < STATE_COLS_24 then do
        let (v1, back) ← Array.index_mut_usize tr.state col
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
        Result.ok (wrap { tr with state := back (back1 v) })
      else do
        let i ← lift (Usize.wrapping_sub col STATE_COLS_24)
        let (v1, back) ← Array.index_mut_usize tr.aux i
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 row
        Result.ok (wrap { tr with aux := back (back1 v) })) = Result.ok (wrap tr_n) := by
  by_cases h24 : col < STATE_COLS_24
  · simp only [h24, ↓reduceIte] at hw ⊢
    obtain ⟨⟨v1, back⟩, hi, hw⟩ := bind_eq_ok hw
    obtain ⟨⟨_, back1⟩, hm, hw⟩ := bind_eq_ok hw
    rw [hi, prod_bind_ok, hm, prod_bind_ok]
    have := Result.ok_injective hw; subst this; rfl
  · simp only [h24, ↓reduceIte, bind_lift] at hw ⊢
    obtain ⟨⟨v1, back⟩, hi, hw⟩ := bind_eq_ok hw
    obtain ⟨⟨_, back1⟩, hm, hw⟩ := bind_eq_ok hw
    rw [hi, prod_bind_ok, hm, prod_bind_ok]
    have := Result.ok_injective hw; subst this; rfl

/-- Inner draw loop `apply_hiding_noise_24_loop0_loop0` depends only on rows `< 1023`,
modifies only column `col` at rows `< 1023`, preserves `Trace24Shape`, and preserves row `1023`. -/
private theorem noise_loop0_loop0_congr_lt1023 {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (seed : Block) (col : Usize) (hcol : col.val < 27)
    (s : Usize) (hs : s.val ≤ 1023) (cnt : U64)
    (tr₁ tr₂ tr₁' : Trace24) (cnt' : U64)
    (hsh₁ : Trace24Shape tr₁) (hsh₂ : Trace24Shape tr₂)
    (hagree : ∀ c r, c < 27 → r < 1023 → traceCell tr₁ c r = traceCell tr₂ c r)
    (hrun₁ : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0
      inst { start := s, «end» := 1023#usize } tr₁ hash seed cnt col = Result.ok (tr₁', cnt')) :
    ∃ tr₂' : Trace24,
      AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0
        inst { start := s, «end» := 1023#usize } tr₂ hash seed cnt col = Result.ok (tr₂', cnt') ∧
      Trace24Shape tr₁' ∧ Trace24Shape tr₂' ∧
      (∀ c r, c < 27 → r < 1023 → traceCell tr₁' c r = traceCell tr₂' c r) ∧
      (∀ c r, c < 27 → c ≠ col.val → r < 1024 → traceCell tr₁' c r = traceCell tr₁ c r) ∧
      (∀ c, c < 27 → traceCell tr₂' c 1023 = traceCell tr₂ c 1023) := by
  generalize hrem : 1023 - s.val = rem
  induction rem generalizing s cnt tr₁ tr₂ with
  | zero =>
    have hs1023 : s.val = 1023 := by omega
    have hdone : ∀ tr, AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0
        inst { start := s, «end» := 1023#usize } tr hash seed cnt col = Result.ok (tr, cnt) := by
      intro tr
      have hbody : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body
          inst hash seed col { start := s, «end» := 1023#usize } tr cnt =
          Result.ok (ControlFlow.done (tr, cnt)) := by
        unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body
        rw [iter_next_done_bound s 1023#usize (by change ¬ s.val < 1023; omega), prod_bind_ok]
      unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0
      rw [loop]; dsimp only; rw [hbody, bind_ok]
    have hpair := Prod.mk.inj (Result.ok_injective ((hdone tr₁).symm.trans hrun₁))
    rcases hpair with ⟨rfl, rfl⟩
    exact ⟨tr₂, hdone tr₂, hsh₁, hsh₂, hagree, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    have hlt : s.val < 1023 := by omega
    obtain ⟨s1, hs1, hnext⟩ := iter_next_lt_bound s 1023#usize hlt (by decide)
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 at hrun₁
    rw [loop] at hrun₁
    dsimp only at hrun₁
    obtain ⟨cf_step, hstep_eq, hrun₁⟩ := bind_eq_ok hrun₁
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body at hstep_eq
    rw [hnext, prod_bind_ok] at hstep_eq; dsimp only at hstep_eq
    obtain ⟨b, hbf, hstep_eq⟩ := bind_eq_ok hstep_eq
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep_eq
      have hcf := Result.ok_injective hstep_eq
      subst hcf
      dsimp only at hrun₁
      obtain ⟨tr₂', hrun₂, hsh₁', hsh₂', hag', hoth', h1023'⟩ :=
        ih s1 (by omega) cnt tr₁ tr₂ hsh₁ hsh₂ hagree hrun₁ (by omega)
      refine ⟨tr₂', ?_, hsh₁', hsh₂', hag', hoth', h1023'⟩
      have hbody : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body
          inst hash seed col { start := s, «end» := 1023#usize } tr₂ cnt =
          Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, tr₂, cnt)) := by
        unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hbf, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0
      rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hrun₂
    | true =>
      simp only [↓reduceIte] at hstep_eq
      obtain ⟨⟨v, cnt1⟩, hdraw, hstep_eq⟩ := bind_eq_ok hstep_eq
      obtain ⟨tr₁_next, hw₁, hsh₁_n, hc₁⟩ := write_cell_shape tr₁ hsh₁ col s hcol (by omega) v
      obtain ⟨tr₂_next, hw₂, hsh₂_n, hc₂⟩ := write_cell_shape tr₂ hsh₂ col s hcol (by omega) v
      let wrap : Trace24 → ControlFlow ((core.ops.range.Range Usize) × Trace24 × U64) (Trace24 × U64) :=
        fun t => ControlFlow.cont ({ start := s1, «end» := 1023#usize }, t, cnt1)
      have hs1_eq := write_cell_cont tr₁ tr₁_next col s v wrap hw₁
      have hs2_eq := write_cell_cont tr₂ tr₂_next col s v wrap hw₂
      have hcf := Result.ok_injective (hs1_eq.symm.trans hstep_eq)
      subst hcf
      dsimp only [wrap] at hrun₁
      have hagree_n : ∀ c r, c < 27 → r < 1023 → traceCell tr₁_next c r = traceCell tr₂_next c r := by
        intro c r hc hr
        rw [hc₁ c r hc (by omega), hc₂ c r hc (by omega)]
        split_ifs
        · rfl
        · exact hagree c r hc hr
      obtain ⟨tr₂', hrun₂, hsh₁', hsh₂', hag', hoth', h1023'⟩ :=
        ih s1 (by omega) cnt1 tr₁_next tr₂_next hsh₁_n hsh₂_n hagree_n hrun₁ (by omega)
      refine ⟨tr₂', ?_, hsh₁', hsh₂', hag', ?_, ?_⟩
      · have hbody : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body
            inst hash seed col { start := s, «end» := 1023#usize } tr₂ cnt =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, tr₂_next, cnt1)) := by
          unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hbf, bind_ok]; simp only [↓reduceIte]
          rw [hdraw, prod_bind_ok]
          exact hs2_eq
        unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0
        rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hrun₂
      · intro c r hc hne hr
        rw [hoth' c r hc hne hr, hc₁ c r hc hr, ite_eq_right (by intro h; exact hne h.1)]
      · intro c hc
        rw [h1023' c hc, hc₂ c 1023 hc (by decide), ite_eq_right (by intro h; omega)]

/-- Refinement of `AspisV2ProverPin8`'s `apply_hiding_noise_24_loop0_loop1`: sums
`traceCell tr col r` over all `r ∈ s..1022` with `!isActiveMask24NK r` (809 inactive rows). -/
private theorem noise_loop0_loop1_refines_nk
    (tr : Trace24) (hsh : Trace24Shape tr) (col : Usize) (hcol : col.val < 27)
    (hcanon : ∀ r, r < 1023 → (traceCell tr col.val r).val < 2147483647)
    (s : Usize) (hs : s.val ≤ 1023) (acc : M31) (hacc_c : acc.val < 2147483647) :
    ∃ sum_out : M31,
      AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1
        { start := s, «end» := 1023#usize } tr col acc = Result.ok (tr, sum_out) ∧
      sum_out.val < 2147483647 ∧
      absM31 sum_out = absM31 acc +
        ∑ r ∈ (Finset.Ico s.val 1023).filter (fun r => !isActiveMask24NK r),
          absM31 (traceCell tr col.val r) := by
  generalize hrem : 1023 - s.val = rem
  induction rem generalizing s acc with
  | zero =>
    have hs1023 : s.val = 1023 := by omega
    refine ⟨acc, ?_, hacc_c, by simp [hs1023]⟩
    have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
        tr col { start := s, «end» := 1023#usize } acc = Result.ok (ControlFlow.done (tr, acc)) := by
      unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
      rw [iter_next_done_bound s 1023#usize (by change ¬ s.val < 1023; omega), prod_bind_ok]
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1
    rw [loop]; dsimp only; rw [hbody, bind_ok]
  | succ rem ih =>
    have hlt : s.val < 1023 := by omega
    obtain ⟨s1, hs1, hnext⟩ := iter_next_lt_bound s 1023#usize hlt (by decide)
    obtain ⟨m, hm_ok, hm_iff⟩ := mask_bit_eval_nk' s (by omega)
    have hIco : Finset.Ico s.val 1023 = insert s.val (Finset.Ico s1.val 1023) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, hs1]; omega
    have hnotmem : s.val ∉ Finset.Ico s1.val 1023 := by simp [hs1]
    cases hact : isActiveMask24NK s.val with
    | true =>
      have hne0 : (m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) ≠ 0#u16 := by
        intro h0; have := hm_iff.mp h0; rw [hact] at this; cases this
      obtain ⟨sum_out, hloop, hc, hv⟩ := ih s1 (by omega) acc hacc_c (by omega)
      refine ⟨sum_out, ?_, hc, ?_⟩
      · have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
            tr col { start := s, «end» := 1023#usize } acc =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, acc)) := by
          unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
            ite_eq_right hne0]
        unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1
        rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
      · rw [hv, hIco, Finset.filter_insert]; simp [hact]
    | false =>
      have heq0 : (m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) = 0#u16 :=
        hm_iff.mpr hact
      have hread := read_cell_ok tr hsh col s hcol (by omega)
      obtain ⟨acc1, hadd, hacc1_c, hacc1_v⟩ := m31_add_refines acc (traceCell tr col.val s.val) hacc_c (hcanon s.val hlt)
      obtain ⟨sum_out, hloop, hc, hv⟩ := ih s1 (by omega) acc1 hacc1_c (by omega)
      refine ⟨sum_out, ?_, hc, ?_⟩
      · have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
            tr col { start := s, «end» := 1023#usize } acc =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 1023#usize }, acc1)) := by
          unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [bind_lift, hm_ok, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift,
            ite_eq_left heq0, eq_aspis_statement_pool_v1_f5w24_trace_STATE_COLS_24,
            hread, bind_ok, eq_aspis_core_field_M31_add, hadd, bind_ok]
        unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1
        rw [loop]; dsimp only; rw [hbody, bind_ok]; exact hloop
      · rw [hv, hacc1_v, hIco, Finset.filter_insert]
        have hnotmem' : s.val ∉ (Finset.Ico s1.val 1023).filter (fun r => !isActiveMask24NK r) := by
          intro hm; exact hnotmem (Finset.mem_filter.mp hm).1
        simp only [hact, Bool.not_false, ↓reduceIte, Finset.sum_insert hnotmem']
        ring

/-- PIN-7 `apply_hiding_noise_24_loop0_loop1` leaves `trace` unchanged whenever it succeeds. -/
private theorem pin7_loop1_preserves_trace
    (tr : Trace24) (col s : Usize) (hs : s.val ≤ 1023) (acc : M31)
    (tr' : Trace24) (sum_out : M31)
    (h : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1
      { start := s, «end» := 1023#usize } tr col acc = Result.ok (tr', sum_out)) :
    tr' = tr := by
  generalize hrem : 1023 - s.val = rem
  induction rem generalizing s acc with
  | zero =>
    have hbody : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
        tr col { start := s, «end» := 1023#usize } acc = Result.ok (ControlFlow.done (tr, acc)) := by
      unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body
      rw [iter_next_done_bound s 1023#usize (by change ¬ s.val < 1023; omega), prod_bind_ok]
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1 at h
    rw [loop] at h; dsimp only at h; rw [hbody, bind_ok] at h
    exact (Prod.mk.inj (Result.ok_injective h)).1.symm
  | succ rem ih =>
    have hlt : s.val < 1023 := by omega
    obtain ⟨s1, hs1, hnext⟩ := iter_next_lt_bound s 1023#usize hlt (by decide)
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1 at h
    rw [loop] at h; dsimp only at h
    obtain ⟨cf_step, hstep_eq, h⟩ := bind_eq_ok h
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop1.body at hstep_eq
    rw [hnext, prod_bind_ok] at hstep_eq; dsimp only at hstep_eq
    rw [bind_lift] at hstep_eq
    obtain ⟨m, _, hstep_eq⟩ := bind_eq_ok hstep_eq
    rw [bind_lift, bind_lift, bind_lift, bind_lift] at hstep_eq
    by_cases hzero : (m &&& U16.wrapping_shl 1#u16 (UScalar.cast .U32 (s &&& 15#usize))) = 0#u16
    · rw [ite_eq_left hzero] at hstep_eq
      obtain ⟨v, _, hstep_eq⟩ := bind_eq_ok hstep_eq
      obtain ⟨acc1, _, hstep_eq⟩ := bind_eq_ok hstep_eq
      have hcf := Result.ok_injective hstep_eq
      subst hcf
      exact ih s1 (by omega) acc1 h (by omega)
    · rw [ite_eq_right hzero] at hstep_eq
      have hcf := Result.ok_injective hstep_eq
      subst hcf
      exact ih s1 (by omega) acc h (by omega)

private theorem trace_rows_sub_one : Usize.wrapping_sub TRACE_ROWS_24 1#usize = 1023#usize := by
  unfold TRACE_ROWS_24
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have hsz : 1024 < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have h1024 : (1024#usize).val = 1024 := rfl
  have h1 : (1#usize).val = 1 := rfl
  rw [h1024, h1, show 1024 + (2 ^ UScalarTy.Usize.numBits - 1) = 1023 + 2 ^ UScalarTy.Usize.numBits by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem write_cell_1023_cont {α : Type} (tr tr_n : Trace24) (col : Usize) (bal : M31)
    (wrap : Trace24 → α)
    (hw : (if col < STATE_COLS_24 then do
        let (v1, back) ← Array.index_mut_usize tr.state col
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 1023#usize
        Result.ok { tr with state := back (back1 bal) }
      else do
        let i ← lift (Usize.wrapping_sub col STATE_COLS_24)
        let (v1, back) ← Array.index_mut_usize tr.aux i
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 1023#usize
        Result.ok { tr with aux := back (back1 bal) }) = Result.ok tr_n) :
    (if col < STATE_COLS_24 then do
        let (v1, back) ← Array.index_mut_usize tr.state col
        let i2 ← lift 1023#usize
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 i2
        Result.ok (wrap { tr with state := back (back1 bal) })
      else do
        let i ← lift (Usize.wrapping_sub col STATE_COLS_24)
        let (v1, back) ← Array.index_mut_usize tr.aux i
        let i3 ← lift 1023#usize
        let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice M31) v1 i3
        Result.ok (wrap { tr with aux := back (back1 bal) })) = Result.ok (wrap tr_n) := by
  have h1 := write_cell_cont tr tr_n col 1023#usize bal wrap hw
  by_cases h24 : col < STATE_COLS_24
  · simp only [h24, ↓reduceIte, bind_lift] at h1 ⊢
    exact h1
  · simp only [h24, ↓reduceIte, bind_lift] at h1 ⊢
    exact h1

/-- Earlier columns `c < t` at rows `< 1023` are untouched by `apply_hiding_noise_24_loop0`
starting at column `t`. -/
private theorem pin7_loop0_preserves_prev_col {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (seed : Block) (c0 : Usize) (hc0 : c0.val < 27)
    (t : Usize) (ht : t.val ≤ 27) (hct : c0.val < t.val) (k : U64)
    (u tr_fin : Trace24) (hshu : Trace24Shape u)
    (hru : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
      inst { start := t, «end» := 27#usize } u hash seed k = Result.ok tr_fin) :
    ∀ r, r < 1023 → traceCell u c0.val r = traceCell tr_fin c0.val r := by
  generalize hrm : 27 - t.val = rm
  induction rm generalizing t k u with
  | zero =>
    have hbody : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
        inst hash seed { start := t, «end» := 27#usize } u k = Result.ok (ControlFlow.done u) := by
      unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
      rw [iter_next_done_bound t 27#usize (by change ¬ t.val < 27; omega), prod_bind_ok]
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0 at hru
    rw [loop] at hru; dsimp only at hru; rw [hbody, bind_ok] at hru
    have := Result.ok_injective hru
    subst this; intro _ _; rfl
  | succ rm ih =>
    have htlt : t.val < 27 := by omega
    obtain ⟨t1, ht1, hnt⟩ := iter_next_lt_bound t 27#usize htlt (by decide)
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0 at hru
    rw [loop] at hru; dsimp only at hru
    obtain ⟨cf_step, hstep_eq, hru⟩ := bind_eq_ok hru
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body at hstep_eq
    rw [hnt, prod_bind_ok] at hstep_eq; dsimp only at hstep_eq
    rw [trace_rows_sub_one, bind_lift] at hstep_eq
    obtain ⟨⟨ua, k1⟩, ha0, hstep_eq⟩ := bind_eq_ok hstep_eq
    simp only [Aeneas.Std.uncurry] at hstep_eq
    obtain ⟨_, _, hshua, _, _, hoth_u, _⟩ :=
      noise_loop0_loop0_congr_lt1023 inst hash seed t htlt 0#usize (by decide) k u u ua k1
        hshu hshu (fun _ _ _ _ => rfl) ha0
    rw [bind_lift] at hstep_eq
    obtain ⟨⟨ub, inb⟩, ha1, hstep_eq⟩ := bind_eq_ok hstep_eq
    simp only [Aeneas.Std.uncurry] at hstep_eq
    have hub : ub = ua := pin7_loop1_preserves_trace ua t 0#usize (by decide) M31.ZERO ub inb ha1
    rw [hub] at hstep_eq
    obtain ⟨balu, _, hstep_eq⟩ := bind_eq_ok hstep_eq
    obtain ⟨uc, hwu, hshuc, hcu⟩ := write_cell_shape ua hshua t 1023#usize htlt (by decide) balu
    let wrap : Trace24 → ControlFlow ((core.ops.range.Range Usize) × Trace24 × U64) Trace24 :=
      fun z => ControlFlow.cont ({ start := t1, «end» := 27#usize }, z, k1)
    have hswu := write_cell_1023_cont ua uc t balu wrap hwu
    have hcf := Result.ok_injective (hswu.symm.trans hstep_eq)
    subst hcf
    dsimp only [wrap] at hru
    intro r hr
    have h1 := ih t1 (by omega) (by omega) k1 uc hshuc hru (by omega) r hr
    rw [← h1, hcu c0.val r hc0 (by omega), ite_eq_right (by intro h; omega),
      hoth_u c0.val r hc0 (by omega) (by omega)]

/-- Outer-loop lockstep simulation between PIN-7 `apply_hiding_noise_24_loop0` and
PIN-8 `apply_hiding_noise_24_loop0`: every cell `(c, r)` with `r < 1023` is identical,
and every column `c ≥ s` sets row `1023` to minus the sum over the `809` NKSPLIT inactive rows. -/
private theorem noise_loop0_lockstep_nk {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (seed : Block) (s : Usize) (hs : s.val ≤ 27) (cnt : U64)
    (tr₁ tr₂ tr₁_fin : Trace24)
    (hsh₁ : Trace24Shape tr₁) (hsh₂ : Trace24Shape tr₂)
    (hagree : ∀ c r, c < 27 → r < 1023 → traceCell tr₁ c r = traceCell tr₂ c r)
    (hprev : ∀ c, c < s.val → (traceCell tr₂ c 1023).val < 2147483647 ∧
      absM31 (traceCell tr₂ c 1023) =
        -(∑ r ∈ (Finset.range 1023).filter (fun r => !isActiveMask24NK r), absM31 (traceCell tr₂ c r)))
    (hrun₁ : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
      inst { start := s, «end» := 27#usize } tr₁ hash seed cnt = Result.ok tr₁_fin)
    (hwf_fin : Trace24WF tr₁_fin) :
    ∃ tr₂_fin : Trace24,
      AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
        inst { start := s, «end» := 27#usize } tr₂ hash seed cnt = Result.ok tr₂_fin ∧
      Trace24WF tr₂_fin ∧
      (∀ c r, c < 27 → r < 1023 → traceCell tr₂_fin c r = traceCell tr₁_fin c r) ∧
      (∀ c, c < 27 →
        absM31 (traceCell tr₂_fin c 1023) =
          -(∑ r ∈ (Finset.range 1023).filter (fun r => !isActiveMask24NK r),
              absM31 (traceCell tr₂_fin c r))) := by
  generalize hrem : 27 - s.val = rem
  induction rem generalizing s cnt tr₁ tr₂ with
  | zero =>
    have hs27 : s.val = 27 := by omega
    have hdone₁ : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
        inst { start := s, «end» := 27#usize } tr₁ hash seed cnt = Result.ok tr₁ := by
      have hbody : AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
          inst hash seed { start := s, «end» := 27#usize } tr₁ cnt = Result.ok (ControlFlow.done tr₁) := by
        unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
        rw [iter_next_done_bound s 27#usize (by change ¬ s.val < 27; omega), prod_bind_ok]
      unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
      rw [loop]; dsimp only; rw [hbody, bind_ok]
    have hdone₂ : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
        inst { start := s, «end» := 27#usize } tr₂ hash seed cnt = Result.ok tr₂ := by
      have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
          inst hash seed { start := s, «end» := 27#usize } tr₂ cnt = Result.ok (ControlFlow.done tr₂) := by
        unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
        rw [iter_next_done_bound s 27#usize (by change ¬ s.val < 27; omega), prod_bind_ok]
      unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
      rw [loop]; dsimp only; rw [hbody, bind_ok]
    have htr1_eq : tr₁ = tr₁_fin := Result.ok_injective (hdone₁.symm.trans hrun₁)
    subst htr1_eq
    refine ⟨tr₂, hdone₂, ⟨hsh₂.1, hsh₂.2, fun c r hc hr => ?_⟩, fun c r hc hr => (hagree c r hc hr).symm,
      fun c hc => (hprev c (by omega)).2⟩
    by_cases hr1023 : r < 1023
    · rw [← hagree c r hc hr1023]; exact hwf_fin.2.2 c r hc hr
    · have hr_eq : r = 1023 := by omega
      subst hr_eq; exact (hprev c (by omega)).1
  | succ rem ih =>
    have hlt : s.val < 27 := by omega
    obtain ⟨s1, hs1, hnext⟩ := iter_next_lt_bound s 27#usize hlt (by decide)
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0 at hrun₁
    rw [loop] at hrun₁; dsimp only at hrun₁
    obtain ⟨cf_step, hstep_eq, hrun₁⟩ := bind_eq_ok hrun₁
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body at hstep_eq
    rw [hnext, prod_bind_ok] at hstep_eq; dsimp only at hstep_eq
    rw [trace_rows_sub_one, bind_lift] at hstep_eq
    obtain ⟨⟨tr₁_a, cnt1⟩, h0, hstep_eq⟩ := bind_eq_ok hstep_eq
    simp only [Aeneas.Std.uncurry] at hstep_eq
    obtain ⟨tr₂_a, h0_2, hsh₁_a, hsh₂_a, hag_a, hoth_a, h1023_a⟩ :=
      noise_loop0_loop0_congr_lt1023 inst hash seed s hlt 0#usize (by decide) cnt tr₁ tr₂ tr₁_a cnt1
        hsh₁ hsh₂ hagree h0
    rw [bind_lift] at hstep_eq
    obtain ⟨⟨tr₁_b, inact₁⟩, h1, hstep_eq⟩ := bind_eq_ok hstep_eq
    simp only [Aeneas.Std.uncurry] at hstep_eq
    have htr1b : tr₁_b = tr₁_a := pin7_loop1_preserves_trace tr₁_a s 0#usize (by decide) M31.ZERO tr₁_b inact₁ h1
    rw [htr1b] at hstep_eq
    obtain ⟨bal₁, _, hstep_eq⟩ := bind_eq_ok hstep_eq
    obtain ⟨tr₁_c, hw₁, hsh₁_c, hc₁⟩ := write_cell_shape tr₁_a hsh₁_a s 1023#usize hlt (by decide) bal₁
    let wrap : Trace24 → ControlFlow ((core.ops.range.Range Usize) × Trace24 × U64) Trace24 :=
      fun z => ControlFlow.cont ({ start := s1, «end» := 27#usize }, z, cnt1)
    have hsw1 := write_cell_1023_cont tr₁_a tr₁_c s bal₁ wrap hw₁
    have hcf := Result.ok_injective (hsw1.symm.trans hstep_eq)
    subst hcf
    dsimp only [wrap] at hrun₁
    have hcanon_s : ∀ r, r < 1023 → (traceCell tr₂_a s.val r).val < 2147483647 := by
      intro r hr
      rw [← hag_a s.val r hlt hr]
      have hstay := pin7_loop0_preserves_prev_col inst hash seed s hlt s1 (by omega) (by omega)
        cnt1 tr₁_c tr₁_fin hsh₁_c hrun₁ r hr
      rw [hc₁ s.val r hlt (by omega), ite_eq_right (by intro h; have h2 : r = 1023 := h.2; omega)] at hstay
      rw [hstay]
      exact hwf_fin.2.2 s.val r hlt (by omega)
    have hzero_c : M31.ZERO.val < 2147483647 := by unfold M31.ZERO; decide
    have hzero_v : absM31 M31.ZERO = 0 := by unfold M31.ZERO absM31; rfl
    obtain ⟨inact₂, h1_2, hin2_c, hin2_v⟩ :=
      noise_loop0_loop1_refines_nk tr₂_a hsh₂_a s hlt hcanon_s 0#usize (by decide) M31.ZERO hzero_c
    obtain ⟨bal₂, hbal2_eq, hbal2_c, hbal2_v⟩ := m31_sub_refines M31.ZERO inact₂ hzero_c hin2_c
    obtain ⟨tr₂_c, hw₂, hsh₂_c, hc₂⟩ := write_cell_shape tr₂_a hsh₂_a s 1023#usize hlt (by decide) bal₂
    have hsw2 := write_cell_1023_cont tr₂_a tr₂_c s bal₂ wrap hw₂
    have hagree_c : ∀ c r, c < 27 → r < 1023 → traceCell tr₁_c c r = traceCell tr₂_c c r := by
      intro c r hc hr
      rw [hc₁ c r hc (by omega), hc₂ c r hc (by omega),
        ite_eq_right (by intro h; have h2 : r = 1023 := h.2; omega),
        ite_eq_right (by intro h; have h2 : r = 1023 := h.2; omega)]
      exact hag_a c r hc hr
    have hprev_c : ∀ c, c < s1.val → (traceCell tr₂_c c 1023).val < 2147483647 ∧
        absM31 (traceCell tr₂_c c 1023) =
          -(∑ r ∈ (Finset.range 1023).filter (fun r => !isActiveMask24NK r), absM31 (traceCell tr₂_c c r)) := by
      intro c hc
      by_cases hcs : c = s.val
      · subst hcs
        have h1023u : (1023#usize).val = 1023 := rfl
        rw [hc₂ s.val 1023 hlt (by decide), ite_eq_left ⟨rfl, h1023u.symm⟩]
        refine ⟨hbal2_c, ?_⟩
        rw [hbal2_v, hzero_v, zero_sub, hin2_v, hzero_v, zero_add]
        have h0u : (0#usize).val = 0 := rfl
        rw [h0u, Nat.Ico_zero_eq_range]
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        have hr1023 : r < 1023 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        rw [hc₂ s.val r hlt (by omega), ite_eq_right (by intro h; have h2 : r = 1023 := h.2; omega)]
      · have hclt : c < s.val := by omega
        have hclt27 : c < 27 := by omega
        rw [hc₂ c 1023 hclt27 (by decide), ite_eq_right (by intro h; exact hcs h.1), h1023_a c hclt27]
        refine ⟨(hprev c hclt).1, ?_⟩
        rw [(hprev c hclt).2]
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        have hr1023 : r < 1023 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        rw [hc₂ c r hclt27 (by omega), ite_eq_right (by intro h; exact hcs h.1),
          ← hag_a c r hclt27 hr1023, hoth_a c r hclt27 hcs (by omega), hagree c r hclt27 hr1023]
    obtain ⟨tr₂_fin, hrun₂, hwf₂, hag_fin, hbal_fin⟩ :=
      ih s1 (by omega) cnt1 tr₁_c tr₂_c hsh₁_c hsh₂_c hagree_c hprev_c hrun₁ (by omega)
    refine ⟨tr₂_fin, ?_, hwf₂, hag_fin, hbal_fin⟩
    have hbody₂ : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
        inst hash seed { start := s, «end» := 27#usize } tr₂ cnt =
        Result.ok (ControlFlow.cont ({ start := s1, «end» := 27#usize }, tr₂_c, cnt1)) := by
      unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0.body
      rw [hnext, prod_bind_ok]; dsimp only
      rw [eq_aspis_statement_pool_v1_f5w24_trace_TRACE_ROWS_24, trace_rows_sub_one, bind_lift,
        eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0,
        h0_2, prod_bind_ok, bind_lift, eq_aspis_core_field_M31_ZERO,
        h1_2, prod_bind_ok, eq_aspis_core_field_M31_sub, hbal2_eq, bind_ok,
        eq_aspis_statement_pool_v1_f5w24_trace_STATE_COLS_24]
      exact hsw2
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0
    rw [loop]; dsimp only; rw [hbody₂, bind_ok]; exact hrun₂

/-! ## 3. Headline `apply_hiding_noise_24` refinement on V2-PIN-8 -/

private theorem base_cols_24_ok_nk :
    AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.BASE_COLS_24 = Result.ok 27#usize := by
  unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.BASE_COLS_24
    AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.STATE_COLS_24
    AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.AUX_COLS_24
  change UScalar.tryMk .Usize ((24#usize).val + (3#usize).val) = Result.ok 27#usize
  have hlt : (24#usize).val + (3#usize).val < 2 ^ UScalarTy.Usize.numBits := by
    have hsz : 27 < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    exact hsz
  have hcb : UScalar.check_bounds .Usize ((24#usize).val + (3#usize).val) = true := by
    unfold UScalar.check_bounds; simp only [decide_eq_true_eq]; exact hlt
  simp only [UScalar.tryMk, UScalar.tryMkOpt, hcb, ↓reduceDIte, Result.ofOption]; rfl

/-- Headline refinement of `AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24`:
identical to PIN-7 on all `8,246` free cells and all constrained cells at rows `< 1023`, and
balances row `1023` of every column over the `809` NKSPLIT inactive rows (`inactivePhysNK`). -/
theorem apply_hiding_noise_24_full_refines_nk {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O)
    (seed : Block) (tr : Trace24) (hwf : Trace24WF tr)
    (ms : List M) (cnt_end : ℕ)
    (hseq : rustRunningSeq O seed 8246 0 = some (ms, cnt_end)) :
    ∃ tr' : Trace24,
      AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24 inst tr hash seed = Result.ok tr' ∧
      Trace24WF tr' ∧
      (∀ c r, c < 27 → r < 1023 →
        if isFreeCell r c = true then
          absM31 (traceCell tr' c r) = ms[freeCellIndex c r]?.getD 0
        else
          traceCell tr' c r = traceCell tr c r) ∧
      (∀ c, c < 27 →
        (∑ r : Fin 1024, if inactivePhysNK r then absM31 (traceCell tr' c r.val) else 0) = 0) := by
  obtain ⟨tr₁, hrun₁, hwf₁, hcells₁, _, _⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO seed tr hwf ms cnt_end hseq
  unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24 at hrun₁
  rw [base_cols_24_ok_nk, bind_ok] at hrun₁
  obtain ⟨tr₂, hloop₂, hwf₂, hag, hbal⟩ :=
    noise_loop0_lockstep_nk inst hash seed 0#usize (by decide) 0#u64 tr tr tr₁
      (shape_of_wf hwf) (shape_of_wf hwf) (fun _ _ _ _ => rfl)
      (fun c hc => by change c < 0 at hc; omega) hrun₁ hwf₁
  refine ⟨tr₂, ?_, hwf₂, ?_, ?_⟩
  · unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24
    rw [eq_aspis_statement_pool_v1_f5w24_trace_BASE_COLS_24, base_cols_24_ok_nk, bind_ok]
    exact hloop₂
  · intro c r hc hr
    rw [hag c r hc hr]
    exact hcells₁ c r hc hr
  · intro c hc
    rw [Fin.sum_univ_castSucc, ite_eq_left inactivePhysNK_last, Fin.val_last, hbal c hc]
    have hsum_eq : (∑ i : Fin 1023, if inactivePhysNK i.castSucc = true then
          absM31 (traceCell tr₂ c i.castSucc.val) else 0) =
        ∑ r ∈ (Finset.range 1023).filter (fun r => !isActiveMask24NK r), absM31 (traceCell tr₂ c r) := by
      rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [inactivePhysNK_eq_not_active i.castSucc]
      rfl
    rw [hsum_eq, add_neg_cancel]

/-- Exact cell-by-cell agreement between `AspisV2ProverPin8.apply_hiding_noise_24` and
`coeffWitness (logicalRows (cleanRowsNK (rawRows tr))) + freeMapNK x`. -/
theorem apply_hiding_noise_matches_freeMap_nk {H : Type}
    (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (seed : Block)
    (ms : List M) (cnt : ℕ) (seq : rustRunningSeq O seed 8246 0 = some (ms, cnt))
    (tr : Trace24) (wf : Trace24WF tr) :
    let x : V2.ZK.V M 8246 := fun j => ms[(rustToModelOrder.symm j).val]?.getD 0
    ∃ u, AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24 inst tr hash seed = Result.ok u ∧
      Trace24WF u ∧
      ∀ c r, rawRows u c r = (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))) +
        freeMapNK x) c (Payment.rowOrder r) := by
  intro x
  obtain ⟨u, hrun, hwf_u, hcells_u, hbal_u⟩ :=
    apply_hiding_noise_24_full_refines_nk inst hash O hO seed tr wf ms cnt seq
  obtain ⟨u7, hrun7, _, hcells7_free⟩ :=
    apply_hiding_noise_matches_freeMap inst hash O hO seed ms cnt seq tr wf
  obtain ⟨u7', hrun7', _, hcells7', _, _⟩ :=
    apply_hiding_noise_24_full_refines inst hash O hO seed tr wf ms cnt seq
  have hu7_eq : u7 = u7' := Result.ok_injective (hrun7.symm.trans hrun7')
  subst hu7_eq
  have hlt1023 : ∀ c (r : Fin 1023),
      rawRows u c r.castSucc =
        (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))) + freeMapNK x)
          c (Payment.rowOrder r.castSucc) := by
    intro c r
    have hraw_eq : rawRows u c r.castSucc = rawRows u7 c r.castSucc := by
      have hu := hcells_u c.val r.val c.isLt r.isLt
      have h7 := hcells7' c.val r.val c.isLt r.isLt
      by_cases hf : isFreeCell r.val c.val = true
      · rw [ite_eq_left hf] at hu h7
        exact hu.trans h7.symm
      · rw [ite_eq_right hf] at hu h7
        unfold rawRows; simp only [Fin.val_castSucc]; rw [hu, h7]
    rw [hraw_eq, hcells7_free c r.castSucc]
    simp only [Pi.add_apply, freeMapNK_lt1023, ← coeffRows_eq, coeffRows, Equiv.symm_apply_apply]
    simp only [cleanRows, cleanRowsNK, Fin.val_castSucc, r.isLt, ↓reduceIte]
    rfl
  refine ⟨u, hrun, hwf_u, fun c r => ?_⟩
  cases r using Fin.lastCases with
  | cast i => exact hlt1023 c i
  | last =>
    have htot_u : rawRows u c (Fin.last 1023) =
        -(∑ i : Fin 1023, if inactivePhysNK i.castSucc then rawRows u c i.castSucc else 0) := by
      have h := hbal_u c.val c.isLt
      rw [Fin.sum_univ_castSucc, ite_eq_left inactivePhysNK_last] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [htot_u]
    simp only [Pi.add_apply, freeMapNK_last, ← coeffRows_eq, coeffRows, Equiv.symm_apply_apply]
    have hclean_last : cleanRowsNK (rawRows tr) c (Fin.last 1023) =
        -(∑ i : Fin 1023, if inactivePhysNK i.castSucc then cleanRowsNK (rawRows tr) c i.castSucc else 0) := by
      unfold cleanRowsNK
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.val_castSucc, Fin.isLt]
    rw [hclean_last, ← neg_add, ← Finset.sum_add_distrib]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    by_cases hin : inactivePhysNK i.castSucc = true
    · simp only [hin, ↓reduceIte]
      have hi := hlt1023 c i
      simp only [Pi.add_apply, freeMapNK_lt1023, ← coeffRows_eq, coeffRows, Equiv.symm_apply_apply] at hi
      exact hi
    · simp [hin]

/-- Live trace noise under `R3.FieldOrder.layout` for `AspisV2ProverPin8`. -/
theorem liveTrace_of_ok_nk
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : (permSeed layout e₀ p (H (List.ofFn p.bytes)) H s).ok i = true)
    (tr : Trace24) (wf : Trace24WF tr) :
    let D := H (List.ofFn p.bytes)
    let tag₀ := V2.Coupling.block (tagWord H p D s (i, 0))
    ∃ u, AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24
        (pureDigest32 (V2.Coupling.block ∘ H)) tr () tag₀ = .ok u ∧ Trace24WF u ∧
      ∀ c r, rawRows u c r =
        (Wire.Attempted.coeffWitness (logicalRows (cleanRowsNK (rawRows tr))) +
          freeMapNK (Wire.Joint.X ((permSeed layout e₀ p D H s).expansion i)))
          c (IOP.Payment.rowOrder r) := by
  intro D tag₀
  obtain ⟨cnt, seq⟩ := noise_sequence_of_ok H p s i ok
  obtain ⟨u, run, hu, eq⟩ := apply_hiding_noise_matches_freeMap_nk
    (pureDigest32 (V2.Coupling.block ∘ H)) () (V2.Coupling.block ∘ H)
    (pureDigest32_spec (V2.Coupling.block ∘ H)) tag₀
    (List.ofFn (noiseValues H p s i)) cnt seq tr wf
  refine ⟨u, run, hu, ?_⟩
  have vec : (fun j => (List.ofFn (noiseValues H p s i))[(rustToModelOrder.symm j).val]?.getD 0) =
      Wire.Joint.X ((permSeed layout e₀ p D H s).expansion i) := by
    rw [noise_coordinate]
    funext j
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (rustToModelOrder.symm j).isLt),
      List.getElem_ofFn]
    rfl
  rw [← vec]
  exact eq

#print axioms inactivePhysNK_eq_not_active
#print axioms cleanRowsNK_balance
#print axioms apply_hiding_noise_24_full_refines_nk
#print axioms apply_hiding_noise_matches_freeMap_nk
#print axioms liveTrace_of_ok_nk

end V2.NKWallet.Arith
