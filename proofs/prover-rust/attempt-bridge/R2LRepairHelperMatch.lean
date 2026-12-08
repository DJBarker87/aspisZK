import PlatformWord
import R2LRepairHelperModel
import R2LS57Stage6Helper
import R2LGlueActiveRowMasks
import R2LGlueMaskOrder
import R2LGlueC1Encode
import R2LJoinNoPoleCounterexample
import RegistrySearch10
import CompilerRowWire27g
import CompilerRowCopyOpen26
import CompilerRowCopyPole25
import CompilerRowCopyHelperV1_22
import ValidJoin49j
import ValidJoin49p
import ValidJoin49as
import ValidJoin48a
import ValidJoin47a
import ModelJoin39a
import RowIndex42

/-!
# Source-Faithful Emitted Helper Correspondence on the Same Compiled Payment (`R2LRepairHelperMatch`)

Proves `s57HelperExact_eq_helperAllSlots23`: for the SAME compiled payment `(payment, compiled)`
(with `CompileReturn32 payment compiled` and `CompilationStorage compiled`), and EVERY pair of
challenges `(lam, chi : Q4)`:
```
  PTOP.R2L.S57.s57HelperExact payment compiled lam chi =
    PTOP.R2L.Repair.helperAllSlots23 pivot g layout MRep
      (I3.preOf39 (I3.canonicalEmbedding42 base) compiled)
      (I3.indexOf47 compiled) (I3.modelVariantOf48 payment) lam chi
```
covering ALL outcomes (`.ok hv` and `.error .activePole`), proving `.error .publicError` is
unreachable on any valid compiled payment, and covering ALL 4 static slots of every copy-active
row (unused zero slots `chi = 0`, nonzero zero-weight slots, and overwritten slots).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Repair

open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_core.state_only_hiding aspis_prover.state_only_hiding
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding hiding link
open aspis_statement.pool_v1.pair_forest_hiding hiding link
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.S57 PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.Satisfier PTOP.TracePhysP PTOP.TraceReadDecomposeP PTOP.TraceValidityP
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LinkModel PTOP.SpecAttempt

attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_statement.pool_v1.pair_trace.PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited aspis_statement.pool_v1.pair_trace.PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16, 0#u32, .OwnerOutput, .One,
    ⟨0#u16, Array.repeat 16#usize .Zero⟩, ⟨0#u16, Array.repeat 16#usize .Zero⟩⟩⟩

/-! ## 1. Field & Representation Bridge (`MRep` ↔ `absQM31 ∘ q4ToQM31`) -/

private theorem pattern_eval_repair (platform : I1.PlatformWord64)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (opening : Nat → Polynomial QM31Exact) (o : Fin 16 → QM31Exact) (x : QM31Exact)
    (hopen : ∀ i : Fin 16, (opening i.val).eval x = o i) (p : Fin 14) :
    (I3.compressedPatternPolynomial lambda opening p.val).eval x =
      R0P.copyPatternValuesLiteral o (absQM31 lambda) p := by
  rw [R0P.copy_pattern_values_eq]
  unfold I3.compressedPatternPolynomial
  rw [if_pos p.isLt]
  unfold I3.patternPrefixPolynomial
  rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hk, hc, hoff⟩ := I3.pattern_descriptors48 p i
  unfold I3.patternCellPolynomial
  by_cases hkind : (R0P.copyPatterns p).kinds i = 1
  · have hekind : (I3.copyPatterns[p.val]!).kinds[i.val]! = 1#u8 :=
      UScalar.eq_of_val_eq (hk.symm.trans hkind)
    rw [if_pos hekind, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_C, I3.pattern_power_table25 platform lambda hlam i.val i.isLt,
      core.convert.num.FromUsizeU8.from_val_eq, ← hc, hopen,
      I3.base_word_nat44, ← hoff]
    simp only [R0P.copyPatternTuple, if_pos hkind]
  · have hekind : (I3.copyPatterns[p.val]!).kinds[i.val]! ≠ 1#u8 := by
      intro he; apply hkind; exact hk.trans (congrArg UScalar.val he)
    rw [if_neg hekind, Polynomial.eval_zero]
    simp only [R0P.copyPatternTuple, if_neg hkind, mul_zero]

private theorem copy_fold_match_repair (platform : I1.PlatformWord64)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda)
    (opening point : Nat → Polynomial QM31Exact) (o : Fin 16 → QM31Exact)
    (b : Fin 1024) (x : QM31Exact) (append : U64) (variant : R0P.Variant)
    (hopen : ∀ i : Fin 16, (opening i.val).eval x = o i)
    (hpt : ∀ i, i < 10 → (point i).eval x = if (b.val / 2 ^ (9 - i)) % 2 = 0 then 0 else 1) :
    I3.evalCopyState49 x (I3.copyFoldPolynomial (I3.pointHighPolynomial point) (I3.pointLowPolynomial point)
      (I3.compressedPatternPolynomial lambda opening) append (I3.copyVariantOf48 variant) 136) =
    PTOP.TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel b))
      (absQM31 lambda) append.val variant := by
  rw [I3.emitted_fold_list48]
  have hh := I3.forall2_flip_property49 I3.LinkDescriptor48 (fun e : I3.CopyLink => e.weight_level.val < 64)
    R0P.copyLinks I3.copyLinks.val I3.link_descriptors48 I3.link_levels48
  have he := I3.folds_match48 (fun e m => I3.LinkDescriptor48 m e ∧ e.weight_level.val < 64)
    (I3.evalCopyState49 x)
    (fun st e => I3.copyStepPolynomial (I3.pointHighPolynomial point) (I3.pointLowPolynomial point)
      (I3.compressedPatternPolynomial lambda opening) e (I3.copyLinkWeight e append (I3.copyVariantOf48 variant)) st)
    (fun st m => I3.copyStep46 o b (absQM31 lambda) append.val variant st m)
    I3.copyLinks.val R0P.copyLinks hh (by
      intro e m hd st
      apply I3.copy_step_match49 _ _ _ o b (absQM31 lambda) x append variant m e hd.1 hd.2
      · exact pattern_eval_repair platform lambda hlam opening o x hopen
      · rw [I3.rowSelector_boolean point x b.val b.isLt hpt,
          core.convert.num.FromUsizeU16.from_val_eq, ← hd.1.2.2.2.1]
        simp only [Fin.ext_iff]
      · rw [I3.rowSelector_boolean point x b.val b.isLt hpt,
          core.convert.num.FromUsizeU16.from_val_eq, ← hd.1.2.2.2.2.2.2.1]
        simp only [Fin.ext_iff]) I3.zeroCopyPolyState
  have hz : I3.evalCopyState49 x I3.zeroCopyPolyState =
      (⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ : R0P.CopyRowExtension QM31Exact) := by
    apply I3.row_ext49 <;> funext i <;> exact Polynomial.eval_zero
  rw [hz] at he
  unfold PTOP.TraceReadDecomposeP.accumulated
  simpa only [I3.copyStep46] using he

abbrev SRep : _root_.Equiv Q4 QM31Exact :=
  canonicalRep22 PTOP.Satisfier.base PTOP.Satisfier.words PTOP.Satisfier.tower

theorem srep_symm_absQM31_eq_qm31ToQ4 (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    SRep.symm (absQM31 q) = qm31ToQ4 q := by
  funext k
  apply Fin.ext
  have h1 := qm31_rep_limbs_val q k
  have h2 : (qm31ToQ4 q k).val =
      match k with
      | ⟨0, _⟩ => q.c0.a.val % 2147483647
      | ⟨1, _⟩ => q.c0.b.val % 2147483647
      | ⟨2, _⟩ => q.c1.a.val % 2147483647
      | ⟨3, _⟩ => q.c1.b.val % 2147483647 := by
    fin_cases k <;> rfl
  change (MRep.symm (absQM31 q) k).val = (qm31ToQ4 q k).val
  rw [h1, h2]
  have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
  rcases hq with ⟨⟨h0, h1'⟩, ⟨h2', h3'⟩⟩
  unfold CanonM31 at h0 h1' h2' h3'
  rw [hP] at h0 h1' h2' h3'
  fin_cases k <;> simp [Nat.mod_eq_of_lt, h0, h1', h2', h3']

theorem srep_qm31ToQ4_eq_absQM31 (q : aspis_core.field.QM31) (hq : CanonQM31 q) :
    SRep (qm31ToQ4 q) = absQM31 q := by
  rw [← srep_symm_absQM31_eq_qm31ToQ4 q hq, Equiv.apply_symm_apply]

theorem absQM31_q4ToQM31_eq_srep (x : Q4) :
    absQM31 (q4ToQM31 x) = SRep x := by
  rw [← srep_qm31ToQ4_eq_absQM31 (q4ToQM31 x) (q4ToQM31_canon x), qm31ToQ4_q4ToQM31]

theorem absQM31_eq_iff_of_canon {a b : aspis_core.field.QM31}
    (ha : CanonQM31 a) (hb : CanonQM31 b) :
    absQM31 a = absQM31 b ↔ a = b := by
  constructor
  · intro h
    have hq : qm31ToQ4 a = qm31ToQ4 b := by
      rw [← srep_symm_absQM31_eq_qm31ToQ4 a ha, ← srep_symm_absQM31_eq_qm31ToQ4 b hb, h]
    rw [← q4ToQM31_qm31ToQ4_of_canon ha, ← q4ToQM31_qm31ToQ4_of_canon hb, hq]
  · intro h; rw [h]

private theorem rowIndex39_eq_rowOf (r : TraceRows) :
    I3.rowIndex39 r = (R0P.rowOf r).val := by
  have hr : I3.rowBits42 (R0P.rowOf r) = r := by
    conv_rhs => rw [← R0P.rowBits_rowOf r]
    funext i
    unfold I3.rowBits42 R0P.rowBits
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : ((R0P.rowOf r).val / 2 ^ (9 - i.val)) % 2 = 0
    · simp [h]
    · have h1 : ((R0P.rowOf r).val / 2 ^ (9 - i.val)) % 2 = 1 := by omega
      simp [h1]
  conv_lhs => rw [← hr]
  exact I3.rowIndex_bits42 (R0P.rowOf r)

private theorem getElem!_set_self {α : Type} [Inhabited α] (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[i]! = x := by
  rw [getElem!_pos _ i (by rw [List.length_set]; exact hi), List.getElem_set_self (by rw [List.length_set]; exact hi)]

private theorem getElem!_set_ne {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (hne : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos _ j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne, getElem!_pos _ j hj]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_set]; omega),
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

attribute [local irreducible] TraceReadDecomposeP.accumulated R0P.copyLinks

/-! ## 2. Static Copy-Link Table Facts (`copyArityUpTo`, `copyArityMatchesSlot`, `copyRowActive`) -/

/-- Number of links `j < k` whose producer (`isProd = true`) or consumer (`isProd = false`)
lands on physical row `row`. -/
def copyArityUpTo (k row : Nat) (isProd : Bool) : Nat :=
  ((List.range k).filter fun j =>
    let ep := if isProd then (I3.copyLinks.val.getD j default).producer
              else (I3.copyLinks.val.getD j default).consumer
    ep.row.val == row).length

theorem copyArityUpTo_zero (row : Nat) (isProd : Bool) :
    copyArityUpTo 0 row isProd = 0 := rfl

theorem copyArityUpTo_succ (k row : Nat) (isProd : Bool) :
    copyArityUpTo (k + 1) row isProd =
      copyArityUpTo k row isProd +
        if (if isProd then (I3.copyLinks.val.getD k default).producer
            else (I3.copyLinks.val.getD k default).consumer).row.val = row then 1 else 0 := by
  unfold copyArityUpTo
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
  split_ifs <;> simp

/-- Static slot of every link `k < 136` equals its running arity on `(row, side)`,
and every endpoint row is `< 1024` and copy-active in `COPY_ACTIVE_ROW_MASKS`. -/
def copyArityAndActiveCheck : Bool :=
  (List.range 136).all fun k =>
    let e := I3.copyLinks.val.getD k default
    let pr := e.producer.row.val
    let cr := e.consumer.row.val
    (copyArityUpTo k pr true == e.producer.slot.val) &&
    (copyArityUpTo k cr false == e.consumer.slot.val) &&
    decide (pr < 1024) && decide (cr < 1024) &&
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.getD (pr / 16) 0#u16).val (pr % 16) &&
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.getD (cr / 16) 0#u16).val (cr % 16)

theorem copyArityAndActiveCheck_true : copyArityAndActiveCheck = true := by
  unfold copyArityAndActiveCheck
  decide +kernel

theorem copyLink_getD_eq_bang (k : Nat) :
    I3.copyLinks.val.getD k default = I3.copyLinks[k]! := by
  rw [Array.getElem!_Nat_eq, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]

theorem copyLink_static_props (_platform : I1.PlatformWord64) (k : Nat) (hk : k < 136) :
    let e := I3.copyLinks[k]!
    copyArityUpTo k e.producer.row.val true = e.producer.slot.val ∧
    copyArityUpTo k e.consumer.row.val false = e.consumer.slot.val ∧
    e.producer.row.val < 1024 ∧
    e.consumer.row.val < 1024 ∧
    R0P.CopyActiveRow ⟨e.producer.row.val, by
      have h := copyArityAndActiveCheck_true
      unfold copyArityAndActiveCheck at h
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hk' := h k hk
      rw [copyLink_getD_eq_bang] at hk'
      exact hk'.1.1.1.2⟩ ∧
    R0P.CopyActiveRow ⟨e.consumer.row.val, by
      have h := copyArityAndActiveCheck_true
      unfold copyArityAndActiveCheck at h
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hk' := h k hk
      rw [copyLink_getD_eq_bang] at hk'
      exact hk'.1.1.2⟩ := by
  have h64u : (64#usize).val = 64 := rfl
  have h := copyArityAndActiveCheck_true
  unfold copyArityAndActiveCheck at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hk' := h k hk
  rw [copyLink_getD_eq_bang] at hk'
  obtain ⟨⟨⟨⟨⟨hp, hc⟩, hpr⟩, hcr⟩, hpa⟩, hca⟩ := hk'
  have hmask : ∀ r (hr : r < 1024),
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.getD (r / 16) 0#u16).val (r % 16) = true →
      R0P.CopyActiveRow ⟨r, hr⟩ := by
    intro r hr htb
    have h1 := copyActiveMask_eq_decide_copyActiveRow ⟨r, hr⟩
    have h64 : r / 16 < aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.length := by
      have := aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.property; omega
    have hget : aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.getD (r / 16) 0#u16 =
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]! := by
      rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h64]
      rfl
    rw [hget] at htb
    rw [h1] at htb
    exact of_decide_eq_true htb
  exact ⟨hp, hc, hpr, hcr, hmask _ hpr hpa, hmask _ hcr hca⟩

/-! ## 2b. Unconditional `StdVecIntoIterU16`, `vec_idx_mut_ok`, and `build_pool_v1_pair_forest_copy_registry_v1_ok` -/

private theorem into_iter_next_cons_repair {T : Type} (it : alloc.vec.into_iter.IntoIter T)
    (hd : T) (tl : List T) (h : it.val = hd :: tl) :
    ∃ it1 : alloc.vec.into_iter.IntoIter T,
      alloc.vec.into_iter.IteratorIntoIter.next it = ok (some hd, it1) ∧ it1.val = tl := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i hd' tl' heq
    rw [h] at heq
    cases heq
    exact ⟨_, rfl, by simp⟩

theorem stdVecIntoIterU16_proved : StdVecIntoIterU16 := by
  refine ⟨fun it => it.val, fun v => ⟨v, rfl, rfl⟩, fun it => ?_⟩
  dsimp only
  cases h : it.val with
  | nil =>
    refine ⟨it, ?_⟩
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rfl
    · rename_i hd tl heq; rw [h] at heq; cases heq
  | cons x rest =>
    exact into_iter_next_cons_repair it x rest h

private theorem vec_idx_mut_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    ∃ (elem : T) (back : T → alloc.vec.Vec T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (elem, back) ∧
      elem = v.val[i.val]'hi ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  obtain ⟨⟨elem, sback⟩, h, hv, hback⟩ := slice_idx_mut_ok v.slice i hi
  refine ⟨elem, fun x => ⟨sback x⟩, ?_, hv, fun x => ?_⟩
  · simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.index_mut, alloc.vec.Vec.deref_mut, h, bind_tc_eq, bind_ok]
    rfl
  · exact hback x

private theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) :
    ∀ i (h1 : i < l1.length) (h2 : i < l2.length), R (l1[i]'h1) (l2[i]'h2) := by
  induction h with
  | nil => intro _ h1 _; simp at h1
  | cons hr _ ih =>
    intro i h1 h2
    cases i with
    | zero => exact hr
    | succ n => exact ih n (by simpa using h1) (by simpa using h2)

private def isPathKindB : PoolV1PairCopyRowLinkKindV1 → Bool
  | .PrivatePathCurrent _ | .PrivatePathLeft _ | .PrivatePathRight _ => true
  | _ => false

private def shiftRowB (r : U16) : U16 :=
  if 864 ≤ r.val then r.wrapping_add 48#u16 else r

private def forestLegacyMatchCheck : Bool :=
  I2.forestModelRows10.all fun s =>
    if isPathKindB s.kind then true
    else
      I2.legacyRows10.any (fun r => decide (r.kind = s.kind)) &&
      I2.legacyRows10.all fun r =>
        !(decide (r.kind = s.kind)) ||
          (decide (shiftRowB r.producer_row = s.producer_row) &&
           decide (shiftRowB r.consumer_row = s.consumer_row))

private theorem forestLegacyMatchCheck_true : forestLegacyMatchCheck = true := by
  unfold forestLegacyMatchCheck
  decide +kernel

private theorem u16_to_usize_to_u16 (_platform : I1.PlatformWord64) (x : U16) :
    UScalar.cast .U16 (core.convert.num.FromUsizeU16.from x) = x := by
  apply UScalar.eq_of_val_eq
  have h1 : (core.convert.num.FromUsizeU16.from x).val = x.val := by
    change (x.bv.setWidth UScalarTy.Usize.numBits).toNat = x.val
    rw [BitVec.toNat_setWidth]
    exact PlatformWord.mod_two_pow_usize_numBits_of_lt_2_32 (lt_trans x.bv.isLt (by decide))
  have h2 : (UScalar.cast .U16 (core.convert.num.FromUsizeU16.from x)).val =
      (core.convert.num.FromUsizeU16.from x).val % 2 ^ 16 := by
    change ((core.convert.num.FromUsizeU16.from x).bv.setWidth 16).toNat = _
    rw [BitVec.toNat_setWidth]; rfl
  rw [h2, h1]
  exact Nat.mod_eq_of_lt x.bv.isLt

private theorem forest_copy_link_ok_of_mem (platform : I1.PlatformWord64)
    (legacy : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (himg : List.Forall₂ I2.NativeRowImage10 I2.legacyRows10 legacy.val)
    (hlen : legacy.val.length = 127)
    (s : PoolV1PairCopyRowLinkV1) (hs : s ∈ I2.forestModelRows10) (id : U16) :
    ∃ link, forest_copy_link (alloc.vec.Vec.deref legacy) s id = ok (.Ok link) := by
  have h8 : (8#usize).val ≤ 16 := by rw [show (8#usize).val = 8 from rfl]; omega
  have hchk := forestLegacyMatchCheck_true
  unfold forestLegacyMatchCheck at hchk
  simp only [List.all_eq_true] at hchk
  have hs_chk := hchk s hs
  unfold forest_copy_link path_kind
  cases hk : s.kind <;>
    simp only [hk, isPathKindB, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok] at hs_chk ⊢
  all_goals
    first
    | (simp only [lift, bind_tc_eq, bind_ok]
       obtain ⟨p, hp, hpr⟩ := I2.registry_tuple_cells_total10
         (core.convert.num.FromUsizeU16.from s.producer_row) _ 8#usize h8 _
       obtain ⟨c, hc, hcr⟩ := I2.registry_tuple_cells_total10
         (core.convert.num.FromUsizeU16.from s.consumer_row) _ 8#usize h8 _
       rw [u16_to_usize_to_u16 platform] at hpr hcr
       rw [hp, hc]; simp only [hpr, hcr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_eq, bind_ok]
       exact ⟨_, rfl⟩)
    | (simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
         Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hs_chk
       obtain ⟨⟨r0, hr0_mem, hr0_kind⟩, hall⟩ := hs_chk
       obtain ⟨idx0, hidx0, hr0_get⟩ := List.getElem_of_mem hr0_mem
       have hlen_eq : I2.legacyRows10.length = legacy.val.length := himg.length_eq
       have hmem_leg : ∃ k, ∃ hk_lt : k < (alloc.vec.Vec.deref legacy).val.length,
           ((alloc.vec.Vec.deref legacy).val[k]'hk_lt).kind = s.kind := by
         refine ⟨idx0, by simpa [alloc.vec.Vec.deref, ← hlen_eq] using hidx0, ?_⟩
         have h1 := (forall₂_getElem himg idx0 hidx0 (by omega)).1
         rw [hr0_get] at h1
         simpa [alloc.vec.Vec.deref, hk] using h1.trans hr0_kind
       obtain ⟨found, hfound, hfb, hfkind⟩ := I2.first_kind_total10 platform
         (alloc.vec.Vec.deref legacy) s.kind (by simp [alloc.vec.Vec.deref, hlen]) hmem_leg
       simp only [hk] at hfound hfkind
       obtain ⟨old, hold, hold_v⟩ := slice_idx_ok (alloc.vec.Vec.deref legacy) found hfb
       obtain ⟨p, hp, hpr⟩ := I2.translate_aux_tuple_total10 old.producer
       obtain ⟨c, hc, hcr⟩ := I2.translate_aux_tuple_total10 old.consumer
       have hfb' : found.val < I2.legacyRows10.length := by simpa [alloc.vec.Vec.deref, ← hlen_eq] using hfb
       have hnat := forall₂_getElem himg found.val hfb' (by simpa [alloc.vec.Vec.deref] using hfb)
       have hold_eq : old = legacy.val[found.val]'(by simpa [alloc.vec.Vec.deref] using hfb) := by
         simpa [alloc.vec.Vec.deref] using hold_v
       rw [← hold_eq] at hnat
       have hr_kind : (I2.legacyRows10[found.val]'hfb').kind = s.kind := by
         rw [← hnat.1, hold_eq, hk]
         simpa [alloc.vec.Vec.deref] using hfkind
       have hrow_match := hall (I2.legacyRows10[found.val]'hfb') (List.getElem_mem hfb')
       rcases hrow_match with hcontra | ⟨hpm, hcm⟩
       · exact absurd (by simpa [hk] using hr_kind) hcontra
       · have hpr' : p.row = s.producer_row := by rw [hpr, hnat.2.1]; exact hpm
         have hcr' : c.row = s.consumer_row := by rw [hcr, hnat.2.2]; exact hcm
         rw [hfound]; simp only [bind_tc_eq, bind_ok]
         rw [hold]; simp only [bind_tc_eq, bind_ok]
         rw [hp]; simp only [bind_tc_eq, bind_ok]
         rw [hc]; simp only [bind_tc_eq, bind_ok]
         simp only [hpr', hcr', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_eq, bind_ok]
         exact ⟨_, rfl⟩)

theorem build_pool_v1_pair_forest_copy_registry_v1_ok
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success) :
    ∃ R, build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) := by
  obtain ⟨legacy, hleg, himg, hleg_len⟩ := I2.legacy_registry_returns10 platform
  have hsched := I2.forest_schedule_returns10 platform contents reserve72
  have hflen : I2.forestVec10.val.length = 136 := by
    simp only [I2.forestVec10, I2.forestModelRows10]; decide
  unfold build_pool_v1_pair_forest_copy_registry_v1
  rw [hleg]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
  rw [hsched]; simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
  have hsp :
      build_pool_v1_pair_forest_copy_registry_v1_loop legacy I2.forestVec10
        (alloc.vec.Vec.with_capacity PoolV1PairCopyLinkV1 (alloc.vec.Vec.len I2.forestVec10))
        none 0#usize ⦃ res => res.2 = none ∧ res.1.val.length = 136 ⦄ := by
    unfold build_pool_v1_pair_forest_copy_registry_v1_loop
    apply loop.spec_decr_nat
      (fun st : alloc.vec.Vec PoolV1PairCopyLinkV1 × Option PoolV1PairTraceErrorV1 × Usize => 136 - st.2.2.val)
      (fun st => st.2.1 = none ∧ st.2.2.val ≤ 136 ∧ st.1.val.length = st.2.2.val)
    · rintro ⟨out, fail, idx⟩ ⟨hfail, hidx, hout⟩
      subst hfail; dsimp only at hidx hout ⊢
      unfold build_pool_v1_pair_forest_copy_registry_v1_loop.body
      by_cases hlt : idx < alloc.vec.Vec.len I2.forestVec10
      · have hlt_v : idx.val < 136 := by
          have : idx.val < I2.forestVec10.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte, core.option.Option.is_none, Option.isNone, ↓reduceIte]
        obtain ⟨sched, hsched_i, hsched_v⟩ := slice_idx_ok I2.forestVec10.slice idx (by change idx.val < I2.forestVec10.val.length; omega)
        have hvidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyRowLinkV1)
            I2.forestVec10 idx = ok sched := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using hsched_i
        have hmem : sched ∈ I2.forestModelRows10 := by
          rw [hsched_v]; exact List.getElem_mem (by change idx.val < I2.forestVec10.val.length; omega)
        obtain ⟨lnk, hlnk⟩ := forest_copy_link_ok_of_mem platform legacy himg hleg_len sched hmem
          (UScalar.cast .U16 (alloc.vec.Vec.len out))
        have hcap : out.length < Usize.max := by
          have hmax := PlatformWord.usize_max_ge; have : out.length = out.val.length := rfl; omega
        obtain ⟨out2, hout2, hout2_v⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec out lnk hcap)
        have hstep := usize_wrapping_add_1_s6 platform idx (by omega)
        have hmod : (idx.val + 1) % Usize.size = idx.val + 1 :=
          PlatformWord.mod_usize_size_of_lt_2_32 (by omega)
        have hlen2 : out2.val.length = out.val.length + 1 := by simp [hout2_v]
        rw [hvidx]; simp only [lift, bind_tc_eq, bind_ok]
        rw [hlnk]; simp only [bind_tc_eq, bind_ok]
        simp [hout2, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
        exact ⟨by omega, by omega, by omega⟩
      · have h136 : idx.val = 136 := by
          have : ¬ (idx.val < I2.forestVec10.val.length) := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        exact ⟨trivial, by omega⟩
    · refine ⟨rfl, ?_, ?_⟩
      · simp
      · simp [alloc.vec.Vec.with_capacity]
  obtain ⟨⟨out1, fail⟩, hloop, hfail, hlen1⟩ := I2.spec_to_ok29 hsp
  subst hfail
  rw [hloop]
  have h136_c : aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1.val = 136 := by
    simp only [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1]
    rfl
  refine ⟨out1, ?_⟩
  simp only [bind_tc_eq, bind_ok]
  have heq_len : out1.val.length =
      aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1.val := by
    rw [hlen1, h136_c]
  simp [heq_len]

/-! ## 3. `host_semantic.tuple_limbs` Agrees with `pair_forest_trace.tuple_value` -/

theorem host_limb_value_of_tuple_limb_value (_platform : I1.PlatformWord64)
    (trace : PoolV1PairForestTraceV1)
    (limb : PoolV1PairTupleLimbV1) (v : aspis_core.field.M31)
    (h : tuple_limb_value trace limb = ok v) :
    host_semantic.limb_value trace limb = ok (.Ok v) := by
  have h16 : (16#usize).val = 16 := rfl
  unfold tuple_limb_value at h
  unfold host_semantic.limb_value host_semantic.trace_cell
  cases limb with
  | Zero =>
    have hv := Result.ok_injective h
    subst hv; rfl
  | Cell source offset =>
    simp only [lift, bind_tc_eq, bind_ok] at h ⊢
    cases hbank : source.bank with
    | Stable =>
      rw [hbank] at h
      obtain ⟨vec, hvec, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨m, hm, hadd⟩ := I1.bind_returns _ _ _ h
      have hcol_lt : (UScalar.cast .Usize source.cell.column).val < 16 := by
        have hlen : trace.stable.c1.val.length = 16 := by simpa [h16] using trace.stable.c1.property
        have := I2.array_index_bound24 _ _ _ hvec
        omega
      have hnot_c : ¬ ((UScalar.cast .Usize source.cell.column) >= 16#usize) := by
        change ¬ ((16#usize).val ≤ (UScalar.cast .Usize source.cell.column).val); omega
      have hrow_lt : (UScalar.cast .Usize source.cell.row).val < vec.val.length := by
        unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index Slice.index_usize at hm
        simp only [alloc.vec.Vec.deref, Slice.getElem?_Usize_eq] at hm
        split at hm
        · simp at hm
        · rename_i x hx; exact (List.getElem?_eq_some_iff.mp hx).1
      have hnot_r : ¬ ((UScalar.cast .Usize source.cell.row) >= alloc.vec.Vec.len vec) := by
        change ¬ ((alloc.vec.Vec.len vec).val ≤ (UScalar.cast .Usize source.cell.row).val)
        have : (alloc.vec.Vec.len vec).val = vec.val.length := rfl
        omega
      unfold host_semantic.bank_cell
      simp only [hnot_c, ↓reduceIte, hvec, hnot_r, hm, hadd, bind_tc_eq, bind_ok]
    | Late =>
      rw [hbank] at h
      obtain ⟨vec, hvec, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨m, hm, hadd⟩ := I1.bind_returns _ _ _ h
      have hcol_lt : (UScalar.cast .Usize source.cell.column).val < 16 := by
        have hlen : trace.late.val.length = 16 := by simpa [h16] using trace.late.property
        have := I2.array_index_bound24 _ _ _ hvec
        omega
      have hnot_c : ¬ ((UScalar.cast .Usize source.cell.column) >= 16#usize) := by
        change ¬ ((16#usize).val ≤ (UScalar.cast .Usize source.cell.column).val); omega
      have hrow_lt : (UScalar.cast .Usize source.cell.row).val < vec.val.length := by
        unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index Slice.index_usize at hm
        simp only [alloc.vec.Vec.deref, Slice.getElem?_Usize_eq] at hm
        split at hm
        · simp at hm
        · rename_i x hx; exact (List.getElem?_eq_some_iff.mp hx).1
      have hnot_r : ¬ ((UScalar.cast .Usize source.cell.row) >= alloc.vec.Vec.len vec) := by
        change ¬ ((alloc.vec.Vec.len vec).val ≤ (UScalar.cast .Usize source.cell.row).val)
        have : (alloc.vec.Vec.len vec).val = vec.val.length := rfl
        omega
      unfold host_semantic.bank_cell
      simp only [hnot_c, ↓reduceIte, hvec, hnot_r, hm, hadd, bind_tc_eq, bind_ok]

theorem host_tuple_limbs_of_limb_vals (platform : I1.PlatformWord64)
    (trace : PoolV1PairForestTraceV1) (tuple : PoolV1PairCopyTupleV1)
    (val : Nat → aspis_core.field.M31)
    (hl : ∀ k, k < 16 → tuple_limb_value trace tuple.limbs.val[k]! = ok (val k)) :
    ∃ a : Array aspis_core.field.M31 16#usize,
      host_semantic.tuple_limbs trace tuple = ok (.Ok a) ∧
      ∀ k, k < 16 → a.val[k]! = val k := by
  have h16 : (16#usize).val = 16 := rfl
  have hlen : tuple.limbs.val.length = 16 := by simpa [h16] using tuple.limbs.property
  have hidx : ∀ (i : Usize) (hi : i.val < 16),
      Array.index_usize tuple.limbs i = ok tuple.limbs.val[i.val]! := by
    intro i hi
    obtain ⟨x, hx, hxv⟩ := arr_idx_ok tuple.limbs i (by omega)
    rw [hx, hxv, getElem!_pos _ _ (by omega)]
  have hstep : ∀ (i : Usize) (hi : i.val < 16)
      (k : aspis_core.field.M31 → Result (core.result.Result (Array aspis_core.field.M31 16#usize) r1_wire.Error))
      (res : Array aspis_core.field.M31 16#usize),
      k (val i.val) = ok (.Ok res) →
      (do
        let l ← Array.index_usize tuple.limbs i
        let r0 ← host_semantic.limb_value trace l
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
        match cf with
        | .Continue v => k v
        | .Break res =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Array aspis_core.field.M31 16#usize) (core.convert.FromSame r1_wire.Error) res) =
        ok (.Ok res) := by
    intro i hi k res hk
    rw [hidx i hi]
    have hlv := host_limb_value_of_tuple_limb_value platform trace tuple.limbs.val[i.val]! (val i.val) (hl i.val hi)
    simp only [hlv, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    exact hk
  let out : Array aspis_core.field.M31 16#usize :=
    Array.make 16#usize [val 0, val 1, val 2, val 3, val 4, val 5, val 6, val 7,
      val 8, val 9, val 10, val 11, val 12, val 13, val 14, val 15]
  refine ⟨out, ?_, ?_⟩
  · unfold host_semantic.tuple_limbs
    apply hstep 0#usize (by rw [show (0#usize).val = 0 from rfl]; omega)
    apply hstep 1#usize (by rw [show (1#usize).val = 1 from rfl]; omega)
    apply hstep 2#usize (by rw [show (2#usize).val = 2 from rfl]; omega)
    apply hstep 3#usize (by rw [show (3#usize).val = 3 from rfl]; omega)
    apply hstep 4#usize (by rw [show (4#usize).val = 4 from rfl]; omega)
    apply hstep 5#usize (by rw [show (5#usize).val = 5 from rfl]; omega)
    apply hstep 6#usize (by rw [show (6#usize).val = 6 from rfl]; omega)
    apply hstep 7#usize (by rw [show (7#usize).val = 7 from rfl]; omega)
    apply hstep 8#usize (by rw [show (8#usize).val = 8 from rfl]; omega)
    apply hstep 9#usize (by rw [show (9#usize).val = 9 from rfl]; omega)
    apply hstep 10#usize (by rw [show (10#usize).val = 10 from rfl]; omega)
    apply hstep 11#usize (by rw [show (11#usize).val = 11 from rfl]; omega)
    apply hstep 12#usize (by rw [show (12#usize).val = 12 from rfl]; omega)
    apply hstep 13#usize (by rw [show (13#usize).val = 13 from rfl]; omega)
    apply hstep 14#usize (by rw [show (14#usize).val = 14 from rfl]; omega)
    apply hstep 15#usize (by rw [show (15#usize).val = 15 from rfl]; omega)
    rfl
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
           k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem host_tuple_limbs_eq_tuple_value (platform : I1.PlatformWord64)
    (trace : PoolV1PairForestTraceV1) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (row start count : Usize) (tweak : Bool) (t : PoolV1PairCopyTupleV1)
    (hr : row.val < 1024) (hc : count.val ≤ 16) (h8 : tweak = false ∨ count = 8#usize)
    (hst : start.val + count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok t) :
    ∃ a : Array aspis_core.field.M31 16#usize,
      tuple_value trace t = ok a ∧
      host_semantic.tuple_limbs trace t = ok (.Ok a) := by
  have h16 : (16#usize).val = 16 := rfl
  obtain ⟨a, ha, _⟩ := I3.tuple_value_abs25 platform trace hs hl row start count tweak t hr hc h8 hst h
  have hlen : a.val.length = 16 := by simpa [h16] using a.property
  -- Extract each limb value from `tuple_value` via `tuple_value_abs25`'s limb proof
  have hreads := I3.tuple_reads25 platform row start count tweak t hc h8 h
  have shape : I1.BankShape (I2.bankByKind trace.stable.c1 trace.late (I2.registryBankKind row.val)) := by
    unfold I2.registryBankKind
    cases I2.intendedLate row.val <;> simp only [Bool.false_eq_true, ↓reduceIte, I2.bankByKind]
    · exact hs
    · exact hl
  have hlimb_ex : ∀ k, k < 16 → ∃ v, tuple_limb_value trace t.limbs.val[k]! = ok v := by
    intro k hk
    have iv := I2.usizen9_val k (by omega)
    have rd := hreads (I2.usizen9 k) (by rw [iv]; exact hk)
    rw [iv] at rd
    have htl_eq : t.limbs.val[k]! = t.limbs[k]! := by rw [Array.getElem!_Nat_eq]
    rw [htl_eq, rd]
    by_cases hlt : k < count.val
    · simp only [hlt, ↓reduceIte, I2.pathTupleLimb]
      have hcol : (Usize.wrapping_add start (I2.usizen9 k)).val = start.val + k := by
        rw [I2.wrap_add_small platform start (I2.usizen9 k) (by rw [iv]; omega), iv]
      have cb : (Usize.wrapping_add start (I2.usizen9 k)).val < 16 := by rw [hcol]; omega
      have cc := I2.cast_column7 platform (Usize.wrapping_add start (I2.usizen9 k)) cb
      have cr := I2.cast_small7 platform row hr
      have ccan := I3.bank_cell_canon25 _ shape (Usize.wrapping_add start (I2.usizen9 k)).val row.val cb hr
      have offcan : CanonM31 (I2.tupleOffset9 tweak k) := by
        unfold I2.tupleOffset9; split_ifs
        · unfold CanonM31 P; decide
        · exact PVQM31.m31_zero_canon
      obtain ⟨z, hz, _, _⟩ := m31_add_refines _ (I2.tupleOffset9 tweak k) ccan offcan
      have hoff : (if tweak = true ∧ (I2.usizen9 k).val = 7 then 1051521018#u32 else aspis_core.field.M31.ZERO) =
          I2.tupleOffset9 tweak k := by simp [I2.tupleOffset9, iv]
      rw [hoff]
      exact ⟨z, I2.tuple_cell_return7 trace _ _ _ _ z shape (by rw [cc]; exact cb) (by rw [cr]; exact hr) (by rw [cc, cr]; exact hz)⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨aspis_core.field.M31.ZERO, rfl⟩
  let val : Nat → aspis_core.field.M31 := fun k =>
    if hk : k < 16 then Classical.choose (hlimb_ex k hk) else aspis_core.field.M31.ZERO
  have hval : ∀ k, k < 16 → tuple_limb_value trace t.limbs.val[k]! = ok (val k) := by
    intro k hk; simp only [val, hk, ↓reduceDIte]; exact Classical.choose_spec (hlimb_ex k hk)
  obtain ⟨a', ha', ha'_eq⟩ := host_tuple_limbs_of_limb_vals platform trace t val hval
  obtain ⟨a2, ha2, ha2_eq⟩ := I2.tuple_value_returns7 platform trace t val
    (fun i hi => by rw [Array.getElem!_Nat_eq]; exact hval i.val hi)
  have ha_eq2 : a = a2 := Result.ok_injective (ha.symm.trans ha2)
  have ha'_eq_a2 : a' = a2 := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem (by rw [a'.property, a2.property])
    intro i hi1 hi2
    have hi16 : i < 16 := by have := a'.property; omega
    have h1 := ha'_eq i hi16
    have h2 := ha2_eq i hi16
    rw [getElem!_pos a'.val i hi1] at h1
    rw [Array.getElem!_Nat_eq] at h2
    rw [getElem!_pos a2.val i hi2] at h2
    exact h1.trans h2.symm
  exact ⟨a, ha, by rw [ha_eq2, ← ha'_eq_a2]; exact ha'⟩

/-! ## 4. Exact Loop Readback of `host_semantic.lean_copy_row_values` -/

/-- Exact readback of `host_semantic.lean_copy_row_values` against `I3.linkCompressRes`
across all 1024 rows, both sides, and both static slots (including unused zero slots). -/
theorem lean_copy_row_values_exact (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (trace : PoolV1PairForestTraceV1) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda) :
    ∃ (R : alloc.vec.Vec PoolV1PairCopyLinkV1)
      (vals : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize)),
      build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) ∧
      R.val.length = 136 ∧
      host_semantic.lean_copy_row_values trace lambda = ok (.Ok vals) ∧
      vals.val.length = 1024 ∧
      (∀ r < 1024, ∀ side < 2, ∀ j < 2, CanonQM31 ((vals.val[r]!).val[side]!).val[j]!) ∧
      (∀ r < 1024, ∀ j < 2,
        absQM31 ((vals.val[r]!).val[0]!).val[j]! =
          ∑ i ∈ Finset.range 136,
            if (I3.copyLinks[i]!).producer.row.val = r ∧ (I3.copyLinks[i]!).producer.slot.val = j then
              match R.val[i]? with
              | some link => absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.producer lambda))
              | none => 0
            else 0) ∧
      (∀ r < 1024, ∀ j < 2,
        absQM31 ((vals.val[r]!).val[1]!).val[j]! =
          ∑ i ∈ Finset.range 136,
            if (I3.copyLinks[i]!).consumer.row.val = r ∧ (I3.copyLinks[i]!).consumer.slot.val = j then
              match R.val[i]? with
              | some link => absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.consumer lambda))
              | none => 0
            else 0) := by
  have h2 : (2#usize).val = 2 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  obtain ⟨R, hR⟩ := build_pool_v1_pair_forest_copy_registry_v1_ok platform contents reserve72
  obtain ⟨hRlen, _⟩ := I3.registry_equals_copy_links25 platform contents reserve72 R hR
  have hrok := I3.registry_ok25 platform contents reserve72 R hR
  -- One-endpoint update lemma
  have hadd_ep : ∀ (vals : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
      (ar : alloc.vec.Vec (Array Usize 2#usize))
      (side : Usize) (hside : side.val < 2)
      (rowU startU countU : Usize) (tweak : Bool) (tuple : PoolV1PairCopyTupleV1)
      (tag : aspis_core.field.M31)
      (hvlen : vals.val.length = 1024) (halen : ar.val.length = 1024)
      (hvcan : ∀ r < 1024, ∀ s < 2, ∀ j < 2, CanonQM31 ((vals.val[r]!).val[s]!).val[j]!)
      (hrow_eq : tuple.row.val = rowU.val) (hrow_lt : rowU.val < 1024)
      (hc : countU.val ≤ 16) (h8 : tweak = false ∨ countU = 8#usize) (hst : startU.val + countU.val ≤ 16)
      (htup : aspis_statement.pool_v1.pair_forest_trace.tuple_cells rowU startU countU tweak = ok tuple)
      (htagc : CanonM31 tag)
      (slot_lt : (ar.val[rowU.val]!).val[side.val]!.val < 2),
      ∃ vals1 ar1,
        host_semantic.add_copy_endpoint trace vals ar side tuple tag lambda = ok (.Ok (), vals1, ar1) ∧
        vals1.val.length = 1024 ∧ ar1.val.length = 1024 ∧
        (∀ r < 1024, ∀ s < 2, ∀ j < 2, CanonQM31 ((vals1.val[r]!).val[s]!).val[j]!) ∧
        (∀ r < 1024, ∀ s < 2,
          (ar1.val[r]!).val[s]!.val =
            (ar.val[r]!).val[s]!.val + if r = rowU.val ∧ s = side.val then 1 else 0) ∧
        (∀ r < 1024, ∀ s < 2, ∀ j < 2,
          absQM31 ((vals1.val[r]!).val[s]!).val[j]! =
            absQM31 ((vals.val[r]!).val[s]!).val[j]! +
              if r = rowU.val ∧ s = side.val ∧ j = (ar.val[rowU.val]!).val[side.val]!.val then
                absQM31 (I3.successfulValue (I3.linkCompressRes trace tag tuple lambda))
              else 0) := by
    intro vals ar side hside rowU startU countU tweak tuple tag hvlen halen hvcan
      hrow_eq hrow_lt hc h8 hst htup htagc slot_lt
    unfold host_semantic.add_copy_endpoint
    let rowFrom := core.convert.num.FromUsizeU16.from tuple.row
    have hcast : rowFrom.val = rowU.val := by
      have h1 : rowFrom.val = tuple.row.bv.toNat % 2 ^ UScalarTy.Usize.numBits := by
        change (tuple.row.bv.setWidth UScalarTy.Usize.numBits).toNat = _
        rw [BitVec.toNat_setWidth]
      have hlt16 : tuple.row.bv.toNat < 2 ^ 32 := lt_trans tuple.row.bv.isLt (by decide)
      rw [h1, PlatformWord.mod_two_pow_usize_numBits_of_lt_2_32 hlt16]
      exact hrow_eq
    have hnot_ge_row : ¬ (rowFrom >= 1024#usize) := by
      change ¬ ((1024#usize).val ≤ rowFrom.val); omega
    obtain ⟨ar_row, har_row, har_row_v⟩ := slice_idx_ok ar.slice rowFrom (by change _ < ar.val.length; omega)
    have hvar_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Usize 2#usize))
        ar rowFrom = ok ar_row := by
      simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref] using har_row
    have har_row_len : ar_row.val.length = 2 := by simpa [h2] using ar_row.property
    obtain ⟨slotU, hslotU, hslotU_v⟩ := arr_idx_ok ar_row side (by omega)
    have hslot_eq : slotU = (ar.val[rowU.val]!).val[side.val]! := by
      have har_eq : ar_row = ar.val[rowU.val]! := by
        rw [har_row_v, getElem!_pos ar.val rowU.val (by omega)]; simp only [hcast]; rfl
      rw [hslotU_v, ← getElem!_pos ar_row.val side.val (by omega), har_eq]
    have hnot_ge_slot : ¬ (slotU >= 2#usize) := by
      change ¬ ((2#usize).val ≤ slotU.val); rw [hslot_eq]; omega
    have har_m' : ar.index_mut_usize rowFrom = ok (ar_row, ar.set rowFrom) := by
      unfold alloc.vec.Vec.index_mut_usize
      have hidx_v : ar.index_usize rowFrom = ok ar_row := har_row
      rw [hidx_v]; simp [bind_tc_eq, bind_ok]
    obtain ⟨⟨_, arr_back1⟩, harr1, _, harr1_back⟩ := arr_idx_mut_ok ar_row side (by omega)
    obtain ⟨a_limbs, ha_tv, ha_hl⟩ := host_tuple_limbs_eq_tuple_value platform trace hs hl
      rowU startU countU tweak tuple hrow_lt hc h8 hst htup
    obtain ⟨q1, hq1_res, hq1_can, _⟩ := I3.side_compress_model25 platform trace hs hl lambda hlam
      tag htagc rowU startU countU tweak tuple hrow_lt hc h8 hst htup
    have hq1_comp : aspis_statement.logup.compress_tagged_tuple tag (Array.to_slice a_limbs) lambda = ok q1 := by
      unfold I3.linkCompressRes at hq1_res
      rw [ha_tv] at hq1_res
      simpa [lift, bind_tc_eq, bind_ok] using hq1_res
    obtain ⟨v_row, hv_row, hv_row_v⟩ := slice_idx_ok vals.slice rowFrom (by change _ < vals.val.length; omega)
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
        vals rowFrom = ok v_row := by
      simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref] using hv_row
    have hv_row_len : v_row.val.length = 2 := by simpa [h2] using v_row.property
    obtain ⟨v_side, hv_side, hv_side_v⟩ := arr_idx_ok v_row side (by omega)
    have hv_side_len : v_side.val.length = 2 := by simpa [h2] using v_side.property
    obtain ⟨q0, hq0, hq0_v⟩ := arr_idx_ok v_side slotU (by rw [hslot_eq]; omega)
    have hq0_eq : q0 = ((vals.val[rowU.val]!).val[side.val]!).val[slotU.val]! := by
      have hv_eq : v_row = vals.val[rowU.val]! := by
        rw [hv_row_v, getElem!_pos vals.val rowU.val (by omega)]; simp only [hcast]; rfl
      have hvs_eq : v_side = (vals.val[rowU.val]!).val[side.val]! := by
        rw [hv_side_v, ← getElem!_pos v_row.val side.val (by omega), hv_eq]
      rw [hq0_v, ← getElem!_pos v_side.val slotU.val (by rw [hslot_eq]; omega), hvs_eq]
    have hq0_can : CanonQM31 q0 := by rw [hq0_eq, hslot_eq]; exact hvcan rowU.val hrow_lt side.val hside _ slot_lt
    obtain ⟨q2, hq2, hq2_can, hq2_abs⟩ := qm31_add_refines q0 q1 hq0_can hq1_can
    have hv_m' : vals.index_mut_usize rowFrom = ok (v_row, vals.set rowFrom) := by
      unfold alloc.vec.Vec.index_mut_usize
      have hidx_v : vals.index_usize rowFrom = ok v_row := hv_row
      rw [hidx_v]; simp [bind_tc_eq, bind_ok]
    obtain ⟨⟨v_side_m, v_back3⟩, hvs_m, hvs_m_v, hvs_m_back⟩ := arr_idx_mut_ok v_row side (by omega)
    dsimp only at hvs_m_v hvs_m_back
    have hvsm_eq : v_side_m = v_side := by
      rw [hvs_m_v, ← getElem!_pos v_row.val side.val (by omega),
        getElem!_pos v_row.val side.val (by omega), ← hv_side_v]
    obtain ⟨a6, ha6, ha6_v⟩ := arr_upd_ok v_side_m slotU q2 (by rw [hvsm_eq, hslot_eq]; omega)
    let i2 := Usize.wrapping_add slotU 1#usize
    have hi2_val : i2.val = slotU.val + 1 := usize_wrapping_add_1_s6 platform slotU (by rw [hslot_eq]; omega)
    let ar1 := ar.set rowFrom (arr_back1 i2)
    let vals1 := vals.set rowFrom (v_back3 a6)
    have hv_m_back : ∀ x, (vals.set rowFrom x).val = vals.val.set rowFrom.val x := fun _ => by simp [alloc.vec.Vec.set]
    have har_m_back : ∀ x, (ar.set rowFrom x).val = ar.val.set rowFrom.val x := fun _ => by simp [alloc.vec.Vec.set]
    have hvrm_eq : v_row = v_row := rfl
    have harm_eq : ar_row = ar_row := rfl
    refine ⟨vals1, ar1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [rowFrom] at har_row hv_row har_m' hv_m'
      have hnot_1024 : ¬ (1024 ≤ tuple.row.val) := by omega
      have hnot_2 : ¬ (2 ≤ slotU.val) := by rw [hslot_eq]; omega
      have har_idx' : ar.index_usize (core.convert.num.FromUsizeU16.from tuple.row) = ok ar_row := har_row
      have hv_idx' : vals.index_usize (core.convert.num.FromUsizeU16.from tuple.row) = ok v_row := hv_row
      simp [lift, hnot_1024, hnot_2, har_idx', hslotU, har_m',
        harr1, ha_hl, core.result.Result.Insts.CoreOpsTry.branch,
        hv_idx', hv_side, hq0, hq1_comp, hq2, hv_m', hvs_m, ha6, bind_tc_eq, bind_ok]
      exact ⟨rfl, rfl⟩
    · change (vals.set rowFrom (v_back3 a6)).val.length = 1024
      rw [hv_m_back, List.length_set, hvlen]
    · change (ar.set rowFrom (arr_back1 i2)).val.length = 1024
      rw [har_m_back, List.length_set, halen]
    · intro r hr s hs2 j hj
      have hr_set : vals1.val = vals.val.set rowU.val (v_back3 a6) := by
        change (vals.set rowFrom (v_back3 a6)).val = _; rw [hv_m_back, hcast]
      by_cases hrr : r = rowU.val
      · rw [hrr, hr_set, getElem!_set_self _ _ _ (by omega)]
        have hs_set : (v_back3 a6).val = v_row.val.set side.val a6 := by
          rw [hvs_m_back, hvrm_eq]
        by_cases hss : s = side.val
        · rw [hss, hs_set, getElem!_set_self _ _ _ (by omega)]
          have hj_set : a6.val = v_side.val.set slotU.val q2 := by rw [ha6_v, hvsm_eq]
          by_cases hjj : j = slotU.val
          · rw [hjj, hj_set, getElem!_set_self _ _ _ (by rw [hslot_eq]; omega)]
            exact hq2_can
          · rw [hj_set, getElem!_set_ne _ _ _ _ (Ne.symm hjj)]
            have hv_eq : v_row = vals.val[rowU.val]! := by
              rw [hv_row_v, getElem!_pos vals.val rowU.val (by omega)]; simp only [hcast]; rfl
            have hvs_eq : v_side = (vals.val[rowU.val]!).val[side.val]! := by
              rw [hv_side_v, ← getElem!_pos v_row.val side.val (by omega), hv_eq]
            rw [hvs_eq]; exact hvcan rowU.val hrow_lt side.val hside j hj
        · rw [hs_set, getElem!_set_ne _ _ _ _ (Ne.symm hss)]
          have hv_eq : v_row = vals.val[rowU.val]! := by
            rw [hv_row_v, getElem!_pos vals.val rowU.val (by omega)]; simp only [hcast]; rfl
          rw [hv_eq]; exact hvcan rowU.val hrow_lt s hs2 j hj
      · rw [hr_set, getElem!_set_ne _ _ _ _ (Ne.symm hrr)]
        exact hvcan r hr s hs2 j hj
    · intro r hr s hs2
      have hr_set : ar1.val = ar.val.set rowU.val (arr_back1 i2) := by
        change (ar.set rowFrom (arr_back1 i2)).val = _; rw [har_m_back, hcast]
      by_cases hrr : r = rowU.val
      · rw [hrr, hr_set, getElem!_set_self _ _ _ (by omega)]
        have hs_set : (arr_back1 i2).val = ar_row.val.set side.val i2 := by
          rw [harr1_back, harm_eq]
        by_cases hss : s = side.val
        · rw [hss, hs_set, getElem!_set_self _ _ _ (by omega), hi2_val, hslot_eq]; simp
        · rw [hs_set, getElem!_set_ne _ _ _ _ (Ne.symm hss)]
          have har_eq : ar_row = ar.val[rowU.val]! := by
            rw [har_row_v, getElem!_pos ar.val rowU.val (by omega)]; simp only [hcast]; rfl
          rw [har_eq]; simp [hss]
      · rw [hr_set, getElem!_set_ne _ _ _ _ (Ne.symm hrr)]; simp [hrr]
    · intro r hr s hs2 j hj
      have hr_set : vals1.val = vals.val.set rowU.val (v_back3 a6) := by
        change (vals.set rowFrom (v_back3 a6)).val = _; rw [hv_m_back, hcast]
      by_cases hrr : r = rowU.val
      · rw [hrr, hr_set, getElem!_set_self _ _ _ (by omega)]
        have hs_set : (v_back3 a6).val = v_row.val.set side.val a6 := by
          rw [hvs_m_back, hvrm_eq]
        by_cases hss : s = side.val
        · rw [hss, hs_set, getElem!_set_self _ _ _ (by omega)]
          have hj_set : a6.val = v_side.val.set slotU.val q2 := by rw [ha6_v, hvsm_eq]
          by_cases hjj : j = slotU.val
          · rw [hjj, hj_set, getElem!_set_self _ _ _ (by rw [hslot_eq]; omega), hq2_abs, hq0_eq,
              I3.successfulValue_eq _ q1 hq1_res]
            simp [hslot_eq]
          · rw [hj_set, getElem!_set_ne _ _ _ _ (Ne.symm hjj)]
            have hv_eq : v_row = vals.val[rowU.val]! := by
              rw [hv_row_v, getElem!_pos vals.val rowU.val (by omega)]; simp only [hcast]; rfl
            have hvs_eq : v_side = (vals.val[rowU.val]!).val[side.val]! := by
              rw [hv_side_v, ← getElem!_pos v_row.val side.val (by omega), hv_eq]
            rw [hvs_eq, if_neg (by rw [← hslot_eq]; simp [hjj]), add_zero]
        · rw [hs_set, getElem!_set_ne _ _ _ _ (Ne.symm hss)]
          have hv_eq : v_row = vals.val[rowU.val]! := by
            rw [hv_row_v, getElem!_pos vals.val rowU.val (by omega)]; simp only [hcast]; rfl
          rw [hv_eq, if_neg (by simp [hss]), add_zero]
      · rw [hr_set, getElem!_set_ne _ _ _ _ (Ne.symm hrr), if_neg (by simp [hrr]), add_zero]
  -- Now run `lean_copy_row_values_loop` with exact invariant for k = 0..136
  let a1_init := Array.repeat 2#usize (Array.repeat 2#usize aspis_core.field.QM31.ZERO)
  let a2_init := Array.repeat 2#usize 0#usize
  have hcl_a1 : (core.clone.CloneArray 2#usize
      (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone)).clone a1_init = ok a1_init := by
    have hinner : ∀ y : Array aspis_core.field.QM31 2#usize,
        (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone).clone y = ok y := fun y => by
      obtain ⟨y', hy', heq⟩ := I2.spec_to_ok29
        (core.array.CloneArray.clone_spec aspis_core.field.QM31.Insts.CoreCloneClone y (fun _ _ => rfl))
      subst heq; exact hy'
    obtain ⟨x', hx', heq⟩ := I2.spec_to_ok29
      (core.array.CloneArray.clone_spec
        (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone) a1_init (fun y _ => hinner y))
    subst heq; exact hx'
  have hcl_a2 : (core.clone.CloneArray 2#usize core.clone.CloneUsize).clone a2_init = ok a2_init := by
    obtain ⟨x', hx', heq⟩ := I2.spec_to_ok29
      (core.array.CloneArray.clone_spec core.clone.CloneUsize a2_init (fun _ _ => rfl))
    subst heq; exact hx'
  obtain ⟨vals0, hvals0, hvals0_vals, hvals0_len⟩ := I2.spec_to_ok29
    (alloc.vec.from_elem_spec
      (core.clone.CloneArray 2#usize (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone))
      a1_init 1024#usize hcl_a1)
  obtain ⟨ar0, har0, har0_vals, har0_len⟩ := I2.spec_to_ok29
    (alloc.vec.from_elem_spec
      (core.clone.CloneArray 2#usize core.clone.CloneUsize)
      a2_init 1024#usize hcl_a2)
  have hsp :
      host_semantic.lean_copy_row_values_loop trace lambda R vals0 ar0 none 0#usize ⦃ res =>
        res.2 = none ∧
        res.1.val.length = 1024 ∧
        (∀ r < 1024, ∀ side < 2, ∀ j < 2, CanonQM31 ((res.1.val[r]!).val[side]!).val[j]!) ∧
        (∀ r < 1024, ∀ j < 2,
          absQM31 ((res.1.val[r]!).val[0]!).val[j]! =
            ∑ i ∈ Finset.range 136,
              if (I3.copyLinks[i]!).producer.row.val = r ∧ (I3.copyLinks[i]!).producer.slot.val = j then
                match R.val[i]? with
                | some link => absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.producer lambda))
                | none => 0
              else 0) ∧
        (∀ r < 1024, ∀ j < 2,
          absQM31 ((res.1.val[r]!).val[1]!).val[j]! =
            ∑ i ∈ Finset.range 136,
              if (I3.copyLinks[i]!).consumer.row.val = r ∧ (I3.copyLinks[i]!).consumer.slot.val = j then
                match R.val[i]? with
                | some link => absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.consumer lambda))
                | none => 0
              else 0) ⦄ := by
    unfold host_semantic.lean_copy_row_values_loop
    apply loop.spec_decr_nat
      (fun st : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize) ×
                alloc.vec.Vec (Array Usize 2#usize) × Option r1_wire.Error × Usize => 136 - st.2.2.2.val)
      (fun st =>
        st.2.2.1 = none ∧ st.2.2.2.val ≤ 136 ∧
        st.1.val.length = 1024 ∧ st.2.1.val.length = 1024 ∧
        (∀ r < 1024, ∀ s < 2, ∀ j < 2, CanonQM31 ((st.1.val[r]!).val[s]!).val[j]!) ∧
        (∀ r < 1024, (st.2.1.val[r]!).val[0]!.val = copyArityUpTo st.2.2.2.val r true ∧
                     (st.2.1.val[r]!).val[1]!.val = copyArityUpTo st.2.2.2.val r false) ∧
        (∀ r < 1024, ∀ j < 2,
          absQM31 ((st.1.val[r]!).val[0]!).val[j]! =
            ∑ i ∈ Finset.range st.2.2.2.val,
              if (I3.copyLinks[i]!).producer.row.val = r ∧ (I3.copyLinks[i]!).producer.slot.val = j then
                match R.val[i]? with
                | some link => absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.producer lambda))
                | none => 0
              else 0) ∧
        (∀ r < 1024, ∀ j < 2,
          absQM31 ((st.1.val[r]!).val[1]!).val[j]! =
            ∑ i ∈ Finset.range st.2.2.2.val,
              if (I3.copyLinks[i]!).consumer.row.val = r ∧ (I3.copyLinks[i]!).consumer.slot.val = j then
                match R.val[i]? with
                | some link => absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.consumer lambda))
                | none => 0
              else 0))
    · rintro ⟨vals, ar, fail, k⟩ ⟨hfail, hk_le, hvlen, halen, hvcan, har, hsp0, hsp1⟩
      subst hfail
      dsimp only at hk_le hvlen halen hvcan har hsp0 hsp1 ⊢
      by_cases hlt : k < alloc.vec.Vec.len R
      · have hk136 : k.val < 136 := by
          have : k.val < (alloc.vec.Vec.len R).val := hlt
          have hll : (alloc.vec.Vec.len R).val = R.val.length := rfl
          omega
        obtain ⟨link, hlink_idx, hlink_v⟩ := slice_idx_ok R.slice k (by change k.val < R.val.length; omega)
        have hR_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyLinkV1)
            R k = ok link := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using hlink_idx
        obtain ⟨s, link', e, hsk, hrk, hek, hl25, hok, hm⟩ := hrok k.val hk136
        have hlink_eq : link = link' := by
          have h1 : R.val[k.val]? = some link := by
            rw [List.getElem?_eq_getElem (by omega : k.val < R.val.length), hlink_v]; rfl
          exact Option.some.inj (h1.symm.trans hrk)
        subst hlink_eq
        have he_bang : I3.copyLinks[k.val]! = e := by
          rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        obtain ⟨hid, htag, _, _, hprod, hcons⟩ := hl25
        obtain ⟨⟨hc1, hc2⟩, ⟨h81, h82⟩, ⟨hst1, hst2⟩⟩ := I3.params25_side s
        obtain ⟨_, _, hmpr, _, hmcr, _⟩ := hm
        have htagc : CanonM31 link.tag := by rw [htag]; exact I3.tag_canon25 _ (by simp [I2.u16n9]; omega)
        obtain ⟨hpar_eq, hcar_eq, hpr_lt, hcr_lt, _, _⟩ := copyLink_static_props platform k.val hk136
        rw [he_bang] at hpar_eq hcar_eq hpr_lt hcr_lt
        have hslot_lt := I3.copy_slots_lt25 k.val hk136
        rw [he_bang] at hslot_lt
        have hok_rows : e.producer.row = s.producer_row ∧ e.consumer.row = s.consumer_row := by
          unfold I3.entryOk25 at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact ⟨hok.1.1.1.1.1.2, hok.1.1.1.1.2⟩
        have hpr_row : link.producer.row.val = (UScalar.cast .Usize s.producer_row).val := by
          rw [I3.cast_usize_val25, hmpr, hok_rows.1]
        have hcr_row : link.consumer.row.val = (UScalar.cast .Usize s.consumer_row).val := by
          rw [I3.cast_usize_val25, hmcr, hok_rows.2]
        have hpr_val : (UScalar.cast .Usize s.producer_row).val = e.producer.row.val := by
          rw [← hpr_row, hmpr]
        have hcr_val : (UScalar.cast .Usize s.consumer_row).val = e.consumer.row.val := by
          rw [← hcr_row, hmcr]
        -- Step 1: producer endpoint (side 0)
        have hslot0_eq : (ar.val[(UScalar.cast .Usize s.producer_row).val]!).val[0]!.val = e.producer.slot.val := by
          rw [hpr_val, (har e.producer.row.val hpr_lt).1, hpar_eq]
        obtain ⟨vals1, ar1, he1, hv1_len, ha1_len, hv1_can, ha1_eq, hv1_abs⟩ :=
          hadd_ep vals ar 0#usize (by rw [show (0#usize).val = 0 from rfl]; omega) (UScalar.cast .Usize s.producer_row)
            _ _ _ link.producer link.tag hvlen halen hvcan hpr_row (by omega) hc1 h81 hst1 hprod htagc
            (by change (ar.val[(UScalar.cast .Usize s.producer_row).val]!).val[(0#usize).val]!.val < 2
                have h0 : (0#usize).val = 0 := rfl
                rw [h0, hslot0_eq]; exact hslot_lt.1)
        -- Step 2: consumer endpoint (side 1)
        have hslot1_eq : (ar1.val[(UScalar.cast .Usize s.consumer_row).val]!).val[1]!.val = e.consumer.slot.val := by
          have ha1' := ha1_eq (UScalar.cast .Usize s.consumer_row).val (by omega) 1 (by omega)
          have h0 : (0#usize).val = 0 := rfl
          rw [h0] at ha1'
          simp only [show (1 : Nat) ≠ 0 by omega, and_false, ↓reduceIte, add_zero] at ha1'
          rw [ha1', hcr_val, (har e.consumer.row.val hcr_lt).2, hcar_eq]
        obtain ⟨vals2, ar2, he2, hv2_len, ha2_len, hv2_can, ha2_eq, hv2_abs⟩ :=
          hadd_ep vals1 ar1 1#usize (by rw [show (1#usize).val = 1 from rfl]; omega) (UScalar.cast .Usize s.consumer_row)
            _ _ _ link.consumer link.tag hv1_len ha1_len hv1_can hcr_row (by omega) hc2 h82 hst2 hcons htagc
            (by change (ar1.val[(UScalar.cast .Usize s.consumer_row).val]!).val[(1#usize).val]!.val < 2
                have h1 : (1#usize).val = 1 := rfl
                rw [h1, hslot1_eq]; exact hslot_lt.2)
        have hadd_link : host_semantic.add_copy_link trace vals ar link lambda = ok (.Ok (), vals2, ar2) := by
          unfold host_semantic.add_copy_link
          simp [he1, core.result.Result.Insts.CoreOpsTry.branch, he2, bind_tc_eq, bind_ok]
        have hk_step : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
          usize_wrapping_add_1_s6 platform k (by omega)
        have hR_idx' : R.index_usize k = ok link := hlink_idx
        have hstep_body :
            host_semantic.lean_copy_row_values_loop.body trace lambda R vals ar none k =
            ok (ControlFlow.cont (vals2, ar2, none, Usize.wrapping_add k 1#usize)) := by
          unfold host_semantic.lean_copy_row_values_loop.body
          simp [hlt, hR_idx', hadd_link, lift, bind_tc_eq, bind_ok]
        rw [hstep_body, spec_ok]
        refine ⟨⟨rfl, by rw [hk_step]; omega, hv2_len, ha2_len, hv2_can, ?_, ?_, ?_⟩, by rw [hk_step]; omega⟩
        · intro r hr
          have h0 : (0#usize).val = 0 := rfl
          have h1 : (1#usize).val = 1 := rfl
          rw [hk_step, copyArityUpTo_succ, copyArityUpTo_succ, copyLink_getD_eq_bang, he_bang]
          constructor
          · have ha2' := ha2_eq r hr 0 (by omega)
            have ha1' := ha1_eq r hr 0 (by omega)
            rw [h1] at ha2'; rw [h0] at ha1'
            simp only [show (0 : Nat) ≠ 1 by omega, and_false, ↓reduceIte, add_zero] at ha2'
            rw [ha2', ha1', (har r hr).1, hpr_val]
            by_cases hre : e.producer.row.val = r
            · simp [hre]
            · simp [hre, Ne.symm hre]
          · have ha2' := ha2_eq r hr 1 (by omega)
            have ha1' := ha1_eq r hr 1 (by omega)
            rw [h1] at ha2'; rw [h0] at ha1'
            simp only [show (1 : Nat) ≠ 0 by omega, and_false, ↓reduceIte, add_zero] at ha1'
            rw [ha2', ha1', (har r hr).2, hcr_val]
            by_cases hre : e.consumer.row.val = r
            · simp [hre]
            · simp [hre, Ne.symm hre]
        · intro r hr j hj
          have h0 : (0#usize).val = 0 := rfl
          have h1 : (1#usize).val = 1 := rfl
          rw [hk_step, Finset.sum_range_succ, ← hsp0 r hr j hj, he_bang, hrk]
          have h2' := hv2_abs r hr 0 (by omega) j hj
          have h1' := hv1_abs r hr 0 (by omega) j hj
          rw [h1] at h2'; rw [h0] at h1'
          simp only [show (0 : Nat) ≠ 1 by omega, false_and, and_false, ↓reduceIte, add_zero] at h2'
          rw [h2', h1', hslot0_eq, hpr_val]
          congr 1
          by_cases hcond : e.producer.row.val = r ∧ e.producer.slot.val = j
          · rw [if_pos ⟨hcond.1.symm, rfl, hcond.2.symm⟩, if_pos hcond]
          · rw [if_neg (fun h => hcond ⟨h.1.symm, h.2.2.symm⟩), if_neg hcond]
        · intro r hr j hj
          have h0 : (0#usize).val = 0 := rfl
          have h1 : (1#usize).val = 1 := rfl
          rw [hk_step, Finset.sum_range_succ, ← hsp1 r hr j hj, he_bang, hrk]
          have h2' := hv2_abs r hr 1 (by omega) j hj
          have h1' := hv1_abs r hr 1 (by omega) j hj
          rw [h1] at h2'; rw [h0] at h1'
          simp only [show (1 : Nat) ≠ 0 by omega, false_and, and_false, ↓reduceIte, add_zero] at h1'
          rw [h2', h1', hslot1_eq, hcr_val]
          congr 1
          by_cases hcond : e.consumer.row.val = r ∧ e.consumer.slot.val = j
          · rw [if_pos ⟨hcond.1.symm, rfl, hcond.2.symm⟩, if_pos hcond]
          · rw [if_neg (fun h => hcond ⟨h.1.symm, h.2.2.symm⟩), if_neg hcond]
      · have hk136 : k.val = 136 := by
          have : ¬ (k.val < (alloc.vec.Vec.len R).val) := hlt
          have hll : (alloc.vec.Vec.len R).val = R.val.length := rfl
          omega
        unfold host_semantic.lean_copy_row_values_loop.body
        simp only [hlt, ↓reduceIte, spec_ok]
        refine ⟨trivial, hvlen, hvcan, ?_, ?_⟩
        · intro r hr j hj; simpa [hk136] using hsp0 r hr j hj
        · intro r hr j hj; simpa [hk136] using hsp1 r hr j hj
    · -- Initial state at k = 0
      have hv0_len : vals0.val.length = 1024 := by rw [hvals0_vals, List.length_replicate, h1024]
      have ha0_len : ar0.val.length = 1024 := by rw [har0_vals, List.length_replicate, h1024]
      have hv0_get : ∀ r < 1024, vals0.val[r]! = a1_init := fun r hr => by
        rw [hvals0_vals, getElem!_pos _ r (by rw [List.length_replicate, h1024]; omega), List.getElem_replicate]
      have ha0_get : ∀ r < 1024, ar0.val[r]! = a2_init := fun r hr => by
        rw [har0_vals, getElem!_pos _ r (by rw [List.length_replicate, h1024]; omega), List.getElem_replicate]
      refine ⟨rfl, by simp, hv0_len, ha0_len, ?_, ?_, ?_, ?_⟩
      · intro r hr s hs2 j hj
        rw [hv0_get r hr]
        simp only [a1_init, Array.repeat_val]
        rw [getElem!_pos _ s (by rw [List.length_replicate, h2]; omega), List.getElem_replicate]
        simp only [Array.repeat_val]
        rw [getElem!_pos _ j (by rw [List.length_replicate, h2]; omega), List.getElem_replicate]
        exact qm31_zero_canon
      · intro r hr
        rw [ha0_get r hr]
        simp only [a2_init, Array.repeat_val, copyArityUpTo_zero]
        have h0 : (0#usize).val = 0 := rfl
        constructor
        · rw [getElem!_pos _ 0 (by rw [List.length_replicate, h2]; omega), List.getElem_replicate, h0]; rfl
        · rw [getElem!_pos _ 1 (by rw [List.length_replicate, h2]; omega), List.getElem_replicate, h0]; rfl
      · intro r hr j hj
        rw [hv0_get r hr]
        simp only [a1_init, Array.repeat_val, Finset.range_zero, Finset.sum_empty]
        rw [getElem!_pos _ 0 (by rw [List.length_replicate, h2]; omega), List.getElem_replicate]
        simp only [Array.repeat_val]
        rw [getElem!_pos _ j (by rw [List.length_replicate, h2]; omega), List.getElem_replicate]
        exact absQM31_zero
      · intro r hr j hj
        rw [hv0_get r hr]
        simp only [a1_init, Array.repeat_val, Finset.range_zero, Finset.sum_empty]
        rw [getElem!_pos _ 1 (by rw [List.length_replicate, h2]; omega), List.getElem_replicate]
        simp only [Array.repeat_val]
        rw [getElem!_pos _ j (by rw [List.length_replicate, h2]; omega), List.getElem_replicate]
        exact absQM31_zero
  obtain ⟨⟨vals, fail⟩, hloop, hfail, hvlen, hvcan, hsp0, hsp1⟩ := I2.spec_to_ok29 hsp
  subst hfail
  refine ⟨R, vals, hR, hRlen, ?_, hvlen, hvcan, hsp0, hsp1⟩
  unfold host_semantic.lean_copy_row_values
  dsimp only [a1_init, a2_init] at hvals0 har0
  simp only [hR, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    hvals0, har0, hloop, bind_tc_eq, bind_ok]
  rfl

/-! ## 5. Exact Equivalence Between `host_semantic.no_pole` and `helperClearAllSlots23` -/

theorem rows_clear_spec (platform : I1.PlatformWord64)
    (vals : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
    (hvals : vals.val.length = 1024)
    (masks : Array U16 64#usize) (chi : aspis_core.field.QM31) :
    ∃ b, host_semantic.rows_clear vals masks chi = ok b ∧
      (b = true ↔ ∀ r < 1024,
        Nat.testBit (masks.val[r / 16]!).val (r % 16) = true →
        ∀ s < 2, ∀ t < 2, chi ≠ ((vals.val[r]!).val[s]!).val[t]!) := by
  have h64 : (64#usize).val = 64 := rfl
  have hm_len : masks.val.length = 64 := by simpa [h64] using masks.property
  have hsp : host_semantic.rows_clear vals masks chi ⦃ b =>
      b = true ↔ ∀ r < 1024,
        Nat.testBit (masks.val[r / 16]!).val (r % 16) = true →
        ∀ s < 2, ∀ t < 2, chi ≠ ((vals.val[r]!).val[s]!).val[t]! ⦄ := by
    unfold host_semantic.rows_clear host_semantic.rows_clear_loop
    apply loop.spec_decr_nat
      (fun st : Bool × Usize × U32 => 1024 - st.2.1.val)
      (fun st => st.2.1.val ≤ 1024 ∧ st.2.2.val = st.2.1.val ∧
        (st.1 = true ↔ ∀ r < st.2.1.val,
          Nat.testBit (masks.val[r / 16]!).val (r % 16) = true →
          ∀ s < 2, ∀ t < 2, chi ≠ ((vals.val[r]!).val[s]!).val[t]!))
    · rintro ⟨cl, row, row32⟩ ⟨hrow_le, h32, hinv⟩
      dsimp only at hrow_le h32 hinv
      unfold host_semantic.rows_clear_loop.body
      by_cases hlt : row < alloc.vec.Vec.len vals
      · have hlt_v : row.val < 1024 := by
          have : row.val < vals.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨a, ha, ha_v⟩ := slice_idx_ok vals.slice row (by change row.val < vals.val.length; omega)
        have hva : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
            vals row = ok a := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using ha
        have ha_eq : a = vals.val[row.val]! := by
          rw [ha_v, getElem!_pos vals.val row.val (by omega)]; rfl
        have hshr : (Usize.wrapping_shr row 4#u32).val = row.val / 16 := I3.shr4_val37 platform row
        obtain ⟨m, hm, hm_v⟩ := arr_idx_ok masks (Usize.wrapping_shr row 4#u32) (by omega)
        have hm_eq : m = masks.val[row.val / 16]! := by
          rw [hm_v, getElem!_pos masks.val (row.val / 16) (by omega)]; simp only [hshr]
        have hmc : ∃ b, host_semantic.masked_row_clear masks a row row32 chi = ok b ∧
            (b = true ↔ (Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true →
              ∀ s < 2, ∀ t < 2, chi ≠ ((vals.val[row.val]!).val[s]!).val[t]!)) := by
          unfold host_semantic.masked_row_clear
          simp only [lift, hm, bind_tc_eq, bind_ok]
          have hprobe := I3.probe_zero_iff37 m row32 (row.val % 16) (by rw [h32])
          by_cases hzero : (m &&& U16.wrapping_shl 1#u16 (row32 &&& 15#u32)) = 0#u16
          · rw [if_pos hzero]
            have htb : Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = false := by
              rw [← hm_eq]; exact hprobe.mp hzero
            exact ⟨true, rfl, by rw [htb]; simp⟩
          · rw [if_neg hzero]
            have htb : Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true := by
              cases hb : Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16)
              · rw [← hm_eq] at hb; exact absurd (hprobe.mpr hb) hzero
              · rfl
            obtain ⟨b, hb, hbs⟩ := PTOP.R2L.Join.row_clear_spec platform a chi
            refine ⟨b, hb, ?_⟩
            rw [← ha_eq]
            simp only [htb, true_imp_iff, hbs]
            have h2u : (2#usize).val = 2 := rfl
            have ha2len : a.val.length = 2 := by simpa [h2u] using a.property
            have hget_a : ∀ (J1 : Inhabited (Array aspis_core.field.QM31 2#usize))
                (J2 : Inhabited aspis_core.field.QM31)
                (s : Nat) (hs : s < 2) (t : Nat) (ht : t < 2),
                (@getElem! (List aspis_core.field.QM31) ℕ _ _ List.instGetElem?NatLtLength J2
                  (@getElem! (List (Array aspis_core.field.QM31 2#usize)) ℕ _ _ List.instGetElem?NatLtLength J1
                    a.val s).val t) =
                (a.val[s]'(by rw [ha2len]; exact hs)).val[t]'(by
                  have := (a.val[s]'(by rw [ha2len]; exact hs)).property; omega) := by
              intro J1 J2 s hs t ht
              have htlen : t < (a.val[s]'(by rw [ha2len]; exact hs)).val.length := by
                have := (a.val[s]'(by rw [ha2len]; exact hs)).property; omega
              simp only [List.getElem!_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [ha2len]; exact hs),
                Option.getD_some, List.getElem?_eq_getElem htlen]
            constructor
            · intro hall s hs t ht
              have h := hall s hs t ht
              rw [hget_a _ _ s hs t ht] at h
              rw [hget_a _ _ s hs t ht]
              exact h
            · intro hall s hs t ht
              have h := hall s hs t ht
              rw [hget_a _ _ s hs t ht] at h
              rw [hget_a _ _ s hs t ht]
              exact h
        obtain ⟨b, hb, hbs⟩ := hmc
        have hstep1 := usize_wrapping_add_1_s6 platform row (by omega)
        have hstep32 : (U32.wrapping_add row32 1#u32).val = row32.val + 1 := by
          show (row32.val + 1) % 2 ^ 32 = row32.val + 1
          omega
        simp only [hva, hb, lift, bind_tc_eq, bind_ok, spec_ok]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        rw [Bool.and_eq_true, hinv, hbs, hstep1]
        constructor
        · intro ⟨hprev, hcur⟩ r hr htb s hs t ht
          by_cases hrr : r < row.val
          · exact hprev r hrr htb s hs t ht
          · have : r = row.val := by omega
            subst this; exact hcur htb s hs t ht
        · intro hall
          exact ⟨fun r hr => hall r (by omega), hall row.val (by omega)⟩
      · have hrow1024 : row.val = 1024 := by
          have : ¬ (row.val < vals.val.length) := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte, spec_ok]
        rw [hinv, hrow1024]
    · refine ⟨by simp, by simp, ?_⟩
      simp
  exact I2.spec_to_ok29 hsp

theorem variantEq25_of_compileReturn32 (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled) :
    I3.VariantEq25 compiled.trace.variant (I3.copyVariantOf48 (I3.modelVariantOf48 payment)) := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, h⟩ := hcomp
    have hv := I3.transfer_variant27 p w ctx s compiled h
    simp [I3.modelVariantOf48, I3.copyVariantOf48, I3.VariantEq25]
    exact hv
  | Withdrawal p =>
    obtain ⟨w, ctx, s, h⟩ := hcomp
    have hv := I3.withdrawal_variant27 p w ctx s compiled h
    simp [I3.modelVariantOf48, I3.copyVariantOf48, I3.VariantEq25]
    exact hv

/-- Exact equivalence between `host_semantic.no_pole` and `helperClearAllSlots23`
on the SAME compiled payment `(payment, compiled)` for ALL `(lam, chi : Q4)`. -/
theorem host_semantic_no_pole_iff_helperClearAllSlots23
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total) (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total) (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled) (hst : I2.CompilationStorage compiled)
    (lam chi : Q4) :
    let pre := I3.preOf39 (I3.canonicalEmbedding42 base) compiled
    let idx := I3.indexOf47 compiled
    let var := I3.modelVariantOf48 payment
    ∃ b, host_semantic.no_pole compiled (q4ToQM31 lam) (q4ToQM31 chi) = ok (.Ok b) ∧
      (b = true ↔ helperClearAllSlots23 pre idx var (SRep lam) (SRep chi)) := by
  intro pre idx var
  have hcan : I1.CanonicalCompilation compiled := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w, ctx, s, h⟩ := hcomp; exact (I1.i1_target platform).1 p w ctx s compiled h
    | Withdrawal p => obtain ⟨w, ctx, s, h⟩ := hcomp; exact (I1.i1_target platform).2 p w ctx s compiled h
  have hlam : CanonQM31 (q4ToQM31 lam) := q4ToQM31_canon lam
  have hchi : CanonQM31 (q4ToQM31 chi) := q4ToQM31_canon chi
  obtain ⟨R, vals, hR, hRlen, hvals_ok, hvals_len, hvcan, hsp0, hsp1⟩ :=
    lean_copy_row_values_exact platform contents reserve72 compiled.trace hcan.1 hcan.2.1 (q4ToQM31 lam) hlam
  have hmasks_ok : pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS) :=
    dynamic_active_masks_match_pinned platform contents reserve72
      sortTotal (sortPerm_of_adopted sortAdopted) dedupTotal (dedupMem_of_adopted dedupAdopted)
      stdVecIntoIterU16_proved
  obtain ⟨b, hb_ok, hb_spec⟩ := rows_clear_spec platform vals hvals_len aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS (q4ToQM31 chi)
  refine ⟨b, ?_, ?_⟩
  · unfold host_semantic.no_pole
    simp only [hvals_ok, core.result.Result.Insts.CoreOpsTry.branch, hmasks_ok,
      core.result.Result.map_err, hb_ok, bind_tc_eq, bind_ok]
  · rw [hb_spec]
    have hvar : I3.VariantEq25 compiled.trace.variant (I3.copyVariantOf48 var) :=
      variantEq25_of_compileReturn32 payment compiled hcomp
    have hpow : ∀ k, k < 16 → absQM31 (I3.patternPowerTable (q4ToQM31 lam))[k]! = (absQM31 (q4ToQM31 lam)) ^ (k + 1) :=
      fun k hk => I3.pattern_power_table25 platform (q4ToQM31 lam) hlam k hk
    -- Row-wise equality between `vals[r][side][j]` and `TraceReadDecomposeP.accumulated`
    have hrow_match : ∀ (r : TraceRows),
        let r0 := (R0P.rowOf r).val
        let acc := TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
          (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) (SRep lam) idx var
        (∀ j : Fin 2, absQM31 ((vals.val[r0]!).val[0]!).val[j.val]! = acc.producerValues j) ∧
        (∀ j : Fin 2, absQM31 ((vals.val[r0]!).val[1]!).val[j.val]! = acc.consumerValues j) := by
      intro r
      dsimp only
      let r0 := (R0P.rowOf r).val
      have hr0 : r0 < 1024 := (R0P.rowOf r).isLt
      let o : Fin 16 → QM31Exact := fun l => pre ⟨l.val, by omega⟩ r
      let opening : Nat → Polynomial QM31Exact := fun col =>
        Polynomial.C (if h : col < 16 then o ⟨col, h⟩ else 0)
      let point : Nat → Polynomial QM31Exact := fun i =>
        Polynomial.C (if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
      have hopen : I3.CopyOpen25 compiled.trace opening 0 r0 := by
        intro i hi
        have hcell : ∀ col, col < 16 → (opening col).eval 0 = I3.baseToQ (absM31 (I3.cellAt25 compiled.trace r0 col)) := by
          intro col hcol
          simp only [opening, Polynomial.eval_C, hcol, ↓reduceDIte, o, pre, I3.preOf39, hcol, ↓reduceIte]
          have hridx : I3.rowIndex39 r = r0 := rowIndex39_eq_rowOf r
          rw [hridx, I2.semantic_cell_eq_bank26 platform compiled hst col hcol r0 hr0]
          have hcan_cell : CanonM31 (I2.bankWord9 compiled col r0) := by
            unfold I2.bankWord9 I2.registryBankKind
            cases I2.intendedLate r0 <;> simp only [Bool.false_eq_true, ↓reduceIte, I2.bankByKind]
            · exact I3.bank_cell_canon25 _ hcan.1 col r0 hcol hr0
            · exact I3.bank_cell_canon25 _ hcan.2.1 col r0 hcol hr0
          rw [(I3.canonicalEmbedding42 base).value _ hcan_cell]
          rfl
        refine ⟨fun ps pc pt hpar _ k hk => hcell (ps + k) ?_, fun ps pc pt hpar _ k hk => hcell (ps + k) ?_⟩
        · have hu := (I3.copy_cells_used26 i hi).1 k (by rw [hpar]; exact hk)
          rw [hpar] at hu; unfold I2.CopyUsed26 at hu; omega
        · have hu := (I3.copy_cells_used26 i hi).2 k (by rw [hpar]; exact hk)
          rw [hpar] at hu; unfold I2.CopyUsed26 at hu; omega
      have hpt : ∀ i, i < 10 → (point i).eval 0 = if (r0 / 2 ^ (9 - i)) % 2 = 0 then 0 else 1 := by
        intro i _; simp only [point, Polynomial.eval_C]
      have hfold := copy_fold_match_repair platform (q4ToQM31 lam) hlam opening point o
        (R0P.rowOf r) 0 compiled.public_statement.live_snapshot.next_pair_index var
        (fun i => by simp [opening, i.isLt]) hpt
      rw [absQM31_q4ToQM31_eq_srep] at hfold
      have hlv := I3.link_values25 platform contents reserve72 R hR compiled.trace hcan.1 hcan.2.1
        compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) hlam
        (I3.copyVariantOf48 var) hvar opening 0 hpow r0 hr0 hopen
      have hfe := I3.copy_fold_eval25 point 0 r0 hr0 hpt
        (I3.compressedPatternPolynomial (q4ToQM31 lam) opening)
        compiled.public_statement.live_snapshot.next_pair_index (I3.copyVariantOf48 var) 136 le_rfl
      constructor
      · intro j
        have hfold_j : (I3.evalCopyState49 0 (I3.copyFoldPolynomial (I3.pointHighPolynomial point)
            (I3.pointLowPolynomial point) (I3.compressedPatternPolynomial (q4ToQM31 lam) opening)
            compiled.public_statement.live_snapshot.next_pair_index (I3.copyVariantOf48 var) 136)).producerValues j =
            (TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) (SRep lam) idx var).producerValues j :=
          congrArg (fun x => x.producerValues j) hfold
        rw [← hfold_j]
        change absQM31 ((vals.val[r0]!).val[0]!).val[j.val]! = ((I3.copyFoldPolynomial _ _ _ _ _ 136).pv j.val).eval 0
        rw [hsp0 r0 hr0 j.val j.isLt, (hfe j.val j.isLt).1]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨link, e, hrk, hek, hP, _, _, _, _⟩ := hlv i hi'
        have he_bang : I3.copyLinks[i]! = e := by
          rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        rw [hrk, he_bang]
        by_cases hcnd : e.producer.row.val = r0 ∧ e.producer.slot.val = j.val
        · rw [if_pos hcnd, if_pos hcnd, hP hcnd.1]
        · rw [if_neg hcnd, if_neg hcnd]
      · intro j
        have hfold_j : (I3.evalCopyState49 0 (I3.copyFoldPolynomial (I3.pointHighPolynomial point)
            (I3.pointLowPolynomial point) (I3.compressedPatternPolynomial (q4ToQM31 lam) opening)
            compiled.public_statement.live_snapshot.next_pair_index (I3.copyVariantOf48 var) 136)).consumerValues j =
            (TraceReadDecomposeP.accumulated o (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) (SRep lam) idx var).consumerValues j :=
          congrArg (fun x => x.consumerValues j) hfold
        rw [← hfold_j]
        change absQM31 ((vals.val[r0]!).val[1]!).val[j.val]! = ((I3.copyFoldPolynomial _ _ _ _ _ 136).cv j.val).eval 0
        rw [hsp1 r0 hr0 j.val j.isLt, (hfe j.val j.isLt).2.2.1]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨link, e, hrk, hek, _, hC, _, _, _⟩ := hlv i hi'
        have he_bang : I3.copyLinks[i]! = e := by
          rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        rw [hrk, he_bang]
        by_cases hcnd : e.consumer.row.val = r0 ∧ e.consumer.slot.val = j.val
        · rw [if_pos hcnd, if_pos hcnd, hC hcnd.1]
        · rw [if_neg hcnd, if_neg hcnd]
    -- Convert between `chi ≠ vals[r0][s][j]` and `SRep chi ≠ acc.{producer,consumer}Values j`
    unfold helperClearAllSlots23
    constructor
    · intro h r hact
      let r0 := (R0P.rowOf r).val
      have hr0 : r0 < 1024 := (R0P.rowOf r).isLt
      have htb : Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r0 / 16]!).val (r0 % 16) = true := by
        rw [copyActiveMask_eq_decide_copyActiveRow (R0P.rowOf r)]; exact decide_eq_true hact
      obtain ⟨hmp, hmc⟩ := hrow_match r
      constructor
      · intro k heq
        have hne := h r0 hr0 htb 0 (by omega) k.val k.isLt
        apply hne
        rw [← absQM31_eq_iff_of_canon hchi (hvcan r0 hr0 0 (by omega) k.val k.isLt),
          absQM31_q4ToQM31_eq_srep, hmp k]
        exact heq
      · intro k heq
        have hne := h r0 hr0 htb 1 (by omega) k.val k.isLt
        apply hne
        rw [← absQM31_eq_iff_of_canon hchi (hvcan r0 hr0 1 (by omega) k.val k.isLt),
          absQM31_q4ToQM31_eq_srep, hmc k]
        exact heq
    · intro h r0 hr0 htb s hs t ht heq
      let r : TraceRows := TracePhysP.physEquiv ⟨r0, hr0⟩
      have hrow_r : R0P.rowOf r = ⟨r0, hr0⟩ := by
        change R0P.rowOf (TraceModelP.physicalRow ⟨r0, hr0⟩) = ⟨r0, hr0⟩
        exact TraceReadGeometryP.row_physical ⟨r0, hr0⟩
      have hact : R0P.CopyActiveRow (R0P.rowOf r) := by
        rw [hrow_r]
        have := copyActiveMask_eq_decide_copyActiveRow ⟨r0, hr0⟩
        rw [this] at htb
        exact of_decide_eq_true htb
      obtain ⟨hmp, hmc⟩ := hrow_match r
      rw [hrow_r] at hmp hmc
      obtain ⟨hp, hc⟩ := h r hact
      have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with rfl | rfl
      · apply hp ⟨t, ht⟩
        rw [hrow_r, ← hmp ⟨t, ht⟩, ← absQM31_q4ToQM31_eq_srep, heq]
      · apply hc ⟨t, ht⟩
        rw [hrow_r, ← hmc ⟨t, ht⟩, ← absQM31_q4ToQM31_eq_srep, heq]

/-! ## 6. When `helperClearAllSlots23` Holds, `build_pool_v1_pair_forest_copy_helper_v1` Succeeds and Matches `helperR` -/

private theorem copy_logup_helper_term_ok_of_ne
    (chi endpoint : aspis_core.field.QM31) (hchi : CanonQM31 chi) (hend : CanonQM31 endpoint)
    (hne : absQM31 chi ≠ absQM31 endpoint)
    (weight : aspis_core.field.M31) (row : Usize) (side : aspis_statement.logup.LogUpSide) :
    ∃ out, aspis_statement.logup.copy_logup_helper_term chi endpoint weight row side = ok (.Ok out) := by
  unfold aspis_statement.logup.copy_logup_helper_term
  obtain ⟨q, hq, cq, eq⟩ := qm31_sub_refines chi endpoint hchi hend
  have hnz : absQM31 q ≠ 0 := by rw [eq]; exact sub_ne_zero.mpr hne
  obtain ⟨inv, hinv, _, _⟩ := qm31_try_inv_refines q cq hnz
  obtain ⟨out, hout⟩ := qm31_mul_m31_total_any inv weight
  exact ⟨out, by simp only [hq, hinv, hout, bind_tc_eq, bind_ok]⟩

private def countNonzero2 (w : Array aspis_core.field.M31 2#usize) : Nat :=
  (if w.val[0]! = aspis_core.field.M31.ZERO then 0 else 1) +
  (if w.val[1]! = aspis_core.field.M31.ZERO then 0 else 1)

theorem pool_v1_pair_forest_copy_rows_v1_ok_and_clear
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (trace : PoolV1PairForestTraceV1) (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (append_index : U64) (lambda : aspis_core.field.QM31) (hlam : CanonQM31 lambda) :
    ∃ (R : alloc.vec.Vec PoolV1PairCopyLinkV1) (rows : alloc.vec.Vec aspis_statement.logup.CopyLogUpRow),
      build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok R) ∧
      R.val.length = 136 ∧
      pool_v1_pair_forest_copy_rows_v1 trace append_index lambda = ok (.Ok rows) ∧
      rows.val.length = 1024 ∧
      (∀ r < 1024, ∀ j < 2,
        (rows.val[r]!).producer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
        ∃ i < 136, ∃ link, R.val[i]? = some link ∧ (I3.copyLinks[i]!).producer.row.val = r ∧
          absQM31 (rows.val[r]!).producer_values.val[j]! =
            absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.producer lambda))) ∧
      (∀ r < 1024, ∀ j < 2,
        (rows.val[r]!).consumer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
        ∃ i < 136, ∃ link, R.val[i]? = some link ∧ (I3.copyLinks[i]!).consumer.row.val = r ∧
          absQM31 (rows.val[r]!).consumer_values.val[j]! =
            absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.consumer lambda))) := by
  have h2 : (2#usize).val = 2 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  obtain ⟨R, hR⟩ := build_pool_v1_pair_forest_copy_registry_v1_ok platform contents reserve72
  obtain ⟨hRlen, _⟩ := I3.registry_equals_copy_links25 platform contents reserve72 R hR
  have hrok := I3.registry_ok25 platform contents reserve72 R hR
  -- Single-endpoint placement when countNonzero2 < 2
  have hplace : ∀ (rows : Slice aspis_statement.logup.CopyLogUpRow)
      (hrows_len : rows.val.length = 1024)
      (rowU startU countU : Usize) (tweak : Bool) (tuple : PoolV1PairCopyTupleV1)
      (tag weight : aspis_core.field.M31) (isProd : Bool)
      (hrow_eq : tuple.row.val = rowU.val) (hrow_lt : rowU.val < 1024)
      (hc : countU.val ≤ 16) (h8 : tweak = false ∨ countU = 8#usize) (hst : startU.val + countU.val ≤ 16)
      (htup : aspis_statement.pool_v1.pair_forest_trace.tuple_cells rowU startU countU tweak = ok tuple)
      (htagc : CanonM31 tag)
      (hroom : countNonzero2 (if isProd then (rows.val[rowU.val]!).producer_weights
                              else (rows.val[rowU.val]!).consumer_weights) < 2),
      ∃ rows1,
        place_copy_endpoint rows trace tag tuple isProd weight lambda = ok (.Ok (), rows1) ∧
        rows1.val.length = 1024 ∧
        (∀ r < 1024,
          countNonzero2 (rows1.val[r]!).producer_weights ≤
            countNonzero2 (rows.val[r]!).producer_weights + (if isProd = true ∧ r = rowU.val then 1 else 0) ∧
          countNonzero2 (rows1.val[r]!).consumer_weights ≤
            countNonzero2 (rows.val[r]!).consumer_weights + (if isProd = false ∧ r = rowU.val then 1 else 0)) ∧
        (∀ r < 1024, ∀ j < 2,
          (rows1.val[r]!).producer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
          ((rows.val[r]!).producer_weights.val[j]! ≠ aspis_core.field.M31.ZERO ∧
            (rows1.val[r]!).producer_values.val[j]! = (rows.val[r]!).producer_values.val[j]!) ∨
          (isProd = true ∧ r = rowU.val ∧
            absQM31 (rows1.val[r]!).producer_values.val[j]! =
              absQM31 (I3.successfulValue (I3.linkCompressRes trace tag tuple lambda)))) ∧
        (∀ r < 1024, ∀ j < 2,
          (rows1.val[r]!).consumer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
          ((rows.val[r]!).consumer_weights.val[j]! ≠ aspis_core.field.M31.ZERO ∧
            (rows1.val[r]!).consumer_values.val[j]! = (rows.val[r]!).consumer_values.val[j]!) ∨
          (isProd = false ∧ r = rowU.val ∧
            absQM31 (rows1.val[r]!).consumer_values.val[j]! =
              absQM31 (I3.successfulValue (I3.linkCompressRes trace tag tuple lambda)))) := by
    intro rows hrows_len rowU startU countU tweak tuple tag weight isProd
      hrow_eq hrow_lt hc h8 hst htup htagc hroom
    have hcast : (UScalar.cast .Usize tuple.row).val = rowU.val := by rw [I3.cast_usize_val25, hrow_eq]
    obtain ⟨a_limbs, ha_tv, _⟩ := I3.tuple_value_abs25 platform trace hs hl rowU startU countU tweak tuple
      hrow_lt hc h8 hst htup
    obtain ⟨q1, hq1_res, _, _⟩ := I3.side_compress_model25 platform trace hs hl lambda hlam
      tag htagc rowU startU countU tweak tuple hrow_lt hc h8 hst htup
    have hq1_comp : aspis_statement.logup.compress_tagged_tuple tag (Array.to_slice a_limbs) lambda = ok q1 := by
      unfold I3.linkCompressRes at hq1_res; rw [ha_tv] at hq1_res
      simpa [lift, bind_tc_eq, bind_ok] using hq1_res
    obtain ⟨⟨row_v, back⟩, hp, hp_v, hp_back⟩ := slice_idx_mut_ok rows (UScalar.cast .Usize tuple.row) (by omega)
    dsimp only at hp_v hp_back
    have hrv_eq : row_v = rows.val[rowU.val]! := by
      rw [hp_v, getElem!_pos rows.val rowU.val (by omega)]; simp only [hcast]
    have hfirst_some : ∀ (w : Array aspis_core.field.M31 2#usize), countNonzero2 w < 2 →
        ∃ found : Usize, first_zero_weight w = ok (some found) ∧ found.val < 2 ∧
          w.val[found.val]! = aspis_core.field.M31.ZERO := by
      intro w hw
      have h0 : (0#usize).val = 0 := rfl
      have h1 : (1#usize).val = 1 := rfl
      have hwlen : w.val.length = 2 := by simpa [h2] using w.property
      obtain ⟨m0, hm0, hm0_v⟩ := arr_idx_ok w 0#usize (by omega)
      obtain ⟨m1, hm1, hm1_v⟩ := arr_idx_ok w 1#usize (by omega)
      have hm0_eq : m0 = w.val[0]! := by rw [hm0_v, getElem!_pos w.val 0 (by omega)]; simp [h0]
      have hm1_eq : m1 = w.val[1]! := by rw [hm1_v, getElem!_pos w.val 1 (by omega)]; simp [h1]
      unfold first_zero_weight
      simp only [hm0, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]
      by_cases hz0 : m0 = aspis_core.field.M31.ZERO
      · rw [if_pos (by simp [hz0])]
        exact ⟨0#usize, rfl, by omega, by rw [h0, ← hm0_eq]; exact hz0⟩
      · rw [if_neg (by simp [hz0])]
        simp only [hm1, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]
        have hz1 : m1 = aspis_core.field.M31.ZERO := by
          unfold countNonzero2 at hw
          rw [← hm0_eq, ← hm1_eq] at hw
          by_contra hnz1; simp [hz0, hnz1] at hw
        rw [if_pos (by simp [hz1])]
        exact ⟨1#usize, rfl, by omega, by rw [h1, ← hm1_eq]; exact hz1⟩
    unfold place_copy_endpoint
    simp only [lift, hp, bind_tc_eq, bind_ok]
    cases isProd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hroom ⊢
      obtain ⟨found, hfound, hflt, hfz⟩ := hfirst_some row_v.consumer_weights (by rw [hrv_eq]; exact hroom)
      obtain ⟨a1, ha1, ha1_v⟩ := arr_upd_ok row_v.consumer_values found q1 (by simpa [h2] using row_v.consumer_values.property |> fun h => by omega)
      obtain ⟨a2, ha2, ha2_v⟩ := arr_upd_ok row_v.consumer_weights found weight (by simpa [h2] using row_v.consumer_weights.property |> fun h => by omega)
      let row_v' := { row_v with consumer_values := a1, consumer_weights := a2 }
      refine ⟨back row_v', ?_, ?_, ?_, ?_, ?_⟩
      · simp [hfound, ha_tv, lift, hq1_comp, ha1, ha2, bind_tc_eq, bind_ok]
        rfl
      · rw [hp_back, List.length_set, hrows_len]
      · intro r hr
        have hset : (back row_v').val = rows.val.set rowU.val row_v' := by rw [hp_back, hcast]
        by_cases hrr : r = rowU.val
        · rw [hrr, hset, getElem!_set_self _ _ _ (by omega)]
          refine ⟨by simp [row_v', hrv_eq], ?_⟩
          simp only [↓reduceIte, row_v', hrv_eq]
          unfold countNonzero2
          have ha2_len : a2.val.length = 2 := by simpa [h2] using a2.property
          have hcw_len : row_v.consumer_weights.val.length = 2 := by simpa [h2] using row_v.consumer_weights.property
          have hf01 : found.val = 0 ∨ found.val = 1 := by omega
          rcases hf01 with hf0 | hf1
          · rw [ha2_v, hf0, getElem!_set_self _ _ _ (by omega), getElem!_set_ne _ _ _ _ (by omega),
              ← hrv_eq]
            rw [hf0] at hfz; rw [hfz]; simp; split_ifs <;> omega
          · rw [ha2_v, hf1, getElem!_set_ne _ _ _ _ (by omega), getElem!_set_self _ _ _ (by omega),
              ← hrv_eq]
            rw [hf1] at hfz; rw [hfz]; simp; split_ifs <;> omega
        · rw [hset, getElem!_set_ne _ _ _ _ (Ne.symm hrr)]; simp [hrr]
      · intro r hr j hj hnz
        have hset : (back row_v').val = rows.val.set rowU.val row_v' := by rw [hp_back, hcast]
        by_cases hrr : r = rowU.val
        · rw [hrr, hset, getElem!_set_self _ _ _ (by omega)] at hnz ⊢
          exact Or.inl ⟨by simpa [row_v', hrv_eq] using hnz, by simp [row_v', hrv_eq]⟩
        · rw [hset, getElem!_set_ne _ _ _ _ (Ne.symm hrr)] at hnz ⊢
          exact Or.inl ⟨hnz, rfl⟩
      · intro r hr j hj hnz
        have hset : (back row_v').val = rows.val.set rowU.val row_v' := by rw [hp_back, hcast]
        by_cases hrr : r = rowU.val
        · rw [hrr, hset, getElem!_set_self _ _ _ (by omega)] at hnz ⊢
          dsimp only [row_v'] at hnz ⊢
          have hcv_len : row_v.consumer_values.val.length = 2 := by simpa [h2] using row_v.consumer_values.property
          have hcw_len : row_v.consumer_weights.val.length = 2 := by simpa [h2] using row_v.consumer_weights.property
          by_cases hjf : j = found.val
          · rw [hjf, ha1_v, getElem!_set_self _ _ _ (by omega), I3.successfulValue_eq _ q1 hq1_res]
            exact Or.inr ⟨trivial, rfl, rfl⟩
          · rw [ha2_v, getElem!_set_ne _ _ _ _ (Ne.symm hjf), hrv_eq] at hnz
            rw [ha1_v, getElem!_set_ne _ _ _ _ (Ne.symm hjf), hrv_eq]
            exact Or.inl ⟨hnz, rfl⟩
        · rw [hset, getElem!_set_ne _ _ _ _ (Ne.symm hrr)] at hnz ⊢
          exact Or.inl ⟨hnz, rfl⟩
    | true =>
      simp only [↓reduceIte] at hroom ⊢
      obtain ⟨found, hfound, hflt, hfz⟩ := hfirst_some row_v.producer_weights (by rw [hrv_eq]; exact hroom)
      obtain ⟨a1, ha1, ha1_v⟩ := arr_upd_ok row_v.producer_values found q1 (by simpa [h2] using row_v.producer_values.property |> fun h => by omega)
      obtain ⟨a2, ha2, ha2_v⟩ := arr_upd_ok row_v.producer_weights found weight (by simpa [h2] using row_v.producer_weights.property |> fun h => by omega)
      let row_v' := { row_v with producer_values := a1, producer_weights := a2 }
      refine ⟨back row_v', ?_, ?_, ?_, ?_, ?_⟩
      · simp [hfound, ha_tv, lift, hq1_comp, ha1, ha2, bind_tc_eq, bind_ok]
        rfl
      · rw [hp_back, List.length_set, hrows_len]
      · intro r hr
        have hset : (back row_v').val = rows.val.set rowU.val row_v' := by rw [hp_back, hcast]
        by_cases hrr : r = rowU.val
        · rw [hrr, hset, getElem!_set_self _ _ _ (by omega)]
          refine ⟨?_, by simp [row_v', hrv_eq]⟩
          simp only [↓reduceIte, row_v', hrv_eq]
          unfold countNonzero2
          have ha2_len : a2.val.length = 2 := by simpa [h2] using a2.property
          have hpw_len : row_v.producer_weights.val.length = 2 := by simpa [h2] using row_v.producer_weights.property
          have hf01 : found.val = 0 ∨ found.val = 1 := by omega
          rcases hf01 with hf0 | hf1
          · rw [ha2_v, hf0, getElem!_set_self _ _ _ (by omega), getElem!_set_ne _ _ _ _ (by omega),
              ← hrv_eq]
            rw [hf0] at hfz; rw [hfz]; simp; split_ifs <;> omega
          · rw [ha2_v, hf1, getElem!_set_ne _ _ _ _ (by omega), getElem!_set_self _ _ _ (by omega),
              ← hrv_eq]
            rw [hf1] at hfz; rw [hfz]; simp; split_ifs <;> omega
        · rw [hset, getElem!_set_ne _ _ _ _ (Ne.symm hrr)]; simp [hrr]
      · intro r hr j hj hnz
        have hset : (back row_v').val = rows.val.set rowU.val row_v' := by rw [hp_back, hcast]
        by_cases hrr : r = rowU.val
        · rw [hrr, hset, getElem!_set_self _ _ _ (by omega)] at hnz ⊢
          dsimp only [row_v'] at hnz ⊢
          have hpv_len : row_v.producer_values.val.length = 2 := by simpa [h2] using row_v.producer_values.property
          have hpw_len : row_v.producer_weights.val.length = 2 := by simpa [h2] using row_v.producer_weights.property
          by_cases hjf : j = found.val
          · rw [hjf, ha1_v, getElem!_set_self _ _ _ (by omega), I3.successfulValue_eq _ q1 hq1_res]
            exact Or.inr ⟨trivial, rfl, rfl⟩
          · rw [ha2_v, getElem!_set_ne _ _ _ _ (Ne.symm hjf), hrv_eq] at hnz
            rw [ha1_v, getElem!_set_ne _ _ _ _ (Ne.symm hjf), hrv_eq]
            exact Or.inl ⟨hnz, rfl⟩
        · rw [hset, getElem!_set_ne _ _ _ _ (Ne.symm hrr)] at hnz ⊢
          exact Or.inl ⟨hnz, rfl⟩
      · intro r hr j hj hnz
        have hset : (back row_v').val = rows.val.set rowU.val row_v' := by rw [hp_back, hcast]
        by_cases hrr : r = rowU.val
        · rw [hrr, hset, getElem!_set_self _ _ _ (by omega)] at hnz ⊢
          exact Or.inl ⟨by simpa [row_v', hrv_eq] using hnz, by simp [row_v', hrv_eq]⟩
        · rw [hset, getElem!_set_ne _ _ _ _ (Ne.symm hrr)] at hnz ⊢
          exact Or.inl ⟨hnz, rfl⟩
  -- Run `pool_v1_pair_forest_copy_rows_v1_loop` over k = 0..136
  let emptyRow : aspis_statement.logup.CopyLogUpRow :=
    { producer_values := Array.repeat 2#usize aspis_core.field.QM31.ZERO
      producer_weights := Array.repeat 2#usize aspis_core.field.M31.ZERO
      consumer_values := Array.repeat 2#usize aspis_core.field.QM31.ZERO
      consumer_weights := Array.repeat 2#usize aspis_core.field.M31.ZERO }
  obtain ⟨rows0, hrows0, hrows0_vals, hrows0_len⟩ := I2.spec_to_ok29
    (alloc.vec.from_elem_spec aspis_statement.logup.CopyLogUpRow.Insts.CoreCloneClone emptyRow 1024#usize rfl)
  have hsp :
      pool_v1_pair_forest_copy_rows_v1_loop trace append_index lambda rows0 R none 0#usize ⦃ res =>
        res.2 = none ∧ res.1.val.length = 1024 ∧
        (∀ r < 1024, ∀ j < 2,
          (res.1.val[r]!).producer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
          ∃ i < 136, ∃ link, R.val[i]? = some link ∧ (I3.copyLinks[i]!).producer.row.val = r ∧
            absQM31 (res.1.val[r]!).producer_values.val[j]! =
              absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.producer lambda))) ∧
        (∀ r < 1024, ∀ j < 2,
          (res.1.val[r]!).consumer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
          ∃ i < 136, ∃ link, R.val[i]? = some link ∧ (I3.copyLinks[i]!).consumer.row.val = r ∧
            absQM31 (res.1.val[r]!).consumer_values.val[j]! =
              absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.consumer lambda))) ⦄ := by
    unfold pool_v1_pair_forest_copy_rows_v1_loop
    apply loop.spec_decr_nat
      (fun st : alloc.vec.Vec aspis_statement.logup.CopyLogUpRow × Option PoolV1PairTraceErrorV1 × Usize => 136 - st.2.2.val)
      (fun st =>
        st.2.1 = none ∧ st.2.2.val ≤ 136 ∧ st.1.val.length = 1024 ∧
        (∀ r < 1024,
          countNonzero2 (st.1.val[r]!).producer_weights ≤ copyArityUpTo st.2.2.val r true ∧
          countNonzero2 (st.1.val[r]!).consumer_weights ≤ copyArityUpTo st.2.2.val r false) ∧
        (∀ r < 1024, ∀ j < 2,
          (st.1.val[r]!).producer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
          ∃ i < st.2.2.val, ∃ link, R.val[i]? = some link ∧ (I3.copyLinks[i]!).producer.row.val = r ∧
            absQM31 (st.1.val[r]!).producer_values.val[j]! =
              absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.producer lambda))) ∧
        (∀ r < 1024, ∀ j < 2,
          (st.1.val[r]!).consumer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
          ∃ i < st.2.2.val, ∃ link, R.val[i]? = some link ∧ (I3.copyLinks[i]!).consumer.row.val = r ∧
            absQM31 (st.1.val[r]!).consumer_values.val[j]! =
              absQM31 (I3.successfulValue (I3.linkCompressRes trace link.tag link.consumer lambda))))
    · rintro ⟨rows, fail, k⟩ ⟨hfail, hk_le, hlen, hcnt, hsrcp, hsrcc⟩
      subst hfail
      dsimp only at hk_le hlen hcnt hsrcp hsrcc ⊢
      by_cases hlt : k < alloc.vec.Vec.len R
      · have hk136 : k.val < 136 := by
          have : k.val < (alloc.vec.Vec.len R).val := hlt
          have hll : (alloc.vec.Vec.len R).val = R.val.length := rfl
          omega
        obtain ⟨link, hlink_idx, hlink_v⟩ := slice_idx_ok R.slice k (by change k.val < R.val.length; omega)
        have hR_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyLinkV1)
            R k = ok link := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using hlink_idx
        obtain ⟨s, link', e, hsk, hrk, hek, hl25, hok, hm⟩ := hrok k.val hk136
        have hlink_eq : link = link' := by
          have h1 : R.val[k.val]? = some link := by
            rw [List.getElem?_eq_getElem (by omega : k.val < R.val.length), hlink_v]; rfl
          exact Option.some.inj (h1.symm.trans hrk)
        subst hlink_eq
        have he_bang : I3.copyLinks[k.val]! = e := by
          rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        obtain ⟨_, htag, _, _, hprod, hcons⟩ := hl25
        obtain ⟨⟨hc1, hc2⟩, ⟨h81, h82⟩, ⟨hst1, hst2⟩⟩ := I3.params25_side s
        obtain ⟨_, _, hmpr, _, hmcr, _⟩ := hm
        have htagc : CanonM31 link.tag := by rw [htag]; exact I3.tag_canon25 _ (by simp [I2.u16n9]; omega)
        obtain ⟨hpar_eq, hcar_eq, hpr_lt, hcr_lt, _, _⟩ := copyLink_static_props platform k.val hk136
        rw [he_bang] at hpar_eq hcar_eq hpr_lt hcr_lt
        have hslot_lt := I3.copy_slots_lt25 k.val hk136
        rw [he_bang] at hslot_lt
        have hok_rows : e.producer.row = s.producer_row ∧ e.consumer.row = s.consumer_row := by
          unfold I3.entryOk25 at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact ⟨hok.1.1.1.1.1.2, hok.1.1.1.1.2⟩
        have hpr_row : link.producer.row.val = (UScalar.cast .Usize s.producer_row).val := by
          rw [I3.cast_usize_val25, hmpr, hok_rows.1]
        have hcr_row : link.consumer.row.val = (UScalar.cast .Usize s.consumer_row).val := by
          rw [I3.cast_usize_val25, hmcr, hok_rows.2]
        have hpr_val : (UScalar.cast .Usize s.producer_row).val = e.producer.row.val := by rw [← hpr_row, hmpr]
        have hcr_val : (UScalar.cast .Usize s.consumer_row).val = e.consumer.row.val := by rw [← hcr_row, hmcr]
        obtain ⟨wt, hwt⟩ := I3.copy_weight_total25 link.weight append_index trace.variant
        obtain ⟨rows1, hp1, hlen1, hcnt1, hsrcp1, hsrcc1⟩ :=
          hplace (alloc.vec.Vec.deref_mut rows).1 hlen (UScalar.cast .Usize s.producer_row)
            _ _ _ link.producer link.tag wt true hpr_row (by omega) hc1 h81 hst1 hprod htagc
            (by simp only [↓reduceIte]; change countNonzero2 (rows.val[(UScalar.cast .Usize s.producer_row).val]!).producer_weights < 2
                rw [hpr_val]; have := (hcnt e.producer.row.val hpr_lt).1; omega)
        obtain ⟨rows2, hp2, hlen2, hcnt2, hsrcp2, hsrcc2⟩ :=
          hplace rows1 hlen1 (UScalar.cast .Usize s.consumer_row)
            _ _ _ link.consumer link.tag wt false hcr_row (by omega) hc2 h82 hst2 hcons htagc
            (by simp only [Bool.false_eq_true, ↓reduceIte]
                have h1 := (hcnt1 (UScalar.cast .Usize s.consumer_row).val (by omega)).2
                simp only [Bool.true_eq_false, false_and, ↓reduceIte, add_zero] at h1
                rw [hcr_val] at h1 ⊢
                have h1' : countNonzero2 (rows1.val[e.consumer.row.val]!).consumer_weights ≤
                    countNonzero2 (rows.val[e.consumer.row.val]!).consumer_weights := h1
                have h2 := (hcnt e.consumer.row.val hcr_lt).2
                have h3 : copyArityUpTo k.val e.consumer.row.val false < 2 := by rw [hcar_eq]; exact hslot_lt.2
                omega)
        have hplink : place_copy_link (alloc.vec.Vec.deref_mut rows).1 trace link wt lambda = ok (.Ok (), rows2) := by
          unfold place_copy_link
          simp [hp1, core.result.Result.Insts.CoreOpsTry.branch, hp2, bind_tc_eq, bind_ok]
        have hk_step : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
          usize_wrapping_add_1_s6 platform k (by omega)
        have hR_idx' : R.index_usize k = ok link := hlink_idx
        have hstep_body :
            pool_v1_pair_forest_copy_rows_v1_loop.body trace append_index lambda R rows none k =
            ok (ControlFlow.cont ((alloc.vec.Vec.deref_mut rows).2 rows2, none, Usize.wrapping_add k 1#usize)) := by
          unfold pool_v1_pair_forest_copy_rows_v1_loop.body
          simp only [hlt, ↓reduceIte, core.option.Option.is_none, Option.isNone, ↓reduceIte]
          have hdm : rows.deref_mut = (rows.slice, fun s => ⟨s⟩) := rfl
          have hplink' : place_copy_link rows.slice trace link wt lambda = ok (.Ok (), rows2) := hplink
          simp [hR_idx', hwt, hdm, hplink', lift, bind_tc_eq, bind_ok]
        rw [hstep_body, spec_ok]
        have hback_val : ((alloc.vec.Vec.deref_mut rows).2 rows2).val = rows2.val := rfl
        refine ⟨⟨rfl, by rw [hk_step]; omega, by rw [hback_val]; exact hlen2, ?_, ?_, ?_⟩, by rw [hk_step]; omega⟩
        · intro r hr
          rw [hback_val, hk_step, copyArityUpTo_succ, copyArityUpTo_succ, copyLink_getD_eq_bang, he_bang]
          obtain ⟨h2p, h2c⟩ := hcnt2 r hr
          obtain ⟨h1p, h1c⟩ := hcnt1 r hr
          obtain ⟨h0p, h0c⟩ := hcnt r hr
          simp only [Bool.false_eq_true, false_and, ↓reduceIte, add_zero, true_and] at h2p h1c h1p h2c
          rw [hpr_val] at h1p; rw [hcr_val] at h2c
          have h1p' : countNonzero2 (rows1.val[r]!).producer_weights ≤
              countNonzero2 (rows.val[r]!).producer_weights + (if r = e.producer.row.val then 1 else 0) := h1p
          have h1c' : countNonzero2 (rows1.val[r]!).consumer_weights ≤
              countNonzero2 (rows.val[r]!).consumer_weights := h1c
          simp only [↓reduceIte, Bool.false_eq_true]
          constructor
          · by_cases hre : e.producer.row.val = r
            · rw [if_pos hre.symm] at h1p'; rw [if_pos hre]; omega
            · rw [if_neg (Ne.symm hre)] at h1p'; rw [if_neg hre]; omega
          · by_cases hre : e.consumer.row.val = r
            · rw [if_pos hre.symm] at h2c; rw [if_pos hre]; omega
            · rw [if_neg (Ne.symm hre)] at h2c; rw [if_neg hre]; omega
        · intro r hr j hj hnz
          rw [hback_val] at hnz ⊢
          rw [hk_step]
          rcases hsrcp2 r hr j hj hnz with ⟨hnz1, heq1⟩ | ⟨habs, _, _⟩
          · rcases hsrcp1 r hr j hj hnz1 with ⟨hnz0, heq0⟩ | ⟨_, hreq, hv_eq⟩
            · obtain ⟨i, hi, l', hl', hri, hvi⟩ := hsrcp r hr j hj hnz0
              exact ⟨i, by omega, l', hl', hri, by rw [heq1, heq0]; exact hvi⟩
            · exact ⟨k.val, by omega, link, hrk, by rw [he_bang, ← hpr_val, hreq], by rw [heq1]; exact hv_eq⟩
          · cases habs
        · intro r hr j hj hnz
          rw [hback_val] at hnz ⊢
          rw [hk_step]
          rcases hsrcc2 r hr j hj hnz with ⟨hnz1, heq1⟩ | ⟨_, hreq, hv_eq⟩
          · rcases hsrcc1 r hr j hj hnz1 with ⟨hnz0, heq0⟩ | ⟨habs, _, _⟩
            · obtain ⟨i, hi, l', hl', hri, hvi⟩ := hsrcc r hr j hj hnz0
              exact ⟨i, by omega, l', hl', hri, by rw [heq1, heq0]; exact hvi⟩
            · cases habs
          · exact ⟨k.val, by omega, link, hrk, by rw [he_bang, ← hcr_val, hreq], hv_eq⟩
      · have hk136 : k.val = 136 := by
          have : ¬ (k.val < (alloc.vec.Vec.len R).val) := hlt
          have hll : (alloc.vec.Vec.len R).val = R.val.length := rfl
          omega
        unfold pool_v1_pair_forest_copy_rows_v1_loop.body
        simp only [hlt, ↓reduceIte, spec_ok]
        refine ⟨trivial, hlen, ?_, ?_⟩
        · intro r hr j hj hnz; simpa [hk136] using hsrcp r hr j hj hnz
        · intro r hr j hj hnz; simpa [hk136] using hsrcc r hr j hj hnz
    · have hr0_len : rows0.val.length = 1024 := by rw [hrows0_vals, List.length_replicate, h1024]
      have hr0_get : ∀ r < 1024, rows0.val[r]! = emptyRow := fun r hr => by
        rw [hrows0_vals, getElem!_pos _ r (by rw [List.length_replicate, h1024]; omega), List.getElem_replicate]
      refine ⟨rfl, by simp, hr0_len, ?_, ?_, ?_⟩
      · intro r hr
        rw [hr0_get r hr]
        simp [emptyRow, countNonzero2, Array.repeat_val, h2, copyArityUpTo_zero]
      · intro r hr j hj hnz
        rw [hr0_get r hr] at hnz
        simp only [emptyRow, Array.repeat_val] at hnz
        rw [getElem!_pos _ j (by rw [List.length_replicate, h2]; omega), List.getElem_replicate] at hnz
        exact absurd rfl hnz
      · intro r hr j hj hnz
        rw [hr0_get r hr] at hnz
        simp only [emptyRow, Array.repeat_val] at hnz
        rw [getElem!_pos _ j (by rw [List.length_replicate, h2]; omega), List.getElem_replicate] at hnz
        exact absurd rfl hnz
  obtain ⟨⟨rows, fail⟩, hloop, hfail, hlen, hsrcp, hsrcc⟩ := I2.spec_to_ok29 hsp
  subst hfail
  refine ⟨R, rows, hR, hRlen, ?_, hlen, hsrcp, hsrcc⟩
  unfold pool_v1_pair_forest_copy_rows_v1
  dsimp only [emptyRow] at hrows0
  simp only [hrows0, hR, core.result.Result.Insts.CoreOpsTry.branch, hloop, bind_tc_eq, bind_ok]
  rfl

private theorem copy_logup_helper_row_ok_of_clear (_platform : I1.PlatformWord64)
    (row : aspis_statement.logup.CopyLogUpRow) (hrc : I3.RowValuesCanon row)
    (row_index : Usize) (chi : aspis_core.field.QM31) (hchi : CanonQM31 chi)
    (hp : ∀ j < 2, row.producer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
      absQM31 chi ≠ absQM31 row.producer_values.val[j]!)
    (hc : ∀ j < 2, row.consumer_weights.val[j]! ≠ aspis_core.field.M31.ZERO →
      absQM31 chi ≠ absQM31 row.consumer_values.val[j]!) :
    ∃ out, aspis_statement.logup.copy_logup_helper_row row row_index chi = ok (.Ok out) := by
  have h0 : (0#usize).val = 0 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have hidx : ∀ {T : Type} [Inhabited T] (a : Array T 2#usize) (i : Usize) (hi : i.val < 2),
      Array.index_usize a i = ok a.val[i.val]! ∧ a.val[i.val]! ∈ a.val := by
    intro T _ a i hi
    have hlen : a.val.length = 2 := by simpa [h2] using a.property
    obtain ⟨x, hx, hxv⟩ := arr_idx_ok a i (by omega)
    rw [hx, hxv, getElem!_pos a.val i.val (by omega)]
    exact ⟨rfl, List.getElem_mem (by omega)⟩
  have hne_spec : ∀ m : aspis_core.field.M31,
      core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
        m aspis_core.field.M31.ZERO = ok (decide (m ≠ aspis_core.field.M31.ZERO)) := by
    intro m
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]
    by_cases hm : m = aspis_core.field.M31.ZERO <;> simp [hm]
  have hp0 := hidx row.producer_weights 0#usize (by omega)
  have hp1 := hidx row.producer_weights 1#usize (by omega)
  have hc0 := hidx row.consumer_weights 0#usize (by omega)
  have hc1 := hidx row.consumer_weights 1#usize (by omega)
  have hv0 := hidx row.producer_values 0#usize (by omega)
  have hv1 := hidx row.producer_values 1#usize (by omega)
  have hcv0 := hidx row.consumer_values 0#usize (by omega)
  have hcv1 := hidx row.consumer_values 1#usize (by omega)
  have step_c1 : ∀ acc, ∃ out,
      (do
        let m3 ← Array.index_usize row.consumer_weights 1#usize
        let b3 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
          m3 aspis_core.field.M31.ZERO
        if b3 then
          let q3 ← Array.index_usize row.consumer_values 1#usize
          let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | .Continue val3 =>
            let v3 ← aspis_core.field.QM31.sub acc val3
            ok (core.result.Result.Ok v3)
          | .Break res =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
        else ok (core.result.Result.Ok acc)) = ok (.Ok out) := by
    intro acc
    rw [hc1.1]; simp only [bind_tc_eq, bind_ok]
    rw [hne_spec]; simp only [bind_tc_eq, bind_ok]
    by_cases hnz : row.consumer_weights.val[(1#usize).val]! ≠ aspis_core.field.M31.ZERO
    · rw [decide_eq_true hnz]; simp only [↓reduceIte, hcv1.1, bind_tc_eq, bind_ok]
      obtain ⟨t, ht⟩ := copy_logup_helper_term_ok_of_ne chi _ hchi (hrc.2 _ hcv1.2)
        (by rw [h1] at hnz ⊢; exact hc 1 (by omega) hnz) _ row_index .Consumer
      obtain ⟨v3, hv3⟩ := qm31_sub_total_any acc t
      exact ⟨v3, by rw [ht]; dsimp only [core.result.Result.Insts.CoreOpsTry.branch]; simp only [bind_tc_eq, bind_ok, hv3]⟩
    · rw [decide_eq_false hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨acc, rfl⟩
  have step_c0 : ∀ acc, ∃ out,
      (do
        let m2 ← Array.index_usize row.consumer_weights 0#usize
        let b2 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
          m2 aspis_core.field.M31.ZERO
        if b2 then
          let q2 ← Array.index_usize row.consumer_values 0#usize
          let r2 ← aspis_statement.logup.copy_logup_helper_term chi q2 m2 row_index .Consumer
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val2 =>
            let acc2 ← aspis_core.field.QM31.sub acc val2
            let m3 ← Array.index_usize row.consumer_weights 1#usize
            let b3 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
              m3 aspis_core.field.M31.ZERO
            if b3 then
              let q3 ← Array.index_usize row.consumer_values 1#usize
              let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | .Continue val3 =>
                let v3 ← aspis_core.field.QM31.sub acc2 val3
                ok (core.result.Result.Ok v3)
              | .Break res =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
            else ok (core.result.Result.Ok acc2)
          | .Break res =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
        else
          let m3 ← Array.index_usize row.consumer_weights 1#usize
          let b3 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
            m3 aspis_core.field.M31.ZERO
          if b3 then
            let q3 ← Array.index_usize row.consumer_values 1#usize
            let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | .Continue val3 =>
              let v3 ← aspis_core.field.QM31.sub acc val3
              ok (core.result.Result.Ok v3)
            | .Break res =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
          else ok (core.result.Result.Ok acc)) = ok (.Ok out) := by
    intro acc
    rw [hc0.1]; simp only [bind_tc_eq, bind_ok]
    rw [hne_spec]; simp only [bind_tc_eq, bind_ok]
    by_cases hnz : row.consumer_weights.val[(0#usize).val]! ≠ aspis_core.field.M31.ZERO
    · rw [decide_eq_true hnz]; simp only [↓reduceIte, hcv0.1, bind_tc_eq, bind_ok]
      obtain ⟨t, ht⟩ := copy_logup_helper_term_ok_of_ne chi _ hchi (hrc.2 _ hcv0.2)
        (by rw [h0] at hnz ⊢; exact hc 0 (by omega) hnz) _ row_index .Consumer
      obtain ⟨acc2, hacc2⟩ := qm31_sub_total_any acc t
      obtain ⟨out, hout⟩ := step_c1 acc2
      exact ⟨out, by rw [ht]; dsimp only [core.result.Result.Insts.CoreOpsTry.branch]; simp only [bind_tc_eq, bind_ok]; rw [hacc2]; simp only [bind_tc_eq, bind_ok]; exact hout⟩
    · rw [decide_eq_false hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact step_c1 acc
  have step_p1 : ∀ acc, ∃ out,
      (do
        let m1 ← Array.index_usize row.producer_weights 1#usize
        let b1 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
          m1 aspis_core.field.M31.ZERO
        if b1 then
          let q1 ← Array.index_usize row.producer_values 1#usize
          let r1 ← aspis_statement.logup.copy_logup_helper_term chi q1 m1 row_index .Producer
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val1 =>
            let acc1 ← aspis_core.field.QM31.add acc val1
            let m2 ← Array.index_usize row.consumer_weights 0#usize
            let b2 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
              m2 aspis_core.field.M31.ZERO
            if b2 then
              let q2 ← Array.index_usize row.consumer_values 0#usize
              let r2 ← aspis_statement.logup.copy_logup_helper_term chi q2 m2 row_index .Consumer
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | .Continue val2 =>
                let acc2 ← aspis_core.field.QM31.sub acc1 val2
                let m3 ← Array.index_usize row.consumer_weights 1#usize
                let b3 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
                  m3 aspis_core.field.M31.ZERO
                if b3 then
                  let q3 ← Array.index_usize row.consumer_values 1#usize
                  let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | .Continue val3 =>
                    let v3 ← aspis_core.field.QM31.sub acc2 val3
                    ok (core.result.Result.Ok v3)
                  | .Break res =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
                else ok (core.result.Result.Ok acc2)
              | .Break res =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
            else
              let m3 ← Array.index_usize row.consumer_weights 1#usize
              let b3 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
                m3 aspis_core.field.M31.ZERO
              if b3 then
                let q3 ← Array.index_usize row.consumer_values 1#usize
                let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | .Continue val3 =>
                  let v3 ← aspis_core.field.QM31.sub acc1 val3
                  ok (core.result.Result.Ok v3)
                | .Break res =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
              else ok (core.result.Result.Ok acc1)
          | .Break res =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
        else
          let m2 ← Array.index_usize row.consumer_weights 0#usize
          let b2 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
            m2 aspis_core.field.M31.ZERO
          if b2 then
            let q2 ← Array.index_usize row.consumer_values 0#usize
            let r2 ← aspis_statement.logup.copy_logup_helper_term chi q2 m2 row_index .Consumer
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | .Continue val2 =>
              let acc2 ← aspis_core.field.QM31.sub acc val2
              let m3 ← Array.index_usize row.consumer_weights 1#usize
              let b3 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
                m3 aspis_core.field.M31.ZERO
              if b3 then
                let q3 ← Array.index_usize row.consumer_values 1#usize
                let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | .Continue val3 =>
                  let v3 ← aspis_core.field.QM31.sub acc2 val3
                  ok (core.result.Result.Ok v3)
                | .Break res =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
              else ok (core.result.Result.Ok acc2)
            | .Break res =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
          else
            let m3 ← Array.index_usize row.consumer_weights 1#usize
            let b3 ← core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
              m3 aspis_core.field.M31.ZERO
            if b3 then
              let q3 ← Array.index_usize row.consumer_values 1#usize
              let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | .Continue val3 =>
                let v3 ← aspis_core.field.QM31.sub acc val3
                ok (core.result.Result.Ok v3)
              | .Break res =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
            else ok (core.result.Result.Ok acc)) = ok (.Ok out) := by
    intro acc
    rw [hp1.1]; simp only [bind_tc_eq, bind_ok]
    rw [hne_spec]; simp only [bind_tc_eq, bind_ok]
    by_cases hnz : row.producer_weights.val[(1#usize).val]! ≠ aspis_core.field.M31.ZERO
    · rw [decide_eq_true hnz]; simp only [↓reduceIte, hv1.1, bind_tc_eq, bind_ok]
      obtain ⟨t, ht⟩ := copy_logup_helper_term_ok_of_ne chi _ hchi (hrc.1 _ hv1.2)
        (by rw [h1] at hnz ⊢; exact hp 1 (by omega) hnz) _ row_index .Producer
      obtain ⟨acc1, hacc1⟩ := qm31_add_total_any acc t
      obtain ⟨out, hout⟩ := step_c0 acc1
      exact ⟨out, by rw [ht]; dsimp only [core.result.Result.Insts.CoreOpsTry.branch]; simp only [bind_tc_eq, bind_ok]; rw [hacc1]; simp only [bind_tc_eq, bind_ok]; exact hout⟩
    · rw [decide_eq_false hnz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact step_c0 acc
  unfold aspis_statement.logup.copy_logup_helper_row
  rw [hp0.1]; simp only [bind_tc_eq, bind_ok]
  rw [hne_spec]; simp only [bind_tc_eq, bind_ok]
  by_cases hnz0 : row.producer_weights.val[(0#usize).val]! ≠ aspis_core.field.M31.ZERO
  · rw [decide_eq_true hnz0]; simp only [↓reduceIte, hv0.1, bind_tc_eq, bind_ok]
    obtain ⟨t, ht⟩ := copy_logup_helper_term_ok_of_ne chi _ hchi (hrc.1 _ hv0.2)
      (by rw [h0] at hnz0 ⊢; exact hp 0 (by omega) hnz0) _ row_index .Producer
    obtain ⟨acc0, hacc0⟩ := qm31_add_total_any aspis_core.field.QM31.ZERO t
    obtain ⟨out, hout⟩ := step_p1 acc0
    exact ⟨out, by rw [ht]; dsimp only [core.result.Result.Insts.CoreOpsTry.branch]; simp only [bind_tc_eq, bind_ok]; rw [hacc0]; simp only [bind_tc_eq, bind_ok]; exact hout⟩
  · rw [decide_eq_false hnz0]; simp only [Bool.false_eq_true, ↓reduceIte]; exact step_p1 aspis_core.field.QM31.ZERO

/-- **Headline Stage 6 Helper Correspondence (`s57HelperExact_eq_helperAllSlots23`)**:
For the SAME compiled payment `(payment, compiled)` and EVERY `(lam, chi : Q4)`,
the emitted Stage 6 helper closure `s57HelperExact payment compiled` equals
`helperAllSlots23` unconditionally on all outcomes (acceptance and `.activePole` refusal),
and `.publicError` is impossible. -/
theorem s57HelperExact_eq_helperAllSlots23 {E : Type} [Field E]
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total) (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total) (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled) (hst : I2.CompilationStorage compiled)
    (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (layout : TraceLayoutObligation23 modelPivot g (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv) :
    s57HelperExact payment compiled =
      helperAllSlots23 modelPivot g layout SRep
        (I3.preOf39 (I3.canonicalEmbedding42 base) compiled)
        (I3.indexOf47 compiled) (I3.modelVariantOf48 payment) := by
  funext lam chi
  let pre := I3.preOf39 (I3.canonicalEmbedding42 base) compiled
  let idx := I3.indexOf47 compiled
  let var := I3.modelVariantOf48 payment
  have hcan : I1.CanonicalCompilation compiled := by
    cases payment with
    | PrivateTransfer p => obtain ⟨w, ctx, s, h⟩ := hcomp; exact (I1.i1_target platform).1 p w ctx s compiled h
    | Withdrawal p => obtain ⟨w, ctx, s, h⟩ := hcomp; exact (I1.i1_target platform).2 p w ctx s compiled h
  have hlam : CanonQM31 (q4ToQM31 lam) := q4ToQM31_canon lam
  have hchi : CanonQM31 (q4ToQM31 chi) := q4ToQM31_canon chi
  obtain ⟨b, hnp, hnp_iff⟩ := host_semantic_no_pole_iff_helperClearAllSlots23 platform contents reserve72
    sortTotal sortAdopted dedupTotal dedupAdopted payment compiled hcomp hst lam chi
  have htrans : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition
      (I3.publicOf32 payment compiled) = ok compiled.public_statement := by
    cases payment <;>
      simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public,
        I3.publicOf32]
  let fnOnceInst :=
    host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
      oracleDigest realBackendCommitments
  have hcall_eq : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (q4ToQM31 lam, q4ToQM31 chi) =
      (do
        let r ← host_semantic.no_pole compiled (q4ToQM31 lam) (q4ToQM31 chi)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue b =>
          if b then
            let t ← aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition
              (I3.publicOf32 payment compiled)
            let r1 ← aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
              compiled.trace t.live_snapshot.next_pair_index (q4ToQM31 lam) (q4ToQM31 chi)
            core.result.Result.map_err
              (host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error
                oracleDigest realBackendCommitments) r1 ()
          else ok (.Err r1_wire.Error.ActivePole)
        | .Break res =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec aspis_core.field.QM31) (core.convert.FromSame r1_wire.Error) res) := rfl
  unfold s57HelperExact helperAllSlots23
  dsimp only
  cases hb : b with
  | false =>
    have hnot : ¬ helperClearAllSlots23 pre idx var (SRep lam) (SRep chi) := by
      rw [← hnp_iff, hb]; decide
    rw [if_neg hnot]
    have hcall : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (q4ToQM31 lam, q4ToQM31 chi) =
        ok (.Err r1_wire.Error.ActivePole) := by
      rw [hcall_eq, hnp, hb]
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    have hnex : ¬ ∃ v, fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled)
        (q4ToQM31 lam, q4ToQM31 chi) = ok (.Ok v) := by
      rintro ⟨v, hv⟩; cases Result.ok_injective (hv.symm.trans hcall)
    rw [dif_neg hnex, if_pos hcall]
  | true =>
    have hclr : helperClearAllSlots23 pre idx var (SRep lam) (SRep chi) := hnp_iff.mp hb
    rw [if_pos hclr]
    -- Show `build_pool_v1_pair_forest_copy_helper_v1` returns `ok (.Ok hv)`
    obtain ⟨R, rows, hR, hRlen, hrows, hrows_len, hsrcp, hsrcc⟩ :=
      pool_v1_pair_forest_copy_rows_v1_ok_and_clear platform contents reserve72
        compiled.trace hcan.1 hcan.2.1 compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) hlam
    obtain ⟨R', hR', _, hrc, _⟩ := I3.copy_rows_vals25 platform 0 compiled.trace
      compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) hcan.1 hcan.2.1 hlam rows hrows
    obtain ⟨R'', vals, hR'', _, hvals_ok, hvals_len, hvcan, hsp0, hsp1⟩ :=
      lean_copy_row_values_exact platform contents reserve72 compiled.trace hcan.1 hcan.2.1 (q4ToQM31 lam) hlam
    have hRR'' : R'' = R := core.result.Result.Ok.inj (Result.ok_injective (hR''.symm.trans hR))
    subst R''
    have hmasks_ok : pool_v1_pair_forest_copy_active_row_masks_v1 =
        ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS) :=
      dynamic_active_masks_match_pinned platform contents reserve72
        sortTotal (sortPerm_of_adopted sortAdopted) dedupTotal (dedupMem_of_adopted dedupAdopted)
        stdVecIntoIterU16_proved
    obtain ⟨b', hb'_ok, hb'_spec⟩ := rows_clear_spec platform vals hvals_len aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS (q4ToQM31 chi)
    have hnp' : host_semantic.no_pole compiled (q4ToQM31 lam) (q4ToQM31 chi) = ok (.Ok b') := by
      unfold host_semantic.no_pole
      simp only [hvals_ok, core.result.Result.Insts.CoreOpsTry.branch, hmasks_ok,
        core.result.Result.map_err, hb'_ok, bind_tc_eq, bind_ok]
    have hb'_true : b' = true := by
      have := core.result.Result.Ok.inj (Result.ok_injective (hnp'.symm.trans hnp))
      rw [this, hb]
    have hall_clear := hb'_spec.mp hb'_true
    -- Every nonzero-weight slot in `rows` matches a static slot of `vals` on a copy-active row, hence ≠ chi
    have hrow_ok : ∀ (r : Nat) (hr : r < 1024), ∃ out,
        aspis_statement.logup.copy_logup_helper_row rows.val[r]!
          (Usize.ofNatCore r (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)))
          (q4ToQM31 chi) = ok (.Ok out) := by
      intro r hr
      have hrmem : rows.val[r]! ∈ rows.val := by
        rw [getElem!_pos rows.val r (by omega)]; exact List.getElem_mem (by omega)
      apply copy_logup_helper_row_ok_of_clear platform rows.val[r]! (hrc _ hrmem) _ (q4ToQM31 chi) hchi
      · intro j hj hnz
        obtain ⟨i, hi, link, hri, hprow, hveq⟩ := hsrcp r hr j hj hnz
        obtain ⟨_, _, hpr_lt, _, hact, _⟩ := copyLink_static_props platform i hi
        have hslot_lt := (I3.copy_slots_lt25 i hi).1
        have htb : Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16) = true := by
          rw [copyActiveMask_eq_decide_copyActiveRow ⟨r, hr⟩]
          apply decide_eq_true
          have hfin : (⟨r, hr⟩ : Fin 1024) = ⟨(I3.copyLinks[i]!).producer.row.val, hpr_lt⟩ := Fin.ext hprow.symm
          rw [hfin]; exact hact
        have hne := hall_clear r hr htb 0 (by omega) (I3.copyLinks[i]!).producer.slot.val hslot_lt
        have hval_eq : absQM31 ((vals.val[r]!).val[0]!).val[(I3.copyLinks[i]!).producer.slot.val]! =
            absQM31 (I3.successfulValue (I3.linkCompressRes compiled.trace link.tag link.producer (q4ToQM31 lam))) := by
          rw [hsp0 r hr _ hslot_lt]
          have huniq : ∀ i' < 136,
              ((I3.copyLinks[i']!).producer.row.val = r ∧
               (I3.copyLinks[i']!).producer.slot.val = (I3.copyLinks[i]!).producer.slot.val) → i' = i := by
            intro i' hi' h'
            by_contra hne'
            exact (I3.cells_unique25' i' i hi' hi hne').1 ⟨h'.1.trans hprow.symm, h'.2⟩
          rw [I3.sum_single25 _ _ i hi ⟨hprow, rfl⟩ huniq, hri]
        rw [hveq, ← hval_eq]
        intro heq
        exact hne ((absQM31_eq_iff_of_canon hchi (hvcan r hr 0 (by omega) _ hslot_lt)).mp heq)
      · intro j hj hnz
        obtain ⟨i, hi, link, hri, hcrow, hveq⟩ := hsrcc r hr j hj hnz
        obtain ⟨_, _, _, hcr_lt, _, hact⟩ := copyLink_static_props platform i hi
        have hslot_lt := (I3.copy_slots_lt25 i hi).2
        have htb : Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16) = true := by
          rw [copyActiveMask_eq_decide_copyActiveRow ⟨r, hr⟩]
          apply decide_eq_true
          have hfin : (⟨r, hr⟩ : Fin 1024) = ⟨(I3.copyLinks[i]!).consumer.row.val, hcr_lt⟩ := Fin.ext hcrow.symm
          rw [hfin]; exact hact
        have hne := hall_clear r hr htb 1 (by omega) (I3.copyLinks[i]!).consumer.slot.val hslot_lt
        have hval_eq : absQM31 ((vals.val[r]!).val[1]!).val[(I3.copyLinks[i]!).consumer.slot.val]! =
            absQM31 (I3.successfulValue (I3.linkCompressRes compiled.trace link.tag link.consumer (q4ToQM31 lam))) := by
          rw [hsp1 r hr _ hslot_lt]
          have huniq : ∀ i' < 136,
              ((I3.copyLinks[i']!).consumer.row.val = r ∧
               (I3.copyLinks[i']!).consumer.slot.val = (I3.copyLinks[i]!).consumer.slot.val) → i' = i := by
            intro i' hi' h'
            by_contra hne'
            exact (I3.cells_unique25' i' i hi' hi hne').2 ⟨h'.1.trans hcrow.symm, h'.2⟩
          rw [I3.sum_single25 _ _ i hi ⟨hcrow, rfl⟩ huniq, hri]
        rw [hveq, ← hval_eq]
        intro heq
        exact hne ((absQM31_eq_iff_of_canon hchi (hvcan r hr 1 (by omega) _ hslot_lt)).mp heq)
    -- Step `build_copy_logup_helper_loop` to `ok (.Ok hv)`
    have hbh_ok : ∃ hv, aspis_statement.logup.build_copy_logup_helper (alloc.vec.Vec.deref rows) (q4ToQM31 chi) = ok (.Ok hv) := by
      unfold aspis_statement.logup.build_copy_logup_helper
      have hsp_h :
          aspis_statement.logup.build_copy_logup_helper_loop
            { start := 0#usize, «end» := Slice.len (alloc.vec.Vec.deref rows) }
            (alloc.vec.Vec.deref rows) (q4ToQM31 chi)
            (alloc.vec.Vec.with_capacity aspis_core.field.QM31 (Slice.len (alloc.vec.Vec.deref rows)))
            ⦃ res => res.2 = none ⦄ := by
        unfold aspis_statement.logup.build_copy_logup_helper_loop
        apply loop.spec_decr_nat
          (fun st : core.ops.range.Range Usize × alloc.vec.Vec aspis_core.field.QM31 => 1024 - st.1.start.val)
          (fun st => st.1.«end».val = 1024 ∧ st.1.start.val ≤ 1024 ∧ st.2.val.length ≤ st.1.start.val)
        · rintro ⟨iter, helper⟩ ⟨hend, hstart, hhl⟩
          dsimp only at hend hstart hhl
          unfold aspis_statement.logup.build_copy_logup_helper_loop.body
          dsimp only
          by_cases hlt : iter.start < iter.«end»
          · have hlt_v : iter.start.val < 1024 := by
              have : iter.start.val < iter.«end».val := hlt; omega
            have hnext : core.iter.range.IteratorRange.next
                core.iter.range.StepUsize iter =
                ok (some iter.start, { start := Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» }) := by
              have hmax := PlatformWord.uscalar_usize_max_ge
              have hstep_v := usize_wrapping_add_1_s6 platform iter.start (by omega)
              have h1 : (1#usize).val = 1 := rfl
              unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
              dsimp only [core.iter.range.UScalarStep]
              have hlt_b : liftFun2 core.cmp.impls.PartialOrdUsize.lt iter.start iter.«end» = ok true := by
                change ok (decide (iter.start < iter.«end»)) = ok true; rw [decide_eq_true hlt]
              have hstep : core.iter.range.UScalarStep.forward_checked iter.start 1#usize =
                  ok (some (iter.start.wrapping_add 1#usize)) := by
                unfold core.iter.range.UScalarStep.forward_checked
                have hle : iter.start.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by omega
                rw [dif_pos hle]; congr 2; apply UScalar.eq_of_val_eq
                change iter.start.val + (1#usize).val = (iter.start.wrapping_add 1#usize).val; omega
              rw [hlt_b]; simp only [↓reduceIte, bind_tc_eq, bind_ok]
              rw [hstep]; simp only [bind_tc_eq, bind_ok]
            rw [hnext]
            simp only [bind_tc_eq, bind_ok]
            obtain ⟨row, hrow_idx, hrow_v⟩ := slice_idx_ok (alloc.vec.Vec.deref rows) iter.start
              (by simpa [alloc.vec.Vec.deref, hrows_len] using hlt_v)
            have hrow_eq : row = rows.val[iter.start.val]! := by
              rw [hrow_v, getElem!_pos rows.val iter.start.val (by omega)]; simp [I3.vec_deref_val]
            obtain ⟨out, hout⟩ := hrow_ok iter.start.val hlt_v
            have hu_eq : Usize.ofNatCore iter.start.val
                (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = iter.start := by
              apply UScalar.eq_of_val_eq; rfl
            rw [hu_eq, ← hrow_eq] at hout
            have hstep_v := usize_wrapping_add_1_s6 platform iter.start (by omega)
            have hpush : ∃ helper1, alloc.vec.Vec.push helper out = ok helper1 ∧
                helper1.val.length = helper.val.length + 1 := by
              have hlen_lt : helper.val.length < Usize.max := by
                have := PlatformWord.usize_max_ge; omega
              obtain ⟨h1, hh1, hh1v⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec helper out (by omega))
              exact ⟨h1, hh1, by rw [hh1v, List.length_append]; simp⟩
            obtain ⟨helper1, hpush_ok, hpush_len⟩ := hpush
            have hmod : (iter.start.val + 1) % Usize.size = iter.start.val + 1 :=
              PlatformWord.mod_usize_size_of_lt_2_32 (by omega)
            simp [hrow_idx, hout, core.result.Result.Insts.CoreOpsTry.branch, hpush_ok,
              bind_tc_eq, bind_ok, spec_ok, hmod]
            exact ⟨hend, by omega, by omega, by omega⟩
          · have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, iter) := by
              unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
              dsimp only [core.iter.range.UScalarStep]
              have hlt_b : liftFun2 core.cmp.impls.PartialOrdUsize.lt iter.start iter.«end» = ok false := by
                change ok (decide (iter.start < iter.«end»)) = ok false; rw [decide_eq_false hlt]
              rw [hlt_b]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok]
            rw [hnext]; simp [bind_tc_eq, bind_ok, spec_ok]
        · refine ⟨by simpa [alloc.vec.Vec.deref] using hrows_len, by simp, by simp [alloc.vec.Vec.with_capacity]⟩
      obtain ⟨⟨hv, fail⟩, hres, hfail⟩ := I2.spec_to_ok29 hsp_h
      subst hfail
      exact ⟨hv, by simp only [hres, bind_tc_eq, bind_ok]; rfl⟩
    obtain ⟨hv, hhv⟩ := hbh_ok
    have hbh_full : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) (q4ToQM31 chi) =
        ok (.Ok hv) := by
      unfold aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      simp only [hrows, core.result.Result.Insts.CoreOpsTry.branch, hhv, core.result.Result.map_err,
        bind_tc_eq, bind_ok]
    have hcall : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (q4ToQM31 lam, q4ToQM31 chi) =
        ok (.Ok hv) := by
      rw [hcall_eq, hnp, hb]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, htrans, hbh_full,
        core.result.Result.map_err, bind_tc_eq, bind_ok]
    have hex : ∃ v, fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled)
        (q4ToQM31 lam, q4ToQM31 chi) = ok (.Ok v) := ⟨hv, hcall⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = hv :=
      core.result.Result.Ok.inj (Result.ok_injective ((Classical.choose_spec hex).symm.trans hcall))
    rw [hch]
    -- Show `qm31ListToQ4 hv.val = List.ofFn (fun k => MRep.symm (helperR ... (layout.phys k)))`
    have hvals_all : ∀ rs : alloc.vec.Vec aspis_statement.logup.CopyLogUpRow,
        pool_v1_pair_forest_copy_rows_v1 compiled.trace compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) = ok (.Ok rs) →
        ∀ r ∈ rs.val, I3.RowValuesCanon r := by
      intro rs hrs
      obtain ⟨_, _, _, hv_c, _⟩ := I3.copy_rows_vals25 platform 0 compiled.trace
        compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) hcan.1 hcan.2.1 hlam rs hrs
      exact hv_c
    obtain ⟨rows', R2, hrows', hR2, hR2len, hhv_len, hhv_rows⟩ :=
      I3.copy_helper_v1_rows platform compiled.trace compiled.public_statement.live_snapshot.next_pair_index
        (q4ToQM31 lam) (q4ToQM31 chi) hchi hv hbh_full hvals_all
    have hhv_canon : ∀ r < 1024, CanonQM31 hv.val[r]! := by
      intro r hr
      have hlen' : (alloc.vec.Vec.deref rows').val.length = 1024 := by
        have := core.result.Result.Ok.inj (Result.ok_injective (hrows'.symm.trans hrows))
        rw [this]; simpa [alloc.vec.Vec.deref] using hrows_len
      have hok := I3.build_copy_logup_helper_rows (alloc.vec.Vec.deref rows') (q4ToQM31 chi) 1024 (by omega) hlen' hv
        (by have := core.result.Result.Ok.inj (Result.ok_injective (hrows'.symm.trans hrows)); subst this; exact hhv)
      have hcan_rows : ∀ r' ∈ rows'.val, I3.RowCanon r' := by
        obtain ⟨_, _, _, _, hcan', _⟩ := I3.copy_rows_v1_sums platform (absQM31 (q4ToQM31 chi))
          compiled.trace compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) rows' hrows'
        exact hcan'
      have hrmem : rows'.val[r]! ∈ rows'.val := by
        have hrl : rows'.val.length = 1024 := by simpa [alloc.vec.Vec.deref] using hlen'
        rw [getElem!_pos rows'.val r (by omega)]; exact List.getElem_mem (by omega)
      let u : Usize := Usize.ofNatCore r (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))
      have hu : u.val = r := rfl
      obtain ⟨out, hout, hget⟩ := hok.2 u (by omega)
      rw [hu] at hout hget
      rw [I3.vec_deref_val] at hout
      rw [hget]
      exact (I3.copy_logup_helper_row_readback _ u (q4ToQM31 chi) out
        (hvals_all rows' hrows' _ hrmem).1 (hvals_all rows' hrows' _ hrmem).2
        (hcan_rows _ hrmem).1 (hcan_rows _ hrmem).2 hchi hout).1
    congr 1
    apply List.ext_getElem (by rw [qm31ListToQ4, List.length_map, List.length_ofFn, hhv_len])
    intro k hk1 hk2
    have hk1024 : k < 1024 := by rw [qm31ListToQ4, List.length_map, hhv_len] at hk1; exact hk1
    simp only [qm31ListToQ4, List.getElem_map, List.getElem_ofFn]
    have hget : hv.val[k] = hv.val[k]! := (getElem!_pos hv.val k (by omega)).symm
    rw [hget, ← srep_symm_absQM31_eq_qm31ToQ4 hv.val[k]! (hhv_canon k hk1024)]
    congr 1
    have hpk : layout.phys ⟨k, hk1024⟩ = TracePhysP.physEquiv ⟨k, hk1024⟩ :=
      congrFun (congrArg DFunLike.coe hphys) ⟨k, hk1024⟩
    rw [(hhv_rows k hk1024).1, hpk]
    -- Equate `regP - regC` to `helperR ... (TracePhysP.physEquiv ⟨k, hk1024⟩)`
    let r : TraceRows := TracePhysP.physEquiv ⟨k, hk1024⟩
    have hrow_r : R0P.rowOf r = ⟨k, hk1024⟩ := TraceReadGeometryP.row_physical ⟨k, hk1024⟩
    have hRR2 : R2 = R := core.result.Result.Ok.inj (Result.ok_injective (hR2.symm.trans hR))
    subst R2
    -- Use `genuine_fold_terms49` + `copy_fold_match_repair`
    let o : Fin 16 → QM31Exact := fun l => pre ⟨l.val, by omega⟩ r
    let opening : Nat → Polynomial QM31Exact := fun col =>
      Polynomial.C (if h : col < 16 then o ⟨col, h⟩ else 0)
    let point : Nat → Polynomial QM31Exact := fun i =>
      Polynomial.C (if (k / 2 ^ (9 - i)) % 2 = 0 then 0 else 1)
    have hpt : ∀ i, i < 10 → (point i).eval 0 = if (k / 2 ^ (9 - i)) % 2 = 0 then 0 else 1 := by
      intro i _; simp only [point, Polynomial.eval_C]
    have hvar : I3.VariantEq25 compiled.trace.variant (I3.copyVariantOf48 var) :=
      variantEq25_of_compileReturn32 payment compiled hcomp
    have hpow : ∀ j, j < 16 → absQM31 (I3.patternPowerTable (q4ToQM31 lam))[j]! = (absQM31 (q4ToQM31 lam)) ^ (j + 1) :=
      fun j hj => I3.pattern_power_table25 platform (q4ToQM31 lam) hlam j hj
    have hopen : I3.CopyOpen25 compiled.trace opening 0 k := by
      intro i hi
      have hcell : ∀ col, col < 16 → (opening col).eval 0 = I3.baseToQ (absM31 (I3.cellAt25 compiled.trace k col)) := by
        intro col hcol
        simp only [opening, Polynomial.eval_C, hcol, ↓reduceDIte, o, pre, I3.preOf39, hcol, ↓reduceIte]
        have hridx : I3.rowIndex39 r = k := by
          rw [rowIndex39_eq_rowOf r, hrow_r]
        rw [hridx, I2.semantic_cell_eq_bank26 platform compiled hst col hcol k hk1024]
        have hcan_cell : CanonM31 (I2.bankWord9 compiled col k) := by
          unfold I2.bankWord9 I2.registryBankKind
          cases I2.intendedLate k <;> simp only [Bool.false_eq_true, ↓reduceIte, I2.bankByKind]
          · exact I3.bank_cell_canon25 _ hcan.1 col k hcol hk1024
          · exact I3.bank_cell_canon25 _ hcan.2.1 col k hcol hk1024
        rw [(I3.canonicalEmbedding42 base).value _ hcan_cell]; rfl
      refine ⟨fun ps pc pt hpar _ j hj => hcell (ps + j) ?_, fun ps pc pt hpar _ j hj => hcell (ps + j) ?_⟩
      · have hu := (I3.copy_cells_used26 i hi).1 j (by rw [hpar]; exact hj)
        rw [hpar] at hu; unfold I2.CopyUsed26 at hu; omega
      · have hu := (I3.copy_cells_used26 i hi).2 j (by rw [hpar]; exact hj)
        rw [hpar] at hu; unfold I2.CopyUsed26 at hu; omega
    have hlv := I3.link_values25 platform contents reserve72 R hR compiled.trace hcan.1 hcan.2.1
      compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) hlam
      (I3.copyVariantOf48 var) hvar opening 0 hpow k hk1024 hopen
    have hfold := copy_fold_match_repair platform (q4ToQM31 lam) hlam opening point o
      (R0P.rowOf r) 0 compiled.public_statement.live_snapshot.next_pair_index var
      (fun i => by simp [opening, i.isLt]) (by simpa [hrow_r] using hpt)
    rw [absQM31_q4ToQM31_eq_srep] at hfold
    have hgft := I3.genuine_fold_terms49 point opening (q4ToQM31 lam) (absQM31 (q4ToQM31 chi)) 0 k hk1024 hpt
      compiled.public_statement.live_snapshot.next_pair_index (I3.copyVariantOf48 var)
    have hreg_eq : I3.regP (absQM31 (q4ToQM31 chi)) compiled.trace
        compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) R.val 136 k -
      I3.regC (absQM31 (q4ToQM31 chi)) compiled.trace
        compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) R.val 136 k =
      I3.genuineHelper44 (absQM31 (q4ToQM31 chi)) (fun s i =>
        (I3.copyPolyRow (I3.copyFoldPolynomial (I3.pointHighPolynomial point)
          (I3.pointLowPolynomial point) (I3.compressedPatternPolynomial (q4ToQM31 lam) opening)
          compiled.public_statement.live_snapshot.next_pair_index (I3.copyVariantOf48 var) 136) s i).eval 0) := by
      rw [hgft]
      apply congrArg₂ (· - ·)
      · unfold I3.regP
        apply Finset.sum_congr rfl; intro i hi
        obtain ⟨link, e, hrk, hek, hP, _, hW, hpr, _⟩ := hlv i (Finset.mem_range.mp hi)
        have he_b : I3.copyLinks[i]! = e := by rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        rw [hrk]; dsimp only; rw [he_b, hpr]
        by_cases hrow : e.producer.row.val = k
        · rw [if_pos hrow, if_pos hrow]; unfold I3.linkTP I3.Vp25 I3.Wt25; rw [he_b, hP hrow, hW]
        · rw [if_neg hrow, if_neg hrow]
      · unfold I3.regC
        apply Finset.sum_congr rfl; intro i hi
        obtain ⟨link, e, hrk, hek, _, hC, hW, _, hcr⟩ := hlv i (Finset.mem_range.mp hi)
        have he_b : I3.copyLinks[i]! = e := by rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        rw [hrk]; dsimp only; rw [he_b, hcr]
        by_cases hrow : e.consumer.row.val = k
        · rw [if_pos hrow, if_pos hrow]; unfold I3.linkTC I3.Vc25 I3.Wt25; rw [he_b, hC hrow, hW]
        · rw [if_neg hrow, if_neg hrow]
    by_cases hact : R0P.CopyActiveRow (R0P.rowOf r)
    · rw [hreg_eq]
      have hhr : TraceValidityP.helperR pre idx var (SRep lam) (SRep chi) r =
          TraceValidityP.helperRowR
            (TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
              (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) (SRep lam) idx var) (SRep chi) := by
        unfold TraceValidityP.helperR; rw [if_pos hact]
      rw [hhr]
      dsimp only [o, idx, I3.indexOf47] at hfold ⊢
      rw [← hfold, absQM31_q4ToQM31_eq_srep]
      unfold TraceValidityP.helperRowR TraceValidityP.helperTermR I3.genuineHelper44 I3.helperTerm43
        I3.evalCopyState49 I3.copyPolyRow
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, zero_add]
    · have hhr : TraceValidityP.helperR pre idx var (SRep lam) (SRep chi) r = 0 := by
        unfold TraceValidityP.helperR; rw [if_neg hact]
      rw [hhr]
      have hnp_zero : I3.regP (absQM31 (q4ToQM31 chi)) compiled.trace
          compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) R.val 136 k = 0 := by
        unfold I3.regP; apply Finset.sum_eq_zero; intro i hi
        obtain ⟨link, e, hrk, hek, _, _, _, hpr, _⟩ := hlv i (Finset.mem_range.mp hi)
        have he_b : I3.copyLinks[i]! = e := by rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        obtain ⟨_, _, _, _, hpa, _⟩ := copyLink_static_props platform i (Finset.mem_range.mp hi)
        have hne : link.producer.row.val ≠ k := by
          intro heq
          apply hact; rw [hrow_r]; convert hpa using 1
          apply Fin.ext
          change k = (I3.copyLinks[i]!).producer.row.val
          rw [he_b]; exact (hpr.symm.trans heq).symm
        rw [hrk]; dsimp only; rw [if_neg hne]
      have hnc_zero : I3.regC (absQM31 (q4ToQM31 chi)) compiled.trace
          compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) R.val 136 k = 0 := by
        unfold I3.regC; apply Finset.sum_eq_zero; intro i hi
        obtain ⟨link, e, hrk, hek, _, _, _, _, hcr⟩ := hlv i (Finset.mem_range.mp hi)
        have he_b : I3.copyLinks[i]! = e := by rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, hek]; rfl
        obtain ⟨_, _, _, _, _, hca⟩ := copyLink_static_props platform i (Finset.mem_range.mp hi)
        have hne : link.consumer.row.val ≠ k := by
          intro heq
          apply hact; rw [hrow_r]; convert hca using 1
          apply Fin.ext
          change k = (I3.copyLinks[i]!).consumer.row.val
          rw [he_b]; exact (hcr.symm.trans heq).symm
        rw [hrk]; dsimp only; rw [if_neg hne]
      rw [hnp_zero, hnc_zero, sub_self]

#print axioms copyArityAndActiveCheck_true
#print axioms lean_copy_row_values_exact
#print axioms host_semantic_no_pole_iff_helperClearAllSlots23
#print axioms s57HelperExact_eq_helperAllSlots23

end PTOP.R2L.Repair
end
