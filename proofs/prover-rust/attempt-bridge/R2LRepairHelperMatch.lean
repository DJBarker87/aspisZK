import PlatformWord
import R2LRepairHelperModel
import R2LS57Stage6Helper
import R2LGlueActiveRowMasks
import R2LGlueMaskOrder
import R2LGlueC1Encode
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


/-- **Headline Stage 6 Helper Correspondence (`s57HelperExact_eq_helperAllSlots23`)**:
For the SAME compiled payment `(payment, compiled)` and EVERY `(lam, chi : Q4)`,
the emitted Stage 6 total helper closure `s57HelperExact payment compiled` equals
`helperAllSlots23` unconditionally (always `.ok`, never `.activePole` or `.publicError`).
Note: the former `lean_copy_row_values_exact`, `rows_clear_spec`, and
`host_semantic_no_pole_iff_helperClearAllSlots23` theorems are retired because
`host_semantic.no_pole` is no longer called by `closure_1` and is omitted by Charon reachability. -/
theorem s57HelperExact_eq_helperAllSlots23 {E : Type} [Field E]
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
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
        let t ← aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition
          (I3.publicOf32 payment compiled)
        let r1 ← aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
          compiled.trace t.live_snapshot.next_pair_index (q4ToQM31 lam) (q4ToQM31 chi)
        core.result.Result.map_err
          (host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error
            oracleDigest realBackendCommitments) r1 ()) := rfl
  unfold s57HelperExact helperAllSlots23
  dsimp only
  -- Show `build_pool_v1_pair_forest_copy_helper_v1` returns `ok (.Ok hv)` unconditionally
  obtain ⟨R, rows, hR, hRlen, hrows, hrows_len, _, _⟩ :=
    pool_v1_pair_forest_copy_rows_v1_ok_and_clear platform contents reserve72
      compiled.trace hcan.1 hcan.2.1 compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) hlam
  obtain ⟨_, _, _, hrc, _⟩ := I3.copy_rows_vals25 platform 0 compiled.trace
    compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) hcan.1 hcan.2.1 hlam rows hrows
  obtain ⟨hv, hhv⟩ := build_copy_logup_helper_total platform (alloc.vec.Vec.deref rows)
    (by simpa [alloc.vec.Vec.deref] using hrows_len)
    (by simpa [alloc.vec.Vec.deref] using hrc) (q4ToQM31 chi) hchi
  have hbh_full : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      compiled.trace compiled.public_statement.live_snapshot.next_pair_index (q4ToQM31 lam) (q4ToQM31 chi) =
      ok (.Ok hv) := by
    unfold aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
    simp only [hrows, core.result.Result.Insts.CoreOpsTry.branch, hhv, bind_tc_eq, bind_ok]
  have hcall : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (q4ToQM31 lam, q4ToQM31 chi) =
      ok (.Ok hv) := by
    rw [hcall_eq]
    simp only [htrans, hbh_full, core.result.Result.map_err, bind_tc_eq, bind_ok]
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
    exact (I3.copy_logup_helper_row_readback _ (q4ToQM31 chi) out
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
#print axioms s57HelperExact_eq_helperAllSlots23

end PTOP.R2L.Repair
end
