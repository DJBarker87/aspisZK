import CompilerRowCopySummand25
import CompilerRowCopyHelper26
import CompilerRowCopyRegistry26
import CompilerRowCopyPowers25
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
local instance : Inhabited PoolV1PairCopyLinkV1 :=
  ⟨⟨0#u16,0#u32,.OwnerOutput,.One,⟨0#u16,Array.repeat 16#usize .Zero⟩,⟨0#u16,Array.repeat 16#usize .Zero⟩⟩⟩

set_option maxHeartbeats 8000000 in
/-- Copy summand core (item 5, before the readbacks are derived).  At a Boolean row `r0` of the honest witness, the terminal copy oracle
polynomial vanishes: compiler side (registry equal to `COPY_LINKS`, hvals, helper rows, pole-freeness, enabled
links present in their slots, helper pairing) joined to the terminal fold through the opening readback
`hopen` (the opening lanes are the trace cells of row `r0`), the helper-lane readback `hhelp`, the pattern
power table `hpow`, and the variant correspondence. -/
theorem copy_summand_core26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents)
    (trace : CTrace) (append : U64) (lambda chi : aspis_core.field.QM31)
    (hs : I1.BankShape trace.stable.c1) (hl : I1.BankShape trace.late)
    (hlam : CanonQM31 lambda) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (hhelper : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      trace append lambda chi = ok (.Ok helper))
    (variant : CopyVariant) (hvar : VariantEq25 trace.variant variant)
    (point z : Nat → Polynomial QM31Exact) (ph : Polynomial QM31Exact) (x : QM31Exact)
    (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1))
    (hopen : CopyOpen25 trace z x r0)
    (hhelp : ph.eval x = absQM31 helper.val[r0]!) :
    (copyOraclePolynomial lambda (absQM31 chi) (pointHighPolynomial point) (pointLowPolynomial point) z ph
      append variant).eval x = 0 := by
  unfold copyOraclePolynomial
  rw [Polynomial.eval_mul]
  suffices hres : (copyResidualPolynomial (absQM31 chi) ph (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136))).eval x = 0 by
    rw [hres,mul_zero]
  have hvals : ∀ rows : alloc.vec.Vec CLRow, pool_v1_pair_forest_copy_rows_v1 trace append lambda = ok (.Ok rows) →
      ∀ r ∈ rows.val, RowValuesCanon r := by
    intro rows h
    obtain ⟨R',_,_,hv,_⟩ := copy_rows_vals25 platform 0 trace append lambda hs hl hlam rows h
    exact hv
  obtain ⟨rows,R,hrows,hR,hRlen,hlen,hall⟩ := copy_helper_v1_rows platform trace append lambda chi hc helper hhelper hvals
  have hh0 := (hall r0 hr0).1
  obtain ⟨R2,hR2,_,hmem⟩ := copy_rows_mem25 platform 0 trace append lambda rows hrows
  have hRR : R2 = R := by
    have := hR2.symm.trans hR
    exact core.result.Result.Ok.inj (Result.ok_injective this)
  subst hRR
  obtain ⟨rows',hrows',hpole⟩ := rows_pole25 platform trace append lambda chi hs hl hlam hc helper hhelper
  have hrr : rows' = rows := Result.ok_injective (hrows'.symm.trans hrows) |> fun h => core.result.Result.Ok.inj h
  subst hrr
  have hlv := link_values26 platform contents R2 hR trace hs hl append lambda hlam variant hvar z x hpow r0 hr0 hopen
  have hfold := copy_fold_eval25 point x r0 hr0 hp (compressedPatternPolynomial lambda z) append variant 136 le_rfl
  have hslots := copy_slots_lt25
  -- per-link facts, indexed by i < 136
  have hlinks : ∀ i, i < 136 → ∃ link, R2.val[i]? = some link ∧
      ((copyLinks[i]!).producer.row.val = r0 → Vp25 lambda z x i =
        absQM31 (successfulValue (linkCompressRes trace link.tag link.producer lambda))) ∧
      ((copyLinks[i]!).consumer.row.val = r0 → Vc25 lambda z x i =
        absQM31 (successfulValue (linkCompressRes trace link.tag link.consumer lambda))) ∧
      Wt25 append variant i = baseToQ (absM31 (linkW trace append link)) ∧
      link.producer.row.val = (copyLinks[i]!).producer.row.val ∧
      link.consumer.row.val = (copyLinks[i]!).consumer.row.val := by
    intro i hi
    obtain ⟨link,e,hrk,hek,hP,hC,hW,hpr,hcr⟩ := hlv i hi
    have hel : copyLinks.val.length = 136 := by
      have := copyLinks.property
      simpa using this
    have he : copyLinks[i]! = e := by
      rw [Array.getElem!_Nat_eq,List.getElem!_eq_getElem?_getD,hek]
      rfl
    refine ⟨link,hrk,?_,?_,?_,?_,?_⟩
    · intro h; rw [he] at h; unfold Vp25; rw [he]; exact hP h
    · intro h; rw [he] at h; unfold Vc25; rw [he]; exact hC h
    · unfold Wt25; rw [he]; exact hW
    · rw [he]; exact hpr
    · rw [he]; exact hcr
  have hform : (copyResidualPolynomial (absQM31 chi) ph (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point)
      (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136))).eval x =
      copyResidualFormula (absQM31 chi) (ph.eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).pv 0).eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).pv 1).eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).cv 0).eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).cv 1).eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).pw 0).eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).pw 1).eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).cw 0).eval x)
        (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) (compressedPatternPolynomial lambda z) append variant 136).cw 1).eval x) := by
    unfold copyResidualPolynomial copyResidualFormula copyPolyRow
    simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    try rfl
  rw [hform]
  -- membership and pole-freeness of enabled links
  have hpoleP : ∀ i, i < 136 → (copyLinks[i]!).producer.row.val = r0 → Wt25 append variant i ≠ 0 →
      absQM31 chi - Vp25 lambda z x i ≠ 0 := by
    intro i hi hrow hW0
    obtain ⟨link,hrk,hV,_,hWl,hprow,_⟩ := hlinks i hi
    rw [hV hrow]
    obtain ⟨w,hw⟩ := copy_weight_total25 link.weight append trace.variant
    have hLW : linkW trace append link = w := successfulValue_eq _ w hw
    rw [hWl,hLW] at hW0
    have hw0 : ¬ absM31 w = 0 := fun h => hW0 (by rw [h]; exact map_zero _)
    obtain ⟨cP,cC,hcP,hcC,hslot⟩ := hmem link (List.mem_of_getElem? hrk)
    obtain ⟨hs1,_⟩ := hslot w hw hw0
    obtain ⟨s,hs2,hs34⟩ := hs1
    simp only [↓reduceIte] at hs34
    obtain ⟨hs3,hs4⟩ := hs34
    rw [successfulValue_eq _ cP hcP]
    have hrp : link.producer.row.val = r0 := by rw [hprow]; exact hrow
    rw [hrp] at hs3 hs4
    have := hpole r0 hr0
    interval_cases s
    · rw [← hs3]; apply this.1; intro h0; apply hw0; rw [← hs4]; exact h0
    · rw [← hs3]; apply this.2.1; intro h0; apply hw0; rw [← hs4]; exact h0
  have hpoleC : ∀ i, i < 136 → (copyLinks[i]!).consumer.row.val = r0 → Wt25 append variant i ≠ 0 →
      absQM31 chi - Vc25 lambda z x i ≠ 0 := by
    intro i hi hrow hW0
    obtain ⟨link,hrk,_,hV,hWl,_,hcrow⟩ := hlinks i hi
    rw [hV hrow]
    obtain ⟨w,hw⟩ := copy_weight_total25 link.weight append trace.variant
    have hLW : linkW trace append link = w := successfulValue_eq _ w hw
    rw [hWl,hLW] at hW0
    have hw0 : ¬ absM31 w = 0 := fun h => hW0 (by rw [h]; exact map_zero _)
    obtain ⟨cP,cC,hcP,hcC,hslot⟩ := hmem link (List.mem_of_getElem? hrk)
    obtain ⟨_,hs1⟩ := hslot w hw hw0
    obtain ⟨s,hs2,hs34⟩ := hs1
    simp only [Bool.false_eq_true,↓reduceIte] at hs34
    obtain ⟨hs3,hs4⟩ := hs34
    rw [successfulValue_eq _ cC hcC]
    have hrp : link.consumer.row.val = r0 := by rw [hcrow]; exact hrow
    rw [hrp] at hs3 hs4
    have := hpole r0 hr0
    interval_cases s
    · rw [← hs3]; apply this.2.2.1; intro h0; apply hw0; rw [← hs4]; exact h0
    · rw [← hs3]; apply this.2.2.2; intro h0; apply hw0; rw [← hs4]; exact h0
  -- terminal slot sums
  obtain ⟨fp0,fw0,fc0,fcw0⟩ := hfold 0 (by omega)
  obtain ⟨fp1,fw1,fc1,fcw1⟩ := hfold 1 (by omega)
  rw [fp0,fp1,fc0,fc1,fw0,fw1,fcw0,fcw1]
  have uP : ∀ j, ∀ i i', i < 136 → i' < 136 →
      ((copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = j) →
      ((copyLinks[i']!).producer.row.val = r0 ∧ (copyLinks[i']!).producer.slot.val = j) → i = i' := by
    intro j i i' hi hi' h h'
    by_contra hne
    exact (cells_unique25' i i' hi hi' hne).1 ⟨h.1.trans h'.1.symm,h.2.trans h'.2.symm⟩
  have uC : ∀ j, ∀ i i', i < 136 → i' < 136 →
      ((copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = j) →
      ((copyLinks[i']!).consumer.row.val = r0 ∧ (copyLinks[i']!).consumer.slot.val = j) → i = i' := by
    intro j i i' hi hi' h h'
    by_contra hne
    exact (cells_unique25' i i' hi hi' hne).2 ⟨h.1.trans h'.1.symm,h.2.trans h'.2.symm⟩
  have sP : ∀ j, (∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = j then
        copyHelperTerm (absQM31 chi) (Vp25 lambda z x i) (Wt25 append variant i) else 0) *
      (absQM31 chi - ∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = j then
        Vp25 lambda z x i else 0) =
      ∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = j then
        Wt25 append variant i else 0 := by
    intro j
    exact slot_eq25 (fun i => (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = j)
      (Vp25 lambda z x) (Wt25 append variant) (absQM31 chi) (uP j)
      (fun i hi h hW => hpoleP i hi h.1 hW)
  have sC : ∀ j, (∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = j then
        copyHelperTerm (absQM31 chi) (Vc25 lambda z x i) (Wt25 append variant i) else 0) *
      (absQM31 chi - ∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = j then
        Vc25 lambda z x i else 0) =
      ∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = j then
        Wt25 append variant i else 0 := by
    intro j
    exact slot_eq25 (fun i => (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = j)
      (Vc25 lambda z x) (Wt25 append variant) (absQM31 chi) (uC j)
      (fun i hi h hW => hpoleC i hi h.1 hW)
  -- the helper value
  have hsumP := side_sum25 r0 (fun i => (copyLinks[i]!).producer.row.val) (fun i => (copyLinks[i]!).producer.slot.val)
    (fun i hi => (hslots i hi).1) (fun i => copyHelperTerm (absQM31 chi) (Vp25 lambda z x i) (Wt25 append variant i))
  have hsumC := side_sum25 r0 (fun i => (copyLinks[i]!).consumer.row.val) (fun i => (copyLinks[i]!).consumer.slot.val)
    (fun i hi => (hslots i hi).2) (fun i => copyHelperTerm (absQM31 chi) (Vc25 lambda z x i) (Wt25 append variant i))
  have hregP : regP (absQM31 chi) trace append lambda R2.val 136 r0 =
      ∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r0 then
        copyHelperTerm (absQM31 chi) (Vp25 lambda z x i) (Wt25 append variant i) else 0 := by
    unfold regP
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨link,hrk,hV,_,hWl,hprow,_⟩ := hlinks i (Finset.mem_range.mp hi)
    rw [hrk]
    simp only [hprow]
    by_cases hrow : (copyLinks[i]!).producer.row.val = r0
    · simp only [hrow,↓reduceIte]
      unfold linkTP
      rw [hV hrow,hWl]
    · rw [if_neg hrow,if_neg hrow]
  have hregC : regC (absQM31 chi) trace append lambda R2.val 136 r0 =
      ∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r0 then
        copyHelperTerm (absQM31 chi) (Vc25 lambda z x i) (Wt25 append variant i) else 0 := by
    unfold regC
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨link,hrk,_,hV,hWl,_,hcrow⟩ := hlinks i (Finset.mem_range.mp hi)
    rw [hrk]
    simp only [hcrow]
    by_cases hrow : (copyLinks[i]!).consumer.row.val = r0
    · simp only [hrow,↓reduceIte]
      unfold linkTC
      rw [hV hrow,hWl]
    · rw [if_neg hrow,if_neg hrow]
  rw [hhelp]
  refine copyResidualFormula_zero_of_terms _ _ _ _ _ _ _ _ _ _
    (∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = 0 then
        copyHelperTerm (absQM31 chi) (Vp25 lambda z x i) (Wt25 append variant i) else 0)
    (∑ i ∈ Finset.range 136, if (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = 1 then
        copyHelperTerm (absQM31 chi) (Vp25 lambda z x i) (Wt25 append variant i) else 0)
    (∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = 0 then
        copyHelperTerm (absQM31 chi) (Vc25 lambda z x i) (Wt25 append variant i) else 0)
    (∑ i ∈ Finset.range 136, if (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = 1 then
        copyHelperTerm (absQM31 chi) (Vc25 lambda z x i) (Wt25 append variant i) else 0)
    (sP 0) (sP 1) (sC 0) (sC 1) ?_
  rw [hh0,hregP,hregC,← hsumP,← hsumC]
  ring


theorem variant_eq26 input out rec chg pub anchor snapshot (c : I1.Compilation)
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (cv : CopyVariant)
    (hcv : (core.option.Option.is_some pub.recipient_commitment = true →
        cv = aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.PrivateTransfer) ∧
      (core.option.Option.is_some pub.recipient_commitment = false →
        cv = aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Withdrawal)) :
    VariantEq25 c.trace.variant cv := by
  have hv := I2.compile_variant12 input out rec chg pub anchor snapshot c h
  cases hb : core.option.Option.is_some pub.recipient_commitment
  · rw [hb] at hv
    simp only [Bool.false_eq_true,↓reduceIte] at hv
    exact Or.inr ⟨hv,hcv.2 hb⟩
  · rw [hb] at hv
    simp only [↓reduceIte] at hv
    exact Or.inl ⟨hv,hcv.1 hb⟩

/-- Copy summand (item 5), readbacks derived.  At a Boolean row `r0` of the honest witness the terminal copy
oracle polynomial vanishes.  Per-execution antecedents: the successful registry construction (inside
`link_values26` via the registry equation and `copy_rows_*`), the successful helper build `hhelper`, the same
execution's column / masking / merge equations (`hag`), the oracle lane readbacks `hz` and `hph`, the trace
variant correspondence `hvar` (see `variant_eq26`), and `hcolhelp` (the helper lane cell equals the helper
entry at row `r0`).  Adopted rows: `StdVecTryReserveExactContents`.  Named exclusion: allocation failure.  NOT
assumed any more: `StdVecTryReserveExactRows72Success`, `CopyOpen25`, `hhelp`. -/
theorem copy_summand_zero26 (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents)
    (c : I1.Compilation) (append : U64) (lambda chi : aspis_core.field.QM31)
    (hs : I1.BankShape c.trace.stable.c1) (hl : I1.BankShape c.trace.late)
    (hlam : CanonQM31 lambda) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (hhelper : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      c.trace append lambda chi = ok (.Ok helper))
    (variant : CopyVariant) (hvar : VariantEq25 c.trace.variant variant)
    (columns : QColumns) (hag : CopyColumnsAgree26 columns c)
    (point z : Nat → Polynomial QM31Exact) (ph : Polynomial QM31Exact) (x : QM31Exact)
    (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (hpow : ∀ k, k < 16 → absQM31 (patternPowerTable lambda)[k]! = (absQM31 lambda)^(k+1))
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hph : ph = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 26)
    (hcolhelp : colCell23 columns 26 r0 = absQM31 helper.val[r0]!) :
    (copyOraclePolynomial lambda (absQM31 chi) (pointHighPolynomial point) (pointLowPolynomial point) z ph
      append variant).eval x = 0 :=
  copy_summand_core26 platform contents c.trace append lambda chi hs hl hlam hc helper hhelper variant hvar
    point z ph x r0 hr0 hp hpow (copy_open26 c columns hag point z x r0 hr0 hp hz)
    ((hhelp_lane26 columns point ph x r0 hr0 hp hph).trans hcolhelp)

#print axioms variant_eq26
#print axioms copy_summand_core26
#print axioms copy_summand_zero26

/-- `copy_summand_zero26` with the pattern power table `hpow` discharged by `pattern_power_table25`. -/
theorem copy_summand_zero26_closed (platform : I1.PlatformWord64)
    (contents : StdVecTryReserveExactContents)
    (c : I1.Compilation) (append : U64) (lambda chi : aspis_core.field.QM31)
    (hs : I1.BankShape c.trace.stable.c1) (hl : I1.BankShape c.trace.late)
    (hlam : CanonQM31 lambda) (hc : CanonQM31 chi) (helper : alloc.vec.Vec aspis_core.field.QM31)
    (hhelper : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      c.trace append lambda chi = ok (.Ok helper))
    (variant : CopyVariant) (hvar : VariantEq25 c.trace.variant variant)
    (columns : QColumns) (hag : CopyColumnsAgree26 columns c)
    (point z : Nat → Polynomial QM31Exact) (ph : Polynomial QM31Exact) (x : QM31Exact)
    (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (hz : ∀ i, i < 16 → z i = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 i)
    (hph : ph = claimAtPolynomial columns (fun k : Fin 10 => point k.val) 0 26)
    (hcolhelp : colCell23 columns 26 r0 = absQM31 helper.val[r0]!) :
    (copyOraclePolynomial lambda (absQM31 chi) (pointHighPolynomial point) (pointLowPolynomial point) z ph
      append variant).eval x = 0 :=
  copy_summand_zero26 platform contents c append lambda chi hs hl hlam hc helper hhelper variant hvar columns hag
    point z ph x r0 hr0 hp (pattern_power_table25 platform lambda hlam) hz hph hcolhelp

#print axioms copy_summand_zero26_closed
end I3
