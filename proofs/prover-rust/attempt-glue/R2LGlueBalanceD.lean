import R2LGlueBalanceZero

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L.Material PTOP.R2L.Gm PTOP.R2L.Exits

/-!
# Stage 3 `balanceZeroFactorD` Totality & Zero Inactive Sum (Discharging Exits #3b & #9)

Proves `balanceZeroFactorD_ok_and_zero`: for `masks = COPY_ACTIVE_ROW_MASKS`,
`balanceZeroFactorD` ALWAYS succeeds on any length-1024 canonical `sampled : Vec QM31`,
preserves length `1024` and canonicality, and satisfies
`prover.inactive_sum_k (alloc.vec.Vec.deref d_vec) COPY_ACTIVE_ROW_MASKS = ok QM31.ZERO`.
-/

theorem expandActive_spec (platform : I1.PlatformWord64) (masks : Array U16 64#usize) :
    ∀ n (active : Array Bool 1024#usize) (row : Usize) (amount : U32),
      row.val + n = 1024 → amount.val = row.val →
      ∃ activeF : Array Bool 1024#usize,
        Material.expandActive masks n active row amount = ok activeF ∧
        (∀ r < 1024, activeF.val[r]! =
          if row.val ≤ r then Nat.testBit (masks.val[r / 16]!).val (r % 16) else active.val[r]!) := by
  intro n
  induction n with
  | zero =>
    intro active row _ hrow _
    refine ⟨active, rfl, ?_⟩
    intro r hr
    have : ¬ (row.val ≤ r) := by omega
    simp [this]
  | succ m ih =>
    intro active row amount hrow ham
    obtain ⟨i2, hi2, hchk⟩ := mask_bit_check_eq platform masks row amount (by omega) ham
    have h1024 : (1024#usize).val = 1024 := rfl
    have hrow_a : row.val < active.val.length := by rw [active.property, h1024]; omega
    let x := i2 &&& Std.U16.wrapping_shl 1#u16 (amount &&& 15#u32)
    have hbitVal : (x != 0#u16) = Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) := by
      by_cases h0 : x = 0#u16
      · have hnot : (!Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16)) = true := hchk.mp h0
        have hfalse : Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = false := by
          by_cases htb : Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true
          · rw [htb] at hnot; simp at hnot
          · exact Bool.eq_false_iff.mpr htb
        rw [h0, hfalse]; rfl
      · have htrue : Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true := by
          by_cases htb : Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true
          · exact htb
          · exfalso; exact h0 (hchk.mpr (by rw [Bool.eq_false_iff.mpr htb]; rfl))
        rw [htrue]
        exact bne_iff_ne.mpr h0
    obtain ⟨active1, hupd, hupd_val⟩ : ∃ active1, Array.update active row (x != 0#u16) = ok active1 ∧
        active1.val = active.val.set row.val (x != 0#u16) := by
      obtain ⟨a, ha, ha_val⟩ := I2.spec_to_ok29 (Array.update_spec active row (x != 0#u16) hrow_a)
      exact ⟨a, ha, by simp [ha_val]⟩
    have hrow1 := usize_add_one_lt platform row (by omega)
    have ham1 := u32_add_one_lt amount (by omega)
    obtain ⟨activeF, hexp, hbits⟩ :=
      ih active1 (Std.Usize.wrapping_add row 1#usize) (Std.U32.wrapping_add amount 1#u32)
        (by rw [hrow1]; omega) (by rw [ham1, hrow1, ham])
    refine ⟨activeF, ?_, ?_⟩
    · unfold Material.expandActive
      rw [hi2]; simp only [bind_ok]
      rw [hupd]; simp only [bind_ok]
      exact hexp
    · intro r hr
      rw [hbits r hr, hrow1]
      by_cases hgt : row.val + 1 ≤ r
      · have hge : row.val ≤ r := by omega
        simp [hgt, hge]
      · by_cases heq : row.val = r
        · subst heq
          have hge : row.val ≤ row.val := le_refl _
          simp only [hgt, hge, ↓reduceIte]
          rw [hupd_val, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hrow_a]
          exact hbitVal
        · have hnotge : ¬ (row.val ≤ r) := by omega
          simp only [hgt, hnotge, ↓reduceIte]
          rw [hupd_val, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne heq,
            ← List.getElem!_eq_getElem?_getD]

private theorem firstInactive_const (platform : I1.PlatformWord64)
    (active : Array Bool 1024#usize) (found : Usize) (hne : found ≠ 1024#usize) :
    ∀ n (row : Usize), row.val + n = 1024 →
      Material.firstInactive active n found row = ok found := by
  intro n
  induction n with
  | zero => intro row _; rfl
  | succ m ih =>
    intro row hrow
    have h1024 : (1024#usize).val = 1024 := rfl
    have hrow_a : row.val < active.val.length := by rw [active.property, h1024]; omega
    have hget_a : Array.index_usize active row = ok (active.val[row.val]'hrow_a) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hrow_a]
    have hrow1 := usize_add_one_lt platform row (by omega)
    unfold Material.firstInactive
    rw [hget_a]; simp only [bind_ok, if_neg hne]
    exact ih (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega)

private theorem firstInactive_eq_zero (platform : I1.PlatformWord64)
    (active : Array Bool 1024#usize) (h0 : active.val[0]! = false) :
    Material.firstInactive active 1024 1024#usize 0#usize = ok 0#usize := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0_a : (0#usize).val < active.val.length := by rw [active.property, h1024]; simp
  have hget0 : Array.index_usize active 0#usize = ok false := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem h0_a]
    have : active.val[0]'(by rw [active.property, h1024]; omega) = false := by
      simpa [List.getElem!_eq_getElem?_getD, active.property, h1024] using h0
    simpa using this
  unfold Material.firstInactive
  rw [hget0]; simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
  have hne : (0#usize : Usize) ≠ 1024#usize := by
    intro h; have := congrArg UScalar.val h; rw [h1024] at this; simp at this
  have hrow1 := usize_add_one_lt platform 0#usize (by simp)
  exact firstInactive_const platform active 0#usize hne 1023
    (Std.Usize.wrapping_add 0#usize 1#usize) (by rw [hrow1]; simp)

private theorem inactiveSum_qm31_val (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ q ∈ values.val, CanonQM31 q)
    (active : Array Bool 1024#usize) (dep : Usize) :
    ∀ n (sum : aspis_core.field.QM31) (row : Usize),
      row.val + n = 1024 → CanonQM31 sum →
      ∃ out, Material.inactiveSum values active dep n sum row = ok out ∧
        CanonQM31 out ∧
        out.c0.a.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c0.a.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c0.a.val ∧
        out.c0.b.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c0.b.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c0.b.val ∧
        out.c1.a.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c1.a.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c1.a.val ∧
        out.c1.b.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c1.b.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c1.b.val := by
  intro n
  induction n with
  | zero => intro sum row _ hcs; exact ⟨sum, rfl, hcs, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro sum row hrow hcs
    have h1024 : (1024#usize).val = 1024 := rfl
    have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
    have hget_a : Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_ab : active.val[row.val]! = active.val[row.val]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hget_v : Slice.index_usize values row = ok (values.val[row.val]'(by omega)) := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_vb : values.val[row.val]! = values.val[row.val]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hrow1 := usize_add_one_lt platform row (by omega)
    have hne_iff : (row != dep) = decide (row.val ≠ dep.val) := by
      by_cases h : row.val = dep.val
      · have heq : row = dep := UScalar.eq_of_val_eq h
        simp [heq, h]
      · have hne : row ≠ dep := fun heq => h (congrArg UScalar.val heq)
        simp [hne, h]
    cases ha : active.val[row.val]'(by omega)
    · by_cases hrd : row.val ≠ dep.val
      · have hne_t : (row != dep) = true := by rw [hne_iff]; simp [hrd]
        have hcv : CanonQM31 (values.val[row.val]'(by omega)) := hcanon _ (List.getElem_mem _)
        obtain ⟨sum1, hadd, v0a, v0b, v1a, v1b, hcs1⟩ :=
          qm31_add_canon sum (values.val[row.val]'(by omega)) hcs hcv
        obtain ⟨out, hout, hco, r0a, r0b, r1a, r1b⟩ :=
          ih sum1 (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs1
        refine ⟨out, ?_, hco, ?_, ?_, ?_, ?_⟩
        · unfold Material.inactiveSum; rw [hget_a]; simp only [bind_ok, hget_v, ha,
            Bool.false_eq_true, ↓reduceIte, hne_t, hadd]; exact hout
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v0a, ← hrow1, ← r0a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v0b, ← hrow1, ← r0b]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v1a, ← hrow1, ← r1a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v1b, ← hrow1, ← r1b]
      · have hne_f : (row != dep) = false := by rw [hne_iff]; simp [hrd]
        obtain ⟨out, hout, hco, r0a, r0b, r1a, r1b⟩ :=
          ih sum (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs
        refine ⟨out, ?_, hco, ?_, ?_, ?_, ?_⟩
        · unfold Material.inactiveSum; rw [hget_a]; simp only [bind_ok, hget_v, ha,
            Bool.false_eq_true, ↓reduceIte, hne_f]; exact hout
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0b]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1b]
    · obtain ⟨out, hout, hco, r0a, r0b, r1a, r1b⟩ :=
        ih sum (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs
      refine ⟨out, ?_, hco, ?_, ?_, ?_, ?_⟩
      · unfold Material.inactiveSum; rw [hget_a]; simp only [bind_ok, hget_v, ha, ↓reduceIte]
        exact hout
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0a]
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0b]
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1a]
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1b]

/-- Discharges #3b (`balanceZeroFactorD` failure) and #9 (`dBalanceFailed`): for
`masks = COPY_ACTIVE_ROW_MASKS`, `balanceZeroFactorD` ALWAYS succeeds on a length-1024 canonical
`sampled : Vec QM31`, preserves length `1024` and canonicality, and satisfies
`prover.inactive_sum_k (Vec.deref d_vec) masks = ok QM31.ZERO`. -/
theorem balanceZeroFactorD_ok_and_zero (platform : I1.PlatformWord64)
    (sampled : alloc.vec.Vec aspis_core.field.QM31)
    (hlen : sampled.val.length = 1024)
    (hcanon : ∀ q ∈ sampled.val, CanonQM31 q)
    (htake : ∀ v : alloc.vec.Vec aspis_core.field.QM31,
      ∃ empty, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) v =
        ok (v, empty)) :
    ∃ d_vec : alloc.vec.Vec aspis_core.field.QM31,
      balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled = ok (.Ok d_vec) ∧
      d_vec.val.length = 1024 ∧
      (∀ q ∈ d_vec.val, CanonQM31 q) ∧
      prover.inactive_sum_k (alloc.vec.Vec.deref d_vec)
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
  let masks := aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0u : (0#usize).val = 0 := rfl
  obtain ⟨active, hexp, hmatch0⟩ := expandActive_spec platform masks 1024
    (Array.repeat 1024#usize false) 0#usize 0#u32 (by simp) (by simp)
  have hmatch : ∀ r < 1024, active.val[r]! = Nat.testBit (masks.val[r / 16]!).val (r % 16) := by
    intro r hr; simpa [h0u] using hmatch0 r hr
  have hbit0 : Nat.testBit (masks.val[0]!).val 0 = false := by
    unfold masks aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS; decide
  have hinact0 : active.val[0]! = false := by
    rw [hmatch 0 (by omega)]; exact hbit0
  have hfirst := firstInactive_eq_zero platform active hinact0
  have hne1024 : (0#usize : Usize) ≠ 1024#usize := by
    intro h; have := congrArg UScalar.val h; rw [h1024, h0u] at this; omega
  have hderef_len : (alloc.vec.Vec.deref sampled).val.length = 1024 := by
    simpa [alloc.vec.Vec.deref] using hlen
  have hderef_canon : ∀ q ∈ (alloc.vec.Vec.deref sampled).val, CanonQM31 q := by
    simpa [alloc.vec.Vec.deref] using hcanon
  obtain ⟨sum, hsum, hcs, s0a, s0b, s1a, s1b⟩ :=
    inactiveSum_qm31_val platform (alloc.vec.Vec.deref sampled) hderef_len hderef_canon
      active 0#usize 1024 aspis_core.field.QM31.ZERO 0#usize (by simp) qm31_zero_canon
  obtain ⟨repl, hrepl, r0a, r0b, r1a, r1b, hcr⟩ := qm31_sub_zero_canon sum hcs
  have h0_lt : (0#usize).val < sampled.val.length := by rw [h0u, hlen]; omega
  obtain ⟨⟨old, sback⟩, hsimut, hsback_spec⟩ := I2.spec_to_ok29
    (Slice.index_mut_usize_spec sampled.slice 0#usize h0_lt)
  let wb : aspis_core.field.QM31 → alloc.vec.Vec aspis_core.field.QM31 := fun x => { slice := sback x }
  have himut_eq : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
      sampled 0#usize = ok (old, wb) := by
    simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.index_mut, Functor.map, bind_tc_eq]
    rw [hsimut]
    simp [bind_ok, pure, wb]
  let updated := wb repl
  have hupd_val : updated.val = sampled.val.set 0 repl := by
    change (sback repl).val = sampled.val.set 0 repl
    simp [hsback_spec.2, h0u]
    rfl
  obtain ⟨empty, htake_eq⟩ := htake updated
  have hupd_len : updated.val.length = 1024 := by rw [hupd_val, List.length_set, hlen]
  have hupd_canon : ∀ q ∈ updated.val, CanonQM31 q := by
    intro q hq
    rw [hupd_val] at hq
    rcases mem_of_mem_set hq with hmem | rfl
    · exact hcanon q hmem
    · exact hcr
  obtain ⟨res, hloop, _, res0a, res0b, res1a, res1b⟩ :=
    inactive_sum_k_loop_val platform (alloc.vec.Vec.deref updated)
      (by simpa [alloc.vec.Vec.deref] using hupd_len)
      (by simpa [alloc.vec.Vec.deref] using hupd_canon)
      masks 1024 aspis_core.field.QM31.ZERO 0#usize 0#u32 (by simp) (by simp) qm31_zero_canon
  have hpred_eq : ∀ (f : aspis_core.field.QM31 → Nat) n r, r + n = 1024 →
      natSumFrom f updated.val (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n r 0 =
      natSumFrom f updated.val (fun i => !active.val[i]!) n r 0 := fun f n r hr =>
    natSumFrom_congr_pred _ _ _ _ n r 0 (fun i _ hhi => by rw [← hmatch i (by omega)])
  have hcomp_zero : ∀ (f : aspis_core.field.QM31 → Nat) (sv : Nat),
      sv = natSumFrom f sampled.val (fun i => !active.val[i]! && decide (i ≠ 0)) 1024 0 0 →
      (f repl + sv) % pM31 = 0 →
      natSumFrom f updated.val (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) 1024 0 0 = 0 := by
    intro f sv hsv hzr
    rw [hpred_eq f 1024 0 (by omega), hupd_val,
      natSumFrom_set_dep f sampled.val (fun i => active.val[i]!) 0 repl (by omega) hinact0 1024 0]
    simp only [le_refl, Nat.zero_add, Nat.zero_lt_succ, and_self, ↓reduceIte, ← hsv]
    exact hzr
  have hz0a : aspis_core.field.QM31.ZERO.c0.a.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  have hz0b : aspis_core.field.QM31.ZERO.c0.b.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  have hz1a : aspis_core.field.QM31.ZERO.c1.a.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  have hz1b : aspis_core.field.QM31.ZERO.c1.b.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  have hdv : (alloc.vec.Vec.deref sampled).val = sampled.val := by simp [alloc.vec.Vec.deref]
  have hdu : (alloc.vec.Vec.deref updated).val = updated.val := by simp [alloc.vec.Vec.deref]
  rw [h0u, hz0a, hdv] at s0a; rw [h0u, hz0a, hdu] at res0a
  rw [h0u, hz0b, hdv] at s0b; rw [h0u, hz0b, hdu] at res0b
  rw [h0u, hz1a, hdv] at s1a; rw [h0u, hz1a, hdu] at res1a
  rw [h0u, hz1b, hdv] at s1b; rw [h0u, hz1b, hdu] at res1b
  have hres_eq : res = aspis_core.field.QM31.ZERO := qm31_eq_zero_of_vals res
    (by rw [res0a]; exact hcomp_zero _ sum.c0.a.val s0a r0a)
    (by rw [res0b]; exact hcomp_zero _ sum.c0.b.val s0b r0b)
    (by rw [res1a]; exact hcomp_zero _ sum.c1.a.val s1a r1a)
    (by rw [res1b]; exact hcomp_zero _ sum.c1.b.val s1b r1b)
  refine ⟨updated, ?_, hupd_len, hupd_canon, ?_⟩
  · unfold balanceZeroFactorD
    rw [hexp]; simp only [bind_ok]
    rw [hfirst]; simp only [bind_ok, if_neg hne1024]
    rw [hsum]; simp only [bind_ok]
    rw [hrepl]; simp only [bind_ok]
    rw [himut_eq]; simp only [bind_ok]
    change Aeneas.Std.bind (core.mem.take
        (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) updated)
      (fun (result, _) => ok (core.result.Result.Ok result)) = ok (.Ok updated)
    rw [htake_eq]; simp only [bind_ok]
  · unfold prover.inactive_sum_k
    rw [hloop, hres_eq]

#print axioms expandActive_spec
#print axioms balanceZeroFactorD_ok_and_zero

end PTOP.R2L.Glue
