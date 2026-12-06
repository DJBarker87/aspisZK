import Derive37g
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase (M31Exact QM31Exact)
open aspis_prover.state_only_entropy
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Writing the dependent row of a canonical length-1024 table to minus the other inactive rows' sum balances it. -/
theorem set_bal_q37 (act : Act37) (l : List aspis_core.field.QM31) (dep : Nat) (hl : l.length = 1024)
    (hc : ∀ x ∈ l, CanonQM31 x) (hdep : dep < 1024) (hna : act.val[dep]? = some false)
    (q : aspis_core.field.QM31) (hq : CanonQM31 q)
    (hqs : absQM31 q = - ∑ k ∈ Finset.range 1024, eterm37 act l dep k) :
    BalQ37 act (l.set dep q) := by
  refine ⟨by simp [hl], ?_, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact hc x hx
    · rw [hx]; exact hq
  · have hpt : ∀ k ∈ Finset.range 1024,
        (if act.val[k]? = some false then absQM31 (((l.set dep q)[k]?).getD aspis_core.field.QM31.ZERO) else 0)
          = eterm37 act l dep k + (if k = dep then absQM31 q else 0) := by
      intro k _
      by_cases hk : k = dep
      · subst hk
        simp [eterm37, hna, List.getElem?_set_self (show k < l.length by omega)]
      · simp [eterm37, hk, List.getElem?_set_ne (Ne.symm hk)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range 1024)]
    simp [hdep, hqs]

/-- `count_inactive_balanced` over columns that all balance returns the number of columns. -/
theorem count_inactive_37 (platform : I1.PlatformWord64) (columns : Slice (alloc.vec.Vec aspis_core.field.M31))
    (m : Array U16 64#usize) (hall : ∀ v ∈ columns.val, BalMaskM37 m v.val) :
    prover.count_inactive_balanced columns m = ok (Slice.len columns) := by
  unfold prover.count_inactive_balanced prover.count_inactive_balanced_loop
  have hstep : ∀ x : Usize × Usize, (x.2.val ≤ columns.val.length ∧ x.1.val = x.2.val) →
      ∃ r, prover.count_inactive_balanced_loop.body columns m x.1 x.2 = ok r ∧
        match r with
        | .cont y => (y.2.val ≤ columns.val.length ∧ y.1.val = y.2.val) ∧
            columns.val.length - y.2.val < columns.val.length - x.2.val
        | .done z => z = Slice.len columns := by
    rintro ⟨cnt, idx⟩ ⟨hle, hc⟩
    dsimp only at hle hc
    unfold prover.count_inactive_balanced_loop.body
    by_cases hlt : idx < Slice.len columns
    · simp only [hlt, ite_true]
      have hlt' : idx.val < columns.val.length := by
        have := (UScalar.lt_equiv idx (Slice.len columns)).mp hlt
        rw [slice_len_val26] at this; exact this
      have hx : Slice.index_usize columns idx = ok (columns.val[idx.val]!) := by
        unfold Slice.index_usize
        have : columns.val[idx.val]? = some columns.val[idx.val] := List.getElem?_eq_getElem hlt'
        simp [Slice.getElem?_Usize_eq, this, getElem!_pos columns.val idx.val hlt']
      have hmem : columns.val[idx.val]! ∈ columns.val := by
        rw [getElem!_pos columns.val idx.val hlt']; exact List.getElem_mem _
      have hz := inactive_sum_m31_zero_37 platform m _ (alloc.vec.Vec.deref (columns.val[idx.val]!)) (by simp [alloc.vec.Vec.deref]) (hall _ hmem)
      have heq : aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq aspis_core.field.M31.ZERO aspis_core.field.M31.ZERO = ok true := by
        simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
      have hw := wrap_succ37 idx (Slice.len columns) ((UScalar.lt_equiv idx (Slice.len columns)).mp hlt)
      have hcast : (UScalar.cast_fromBool .Usize true).val = 1 := by
        simp only [UScalar.cast_fromBool, if_true]
        first
        | (simp; done)
        | scalar_tac
        | (simp [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by rcases System.Platform.numBits_eq with h|h <;> simp [h])))
      have hw2 : (Usize.wrapping_add cnt (UScalar.cast_fromBool .Usize true)).val = cnt.val + 1 := by
        rw [Usize.wrapping_add_val_eq, hcast]
        have h4 : (Slice.len columns).val < Usize.size := by scalar_tac
        rw [slice_len_val26] at h4
        rw [Nat.mod_eq_of_lt (by simp; omega)]
      refine ⟨.cont (Usize.wrapping_add cnt (UScalar.cast_fromBool .Usize true), Usize.wrapping_add idx 1#usize), ?_, ?_⟩
      · simp only [hx, hz, heq, lift, bind_ok]
      · refine ⟨⟨by rw [hw]; omega, by rw [hw2, hw, hc]⟩, by rw [hw]; omega⟩
    · simp only [hlt, ite_false]
      have hge : columns.val.length ≤ idx.val := by
        have := (UScalar.le_equiv (Slice.len columns) idx).mp (not_lt.mp hlt)
        rw [slice_len_val26] at this; exact this
      refine ⟨.done cnt, rfl, ?_⟩
      apply UScalar.eq_of_val_eq
      rw [hc, slice_len_val26]; omega
  obtain ⟨y, hy, hp⟩ := I2.loop_ok_inv30
    (fun p => prover.count_inactive_balanced_loop.body columns m p.1 p.2)
    (fun p => columns.val.length - p.2.val)
    (fun p => p.2.val ≤ columns.val.length ∧ p.1.val = p.2.val)
    (fun y => y = Slice.len columns)
    (0#usize, 0#usize) ⟨by simp, by simp⟩
    (by
      intro x hx
      obtain ⟨r, hr, hp⟩ := hstep x hx
      exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  rw [hy, hp]

/-- `derive_pool_v1_zero_factor_d` returning `Ok d`, for every seed: `d` is balanced over the rows whose mask bit is clear. -/
theorem derive_d_core_37 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) {H : Type}
    (dg : aspis_core.digest.Digest32 H) (self : ReservedStateOnlyAttemptSecrets) (hash : H)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext) (fp : U64) (m : Array U16 64#usize)
    (d : alloc.vec.Vec aspis_core.field.QM31)
    (h : ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d dg self hash ctx fp m
      = ok (core.result.Result.Ok d)) : BalMaskQ37 m d.val := by
  unfold ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d at h
  bt r hr val
  split at h
  · simp at h
  · simp only [lift, bind_ok] at h
    ba
    ba
    ba
    ba
    bn i hi
    obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
    have hiz := Result.ok_injective (hi.symm.trans hzr)
    subst hiz
    obtain ⟨⟨r1, e1, v1⟩, hr1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with u1 | err
    swap
    · exfalso
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
    cases u1
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    have e2 := Result.ok_injective hcf1
    subst e2
    dsimp only at h
    obtain ⟨hl1, hc1⟩ := sample_source_d_37 dg _ _ _ (by simp [with_capacity_val37]) _ _ hr1
    simp only [with_capacity_val37, List.length_nil, zero_add, vzr] at hl1
    bn act hact
    bn dep hdep
    have hfi := first_inactive_37 platform act dep hdep
    have hlink := active_from_masks_37 platform m act hact
    split at h
    · simp at h
    · rename_i hne
      have hdep1 : dep.val < 1024 := by
        rcases hfi with h1 | ⟨h1, _⟩
        · exfalso; apply hne; exact UScalar.eq_of_val_eq (by rw [h1, vzr])
        · exact h1
      have hna : act.val[dep.val]? = some false := by
        rcases hfi with h1 | ⟨_, h2⟩
        · omega
        · exact h2
      bn sum hsum
      bn q hq
      obtain ⟨⟨x, back⟩, hb, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨⟨v3, v4⟩, hv3, h⟩ := I1.bind_returns _ _ _ h
      have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj e
      have hdv : (alloc.vec.Vec.deref v1).val = v1.val := by simp [alloc.vec.Vec.deref]
      obtain ⟨z, hz, hzc, hzd⟩ := esum_37 platform (alloc.vec.Vec.deref v1) act dep (by rw [hdv]; exact hl1)
        (by rw [hdv]; exact hc1)
      have hzz : sum = z := Result.ok_injective (hsum.symm.trans hz)
      subst hzz
      obtain ⟨hbk, hbd⟩ := I2.vec_index_mut24 v1 dep x back (by rw [← alloc.vec.Vec.index_mut_slice_index]; exact hb)
      have hv3' := takeRow _ _ _ hv3
      obtain ⟨q', hq', hqc, hqd⟩ := qm31_sub_refines aspis_core.field.QM31.ZERO sum qm31_zero_canon hzc
      have hqq : q = q' := Result.ok_injective (hq.symm.trans hq')
      subst hqq
      rw [hdv] at hzd
      have hbal := set_bal_q37 act v1.val dep.val hl1 hc1 hdep1 hna q hqc
        (by rw [hqd, absQM31_zero, hzd]; ring)
      have hdd : d.val = v1.val.set dep.val q := by
        rw [← e1, hv3', hbk]
        simp [alloc.vec.Vec.set_val_eq]
      rw [hdd]
      exact bal_mask_q37 act m _ hlink hbal

#print axioms set_bal_q37
#print axioms count_inactive_37
end I3
