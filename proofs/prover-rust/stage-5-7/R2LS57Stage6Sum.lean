import PlatformWord
import R2LS57Stage6Cols
import CompilerRowCopyHelper22
import I3InitialClaim

/-!
# Stage 6 Helper Canonicality, Slice-to-Array, Helper Sum & Mask Sum Canon (`R2LS57Stage6Sum`)

Proves:
1. `helper_len_and_canon_of_build`
2. `try_from_slice_1024_ok`
3. `semantic_sum_zero_of_helper_sum`
4. `mask_sum2_canon`
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Aeneas.Std.WP Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_forest_semantic_oracle
open PVSim PVSim.Causal PVSim.Semantic
open PTOP.R2L PTOP.R2L.Glue

/-! ## 2. Copy Helper Length & Canonicality, and `TryFromSharedArraySlice` -/

/-- Any `Ok hv` returned by `build_pool_v1_pair_forest_copy_helper_v1` for a compiled payment
and canonical `(lam, chi)` has length `1024` and coordinate-wise canonical `QM31` entries. -/
theorem helper_len_and_canon_of_build (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (lam chi : aspis_core.field.QM31)
    (hlam : PVQM31.CanonQM31 lam) (hchi : PVQM31.CanonQM31 chi)
    (hv : alloc.vec.Vec aspis_core.field.QM31)
    (hbuild : build_pool_v1_pair_forest_copy_helper_v1 compiled.trace
      compiled.public_statement.live_snapshot.next_pair_index lam chi = ok (.Ok hv)) :
    hv.val.length = 1024 ∧ ∀ r, r < 1024 → PVQM31.CanonQM31 hv.val[r]! := by
  have hcan : I1.CanonicalCompilation compiled := by
    cases payment with
    | PrivateTransfer p =>
      obtain ⟨w, ctx, s, hc⟩ := hcomp
      exact (I1.i1_target platform).1 p w ctx s compiled hc
    | Withdrawal p =>
      obtain ⟨w, ctx, s, hc⟩ := hcomp
      exact (I1.i1_target platform).2 p w ctx s compiled hc
  obtain ⟨rows, hrows, hhelper⟩ := I3.copy_helper_v1_unfold compiled.trace
    compiled.public_statement.live_snapshot.next_pair_index lam chi hv hbuild
  obtain ⟨_, _, _, hlen_rows, hcan_rows, _⟩ := I3.copy_rows_v1_sums platform 0
    compiled.trace compiled.public_statement.live_snapshot.next_pair_index lam rows hrows
  obtain ⟨_, _, _, hvals_rows, _⟩ := I3.copy_rows_vals25 platform 0
    compiled.trace compiled.public_statement.live_snapshot.next_pair_index lam
    hcan.1 hcan.2.1 hlam rows hrows
  have hlen_d : (alloc.vec.Vec.deref rows).val.length = 1024 := by
    simpa [alloc.vec.Vec.deref] using hlen_rows
  have hok := I3.build_copy_logup_helper_rows (alloc.vec.Vec.deref rows) chi 1024 (by omega)
    hlen_d hv hhelper
  refine ⟨hok.1, fun r hr => ?_⟩
  let u : Usize := ⟨BitVec.ofNat _ r⟩
  have hu : u.val = r := by
    show (BitVec.ofNat _ r).toNat = r
    rw [BitVec.toNat_ofNat]
    exact PlatformWord.mod_two_pow_usize_numBits_of_lt_2_32 (by omega)
  obtain ⟨out, hrow_ok, hout_eq⟩ := hok.2 u (by rw [hu]; exact hr)
  rw [hu] at hrow_ok hout_eq
  have hrmem : (alloc.vec.Vec.deref rows).val[r]! ∈ rows.val := by
    have hlt : r < rows.val.length := by omega
    have hd : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
    rw [hd, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hrvc := hvals_rows _ hrmem
  have hrw := hcan_rows _ hrmem
  obtain ⟨hcout, _⟩ := I3.copy_logup_helper_row_readback _ u chi out
    hrvc.1 hrvc.2 hrw.1 hrw.2 hchi hrow_ok
  rw [hout_eq]
  exact hcout

/-- Totality of `core.array.TryFromSharedArraySlice.try_from 1024#usize` on any 1024-element slice. -/
theorem try_from_slice_1024_ok (_platform : I1.PlatformWord64)
    (s : Slice aspis_core.field.QM31) (hlen : s.val.length = 1024) :
    ∃ a : Array aspis_core.field.QM31 1024#usize,
      core.array.TryFromSharedArraySlice.try_from 1024#usize s = ok (.Ok a) ∧
      a.val = s.val := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlen_eq : s.len = 1024#usize := by
    apply UScalar.eq_of_val_eq
    rw [h1024]
    simpa [Slice.len] using hlen
  unfold core.array.TryFromSharedArraySlice.try_from
  simp only [hlen_eq, ↓reduceDIte]
  exact ⟨Array.from s.val (by rw [hlen, h1024]), rfl, Array.from_val s.val _⟩

/-! ## 3. `Semantic.sum` Zero from `state_only_copy_helper_sum`, and `mask_sum2` Canonicality -/

private theorem m31_add_canon_and_val (x y z : aspis_core.field.M31)
    (hx : x.val < 2147483647) (hy : y.val < 2147483647)
    (hadd : aspis_core.field.M31.add x y = ok z) :
    z.val < 2147483647 ∧ z.val = (x.val + y.val) % 2147483647 := by
  obtain ⟨z', hz', hcz, hez⟩ := PVQM31.m31_add_refines x y hx hy
  have heq : z' = z := Result.ok_injective (hz'.symm.trans hadd)
  subst heq
  refine ⟨hcz, ?_⟩
  have hval : (PVQM31.absM31 z').val = (PVQM31.absM31 x + PVQM31.absM31 y).val :=
    congrArg ZMod.val hez
  have hzmod : ∀ a : aspis_core.field.M31, a.val < 2147483647 → (PVQM31.absM31 a).val = a.val := by
    intro a ha
    change (a.val : ZMod 2147483647).val = a.val
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt ha
  rw [hzmod z' hcz, ZMod.val_add, hzmod x hx, hzmod y hy] at hval
  exact hval

private theorem cm31_add_canon_and_val (x y z : aspis_core.field.CM31)
    (hx : x.a.val < 2147483647 ∧ x.b.val < 2147483647)
    (hy : y.a.val < 2147483647 ∧ y.b.val < 2147483647)
    (hadd : aspis_core.field.CM31.add x y = ok z) :
    (z.a.val < 2147483647 ∧ z.b.val < 2147483647) ∧
    z.a.val = (x.a.val + y.a.val) % 2147483647 ∧
    z.b.val = (x.b.val + y.b.val) % 2147483647 := by
  unfold aspis_core.field.CM31.add at hadd
  obtain ⟨za, hza, hadd⟩ := I1.bind_returns _ _ _ hadd
  obtain ⟨zb, hzb, hadd⟩ := I1.bind_returns _ _ _ hadd
  have hz_eq : z = { a := za, b := zb } := (Result.ok_injective hadd).symm
  subst hz_eq
  obtain ⟨ca, va⟩ := m31_add_canon_and_val x.a y.a za hx.1 hy.1 hza
  obtain ⟨cb, vb⟩ := m31_add_canon_and_val x.b y.b zb hx.2 hy.2 hzb
  exact ⟨⟨ca, cb⟩, va, vb⟩

private theorem qm31_add_canon_and_toQ4 (x y z : aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (hy : PVQM31.CanonQM31 y)
    (hadd : aspis_core.field.QM31.add x y = ok z) :
    PVQM31.CanonQM31 z ∧ qm31ToQ4 z = Semantic.add (qm31ToQ4 x) (qm31ToQ4 y) := by
  unfold aspis_core.field.QM31.add at hadd
  obtain ⟨c0', hc0', hadd⟩ := I1.bind_returns _ _ _ hadd
  obtain ⟨c1', hc1', hadd⟩ := I1.bind_returns _ _ _ hadd
  have hz_eq : z = { c0 := c0', c1 := c1' } := (Result.ok_injective hadd).symm
  subst hz_eq
  obtain ⟨cc0, va0, vb0⟩ := cm31_add_canon_and_val x.c0 y.c0 c0' hx.1 hy.1 hc0'
  obtain ⟨cc1, va1, vb1⟩ := cm31_add_canon_and_val x.c1 y.c1 c1' hx.2 hy.2 hc1'
  refine ⟨⟨cc0, cc1⟩, ?_⟩
  funext i
  fin_cases i <;> apply Fin.ext
  · simpa [qm31ToQ4, Semantic.add, f4, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1,
      Nat.mod_eq_of_lt cc0.1] using va0
  · simpa [qm31ToQ4, Semantic.add, f4, Nat.mod_eq_of_lt hx.1.2, Nat.mod_eq_of_lt hy.1.2,
      Nat.mod_eq_of_lt cc0.2] using vb0
  · simpa [qm31ToQ4, Semantic.add, f4, Nat.mod_eq_of_lt hx.2.1, Nat.mod_eq_of_lt hy.2.1,
      Nat.mod_eq_of_lt cc1.1] using va1
  · simpa [qm31ToQ4, Semantic.add, f4, Nat.mod_eq_of_lt hx.2.2, Nat.mod_eq_of_lt hy.2.2,
      Nat.mod_eq_of_lt cc1.2] using vb1

/-- If `state_only_copy_helper_sum (Array.to_slice h1) = ok (some QM31.ZERO)` and `h1` is
coordinate-wise canonical, then `Semantic.sum (qm31ListToQ4 h1.val) = Semantic.zero`. -/
theorem semantic_sum_zero_of_helper_sum (platform : I1.PlatformWord64)
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (h1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!)
    (hsum : aspis_statement.state_only_semantic.state_only_copy_helper_sum
      (Array.to_slice h1) = ok (some aspis_core.field.QM31.ZERO)) :
    Semantic.sum (qm31ListToQ4 h1.val) = Semantic.zero := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlen : h1.val.length = 1024 := by simpa [h1024] using h1.property
  obtain ⟨z, hz, hvz⟩ := I3.trace_rows34 platform
  have hlen_eq : Slice.len (Array.to_slice h1) = z := by
    apply UScalar.eq_of_val_eq
    rw [hvz]
    simpa [Slice.len, Array.val_to_slice] using hlen
  unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum at hsum
  simp only [hz, hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok] at hsum
  obtain ⟨s_out, hloop, hsome⟩ := I1.bind_returns _ _ _ hsum
  have hs_zero : s_out = aspis_core.field.QM31.ZERO := Option.some.inj (Result.ok_injective hsome)
  subst hs_zero
  have hinv : ∀ (k : Nat) (row : Usize) (acc : aspis_core.field.QM31),
      row.val + k = 1024 →
      PVQM31.CanonQM31 acc →
      qm31ToQ4 acc = ((qm31ListToQ4 h1.val).take row.val).foldl Semantic.add Semantic.zero →
      aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop
        z (Array.to_slice h1) acc row = ok aspis_core.field.QM31.ZERO →
      Semantic.sum (qm31ListToQ4 h1.val) = Semantic.zero := by
    intro k
    induction k with
    | zero =>
      intro row acc hrow _ hacc hlp
      have hge : ¬ (row < z) := by
        change ¬ (row.val < z.val); omega
      unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop at hlp
      conv_lhs at hlp => unfold loop
      unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body at hlp
      simp only [hge, ↓reduceIte, bind_tc_eq, bind_ok] at hlp
      have hacc0 : acc = aspis_core.field.QM31.ZERO := Result.ok_injective hlp
      subst hacc0
      have htake : (qm31ListToQ4 h1.val).take row.val = qm31ListToQ4 h1.val := by
        apply List.take_of_length_le
        simp [qm31ListToQ4, hlen]; omega
      rw [htake] at hacc
      exact hacc.symm.trans qm31ToQ4_zero
    | succ k ih =>
      intro row acc hrow hcacc hacc hlp
      have hlt : row < z := by
        change row.val < z.val; omega
      have hidx : Slice.index_usize (Array.to_slice h1) row = ok h1.val[row.val]! := by
        simp [Slice.index_usize, Array.val_to_slice,
          List.getElem?_eq_getElem (by omega : row.val < h1.val.length),
          List.getElem!_eq_getElem?_getD]
      have hstep_ok : ∃ acc1, aspis_core.field.QM31.add acc h1.val[row.val]! = ok acc1 :=
        qm31_add_total_any acc h1.val[row.val]!
      obtain ⟨acc1, hadd⟩ := hstep_ok
      have hbody : aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body
          z (Array.to_slice h1) acc row = ok (.cont (acc1, Usize.wrapping_add row 1#usize)) := by
        unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body
        simp only [hlt, ↓reduceIte, hidx, hadd, lift, bind_tc_eq, bind_ok]
      have hlp1 : aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop
          z (Array.to_slice h1) acc1 (Usize.wrapping_add row 1#usize) = ok aspis_core.field.QM31.ZERO := by
        unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop at hlp ⊢
        conv_lhs at hlp => unfold loop
        dsimp only at hlp
        rw [hbody] at hlp
        simpa only [bind_tc_eq, bind_ok] using hlp
      obtain ⟨hc1, hto1⟩ := qm31_add_canon_and_toQ4 acc h1.val[row.val]! acc1
        hcacc (h1_canon row.val (by omega)) hadd
      have hstep : (Usize.wrapping_add row 1#usize).val = row.val + 1 :=
        PlatformWord.usize_wrapping_add_one row (by omega)
      have htake_succ : (qm31ListToQ4 h1.val).take (row.val + 1) =
          (qm31ListToQ4 h1.val).take row.val ++ [qm31ToQ4 h1.val[row.val]!] := by
        rw [List.take_succ, List.getElem?_eq_getElem (by simp [qm31ListToQ4, hlen]; omega)]
        simp only [Option.toList_some, qm31ListToQ4, List.getElem_map]
        congr 2
        simp only [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : row.val < h1.val.length), Option.getD_some]
      apply ih (Usize.wrapping_add row 1#usize) acc1 (by omega) hc1 _ hlp1
      rw [hstep, htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hacc]
      exact hto1
  have h0v : (0#usize).val = 0 := rfl
  have hcz : PVQM31.CanonQM31 aspis_core.field.QM31.ZERO := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [PVQM31.CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
        aspis_core.field.M31.ZERO]
  exact hinv 1024 0#usize aspis_core.field.QM31.ZERO (by omega) hcz
    (by simp [h0v, qm31ToQ4_zero]) hloop

/-- Canonicality of `mask_sum2` (initial sumcheck claim) directly from `I3.initial_claim_arithmetic`. -/
theorem mask_sum2_canon (platform : I1.PlatformWord64)
    (cols : I3.QColumns) (hcols : I3.ColumnShape cols)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (hdc_canon : ∀ y ∈ dc.val, PVQM31.CanonQM31 y)
    (total q0 q1 s1 q2 q3 mask_sum2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum cols = ok total)
    (hf0 : host_semantic.side_fold dc 0#usize = ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1)
    (ha0 : aspis_core.field.QM31.add total q1 = ok s1)
    (hf1 : host_semantic.side_fold dc 1#usize = ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3 = ok mask_sum2) :
    PVQM31.CanonQM31 mask_sum2 :=
  (I3.initial_claim_arithmetic platform cols hcols dc hdc_canon
    total q0 q1 q2 q3 s1 mask_sum2 htotal hf0 hm0 ha0 hf1 hm1 ha1).1

#print axioms helper_len_and_canon_of_build
#print axioms try_from_slice_1024_ok
#print axioms semantic_sum_zero_of_helper_sum
#print axioms mask_sum2_canon

end PTOP.R2L.S57
end
