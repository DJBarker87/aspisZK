import Pin3ConTerminalTotal
import Pin3RedoCompose

/-!
# Full Discharge of `ComposeSpecAt` for `build_with_helper_mode.closure_3`

Proves:
1. `host_extra_total`: unconditional totality of `host_semantic.extra`.
2. `host_compose_total`: totality of `build_with_helper_mode.closure_3.call_mut`
   for every `(claims, point)` whenever `ValidPublic self` holds (plus the
   four standard Aeneas stdlib totality rows).
3. `host_compose_spec_at_discharged`: full discharge of `Pin3Redo.ComposeSpecAt`
   for `closure_3` (standard `I3.StdArrayMapPointwise19` variant) with NO
   `htotal` hypothesis.
4. `host_compose_spec_at_discharged_r35`: full discharge of `Pin3Redo.ComposeSpecAt`
   for `closure_3` (R35 `I3.MapRows35S7` variant) with NO `htotal` hypothesis.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open ProverAspis

namespace Pin3Con

private theorem usize_two_pow_ge_c : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by omega) System.Platform.le_numBits

private theorem usize_sub_val_c (a b : Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  have hlt : a.val < 2 ^ System.Platform.numBits := a.bv.isLt
  change (a.bv - b.bv).toNat = a.val - b.val
  rw [BitVec.toNat_sub_of_le (by exact h)]
  rfl

private theorem usize_add_val_c (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hp := usize_two_pow_ge_c
  change (a.bv + b.bv).toNat = a.val + b.val
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change a.val + b.val < 2 ^ System.Platform.numBits; omega)]
  rfl

private theorem usize_mul_val_c (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  have hp := usize_two_pow_ge_c
  change (a.bv * b.bv).toNat = a.val * b.val
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by change a.val * b.val < 2 ^ System.Platform.numBits; omega)]
  rfl

theorem host_extra_side_loop_total
    (x : aspis_core.field.QM31)
    (side : Slice aspis_core.field.QM31)
    (k_nat : Nat) (v : aspis_core.field.QM31) (k : Usize)
    (hk : k.val = k_nat) (hle : k_nat ≤ side.val.length) :
    ∃ out, host_semantic.extra_side_loop x side v k = ok out := by
  induction k_nat generalizing v k with
  | zero =>
    unfold host_semantic.extra_side_loop
    refine ⟨v, Pin3Fold.loop_done_step _ _ v ?_⟩
    dsimp only
    unfold host_semantic.extra_side_loop.body
    have hng : ¬ (k > 0#usize) := by
      change ¬ (0 < k.val)
      omega
    simp [hng]
  | succ k_nat ih =>
    unfold host_semantic.extra_side_loop
    have hgt : k > 0#usize := by
      change 0 < k.val
      omega
    set k1 : Usize := Std.Usize.wrapping_sub k 1#usize
    have hk1 : k1.val = k_nat := by
      have h : k1.val = k.val - (1#usize).val := usize_sub_val_c k 1#usize (by change 1 ≤ k.val; omega)
      have h1 : (1#usize).val = 1 := rfl
      omega
    obtain ⟨q, hq⟩ := qm31_mul_total v x
    obtain ⟨q1, hq1⟩ := slice_index_total' side k1 (by omega)
    obtain ⟨v1, hv1⟩ := qm31_add_total q q1
    obtain ⟨out, hout⟩ := ih v1 k1 hk1 (by omega)
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (v1, k1) _ ?_ hout⟩
    dsimp only
    unfold host_semantic.extra_side_loop.body
    simp [hgt, hq, hq1, hv1, lift, bind_tc_eq, bind_ok, k1]

theorem host_extra_side_total
    (coefficients : Std.Array aspis_core.field.QM31 1024#usize)
    (s : Usize) (hs : s.val < 2)
    (x : aspis_core.field.QM31) :
    ∃ out, host_semantic.extra_side coefficients s x = ok out := by
  unfold host_semantic.extra_side
  set i0 : Usize := Std.Usize.wrapping_mul s 28#usize
  have hi0 : i0.val = s.val * 28 := usize_mul_val_c s 28#usize (by change s.val * 28 < 2 ^ 32; omega)
  set i2 : Usize := Std.Usize.wrapping_add i0 28#usize
  have hi2 : i2.val = i0.val + 28 := usize_add_val_c i0 28#usize (by change i0.val + 28 < 2 ^ 32; omega)
  have hslice : ∃ side : Slice aspis_core.field.QM31,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31))
        coefficients { start := i0, «end» := i2 } = ok side := by
    unfold core.array.Array.index core.ops.index.IndexSlice
      core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index
      core.slice.index.Slice.index
    have h1 : i0.val ≤ i2.val := by omega
    have h2 : i2.val ≤ 1024 := by omega
    simp [Array.to_slice, h1, h2]
  obtain ⟨side, hside⟩ := hslice
  have hlen : (Slice.len side).val = side.val.length := by simp [Slice.len]
  obtain ⟨out, hout⟩ := host_extra_side_loop_total x side side.val.length
    aspis_core.field.QM31.ZERO (Slice.len side) hlen (le_refl _)
  exact ⟨out, by simp only [lift, bind_tc_eq, bind_ok]; rw [hside]; simp only [hout, bind_tc_eq, bind_ok]⟩

theorem host_extra_total
    (coefficients : Std.Array aspis_core.field.QM31 1024#usize)
    (a b : aspis_core.field.QM31) :
    ∃ out, host_semantic.extra coefficients a b = ok out := by
  have hloop : ∀ k : Nat, ∀ sum : aspis_core.field.QM31, ∀ s : Usize,
      s.val + k = 2 →
      ∃ out, host_semantic.extra_loop coefficients a b sum s = ok out := by
    intro k
    induction k with
    | zero =>
      intro sum s hsum
      unfold host_semantic.extra_loop
      refine ⟨sum, Pin3Fold.loop_done_step _ _ sum ?_⟩
      dsimp only
      unfold host_semantic.extra_loop.body
      have hge : ¬ (s < 2#usize) := by
        change ¬ (s.val < 2)
        omega
      simp [hge]
    | succ k ih =>
      intro sum s hsum
      unfold host_semantic.extra_loop
      have hlt : s < 2#usize := by
        change s.val < 2
        omega
      let a1 : aspis_core.field.QM31 := if s = 0#usize then a else b
      have ha1 : (if s = 0#usize then ok a else ok b) = ok a1 := by
        by_cases h : s = 0#usize <;> simp [a1, h]
      obtain ⟨q, hq⟩ := host_extra_side_total coefficients s (by omega) a1
      obtain ⟨sum1, hsum1⟩ := qm31_add_total sum q
      set s1 : Usize := Std.Usize.wrapping_add s 1#usize
      have hs1 : s1.val = s.val + 1 := usize_add_val_c s 1#usize (by change s.val + 1 < 2 ^ 32; omega)
      obtain ⟨out, hout⟩ := ih sum1 s1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (sum1, s1) _ ?_ hout⟩
      dsimp only
      unfold host_semantic.extra_loop.body
      simp [hlt, ha1, hq, hsum1, lift, bind_tc_eq, bind_ok, s1]
  exact hloop 2 aspis_core.field.QM31.ZERO 0#usize (by decide)

/-- Unconditional totality of `build_with_helper_mode.closure_3.call_mut`
    for every `(claims, point)` whenever `ValidPublic self` holds. -/
theorem host_compose_total
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hvalid : ValidPublic self)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Std.Array aspis_core.field.QM31 1024#usize)
    (claims : Std.Array (Std.Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Std.Array aspis_core.field.QM31 10#usize) :
    ∃ out,
      host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut
        digest fn commit (self, c, eta, coefficients) (claims, point) =
        ok (core.result.Result.Ok out, (self, c, eta, coefficients)) := by
  unfold host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut
  obtain ⟨val, hterm⟩ := public_terminal_qm31_total hmap hclone hco htz self hvalid claims point c
  obtain ⟨a1, ha1⟩ := from_fn_total_usize 16#usize
    (host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 digest fn commit)
    claims (fun i hi => by
      unfold host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      obtain ⟨row0, hrow0⟩ := array_index_total' claims 0#usize (by decide)
      obtain ⟨q, hq⟩ := array_index_total' row0 i (by change i.val < 16 at hi; change i.val < 29; omega)
      exact ⟨q, by simp [hrow0, hq, bind_tc_eq, bind_ok]⟩)
  obtain ⟨a2, ha2⟩ := from_fn_total_usize 10#usize
    (host_semantic.build_with_helper_mode.closure_3.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 digest fn commit)
    claims (fun i hi => by
      unfold host_semantic.build_with_helper_mode.closure_3.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        host_semantic.build_with_helper_mode.closure_3.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi' : i.val < 10 := hi
      set idx : Usize := Std.Usize.wrapping_add 16#usize i
      have hidx : idx.val = 16 + i.val := usize_add_val_c 16#usize i (by change 16 + i.val < 2 ^ 32; omega)
      obtain ⟨row0, hrow0⟩ := array_index_total' claims 0#usize (by decide)
      obtain ⟨q, hq⟩ := array_index_total' row0 idx (by change idx.val < 29; omega)
      exact ⟨q, by simp [hrow0, hq, lift, bind_tc_eq, bind_ok, idx]⟩)
  obtain ⟨a3, ha3⟩ := array_index_total' claims 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := array_index_total' a3 27#usize (by decide)
  obtain ⟨mask, hmask⟩ := state_only_selected_mask_value_total a1 a2 q1 point
  obtain ⟨q2, hq2⟩ := qm31_mul_total eta val
  obtain ⟨q3, hq3⟩ := qm31_add_total mask q2
  obtain ⟨q4, hq4⟩ := array_index_total' point 8#usize (by decide)
  obtain ⟨q5, hq5⟩ := array_index_total' point 9#usize (by decide)
  obtain ⟨q6, hq6⟩ := host_extra_total coefficients q4 q5
  obtain ⟨q7, hq7⟩ := qm31_add_total q3 q6
  exact ⟨q7, by
    simp [hterm, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      ha1, ha2, ha3, hq1, hmask, hq2, hq3, hq4, hq5, hq6, hq7, bind_tc_eq, bind_ok]
    rfl⟩

/-- Full discharge of `Pin3Redo.ComposeSpecAt` for `closure_3`
    (standard `I3.StdArrayMapPointwise19` variant) with NO `htotal` hypothesis. -/
theorem host_compose_spec_at_discharged
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Std.Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (hvalid : ValidSemanticPublic sp)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)) :
    Pin3Redo.ComposeSpecAt
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
      (self, c, eta, coefficients)
      (Pin3Redo.hostEvalCompose sp c eta coefficients) := by
  exact Pin3Redo.host_compose_spec_at digest fn commit self c eta coefficients
    platform mapRow (stdRangeCloneUsize19_of_total hclone)
    sp cpub hsp clambda cchi ctheta cmu czc ceta cd ca cw
    (fun claims point _ _ => by
      obtain ⟨out, hout⟩ := host_compose_total digest fn commit hmap hclone hco htz
        self ⟨sp, hsp, hvalid⟩ c eta coefficients claims point
      exact ⟨out, (self, c, eta, coefficients), hout⟩)

/-- Full discharge of `Pin3Redo.ComposeSpecAt` for `closure_3`
    (R35 `I3.MapRows35S7` variant) with NO `htotal` hypothesis. -/
theorem host_compose_spec_at_discharged_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Std.Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64)
    (mapRow : I3.MapRows35S7)
    (hmap : StdArrayMapTotal)
    (hclone : StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (sp : I3.DigestPublic) (cpub : I3.DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self = ok sp)
    (hvalid : ValidSemanticPublic sp)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi) (ctheta : PVQM31.CanonQM31 c.theta)
    (cmu : PVQM31.CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, PVQM31.CanonQM31 q)
    (ca : PVQM31.CanonM31 sp.asset_id) (cw : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)) :
    Pin3Redo.ComposeSpecAt
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error digest fn commit)
      (self, c, eta, coefficients)
      (Pin3Redo.hostEvalCompose sp c eta coefficients) := by
  intro claims pt cclaims cpt
  obtain ⟨out, hcall⟩ := host_compose_total digest fn commit hmap hclone hco htz
    self ⟨sp, hsp, hvalid⟩ c eta coefficients claims pt
  obtain ⟨_, cout, eout⟩ := Pin3Redo.host_compose_eval_r35 digest fn commit self c eta coefficients
    claims pt out (self, c, eta, coefficients)
    platform mapRow (stdRangeCloneUsize19_of_total hclone)
    sp cpub hsp cclaims cpt clambda cchi ctheta cmu czc ceta cd ca cw hcall
  exact ⟨out, hcall, cout, eout⟩

#print axioms Pin3Con.host_extra_total
#print axioms Pin3Con.host_compose_total
#print axioms Pin3Con.host_compose_spec_at_discharged
#print axioms Pin3Con.host_compose_spec_at_discharged_r35

end Pin3Con
