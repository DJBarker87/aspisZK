import compose6.Codecs
import compose5.Withdrawal

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std
open V2.Compose.Codec
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Refine V2.Refine.Fwd8 V2.Refine.Rev V2.Refine.Iff V2.Refine.Iff.Fixture

private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases hx : x with
  | ret a => exact ⟨a, rfl, by simpa [hx] using h⟩
  | vis e k => rw [hx] at h; simp [Bind.bind, bind_vis] at h
  | div => rw [hx] at h; simp [Bind.bind, bind_div] at h

private theorem map_err_err_eq {α ε₁ ε₂ F : Type}
    {inst : core.ops.function.FnOnce F ε₁ ε₂} {cl : F} {e : ε₁}
    {r1 : core.result.Result α ε₂}
    (h : core.result.Result.map_err inst (.Err e) cl = .ok r1) :
    ∃ m, r1 = .Err m := by
  unfold core.result.Result.map_err at h
  obtain ⟨m, _, hr⟩ := bind_eq_ok h
  exact ⟨m, (Result.ok_injective hr).symm⟩

private theorem byte_inj {x y : U8} (h : V2.Refine.byte x = V2.Refine.byte y) : x = y := by
  apply UScalar.val_eq_imp
  have hv := congrArg UInt8.toNat h
  unfold V2.Refine.byte at hv
  have hx : x.val < 256 := x.hBounds
  have hy : y.val < 256 := y.hBounds
  simpa [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hv

private theorem bytes_inj {xs ys : List U8} (h : V2.Refine.bytes xs = V2.Refine.bytes ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [V2.Refine.bytes] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [V2.Refine.bytes] at h
    | cons y ys =>
      simp only [V2.Refine.bytes, List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (byte_inj h.1) (ih h.2)

private theorem partialEqArray_u8_ne_false_iff (a b : B32) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false ↔ a = b := by
  unfold core.array.equality.PartialEqArray.ne
  rw [partialEqArray_u8_eq]
  change (Result.ok (decide (a.val = b.val)) >>= fun b1 => Result.ok (!b1)) = .ok false ↔ a = b
  rw [bind_tc_ok]
  constructor
  · intro h
    have hb := Result.ok_injective h
    have ht : decide (a.val = b.val) = true := by
      cases hdec : decide (a.val = b.val)
      · rw [hdec] at hb; simp at hb
      · rfl
    exact (Array.eq_iff a b).mpr (of_decide_eq_true ht)
  · rintro rfl
    simp

private theorem vec_index_mut_range_eq {v : alloc.vec.Vec U8} {lo hi : Usize}
    {dst : Slice U8} {back : Slice U8 → alloc.vec.Vec U8}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v
      { start := lo, «end» := hi } = .ok (dst, back)) :
    lo.val ≤ hi.val ∧ hi.val ≤ v.val.length ∧
    dst.val = (v.val.drop lo.val).take (hi.val - lo.val) ∧
    ∀ s : Slice U8, s.val.length = hi.val - lo.val →
      (back s).val = v.val.take lo.val ++ s.val ++ v.val.drop hi.val := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨o, b⟩, hidx, hpure⟩ := bind_eq_ok h
  simp only [pure] at hpure
  have hinj := Prod.mk.inj (Result.ok_injective hpure)
  rcases hinj with ⟨rfl, rfl⟩
  dsimp only [core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hidx
  split at hidx
  · rename_i hcond
    have hpair := Prod.mk.inj (Result.ok_injective hidx)
    rcases hpair with ⟨rfl, rfl⟩
    have hlo : lo.val ≤ hi.val := hcond.1
    have hhi : hi.val ≤ v.val.length := hcond.2
    refine ⟨hlo, hhi, ?_, ?_⟩
    · simp only [Slice.from, List.slice, Slice.val, alloc.vec.Vec.val,
        Data.ListN.ListN.from_to_inverse]
    · intro s hs
      have hlen : s.val.length = hi.val - lo.val := hs
      simp only [Slice.from, Slice.val, alloc.vec.Vec.val,
        Data.ListN.ListN.from_to_inverse, List.setSlice!]
      have hmin : min s.list.toList.length (v.slice.list.toList.length - lo.val) = hi.val - lo.val := by
        have hv : v.slice.list.toList.length = v.val.length := rfl
        have hs' : s.list.toList.length = s.val.length := rfl
        omega
      have htakeS : List.take (hi.val - lo.val) s.list.toList = s.list.toList :=
        List.take_of_length_le (by change s.val.length ≤ hi.val - lo.val; omega)
      rw [hmin, show lo.val + (hi.val - lo.val) = hi.val by omega, htakeS]
  · exact False.elim (fail_not_ok hidx)

private theorem copy_from_slice_ok {dst src out : Slice U8}
    (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok out) :
    dst.val.length = src.val.length ∧ out = src := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · rename_i hlen
    have hv := congrArg UScalar.val hlen
    simp only [Slice.len_val, Slice.length] at hv
    exact ⟨hv, (Result.ok_injective h).symm⟩
  · exact False.elim (fail_not_ok h)

private theorem encode_result_afterstate_eq
    {r : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {live_seq : U64} {payArr : Array U8 316#usize}
    {after : Slice U8} {retVec : alloc.vec.Vec U8}
    (henc : AspisV2.r1_pool_adapter_w24.encode_result_w24 r live_seq payArr after = .ok (.Ok retVec))
    (hderef : alloc.vec.Vec.deref retVec = response.to_slice) :
    after = candidate.to_slice := by
  have htot : AspisV2.aspis_statement.pool_v1.f5w24_types.TERMINAL_RESULT_24_BYTES = .ok 888#usize := by
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.TERMINAL_RESULT_24_BYTES
    rw [usize_add_eq_ok 8#usize 32#usize 40#usize rfl, bind_ok, tree, bind_ok]
    exact usize_add_eq_ok _ _ _ rfl
  have h888 : Usize.wrapping_add 40#usize 848#usize = 888#usize := by
    apply UScalar.val_eq_imp
    exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)
  obtain ⟨v0, hv0, hv0len⟩ := blank 888#usize
  unfold AspisV2.r1_pool_adapter_w24.encode_result_w24 at henc
  obtain ⟨d, _, henc⟩ := bind_eq_ok henc
  obtain ⟨bh, _, henc⟩ := bind_eq_ok henc
  simp only [htot, hv0, bind_ok, bind_tc_ok] at henc
  obtain ⟨⟨s0, b0⟩, hm0, henc⟩ := bind_eq_ok henc
  simp only [lift, bind_ok, bind_tc_ok] at henc
  obtain ⟨s2, hc0, henc⟩ := bind_eq_ok henc
  obtain ⟨_, _, _, hb0⟩ := vec_index_mut_range_eq hm0
  obtain ⟨_, rfl⟩ := copy_from_slice_ok hc0
  have hv0v : (0#usize).val = 0 := rfl
  have hv8v : (8#usize).val = 8 := rfl
  have hv40v : (40#usize).val = 40 := rfl
  have hv888v : (888#usize).val = 888 := rfl
  have hv1len : (b0 AspisV2.aspis_statement.pool_v1.f5w24_types.MAGIC_RESULT_24.to_slice).val.length = 888 := by
    rw [hb0 _ (by rw [Array.val_to_slice, Array.property]; rfl)]
    simp only [List.length_append, List.length_take, List.length_drop, hv0len,
      Array.val_to_slice, Array.property, hv0v, hv8v]
    omega
  obtain ⟨⟨s3, b1⟩, hm1, henc⟩ := bind_eq_ok henc
  obtain ⟨s5, hc1, henc⟩ := bind_eq_ok henc
  obtain ⟨_, _, _, hb1⟩ := vec_index_mut_range_eq hm1
  obtain ⟨_, rfl⟩ := copy_from_slice_ok hc1
  have hv32v : (32#usize).val = 32 := rfl
  have hv2len : (b1 bh.to_slice).val.length = 888 := by
    rw [hb1 _ (by rw [Array.val_to_slice, Array.property]; rfl)]
    simp only [List.length_append, List.length_take, List.length_drop, hv1len,
      Array.val_to_slice, Array.property, hv8v, hv32v, hv40v]
    omega
  obtain ⟨i1, hi1, henc⟩ := bind_eq_ok henc
  have hi1Eq : i1 = 848#usize := Result.ok_injective (hi1.symm.trans tree)
  subst hi1Eq
  rw [h888] at henc
  obtain ⟨⟨s6, b2⟩, hm2, henc⟩ := bind_eq_ok henc
  obtain ⟨s7, hc2, henc⟩ := bind_eq_ok henc
  have hret := core.result.Result.Ok.inj (Result.ok_injective henc)
  obtain ⟨_, _, hs6, hb2⟩ := vec_index_mut_range_eq hm2
  obtain ⟨hl2, hs7⟩ := copy_from_slice_ok hc2
  have haLen : after.val.length = 848 := by
    rw [← hl2, hs6, List.length_take, List.length_drop, hv2len, hv40v, hv888v]; omega
  have hval : retVec.val = (b1 bh.to_slice).val.take 40 ++ after.val := by
    rw [← hret, hs7, hb2 after (by rw [hv40v, hv888v]; exact haLen), hv40v, hv888v,
      List.drop_eq_nil_of_le (by rw [hv2len]), List.append_nil]
  have hd : retVec.val = response.val := by
    have h := congrArg Slice.val hderef
    rw [Array.val_to_slice] at h
    unfold alloc.vec.Vec.deref at h
    simp only [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse] at h
    exact h
  have htake40 : ((b1 bh.to_slice).val.take 40).length = 40 := by
    rw [List.length_take, hv2len]; omega
  have hdrop : response.val.drop 40 = after.val := by
    rw [← hd, hval, List.drop_append, List.drop_eq_nil_of_le (by omega),
      List.nil_append, htake40, Nat.sub_self, List.drop_zero]
  apply (Slice.eq_iff _ _).mpr
  rw [Array.val_to_slice, candidate, Array.from_val, hdrop]

private theorem auth_master_pool_domain
    {id poolKey : _root_.solana_pubkey.Pubkey}
    {ai1 ai4 ai5 : AspisV2.solana_account_info.AccountInfo}
    {slot : U64} {masterHash : B32}
    (h : AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24 id poolKey req ai1 ai4 ai5 slot =
      .ok (.Ok masterHash)) :
    _root_.solana_pubkey.Pubkey.to_bytes ai1.key = .ok pk_master ∧ masterHash = domain := by
  unfold AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24 at h
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => simp at h
  | Ok v =>
    obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨rm, _, h⟩ := bind_eq_ok h
    cases rm with
    | Err e =>
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      obtain ⟨m, _, hr1⟩ := bind_eq_ok (by simpa [core.result.Result.map_err] using hr1)
      have hr1' := Result.ok_injective hr1
      subst hr1'
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_ok, bind_tc_ok] at h
    | Ok val =>
      simp only [core.result.Result.map_err, try_branch_ok, bind_ok, bind_tc_ok, lift] at h
      obtain ⟨s1, _, h⟩ := bind_eq_ok h
      obtain ⟨rp, _, h⟩ := bind_eq_ok h
      cases rp with
      | Err e =>
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        obtain ⟨m, _, hr1⟩ := bind_eq_ok (by simpa [core.result.Result.map_err] using hr1)
        have hr1' := Result.ok_injective hr1
        subst hr1'
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_ok, bind_tc_ok] at h
      | Ok val1 =>
        simp only [core.result.Result.map_err, try_branch_ok, bind_ok, bind_tc_ok] at h
        obtain ⟨a, hto, h⟩ := bind_eq_ok h
        obtain ⟨b0, hne0, h⟩ := bind_eq_ok h
        cases b0 with
        | true => simp at h
        | false =>
          have hpoolA : val.identity.pool = a := (partialEqArray_u8_ne_false_iff _ _).mp hne0
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · simp at h
          · obtain ⟨b1, _, h⟩ := bind_eq_ok h
            cases b1 with
            | true => simp at h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte,
                show AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool req.payment =
                  .ok pk_master from rfl, bind_ok, bind_tc_ok] at h
              obtain ⟨b2, hne2, h⟩ := bind_eq_ok h
              cases b2 with
              | true => simp at h
              | false =>
                have hpoolM : pk_master = val.identity.pool :=
                  (partialEqArray_u8_ne_false_iff _ _).mp hne2
                simp only [Bool.false_eq_true, ↓reduceIte,
                  show AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain
                    req.payment = .ok domain from rfl, bind_ok, bind_tc_ok] at h
                obtain ⟨b3, hne3, h⟩ := bind_eq_ok h
                cases b3 with
                | true => simp at h
                | false =>
                  have hdomEq : domain = val.identity.deployment_domain :=
                    (partialEqArray_u8_ne_false_iff _ _).mp hne3
                  simp only [Bool.false_eq_true, ↓reduceIte,
                    show AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id
                      req.payment = .ok 77#u32 from rfl, bind_ok, bind_tc_ok] at h
                  obtain ⟨b4, _, h⟩ := bind_eq_ok h
                  cases b4 with
                  | true => simp at h
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨rr, _, h⟩ := bind_eq_ok h
                    cases rr with
                    | Err _ =>
                      simp [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        bind_ok, bind_tc_ok] at h
                    | Ok _ =>
                      simp only [try_branch_ok, bind_ok, bind_tc_ok] at h
                      have hres := core.result.Result.Ok.inj (Result.ok_injective h)
                      exact ⟨by rw [hto, ← hpoolA, ← hpoolM], by rw [← hres, ← hdomEq]⟩

private theorem decode_afterstate_of_slice {sBuf : Slice U8}
    {val1 : AspisV2.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24}
    (hdec : AspisV2.r1_pool_adapter_w24.decode_afterstate_boxed_w24 sBuf = .ok (.Ok val1))
    (hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      sBuf { «end» := 848#usize } = .ok candidate.to_slice) :
    val1 = fixturePub.transition.candidate_afterstate := by
  unfold AspisV2.r1_pool_adapter_w24.decode_afterstate_boxed_w24 at hdec
  rw [tree, bind_ok, V2.Refine.proof_size, bind_ok, lift, bind_ok] at hdec
  split at hdec
  · simp at hdec
  · simp only [lift, bind_ok, bind_tc_ok] at hdec
    obtain ⟨tag, _, hdec⟩ := bind_eq_ok hdec
    simp only [AspisV2.aspis_r1_cost_probe.transport.Variant.tag, bind_ok, bind_tc_ok] at hdec
    split at hdec
    · simp at hdec
    · simp only [hslice, vAfterProved, core.result.Result.map_err, try_branch_ok,
        bind_ok, bind_tc_ok] at hdec
      exact (core.result.Result.Ok.inj (Result.ok_injective hdec)).symm

private theorem decode_lane_tree_of_live_slice
    {poolKey masterKey : _root_.solana_pubkey.Pubkey} {outputLane : U8}
    {ai3 : AspisV2.solana_account_info.AccountInfo} {sLane : Slice U8}
    {val : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24}
    (hdec : AspisV2.r1_pool_adapter_w24.decode_lane_boxed_w24 poolKey masterKey outputLane ai3 sLane =
      .ok (.Ok val))
    (hlive : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      sLane { start := AspisV2.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES } =
      .ok fixtureSlices.live_tree_bytes) :
    val.tree = liveLane.tree := by
  have hliveEq : fixtureSlices.live_tree_bytes = live.to_slice := by
    apply (Slice.eq_iff _ _).mpr
    rw [← live_input, Array.val_to_slice]
    have hln : data2.val.drop 80 = live.val := by
      have : data2 = ln := by
        apply (Array.eq_iff _ _).mpr; simp only [data2, Array.from_val, List.append_assoc]; rfl
      rw [this]; rfl
    exact hln
  unfold AspisV2.r1_pool_adapter_w24.decode_lane_boxed_w24 at hdec
  obtain ⟨r, hld, hdec⟩ := bind_eq_ok hdec
  cases r with
  | Err _ =>
    obtain ⟨r1, hr1, hdec⟩ := bind_eq_ok hdec
    obtain ⟨m, _, hr1⟩ := bind_eq_ok (by simpa [core.result.Result.map_err] using hr1)
    have hr1' := Result.ok_injective hr1
    subst hr1'
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok, bind_tc_ok] at hdec
  | Ok decoded =>
    have hvalEq : val = decoded := by
      simp only [core.result.Result.map_err, try_branch_ok, bind_ok, bind_tc_ok] at hdec
      obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
      simp only [lift, bind_ok, bind_tc_ok] at hdec
      obtain ⟨rp, _, hdec⟩ := bind_eq_ok hdec
      cases rp with
      | Err _ =>
        obtain ⟨r1, hr1, hdec⟩ := bind_eq_ok hdec
        obtain ⟨m, _, hr1⟩ := bind_eq_ok (by simpa [core.result.Result.map_err] using hr1)
        have hr1' := Result.ok_injective hr1
        subst hr1'
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_ok, bind_tc_ok] at hdec
      | Ok _ =>
        simp only [core.result.Result.map_err, try_branch_ok, bind_ok, bind_tc_ok] at hdec
        obtain ⟨_, _, hdec⟩ := bind_eq_ok hdec
        obtain ⟨b, _, hdec⟩ := bind_eq_ok hdec
        cases b with
        | true => simp at hdec
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hdec
          split at hdec
          · simp at hdec
          · obtain ⟨b1, _, hdec⟩ := bind_eq_ok hdec
            cases b1 with
            | true => simp at hdec
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hdec
              exact (core.result.Result.Ok.inj (Result.ok_injective hdec)).symm
    subst hvalEq
    unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.decode at hld
    simp only [vLane, bind_ok, bind_tc_ok] at hld
    split at hld
    · simp at hld
    · obtain ⟨_, _, hld⟩ := bind_eq_ok hld
      obtain ⟨b0, _, hld⟩ := bind_eq_ok hld
      cases b0 with
      | true => simp at hld
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hld
        obtain ⟨_, _, hld⟩ := bind_eq_ok hld
        split at hld
        · simp at hld
        · obtain ⟨_, _, hld⟩ := bind_eq_ok hld
          obtain ⟨b1, _, hld⟩ := bind_eq_ok hld
          cases b1 with
          | true => simp at hld
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hld
            obtain ⟨_, _, hld⟩ := bind_eq_ok hld
            obtain ⟨b2, _, hld⟩ := bind_eq_ok hld
            cases b2 with
            | true => simp at hld
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hld
              obtain ⟨_, _, hld⟩ := bind_eq_ok hld
              obtain ⟨_, _, hld⟩ := bind_eq_ok hld
              simp only [lift, bind_ok, bind_tc_ok] at hld
              split at hld
              · simp at hld
              · obtain ⟨_, _, hld⟩ := bind_eq_ok hld
                obtain ⟨r3, _, hld⟩ := bind_eq_ok hld
                cases r3 with
                | Err _ =>
                  obtain ⟨r1, hr1, hld⟩ := bind_eq_ok hld
                  obtain ⟨m, _, hr1⟩ := bind_eq_ok (by simpa [core.result.Result.map_err] using hr1)
                  have hr1' := Result.ok_injective hr1
                  subst hr1'
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    bind_ok, bind_tc_ok] at hld
                | Ok _ =>
                  simp only [core.result.Result.map_err, try_branch_ok, bind_ok, bind_tc_ok] at hld
                  obtain ⟨b3, _, hld⟩ := bind_eq_ok hld
                  cases b3 with
                  | true => simp at hld
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hld
                    simp only [hlive, hliveEq, V.readTree0, try_branch_ok, bind_ok, bind_tc_ok] at hld
                    have hdecEq := core.result.Result.Ok.inj (Result.ok_injective hld)
                    have htree0 : V.tree0 = liveLane.tree := by
                      have hdata2Eq : data2.to_slice = ln.to_slice := by
                        apply (Slice.eq_iff _ _).mpr
                        simp only [Array.val_to_slice, data2, Array.from_val, List.append_assoc]; rfl
                      have hboth := V.readLane.symm.trans (hdata2Eq ▸ vLaneProved)
                      exact congrArg AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestLaneState24.tree
                        (core.result.Result.Ok.inj (Result.ok_injective hboth))
                    rw [← hdecEq]; exact htree0

private theorem checked_add_eq_some_two {x : U64}
    (hne : core.cmp.PartialEq.ne.trait_default
      (AspisV2.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (U64.checked_add x 1#u64) (some 2#u64) = .ok false) :
    x = 1#u64 := by
  rcases hadd : U64.checked_add x 1#u64 with _ | v
  · rw [hadd] at hne
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      AspisV2.core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok, bind_tc_ok] at hne
  · rw [hadd] at hne
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      AspisV2.core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, liftFun2, bind_ok, bind_tc_ok] at hne
    have hv2 : v = 2#u64 := by
      have hb := Result.ok_injective hne
      by_contra hne2
      simp [hne2] at hb
    subst hv2
    unfold U64.checked_add core.num.checked_add_UScalar at hadd
    cases hplus : x + 1#u64 with
    | ret w =>
      rw [hplus] at hadd
      have hw2 : w = 2#u64 := Option.some.inj hadd
      subst hw2
      have h1 : (1#u64).val = 1 := rfl
      have h2 : (2#u64).val = 2 := rfl
      have hsum := UScalar.add_equiv x 1#u64
      rw [hplus, Result.match.ok] at hsum
      apply UScalar.val_eq_imp
      omega
    | vis _ _ => rw [hplus] at hadd; cases hadd
    | div => rw [hplus] at hadd; cases hadd

/-- Unconditional agreement of ten out of twelve fields of `(c.pub, c.slices)`
for EVERY successful invocation `c` sharing the recorded 429-byte request and
888-byte return. Only `c.slices.live_tree_bytes` (with the resulting root and
frontier in `c.pub.transition.live_snapshot`) and `c.proof` remain unfixed by
the request and return bytes alone. -/
theorem invoked_forced_fields {k : V2.Funds10.Sample.Keys} {c : Call}
    (inv : Invoked (withdrawal k) c) :
    c.pub.payment = fixturePub.payment ∧
    c.pub.transition.candidate_afterstate = fixturePub.transition.candidate_afterstate ∧
    c.pub.transition.output_lane = fixturePub.transition.output_lane ∧
    c.pub.transition.checkpoint_sequence = fixturePub.transition.checkpoint_sequence ∧
    c.pub.transition.live_snapshot.pool = fixturePub.transition.live_snapshot.pool ∧
    c.pub.transition.live_snapshot.deployment_domain =
      fixturePub.transition.live_snapshot.deployment_domain ∧
    c.pub.transition.live_snapshot.sequence = fixturePub.transition.live_snapshot.sequence ∧
    c.pub.transition.live_snapshot.next_pair_index =
      fixturePub.transition.live_snapshot.next_pair_index ∧
    c.slices.pay_bytes = fixtureSlices.pay_bytes ∧
    c.slices.afterstate_bytes = fixtureSlices.afterstate_bytes := by
  obtain ⟨id, acc, retVec, _, hderef, _, a0, a1, a2, a3, a4, a5, a6,
    req', poolId, poolKey, clk, masterHash, v0, v3, b0, b3, sLane, sBuf, stmt, live_seq,
    paySlice, payArr, treeBytes, proofBytes, live_tree_bytes, afterstate_bytes, proofSlice,
    _, _, _, _, _, _, _, hreq, _, _, _, _, _, hauth, _, _, _, _, _, hbuild,
    hpaySlice, hpayArr, _, htreeB, hafterSlice, _, _, _, henc, hc⟩ := inv
  have hreqEq : req' = req := core.result.Result.Ok.inj (Result.ok_injective (hreq.symm.trans vRequestProved))
  subst hreqEq
  have htreeEq : treeBytes = 848#usize := Result.ok_injective (htreeB.symm.trans tree)
  subst htreeEq
  have hpaySliceEq : paySlice = payBytes.to_slice := by
    have h429 : Usize.wrapping_add 113#usize
        AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES = 429#usize := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
      apply UScalar.val_eq_imp
      exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)
    rw [h429] at hpaySlice
    exact Result.ok_injective (hpaySlice.symm.trans suffix316)
  subst hpaySliceEq
  have hpayArrEq : payArr = payBytes :=
    core.result.Result.Ok.inj (Result.ok_injective (hpayArr.symm.trans (array316 _)))
  subst hpayArrEq
  have hafterEq : afterstate_bytes = candidate.to_slice :=
    encode_result_afterstate_eq henc hderef
  subst hafterEq
  obtain ⟨hmasterToBytes, hdomEq⟩ := auth_master_pool_domain hauth
  subst hdomEq
  unfold AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 at hbuild
  obtain ⟨rl, _, hbuild⟩ := bind_eq_ok hbuild
  cases rl with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok, bind_tc_ok] at hbuild
  | Ok val =>
    simp only [try_branch_ok, bind_ok, bind_tc_ok] at hbuild
    obtain ⟨ra, hda, hbuild⟩ := bind_eq_ok hbuild
    cases ra with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_ok, bind_tc_ok] at hbuild
    | Ok val1 =>
      simp only [try_branch_ok, bind_ok, bind_tc_ok] at hbuild
      have hval1Eq : val1 = fixturePub.transition.candidate_afterstate :=
        decode_afterstate_of_slice hda hafterSlice
      subst hval1Eq
      have hcap : AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
        unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
          AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; rfl
      simp only [hcap, bind_ok, bind_tc_ok] at hbuild
      split at hbuild
      · simp at hbuild
      · simp only [lift, bind_ok, bind_tc_ok] at hbuild
        obtain ⟨b, hne, hbuild⟩ := bind_eq_ok hbuild
        cases b with
        | true => simp at hbuild
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hmasterToBytes, bind_ok, bind_tc_ok] at hbuild
          have hpair := core.result.Result.Ok.inj (Result.ok_injective hbuild)
          have hstmtEq : stmt = _ := (Prod.mk.inj hpair).1.symm
          have hseq1 : val.tree.next_leaf_index = 1#u64 := by
            change core.cmp.PartialEq.ne.trait_default
              (AspisV2.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
              (U64.checked_add val.tree.next_leaf_index 1#u64) (some 2#u64) = .ok false at hne
            exact checked_add_eq_some_two hne
          rw [hc, hstmtEq, hseq1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, payment_input, after_input⟩

/-- Minimal two-slice agreement for other invocations sharing the recorded
request and return: fixing only the unhashed live lane tree bytes (848 B)
and proof bytes (65,372 B) identifies the entire call. -/
def TwoSliceAgreement (k : V2.Funds10.Sample.Keys) : Prop :=
  ∀ c, Invoked (withdrawal k) c →
    c.slices.live_tree_bytes = fixtureSlices.live_tree_bytes ∧
    V2.Refine.bytes c.proof.val = fixtureProofBytes

theorem call_eq_signed_of_two_slices {k : V2.Funds10.Sample.Keys} {c : Call}
    (inv : Invoked (withdrawal k) c)
    (hlive : c.slices.live_tree_bytes = fixtureSlices.live_tree_bytes)
    (hproof : V2.Refine.bytes c.proof.val = fixtureProofBytes) :
    c = signedCall := by
  have hforced := invoked_forced_fields inv
  obtain ⟨id, acc, retVec, _, hderef, _, a0, a1, a2, a3, a4, a5, a6,
    req', poolId, poolKey, clk, masterHash, v0, v3, b0, b3, sLane, sBuf, stmt, live_seq,
    paySlice, payArr, treeBytes, proofBytes, live_tree_bytes, afterstate_bytes, proofSlice,
    _, _, _, _, _, _, _, hreq, _, _, _, _, _, hauth, _, _, _, _, _, hbuild,
    _, _, hliveSlice, _, _, _, _, _, _, hc⟩ := inv
  have hreqEq : req' = req := core.result.Result.Ok.inj (Result.ok_injective (hreq.symm.trans vRequestProved))
  subst hreqEq
  have hliveS : live_tree_bytes = fixtureSlices.live_tree_bytes := by
    rw [hc] at hlive; exact hlive
  subst hliveS
  have hproofEq : proofSlice = fixtureProof := by
    apply (Slice.eq_iff _ _).mpr
    apply bytes_inj
    rw [hc] at hproof
    exact hproof.trans fixtureProof_bytes.symm
  unfold AspisV2.r1_pool_adapter_w24.build_stmt_boxed_w24 at hbuild
  obtain ⟨rl, hdl, hbuild⟩ := bind_eq_ok hbuild
  cases rl with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok, bind_tc_ok] at hbuild
  | Ok val =>
    have htreeEq : val.tree = liveLane.tree := decode_lane_tree_of_live_slice hdl hliveSlice
    simp only [try_branch_ok, bind_ok, bind_tc_ok] at hbuild
    obtain ⟨ra, _, hbuild⟩ := bind_eq_ok hbuild
    cases ra with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_ok, bind_tc_ok] at hbuild
    | Ok val1 =>
      simp only [try_branch_ok, bind_ok, bind_tc_ok] at hbuild
      have hcap : AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
        unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
          AspisV2.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; rfl
      simp only [hcap, bind_ok, bind_tc_ok] at hbuild
      split at hbuild
      · simp at hbuild
      · simp only [lift, bind_ok, bind_tc_ok] at hbuild
        obtain ⟨b, _, hbuild⟩ := bind_eq_ok hbuild
        cases b with
        | true => simp at hbuild
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbuild
          obtain ⟨a, _, hbuild⟩ := bind_eq_ok hbuild
          have hpair := core.result.Result.Ok.inj (Result.ok_injective hbuild)
          have hstmtEq : stmt = _ := (Prod.mk.inj hpair).1.symm
          rcases hforced with ⟨hp, hca, hol, hcs, hpool, hdom, hseq, hidx, hpay, hafter⟩
          cases c with
          | mk pub slices proof =>
            have hpubEq : pub = fixturePub := by
              cases pub with
              | mk p tr =>
                cases tr with
                | mk ls ca ol cs =>
                  cases ls with
                  | mk pl dd sq npi cr fr =>
                    simp only at hp hca hol hcs hpool hdom hseq hidx
                    have hcr : cr = fixturePub.transition.live_snapshot.current_root := by
                      have h1 := congrArg (fun x : Call => x.pub.transition.live_snapshot.current_root) hc
                      simp only [hstmtEq, htreeEq] at h1
                      exact h1
                    have hfr : fr = fixturePub.transition.live_snapshot.frontier := by
                      have h1 := congrArg (fun x : Call => x.pub.transition.live_snapshot.frontier) hc
                      simp only [hstmtEq, htreeEq] at h1
                      exact h1
                    subst hp; subst hca; subst hol; subst hcs
                    subst hpool; subst hdom; subst hseq; subst hidx
                    rw [hcr, hfr]
            have hslicesEq : slices = fixtureSlices := by
              cases slices with
              | mk pb ltb ab =>
                simp only at hpay hafter hlive
                rw [hpay, hlive, hafter]
            have hpEq : proof = fixtureProof := by
              have h1 := congrArg Call.proof hc
              exact h1.trans hproofEq
            unfold signedCall
            rw [hpubEq, hslicesEq, hpEq]

/-- Exact equivalence: `OtherCalls k` (and `Agreement k`) holds if and only if
every invocation sharing the recorded request and return also agrees on the two
unhashed existential slices (`live_tree_bytes` and `proof`), equivalently equals `signedCall`. -/
theorem otherCalls_iff_two_slices (k : V2.Funds10.Sample.Keys) :
    OtherCalls k ↔ TwoSliceAgreement k := by
  constructor
  · intro h c inv
    by_cases hEq : c = signedCall
    · subst hEq
      exact ⟨rfl, fixtureProof_bytes⟩
    · obtain ⟨hcommon, hproof⟩ := h c inv hEq
      refine ⟨?_, hproof⟩
      have hbytes : c.slices.live_tree_bytes = fixtureSlices.live_tree_bytes := by
        obtain ⟨⟨hsizes, hsup⟩, _, _⟩ := hcommon
        have hfix := fixture_commonCaller.1
        obtain ⟨hfixSizes, hfixSup⟩ := hfix
        have heqSup : supplied c.pub c.slices = supplied fixturePub fixtureSlices :=
          hsup.symm.trans hfixSup
        have hforced := invoked_forced_fields inv
        have hlaneBytesEq : laneBytes c.pub = laneBytes fixturePub := by
          unfold laneBytes
          rw [hforced.2.2.1, hforced.2.2.2.1, hforced.2.2.2.2.2.2.1]
        unfold supplied at heqSup
        rw [hforced.2.2.2.2.2.2.2.2.1, hforced.2.2.2.2.2.2.2.2.2, hlaneBytesEq] at heqSup
        simp only [List.append_assoc] at heqSup
        have h1 := List.append_cancel_left heqSup
        have h2 := List.append_cancel_left h1
        have h3 := List.append_cancel_left h2
        have h4 := List.append_cancel_right h3
        apply (Slice.eq_iff _ _).mpr
        exact bytes_inj h4
      exact hbytes
  · intro h c inv _
    obtain ⟨hlive, hproof⟩ := h c inv
    have hEq := call_eq_signed_of_two_slices inv hlive hproof
    subst hEq
    exact ⟨fixture_commonCaller, fixtureProof_bytes⟩

theorem agreement_iff_eq_signed (k : V2.Funds10.Sample.Keys) :
    Agreement k ↔ ∀ c, Invoked (withdrawal k) c → c = signedCall := by
  rw [others, otherCalls_iff_two_slices]
  constructor
  · intro h c inv
    exact call_eq_signed_of_two_slices inv (h c inv).1 (h c inv).2
  · intro h c inv
    rw [h c inv]
    exact ⟨rfl, fixtureProof_bytes⟩

#print axioms invoked_forced_fields
#print axioms call_eq_signed_of_two_slices
#print axioms otherCalls_iff_two_slices
#print axioms agreement_iff_eq_signed
end V2.Compose.Step3.Capture
