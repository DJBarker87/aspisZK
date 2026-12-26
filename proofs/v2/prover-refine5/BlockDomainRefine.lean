import CircleOrderAndSimd

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field
open AspisV2Prover.speed_kernels.m31_simd
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 2048

/-! ## `BlockDomainF5` and 8-Stage Circle FFT Refinement (`BlockDomainRefine`)

Refines `f5w24_prover.BlockDomainF5.{new, fill_block, eval_256_m31x4}` directly to
`V2.ZK3.Honest.Trial.Domain.factored` and `V2.Sound.Concrete.line`.
-/
/-! ### 4. `BlockDomainF5` refinement (`new`, `fill_block`, `eval_256_m31x4`) -/

/-- Exact specification of an initialized `SharedLoPoints` table of size `len ≤ 2048`. -/
structure SharedLoPointsInv (len : ℕ) (shared : f5w24_prover.SharedLoPoints) : Prop where
  len_eq : shared.len.val = len
  pts_len : shared.lo_pts.val.length = len
  pts_eq : ∀ (j : ℕ) (hj : j < len),
    let c := shared.lo_pts.val[j]'(by rw [pts_len]; exact hj)
    CanonCM31 c ∧
      absCM31 c = V2.ZK3.Honest.Trial.Domain.power
        (128 + 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 j * 1024))

/-- Allocated (unfilled) buffer shape of `BlockDomainF5`. -/
structure BlockDomainShape (len : ℕ) (dom : f5w24_prover.BlockDomainF5) : Prop where
  len_eq : dom.len.val = len
  xy_len : dom.xy.val.length = len
  tmp_len : dom.lvl_tmp.val.length = len
  even_len : ∀ (d : ℕ) (hd : d < 8),
    (dom.lvl_even.val[d]'(by rw [dom.lvl_even.property]; exact hd)).val.length =
      len / 2 ^ (d + 1)

/-- Filled `BlockDomainF5` invariant for block `[start, start + len)`. -/
structure BlockDomainInv (len start : ℕ) (dom : f5w24_prover.BlockDomainF5) : Prop where
  shape : BlockDomainShape len dom
  xy_eq : ∀ (lo : ℕ) (hlo : lo < len),
    let pt := dom.xy.val[lo]'(by rw [shape.xy_len]; exact hlo)
    CanonM31 pt.x ∧ CanonM31 pt.y ∧
      (absM31 pt.x, absM31 pt.y) = V2.ZK3.Honest.Trial.Domain.factored (start + lo)
  even_eq : ∀ (d : ℕ) (hd : d < 8) (j : ℕ) (hj : j < len / 2 ^ (d + 1)),
    let tw := (dom.lvl_even.val[d]'(by rw [dom.lvl_even.property]; exact hd)).val[j]'(by
      rw [shape.even_len d hd]; exact hj)
    CanonM31 tw ∧ absM31 tw = sqMap^[d] (fibreX0 (start + 2 ^ (d + 1) * j))

theorem usize_shr_val (x : Usize) (k : U32) (hk : k.val < 32) :
    (Usize.wrapping_shr x k).val = x.val / 2 ^ k.val := by
  have hb : k.val < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; omega
    | inr h => rw [UScalarTy.numBits, h]; omega
  change (x.bv >>> (k.val % UScalarTy.Usize.numBits)).toNat = x.val / 2 ^ k.val
  rw [Nat.mod_eq_of_lt hb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem usize_shl_val (x : Usize) (k : U32) (hk : k.val < 32)
    (hbd : x.val * 2 ^ k.val ≤ 2 ^ 30) :
    (Usize.wrapping_shl x k).val = x.val * 2 ^ k.val := by
  have hb : k.val < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; omega
    | inr h => rw [UScalarTy.numBits, h]; omega
  change (x.bv <<< (k.val % UScalarTy.Usize.numBits)).toNat = x.val * 2 ^ k.val
  rw [Nat.mod_eq_of_lt hb, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hxv : x.bv.toNat = x.val := rfl
  rw [hxv]
  exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))

theorem usize_and_one (x : Usize) : (x &&& 1#usize).val = x.val % 2 := by
  let one1 : Usize := 1#usize
  change (x &&& one1).val = x.val % 2
  have hbv : (x &&& one1).bv = x.bv &&& one1.bv := rfl
  change (x &&& one1).bv.toNat = x.val % 2
  rw [hbv, BitVec.toNat_and]
  have h1 : one1.bv.toNat = 2 ^ 1 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem block_domain_new_refines (htr : TryReserveExactSpec)
    (len : Usize) (hlen : len.val = 256 ∨ len.val = 1024) :
    ∃ dom : f5w24_prover.BlockDomainF5,
      f5w24_prover.BlockDomainF5.new len = Result.ok (core.result.Result.Ok dom) ∧
      BlockDomainShape len.val dom := by
  have hcl_pt : (aspis_core.r0.domain.Point.Insts.CoreMarkerCopy
      aspis_core.field.M31.Insts.CoreMarkerCopy).cloneInst.clone
      { x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO } =
      Result.ok { x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO } := by
    simp [aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone,
      aspis_core.field.M31.Insts.CoreCloneClone.clone, bind_ok]
  have hcl_u32 : core.marker.CopyU32.cloneInst.clone 0#u32 = Result.ok 0#u32 := rfl
  have hcl_m31 : aspis_core.field.M31.Insts.CoreMarkerCopy.cloneInst.clone
      aspis_core.field.M31.ZERO = Result.ok aspis_core.field.M31.ZERO := rfl
  have hpt : len.val * 8 ≤ reserveByteBound := by unfold reserveByteBound; omega
  have hu32 : len.val * 4 ≤ reserveByteBound := by unfold reserveByteBound; omega
  obtain ⟨vxy, hvxy, hvxy_val⟩ := heap_filled_ok _ htr .pointM31 len hpt _ hcl_pt
  have hsh : ∀ k : U32, k.val < 32 → (Usize.wrapping_shr len k).val * 4 ≤ reserveByteBound := by
    intro k hk; rw [usize_shr_val len k hk]
    exact (Nat.mul_le_mul_right 4 (Nat.div_le_self _ _)).trans hu32
  obtain ⟨v1, hv1, hv1_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 1#u32) (hsh 1#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨v2, hv2, hv2_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 2#u32) (hsh 2#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨v3, hv3, hv3_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 3#u32) (hsh 3#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨v4, hv4, hv4_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 4#u32) (hsh 4#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨v5, hv5, hv5_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 5#u32) (hsh 5#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨v6, hv6, hv6_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 6#u32) (hsh 6#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨v7, hv7, hv7_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 7#u32) (hsh 7#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨v8, hv8, hv8_val⟩ := heap_filled_ok _ htr .u32 (Usize.wrapping_shr len 8#u32) (hsh 8#u32 (by decide)) 0#u32 hcl_u32
  obtain ⟨vtmp, hvtmp, hvtmp_val⟩ := heap_filled_ok _ htr .u32 len hu32 aspis_core.field.M31.ZERO hcl_m31
  let dom : f5w24_prover.BlockDomainF5 :=
    { len, xy := vxy, lvl_even := Array.make 8#usize [v1, v2, v3, v4, v5, v6, v7, v8], lvl_tmp := vtmp }
  refine ⟨dom, ?_, ?_⟩
  · unfold f5w24_prover.BlockDomainF5.new
    have hme : ∀ {T : Type} {C : Type} (inst : core.ops.function.FnOnce C aspis_core.r0.Error verifier.Error)
        (c : C) (x : T),
        core.result.Result.map_err inst (core.result.Result.Ok x) c = Result.ok (core.result.Result.Ok x) :=
      fun _ _ _ => rfl
    have hbr : ∀ {T : Type} (x : T),
        core.result.Result.Insts.CoreOpsTry.branch (E := verifier.Error) (core.result.Result.Ok x) =
        Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
    simp only [bind_lift, hvxy, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hvtmp, hme, hbr, bind_ok]
    rfl
  · refine ⟨rfl, by rw [hvxy_val, List.length_replicate], by rw [hvtmp_val, List.length_replicate], ?_⟩
    intro d hd
    interval_cases d
    · change v1.val.length = len.val / 2 ^ 1; rw [hv1_val, List.length_replicate, usize_shr_val len 1#u32 (by decide)]; rfl
    · change v2.val.length = len.val / 2 ^ 2; rw [hv2_val, List.length_replicate, usize_shr_val len 2#u32 (by decide)]; rfl
    · change v3.val.length = len.val / 2 ^ 3; rw [hv3_val, List.length_replicate, usize_shr_val len 3#u32 (by decide)]; rfl
    · change v4.val.length = len.val / 2 ^ 4; rw [hv4_val, List.length_replicate, usize_shr_val len 4#u32 (by decide)]; rfl
    · change v5.val.length = len.val / 2 ^ 5; rw [hv5_val, List.length_replicate, usize_shr_val len 5#u32 (by decide)]; rfl
    · change v6.val.length = len.val / 2 ^ 6; rw [hv6_val, List.length_replicate, usize_shr_val len 6#u32 (by decide)]; rfl
    · change v7.val.length = len.val / 2 ^ 7; rw [hv7_val, List.length_replicate, usize_shr_val len 7#u32 (by decide)]; rfl
    · change v8.val.length = len.val / 2 ^ 8; rw [hv8_val, List.length_replicate, usize_shr_val len 8#u32 (by decide)]; rfl

theorem list_getElem_set_eq {T : Type} (l : List T) (i j : ℕ) (v : T)
    (hi : i < l.length) (heq : i = j) :
    (l.set i v)[j]'(by rw [List.length_set]; omega) = v := by
  subst heq; exact List.getElem_set_self (by rw [List.length_set]; exact hi)

theorem list_getElem_set_ne {T : Type} (l : List T) (i j : ℕ) (v : T)
    (hj : j < l.length) (hne : i ≠ j) :
    (l.set i v)[j]'(by rw [List.length_set]; exact hj) = l[j]'hj :=
  List.getElem_set_ne hne (by rw [List.length_set]; exact hj)

theorem vec_index_mut_usize_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    ∃ x : T, ∃ back : T → alloc.vec.Vec T,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = Result.ok (x, back) ∧
      x = v.val[i.val]'hi ∧
      ∀ y : T, (back y).val = v.val.set i.val y := by
  refine ⟨v.val[i.val]'hi, fun y => { slice := v.slice.set i y }, ?_, rfl,
    fun y => by change (v.slice.set i y).val = v.slice.val.set i.val y; simp [Slice.set, Slice.setAtNat]⟩
  unfold alloc.vec.Vec.index_mut
  dsimp only [core.slice.index.SliceIndexUsizeSlice]
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize Slice.index_usize
  rw [show v.slice[i]? = some (v.val[i.val]'hi) from List.getElem?_eq_getElem hi]
  simp [Bind.bind, Pure.pure]

theorem array_index_mut_usize_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    ∃ x : T, ∃ back : T → Array T n,
      Array.index_mut_usize a i = Result.ok (x, back) ∧
      x = a.val[i.val]'(by rw [a.property]; exact hi) ∧
      ∀ y : T, (back y).val = a.val.set i.val y := by
  have hi' : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hi']

private theorem m31_sqMap_step (x : M31) (hx : CanonM31 x) :
    ∃ m m1 v0 : M31,
      M31.mul x x = Result.ok m ∧
      M31.double m = Result.ok m1 ∧
      M31.sub m1 M31.ONE = Result.ok v0 ∧
      CanonM31 v0 ∧ absM31 v0 = sqMap (absM31 x) := by
  obtain ⟨m, hm, cm, am⟩ := m31_mul_refines x x hx hx
  obtain ⟨m1, hm1, cm1, am1⟩ := m31_double_refines m cm
  have h1c : CanonM31 M31.ONE := by unfold M31.ONE CanonM31 p; decide
  obtain ⟨v0, hv0, cv0, av0⟩ := m31_sub_refines m1 M31.ONE cm1 h1c
  refine ⟨m, m1, v0, hm, hm1, hv0, cv0, ?_⟩
  rw [av0, am1, am, sqMap]
  have h1a : absM31 M31.ONE = 1 := by simp [absM31, M31.ONE]
  rw [h1a]; ring

theorem block_domain_fill_block_refines (hrev : U32ReverseBitsExactSpec)
    (len : ℕ) (hlen : len = 256 ∨ len = 1024)
    (dom : f5w24_prover.BlockDomainF5) (hshape : BlockDomainShape len dom)
    (shared : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv len shared)
    (start : Usize) (hdvd : len ∣ start.val) (hstart : start.val + len ≤ 2 ^ 21) :
    ∃ dom1 : f5w24_prover.BlockDomainF5,
      f5w24_prover.BlockDomainF5.fill_block dom shared start = Result.ok dom1 ∧
      BlockDomainInv len start.val dom1 := by
  have hb_ex : ∃ b : ℕ, b ≤ 11 ∧ len = 2 ^ b := by
    rcases hlen with rfl | rfl
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨10, by decide, by decide⟩
  obtain ⟨b, hb_le, hlen_pow⟩ := hb_ex
  have hstart_lt : start.val < 2 ^ 21 := by omega
  let g : CM31 := { a := 2#u32, b := 1268011823#u32 }
  have hgn : CM31.new 2#u32 1268011823#u32 = Result.ok g := rfl
  have hg_c : CanonCM31 g := ⟨by unfold CanonM31 p; decide, by unfold CanonM31 p; decide⟩
  have hg_a : absCM31 g = V2.ZK3.Honest.Trial.Domain.g := rfl
  let u_start := UScalar.cast .U32 start
  have hu_start : u_start.val = start.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change start.val < 2 ^ 32; omega)
  have hrb := hrev u_start
  let rb_u32 : U32 := UScalar.ofNatCore (bitRev32 u_start.val) (bitRev32_lt u_start.val)
  let rb_u64 := UScalar.cast .U64 rb_u32
  have hrb64 : rb_u64.val = bitRev32 start.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      change bitRev32 u_start.val < 2 ^ 64; exact (bitRev32_lt _).trans (by decide))]
    change bitRev32 u_start.val = _; rw [hu_start]
  let r_start := U64.wrapping_shr rb_u64 11#u32
  have hr_start : r_start.val = V2.ZK3.Honest.Trial.Domain.rev 21 start.val := by
    rw [u64_shr_val _ 11#u32 (by decide), Nat.shiftRight_eq_div_pow, hrb64]
    exact bitRev32_shr11_rev21 start.val hstart_lt
  have hr_lt : r_start.val < 2 ^ 21 := by rw [hr_start]; exact domain_rev_lt 21 start.val
  let exp64 := U64.wrapping_mul 512#u64 r_start
  have hexp64 : exp64.val = 512 * V2.ZK3.Honest.Trial.Domain.rev 21 start.val := by
    rw [u64_mul_no_wrap _ _ (by change 512 * r_start.val < 2 ^ 64; omega), hr_start]; rfl
  obtain ⟨hi_pt, hhi_eq, hhi_c, hhi_a⟩ := cm31_pow_refines g hg_c exp64
  rw [hg_a, ptPow_g_eq_power, hexp64] at hhi_a
  -- Loop 0: populate xy[0..len), lvl_tmp[0..len), and lvl_even[0][0..len/2)
  have hloop0 : ∀ (k : ℕ) (lo : Usize) (_ : lo.val + k = len)
      (vxy : alloc.vec.Vec (aspis_core.r0.domain.Point M31))
      (aeven : Array (alloc.vec.Vec U32) 8#usize)
      (vtmp : alloc.vec.Vec M31)
      (hvxy : vxy.val.length = len)
      (hvtmp : vtmp.val.length = len)
      (haev : ∀ (d : ℕ) (hd : d < 8), (aeven.val[d]'(by rw [aeven.property]; exact hd)).val.length = len / 2 ^ (d + 1))
      (_ : ∀ (j : ℕ) (hj : j < lo.val),
        let pt := vxy.val[j]'(by omega)
        CanonM31 pt.x ∧ CanonM31 pt.y ∧ (absM31 pt.x, absM31 pt.y) = V2.ZK3.Honest.Trial.Domain.factored (start.val + j))
      (_ : ∀ (j : ℕ) (hj : j < lo.val),
        let t := vtmp.val[j]'(by omega)
        CanonM31 t ∧ absM31 t = fibreX0 (start.val + j))
      (_ : ∀ (j : ℕ) (hj : 2 * j < lo.val),
        let tw := (aeven.val[0]'(by rw [aeven.property]; decide)).val[j]'(by
          have := haev 0 (by decide); omega)
        CanonM31 tw ∧ absM31 tw = fibreX0 (start.val + 2 * j)),
      ∃ vxy' aeven' vtmp',
        f5w24_prover.BlockDomainF5.fill_block_loop0 { start := lo, «end» := dom.len } vxy aeven vtmp shared hi_pt =
          Result.ok (vxy', aeven', vtmp') ∧
        ∃ hvxy' : vxy'.val.length = len,
        ∃ hvtmp' : vtmp'.val.length = len,
        ∃ haev' : (∀ (d : ℕ) (hd : d < 8), (aeven'.val[d]'(by rw [aeven'.property]; exact hd)).val.length = len / 2 ^ (d + 1)),
        (∀ (j : ℕ) (hj : j < len),
          let pt := vxy'.val[j]'(by omega)
          CanonM31 pt.x ∧ CanonM31 pt.y ∧ (absM31 pt.x, absM31 pt.y) = V2.ZK3.Honest.Trial.Domain.factored (start.val + j)) ∧
        (∀ (j : ℕ) (hj : j < len),
          let t := vtmp'.val[j]'(by omega)
          CanonM31 t ∧ absM31 t = fibreX0 (start.val + j)) ∧
        (∀ (j : ℕ) (hj : j < len / 2),
          let tw := (aeven'.val[0]'(by rw [aeven'.property]; decide)).val[j]'(by
            have := haev' 0 (by decide); omega)
          CanonM31 tw ∧ absM31 tw = fibreX0 (start.val + 2 * j)) := by
    intro k; induction k with
    | zero =>
      intro lo hlo vxy aeven vtmp hvxy hvtmp haev hinv_xy hinv_tmp hinv_ev
      have hlo_eq : lo = dom.len := UScalar.val_eq_imp _ _ (by rw [hshape.len_eq]; omega)
      subst hlo_eq
      refine ⟨vxy, aeven, vtmp, ?_, hvxy, hvtmp, haev,
        fun j hj => hinv_xy j (by rw [hshape.len_eq]; exact hj),
        fun j hj => hinv_tmp j (by rw [hshape.len_eq]; exact hj),
        fun j hj => hinv_ev j (by rw [hshape.len_eq]; omega)⟩
      conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop0; rw [loop]
      have hbody : f5w24_prover.BlockDomainF5.fill_block_loop0.body shared hi_pt
          { start := dom.len, «end» := dom.len } vxy aeven vtmp = Result.ok (ControlFlow.done (vxy, aeven, vtmp)) := by
        unfold f5w24_prover.BlockDomainF5.fill_block_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro lo hlo vxy aeven vtmp hvxy hvtmp haev hinv_xy hinv_tmp hinv_ev
      have hlo_lt : lo.val < len := by omega
      let lo1 : Usize := UScalar.ofNatCore (lo.val + 1) (usize_lt_pow_w _ (by omega))
      have hlo1 : lo1.val = lo.val + 1 := rfl
      have hnext := usize_step_next_lt_w lo dom.len (by rw [hshape.len_eq]; exact hlo_lt) (by rw [hshape.len_eq]; omega)
      let c := shared.lo_pts.val[lo.val]'(by rw [hsh.pts_len]; exact hlo_lt)
      have hc_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice CM31) shared.lo_pts lo = Result.ok c :=
        vec_index_usize_eq shared.lo_pts lo (by rw [hsh.pts_len]; exact hlo_lt)
      obtain ⟨hc_c, hc_a⟩ := hsh.pts_eq lo.val hlo_lt
      obtain ⟨pt, hpt_eq, hpt_c, hpt_a⟩ := cm31_mul_refines c hi_pt hc_c hhi_c
      have hpt_fac : absCM31 pt = V2.ZK3.Honest.Trial.Domain.factored (start.val + lo.val) := by
        rw [hpt_a, hc_a, hhi_a, ← V2.ZK3.Honest.Trial.Domain.powerAdd,
            V2.ZK3.Honest.Trial.Domain.tables, V2.ZK3.Honest.Trial.Domain.direct]
        apply congrArg V2.ZK3.Honest.Trial.Domain.power
        have hrev := domain_rev21_block_add b start.val lo.val hb_le (hlen_pow ▸ hdvd) (hlen_pow ▸ hlo_lt)
        rw [hrev]; ring
      obtain ⟨_, back_xy, hxy_mut, _, hxy_back⟩ := vec_index_mut_usize_ok vxy lo (by omega)
      obtain ⟨msq, mdbl, v0, hmsq, hmdbl, hv0_sub, hv0_c, hv0_a⟩ := m31_sqMap_step pt.a hpt_c.1
      have hv0_fx : absM31 v0 = fibreX0 (start.val + lo.val) := by
        rw [hv0_a, fibreX0, ← hpt_fac]; rfl
      obtain ⟨_, back_tmp, htmp_mut, _, htmp_back⟩ := vec_index_mut_usize_ok vtmp lo (by omega)
      let vxy1 := back_xy ({ x := pt.a, y := pt.b } : aspis_core.r0.domain.Point M31)
      let vtmp1 := back_tmp v0
      have hvxy1_v : vxy1.val = vxy.val.set lo.val ({ x := pt.a, y := pt.b } : aspis_core.r0.domain.Point M31) := hxy_back _
      have hvtmp1_v : vtmp1.val = vtmp.val.set lo.val v0 := htmp_back _
      have hvxy1_len : vxy1.val.length = len := by rw [hvxy1_v, List.length_set, hvxy]
      have hvtmp1_len : vtmp1.val.length = len := by rw [hvtmp1_v, List.length_set, hvtmp]
      have hinv_xy1 : ∀ (j : ℕ) (hj : j < lo1.val),
          let pt' := vxy1.val[j]'(by omega)
          CanonM31 pt'.x ∧ CanonM31 pt'.y ∧ (absM31 pt'.x, absM31 pt'.y) = V2.ZK3.Honest.Trial.Domain.factored (start.val + j) := by
        intro j hj
        by_cases heq : j = lo.val
        · have hel : vxy1.val[j]'(by omega) = ({ x := pt.a, y := pt.b } : aspis_core.r0.domain.Point M31) := by
            simp only [hvxy1_v]
            exact list_getElem_set_eq vxy.val lo.val j _ (by omega) heq.symm
          dsimp only; rw [hel, heq]; exact ⟨hpt_c.1, hpt_c.2, hpt_fac⟩
        · have hel : vxy1.val[j]'(by omega) = vxy.val[j]'(by omega) := by
            simp only [hvxy1_v]
            exact list_getElem_set_ne vxy.val lo.val j _ (by omega) (Ne.symm heq)
          dsimp only; rw [hel]; exact hinv_xy j (by omega)
      have hinv_tmp1 : ∀ (j : ℕ) (hj : j < lo1.val),
          let t := vtmp1.val[j]'(by omega)
          CanonM31 t ∧ absM31 t = fibreX0 (start.val + j) := by
        intro j hj
        by_cases heq : j = lo.val
        · have hel : vtmp1.val[j]'(by omega) = v0 := by
            simp only [hvtmp1_v]
            exact list_getElem_set_eq vtmp.val lo.val j v0 (by omega) heq.symm
          dsimp only; rw [hel, heq]; exact ⟨hv0_c, hv0_fx⟩
        · have hel : vtmp1.val[j]'(by omega) = vtmp.val[j]'(by omega) := by
            simp only [hvtmp1_v]
            exact list_getElem_set_ne vtmp.val lo.val j v0 (by omega) (Ne.symm heq)
          dsimp only; rw [hel]; exact hinv_tmp j (by omega)
      by_cases heven : (lo &&& 1#usize) = 0#usize
      · have hmod0 : lo.val % 2 = 0 := by rw [← usize_and_one, heven]; rfl
        obtain ⟨ev0, back_a, ha_mut, hev0_eq, ha_back⟩ := array_index_mut_usize_ok aeven 0#usize (by decide)
        let i1 := Usize.wrapping_shr lo 1#u32
        have hi1 : i1.val = lo.val / 2 := usize_shr_val lo 1#u32 (by decide)
        have hev0_len : ev0.val.length = len / 2 := by
          rw [hev0_eq]; simpa using haev 0 (by decide)
        obtain ⟨_, back_ev0, hev0_mut, _, hev0_back⟩ := vec_index_mut_usize_ok ev0 i1 (by omega)
        let ev0' := back_ev0 v0
        let aeven1 := back_a ev0'
        have hev0'_v : ev0'.val = ev0.val.set i1.val v0 := hev0_back _
        have haeven1_v : aeven1.val = aeven.val.set (0#usize).val ev0' := ha_back _
        have haev1_len : ∀ (d : ℕ) (hd : d < 8), (aeven1.val[d]'(by rw [aeven1.property]; exact hd)).val.length = len / 2 ^ (d + 1) := by
          intro d hd
          by_cases hd0 : d = 0
          · have hel : aeven1.val[d]'(by rw [aeven1.property]; exact hd) = ev0' := by
              simp only [haeven1_v]
              exact list_getElem_set_eq aeven.val (0#usize).val d ev0' (by rw [aeven.property]; decide) (by change 0 = d; omega)
            rw [hel, hd0, hev0'_v, List.length_set, hev0_len]; rfl
          · have hel : aeven1.val[d]'(by rw [aeven1.property]; exact hd) = aeven.val[d]'(by rw [aeven.property]; exact hd) := by
              simp only [haeven1_v]
              exact list_getElem_set_ne aeven.val (0#usize).val d ev0' (by rw [aeven.property]; exact hd) (by change 0 ≠ d; omega)
            rw [hel]; exact haev d hd
        have hinv_ev1 : ∀ (j : ℕ) (hj : 2 * j < lo1.val),
            let tw := (aeven1.val[0]'(by rw [aeven1.property]; decide)).val[j]'(by
              have := haev1_len 0 (by decide); omega)
            CanonM31 tw ∧ absM31 tw = fibreX0 (start.val + 2 * j) := by
          intro j hj
          have hel0 : aeven1.val[0]'(by rw [aeven1.property]; decide) = ev0' := by
            simp only [haeven1_v]
            exact list_getElem_set_eq aeven.val (0#usize).val 0 ev0' (by rw [aeven.property]; decide) rfl
          by_cases hjeq : j = i1.val
          · have h2j : 2 * j = lo.val := by omega
            have hel : (aeven1.val[0]'(by rw [aeven1.property]; decide)).val[j]'(by
                have := haev1_len 0 (by decide); omega) = v0 := by
              simp only [hel0, hev0'_v]
              exact list_getElem_set_eq ev0.val i1.val j v0 (by omega) hjeq.symm
            dsimp only; rw [hel, h2j]; exact ⟨hv0_c, hv0_fx⟩
          · have hel : (aeven1.val[0]'(by rw [aeven1.property]; decide)).val[j]'(by
                have := haev1_len 0 (by decide); omega) =
                (aeven.val[0]'(by rw [aeven.property]; decide)).val[j]'(by
                  have := haev 0 (by decide); omega) := by
              simp only [hel0, hev0'_v]
              exact (list_getElem_set_ne ev0.val i1.val j v0 (by omega) (Ne.symm hjeq)).trans (by cases hev0_eq; rfl)
            dsimp only; rw [hel]; exact hinv_ev j (by omega)
        obtain ⟨vxy', aeven', vtmp', hrest, h1, h2, h3, h4, h5, h6⟩ :=
          ih lo1 (by omega) vxy1 aeven1 vtmp1 hvxy1_len hvtmp1_len haev1_len hinv_xy1 hinv_tmp1 hinv_ev1
        refine ⟨vxy', aeven', vtmp', ?_, h1, h2, h3, h4, h5, h6⟩
        have hbody : f5w24_prover.BlockDomainF5.fill_block_loop0.body shared hi_pt
            { start := lo, «end» := dom.len } vxy aeven vtmp =
            Result.ok (ControlFlow.cont ({ start := lo1, «end» := dom.len }, vxy1, aeven1, vtmp1)) := by
          unfold f5w24_prover.BlockDomainF5.fill_block_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hc_get, bind_ok, hpt_eq, bind_ok, hxy_mut, prod_bind_ok,
              hmsq, bind_ok, hmdbl, bind_ok, hv0_sub, bind_ok,
              htmp_mut, prod_bind_ok, bind_lift, ite_eq_left heven,
              ha_mut, prod_bind_ok, bind_lift, hev0_mut, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
      · have hmod1 : lo.val % 2 = 1 := by
          have hne : (lo &&& 1#usize).val ≠ 0 := fun h => heven (UScalar.val_eq_imp _ _ h)
          rw [usize_and_one] at hne; omega
        have hinv_ev1 : ∀ (j : ℕ) (hj : 2 * j < lo1.val),
            let tw := (aeven.val[0]'(by rw [aeven.property]; decide)).val[j]'(by
              have := haev 0 (by decide); omega)
            CanonM31 tw ∧ absM31 tw = fibreX0 (start.val + 2 * j) := by
          intro j hj; exact hinv_ev j (by omega)
        obtain ⟨vxy', aeven', vtmp', hrest, h1, h2, h3, h4, h5, h6⟩ :=
          ih lo1 (by omega) vxy1 aeven vtmp1 hvxy1_len hvtmp1_len haev hinv_xy1 hinv_tmp1 hinv_ev1
        refine ⟨vxy', aeven', vtmp', ?_, h1, h2, h3, h4, h5, h6⟩
        have hbody : f5w24_prover.BlockDomainF5.fill_block_loop0.body shared hi_pt
            { start := lo, «end» := dom.len } vxy aeven vtmp =
            Result.ok (ControlFlow.cont ({ start := lo1, «end» := dom.len }, vxy1, aeven, vtmp1)) := by
          unfold f5w24_prover.BlockDomainF5.fill_block_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hc_get, bind_ok, hpt_eq, bind_ok, hxy_mut, prod_bind_ok,
              hmsq, bind_ok, hmdbl, bind_ok, hv0_sub, bind_ok,
              htmp_mut, prod_bind_ok, bind_lift, ite_eq_right heven]
        conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨vxy0, aeven0, vtmp0, hloop0_ok, hvxy0_len, hvtmp0_len, haev0_len, hxy0_inv, htmp0_inv, hev0_inv⟩ :=
    hloop0 len 0#usize (by change 0 + len = len; omega) dom.xy dom.lvl_even dom.lvl_tmp
      hshape.xy_len hshape.tmp_len hshape.even_len
      (fun _ hj => by change _ < 0 at hj; omega)
      (fun _ hj => by change _ < 0 at hj; omega)
      (fun _ hj => by change _ < 0 at hj; omega)
  -- Loop 1 inner: for depth d1 = d + 1 ∈ [1..7], halve vtmp into vtmp[0..len/2^d1) and dst_even[0..len/2^(d1+1))
  have hloop1_inner : ∀ (d : ℕ) (hd : d < 7) (next_len : Usize) (hnl : next_len.val = len / 2 ^ (d + 1))
      (v : alloc.vec.Vec M31) (dst : alloc.vec.Vec U32)
      (hv_len : v.val.length = len) (hdst_len : dst.val.length = len / 2 ^ (d + 2))
      (hv_inv : ∀ (j : ℕ) (hj : j < len / 2 ^ d),
        let t := v.val[j]'(by have := Nat.div_le_self len (2 ^ d); omega)
        CanonM31 t ∧ absM31 t = sqMap^[d] (fibreX0 (start.val + 2 ^ d * j))),
      ∃ v' dst',
        f5w24_prover.BlockDomainF5.fill_block_loop1_loop0 { start := 0#usize, «end» := next_len } v dst =
          Result.ok (v', dst') ∧
        ∃ hv'_l : v'.val.length = len,
        ∃ hdst'_l : dst'.val.length = len / 2 ^ (d + 2),
        (∀ (j : ℕ) (hj : j < len / 2 ^ (d + 1)),
          let t := v'.val[j]'(by have := Nat.div_le_self len (2 ^ (d + 1)); omega)
          CanonM31 t ∧ absM31 t = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 1) * j))) ∧
        (∀ (j : ℕ) (hj : j < len / 2 ^ (d + 2)),
          let tw := dst'.val[j]'(by omega)
          CanonM31 tw ∧ absM31 tw = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 2) * j))) := by
    intro d hd next_len hnl v0 dst0 hv0_l hdst0_l hv0_i
    have h2_div : 2 * (len / 2 ^ (d + 2)) = next_len.val := by
      rw [hnl]
      have hdvd2 : 2 ^ (d + 2) ∣ len :=
        (Nat.pow_dvd_pow 2 (by omega : d + 2 ≤ 8)).trans (by rcases hlen with rfl | rfl <;> decide)
      obtain ⟨q, hq⟩ := hdvd2
      have h1 : len / 2 ^ (d + 2) = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      have h2 : len / 2 ^ (d + 1) = 2 * q := by
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      rw [h1, h2]
    have h2_div_prev : 2 * next_len.val = len / 2 ^ d := by
      rw [hnl]
      have hdvd1 : 2 ^ (d + 1) ∣ len :=
        (Nat.pow_dvd_pow 2 (by omega : d + 1 ≤ 8)).trans (by rcases hlen with rfl | rfl <;> decide)
      obtain ⟨q, hq⟩ := hdvd1
      have h1 : len / 2 ^ (d + 1) = q := by rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      have h2 : len / 2 ^ d = 2 * q := by
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      rw [h1, h2]
    have haux : ∀ (k : ℕ) (j : Usize) (_ : j.val + k = next_len.val)
        (v : alloc.vec.Vec M31) (dst : alloc.vec.Vec U32)
        (hvl : v.val.length = len) (hdstl : dst.val.length = len / 2 ^ (d + 2))
        (_ : ∀ (m : ℕ) (hm : m < j.val),
          let t := v.val[m]'(by have := Nat.div_le_self len (2 ^ (d + 1)); omega)
          CanonM31 t ∧ absM31 t = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 1) * m)))
        (_ : ∀ (m : ℕ) (hm : j.val ≤ m ∧ m < len / 2 ^ d),
          let t := v.val[m]'(by have := Nat.div_le_self len (2 ^ d); omega)
          CanonM31 t ∧ absM31 t = sqMap^[d] (fibreX0 (start.val + 2 ^ d * m)))
        (_ : ∀ (m : ℕ) (hm : 2 * m < j.val),
          let tw := dst.val[m]'(by omega)
          CanonM31 tw ∧ absM31 tw = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 2) * m))),
        ∃ v' dst',
          f5w24_prover.BlockDomainF5.fill_block_loop1_loop0 { start := j, «end» := next_len } v dst =
            Result.ok (v', dst') ∧
          ∃ hv'_l : v'.val.length = len,
          ∃ hdst'_l : dst'.val.length = len / 2 ^ (d + 2),
          (∀ (m : ℕ) (hm : m < len / 2 ^ (d + 1)),
            let t := v'.val[m]'(by have := Nat.div_le_self len (2 ^ (d + 1)); omega)
            CanonM31 t ∧ absM31 t = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 1) * m))) ∧
          (∀ (m : ℕ) (hm : m < len / 2 ^ (d + 2)),
            let tw := dst'.val[m]'(by omega)
            CanonM31 tw ∧ absM31 tw = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 2) * m))) := by
      intro k; induction k with
      | zero =>
        intro j hj v dst hvl hdstl hdone _ hevd
        have hjeq : j = next_len := UScalar.val_eq_imp _ _ (by omega)
        refine ⟨v, dst, ?_, hvl, hdstl,
          fun m hm => hdone m (by omega),
          fun m hm => hevd m (by omega)⟩
        rw [hjeq]
        conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop1_loop0; rw [loop]
        have hbody : f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body
            { start := next_len, «end» := next_len } v dst = Result.ok (ControlFlow.done (v, dst)) := by
          unfold f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ k ih =>
        intro j hj v dst hvl hdstl hdone hrem hevd
        have hj_lt : j.val < next_len.val := by omega
        have hnl_le : next_len.val ≤ len := by rw [hnl]; exact Nat.div_le_self len _
        have h2j_lt : 2 * j.val < len / 2 ^ d := by omega
        have h2j_len : 2 * j.val < len := by
          have := Nat.div_le_self len (2 ^ d); omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
        have hj1 : j1.val = j.val + 1 := rfl
        have hnext := usize_step_next_lt_w j next_len hj_lt (by omega)
        let i2j := Usize.wrapping_mul 2#usize j
        have hi2j : i2j.val = 2 * j.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          change (2 * j.val) % 2 ^ UScalarTy.Usize.numBits = 2 * j.val
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let x2j := v.val[2 * j.val]'(by omega)
        have hx2j_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v i2j = Result.ok x2j := by
          rw [vec_index_usize_eq v i2j (by omega)]
          have hidx_eq : ∀ (a b : ℕ) (ha : a < v.val.length) (hb : b < v.val.length), a = b → v.val[a]'ha = v.val[b]'hb := by
            intro a b ha hb h; subst h; rfl
          exact congrArg Result.ok (hidx_eq i2j.val (2 * j.val) (by omega) (by omega) hi2j)
        obtain ⟨hx2j_c, hx2j_a⟩ := hrem (2 * j.val) ⟨by omega, h2j_lt⟩
        obtain ⟨msq, mdbl, nv, hmsq, hmdbl, hnv_sub, hnv_c, hnv_a⟩ := m31_sqMap_step x2j hx2j_c
        have hnv_fx : absM31 nv = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 1) * j.val)) := by
          rw [hnv_a, hx2j_a, ← Function.iterate_succ_apply' sqMap d]
          have harg : start.val + 2 ^ d * (2 * j.val) = start.val + 2 ^ (d + 1) * j.val := by rw [pow_succ]; ring
          rw [harg]
        obtain ⟨_, back_v, hv_mut, _, hv_back⟩ := vec_index_mut_usize_ok v j (by omega)
        let v1 := back_v nv
        have hv1_v : v1.val = v.val.set j.val nv := hv_back _
        have hv1_l : v1.val.length = len := by rw [hv1_v, List.length_set, hvl]
        have hdone1 : ∀ (m : ℕ) (hm : m < j1.val),
            let t := v1.val[m]'(by have := Nat.div_le_self len (2 ^ (d + 1)); omega)
            CanonM31 t ∧ absM31 t = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 1) * m)) := by
          intro m hm
          by_cases heq : m = j.val
          · have hel : v1.val[m]'(by have := Nat.div_le_self len (2 ^ (d + 1)); omega) = nv := by
              simp only [hv1_v]
              exact list_getElem_set_eq v.val j.val m nv (by omega) heq.symm
            dsimp only; rw [hel, heq]; exact ⟨hnv_c, hnv_fx⟩
          · have hel : v1.val[m]'(by have := Nat.div_le_self len (2 ^ (d + 1)); omega) =
                v.val[m]'(by have := Nat.div_le_self len (2 ^ (d + 1)); omega) := by
              simp only [hv1_v]
              exact list_getElem_set_ne v.val j.val m nv (by have := Nat.div_le_self len (2 ^ (d + 1)); omega) (Ne.symm heq)
            dsimp only; rw [hel]; exact hdone m (by omega)
        have hrem1 : ∀ (m : ℕ) (hm : j1.val ≤ m ∧ m < len / 2 ^ d),
            let t := v1.val[m]'(by have := Nat.div_le_self len (2 ^ d); omega)
            CanonM31 t ∧ absM31 t = sqMap^[d] (fibreX0 (start.val + 2 ^ d * m)) := by
          intro m hm
          have hel : v1.val[m]'(by have := Nat.div_le_self len (2 ^ d); omega) =
              v.val[m]'(by have := Nat.div_le_self len (2 ^ d); omega) := by
            simp only [hv1_v]
            exact list_getElem_set_ne v.val j.val m nv (by have := Nat.div_le_self len (2 ^ d); omega) (by omega)
          dsimp only; rw [hel]; exact hrem m ⟨by omega, hm.2⟩
        by_cases hev : (j &&& 1#usize) = 0#usize
        · have hmod0 : j.val % 2 = 0 := by rw [← usize_and_one, hev]; rfl
          let idx := Usize.wrapping_shr j 1#u32
          have hidx : idx.val = j.val / 2 := usize_shr_val j 1#u32 (by decide)
          have hidx_lt : idx.val < dst.val.length := by omega
          obtain ⟨_, back_dst, hdst_mut, _, hdst_back⟩ := vec_index_mut_usize_ok dst idx hidx_lt
          let dst1 := back_dst nv
          have hdst1_v : dst1.val = dst.val.set idx.val nv := hdst_back _
          have hdst1_l : dst1.val.length = len / 2 ^ (d + 2) := by rw [hdst1_v, List.length_set, hdstl]
          have hevd1 : ∀ (m : ℕ) (hm : 2 * m < j1.val),
              let tw := dst1.val[m]'(by omega)
              CanonM31 tw ∧ absM31 tw = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 2) * m)) := by
            intro m hm
            by_cases hmeq : m = idx.val
            · have h2m : 2 * m = j.val := by omega
              have hel : dst1.val[m]'(by omega) = nv := by
                simp only [hdst1_v]
                exact list_getElem_set_eq dst.val idx.val m nv hidx_lt hmeq.symm
              dsimp only; rw [hel]; refine ⟨hnv_c, ?_⟩
              rw [hnv_fx]
              have harg : start.val + 2 ^ (d + 1) * j.val = start.val + 2 ^ (d + 2) * m := by
                rw [← h2m, show 2 ^ (d + 2) = 2 ^ (d + 1) * 2 by rw [pow_succ]]; ring
              rw [harg]
            · have hel : dst1.val[m]'(by omega) = dst.val[m]'(by omega) := by
                simp only [hdst1_v]
                exact list_getElem_set_ne dst.val idx.val m nv (by omega) (Ne.symm hmeq)
              dsimp only; rw [hel]; exact hevd m (by omega)
          obtain ⟨v', dst', hrest, h1, h2, h3, h4⟩ :=
            ih j1 (by omega) v1 dst1 hv1_l hdst1_l hdone1 hrem1 hevd1
          refine ⟨v', dst', ?_, h1, h2, h3, h4⟩
          have hbody : f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body
              { start := j, «end» := next_len } v dst =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := next_len }, v1, dst1)) := by
            unfold f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [bind_lift, hx2j_get, bind_ok, hmsq, bind_ok, hmdbl, bind_ok, hnv_sub, bind_ok,
                hv_mut, prod_bind_ok, bind_lift, ite_eq_left hev, bind_lift, hdst_mut, prod_bind_ok]
          conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop1_loop0; rw [loop]
          dsimp only; rw [hbody, bind_ok]; exact hrest
        · have hmod1 : j.val % 2 = 1 := by
            have hne : (j &&& 1#usize).val ≠ 0 := fun h => hev (UScalar.val_eq_imp _ _ h)
            rw [usize_and_one] at hne; omega
          have hevd1 : ∀ (m : ℕ) (hm : 2 * m < j1.val),
              let tw := dst.val[m]'(by omega)
              CanonM31 tw ∧ absM31 tw = sqMap^[d + 1] (fibreX0 (start.val + 2 ^ (d + 2) * m)) := by
            intro m hm; exact hevd m (by omega)
          obtain ⟨v', dst', hrest, h1, h2, h3, h4⟩ :=
            ih j1 (by omega) v1 dst hv1_l hdstl hdone1 hrem1 hevd1
          refine ⟨v', dst', ?_, h1, h2, h3, h4⟩
          have hbody : f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body
              { start := j, «end» := next_len } v dst =
              Result.ok (ControlFlow.cont ({ start := j1, «end» := next_len }, v1, dst)) := by
            unfold f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body
            rw [hnext, prod_bind_ok]; dsimp only
            rw [bind_lift, hx2j_get, bind_ok, hmsq, bind_ok, hmdbl, bind_ok, hnv_sub, bind_ok,
                hv_mut, prod_bind_ok, bind_lift, ite_eq_right hev]
          conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop1_loop0; rw [loop]
          dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux next_len.val 0#usize (by change 0 + next_len.val = next_len.val; omega)
      v0 dst0 hv0_l hdst0_l
      (fun _ hm => by change _ < 0 at hm; omega)
      (fun m hm => hv0_i m hm.2)
      (fun _ hm => by change _ < 0 at hm; omega)
  -- Loop 1 outer: d = 0..6 fills lvl_even[1..7]
  have hloop1 : ∀ (k : ℕ) (d : Usize) (_ : d.val + k = 7)
      (aeven : Array (alloc.vec.Vec U32) 8#usize) (vtmp : alloc.vec.Vec M31) (cur_len : Usize)
      (_ : cur_len.val = len / 2 ^ d.val)
      (hvtmp : vtmp.val.length = len)
      (haev : ∀ (r : ℕ) (hr : r < 8), (aeven.val[r]'(by rw [aeven.property]; exact hr)).val.length = len / 2 ^ (r + 1))
      (_ : ∀ (j : ℕ) (hj : j < len / 2 ^ d.val),
        let t := vtmp.val[j]'(by have := Nat.div_le_self len (2 ^ d.val); omega)
        CanonM31 t ∧ absM31 t = sqMap^[d.val] (fibreX0 (start.val + 2 ^ d.val * j)))
      (_ : ∀ (r : ℕ) (hr : r ≤ d.val) (hr8 : r < 8) (j : ℕ) (hj : j < len / 2 ^ (r + 1)),
        let tw := (aeven.val[r]'(by rw [aeven.property]; exact hr8)).val[j]'(by
          have := haev r hr8; omega)
        CanonM31 tw ∧ absM31 tw = sqMap^[r] (fibreX0 (start.val + 2 ^ (r + 1) * j))),
      ∃ aeven' vtmp',
        f5w24_prover.BlockDomainF5.fill_block_loop1 { start := d, «end» := 7#usize } aeven vtmp cur_len =
          Result.ok (aeven', vtmp') ∧
        ∃ _ : vtmp'.val.length = len,
        ∃ haev' : (∀ (r : ℕ) (hr : r < 8), (aeven'.val[r]'(by rw [aeven'.property]; exact hr)).val.length = len / 2 ^ (r + 1)),
        (∀ (r : ℕ) (hr : r < 8) (j : ℕ) (hj : j < len / 2 ^ (r + 1)),
          let tw := (aeven'.val[r]'(by rw [aeven'.property]; exact hr)).val[j]'(by
            have := haev' r hr; omega)
          CanonM31 tw ∧ absM31 tw = sqMap^[r] (fibreX0 (start.val + 2 ^ (r + 1) * j))) := by
    intro k; induction k with
    | zero =>
      intro d hd aeven vtmp cur_len _ hvtmp haev _ hinv
      have hdeq : d = 7#usize := UScalar.val_eq_imp _ _ (by change d.val = 7; omega)
      refine ⟨aeven, vtmp, ?_, hvtmp, haev, fun r hr => hinv r (by omega) hr⟩
      rw [hdeq]
      conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop1; rw [loop]
      have hbody : f5w24_prover.BlockDomainF5.fill_block_loop1.body
          { start := 7#usize, «end» := 7#usize } aeven vtmp cur_len =
          Result.ok (ControlFlow.done (aeven, vtmp)) := by
        unfold f5w24_prover.BlockDomainF5.fill_block_loop1.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro d hd aeven vtmp cur_len hcur hvtmp haev htmp_inv hev_inv
      have hd_lt : d.val < 7 := by omega
      let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_w _ (by omega))
      have hd1 : d1.val = d.val + 1 := rfl
      have hnext := usize_step_next_lt_w d 7#usize (by change d.val < 7; exact hd_lt) (by decide)
      let next_len := Usize.wrapping_shr cur_len 1#u32
      have hnl : next_len.val = len / 2 ^ (d.val + 1) := by
        rw [usize_shr_val cur_len 1#u32 (by decide), hcur, pow_succ, ← Nat.div_div_eq_div_mul]; rfl
      let i_d1 := Usize.wrapping_add d 1#usize
      have hi_d1 : i_d1.val = d.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        change (d.val + 1) % 2 ^ UScalarTy.Usize.numBits = d.val + 1
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      obtain ⟨dst, back_a, ha_mut, hdst_eq, ha_back⟩ := array_index_mut_usize_ok aeven i_d1 (by change i_d1.val < 8; omega)
      have hdst_len : dst.val.length = len / 2 ^ (d.val + 2) := by
        rw [hdst_eq]
        have := haev i_d1.val (by omega)
        simpa only [hi_d1] using this
      obtain ⟨vtmp1, dst1, hin_ok, hvtmp1_l, hdst1_l, htmp1_inv, hdst1_inv⟩ :=
        hloop1_inner d.val hd_lt next_len hnl vtmp dst hvtmp hdst_len htmp_inv
      let aeven1 := back_a dst1
      have haeven1_v : aeven1.val = aeven.val.set i_d1.val dst1 := ha_back _
      have haev1_len : ∀ (r : ℕ) (hr : r < 8), (aeven1.val[r]'(by rw [aeven1.property]; exact hr)).val.length = len / 2 ^ (r + 1) := by
        intro r hr
        by_cases hreq : r = i_d1.val
        · have hel : aeven1.val[r]'(by rw [aeven1.property]; exact hr) = dst1 := by
            simp only [haeven1_v]
            exact list_getElem_set_eq aeven.val i_d1.val r dst1 (by rw [aeven.property]; change i_d1.val < 8; omega) hreq.symm
          rw [hel, hdst1_l, hreq, hi_d1]
        · have hel : aeven1.val[r]'(by rw [aeven1.property]; exact hr) = aeven.val[r]'(by rw [aeven.property]; exact hr) := by
            simp only [haeven1_v]
            exact list_getElem_set_ne aeven.val i_d1.val r dst1 (by rw [aeven.property]; exact hr) (Ne.symm hreq)
          rw [hel]; exact haev r hr
      have hev1_inv : ∀ (r : ℕ) (hr : r ≤ d1.val) (hr8 : r < 8) (j : ℕ) (hj : j < len / 2 ^ (r + 1)),
          let tw := (aeven1.val[r]'(by rw [aeven1.property]; exact hr8)).val[j]'(by
            have := haev1_len r hr8; omega)
          CanonM31 tw ∧ absM31 tw = sqMap^[r] (fibreX0 (start.val + 2 ^ (r + 1) * j)) := by
        intro r hr hr8 j hj
        by_cases hreq : r = d.val + 1
        · have hel : aeven1.val[r]'(by rw [aeven1.property]; exact hr8) = dst1 := by
            simp only [haeven1_v]
            exact list_getElem_set_eq aeven.val i_d1.val r dst1 (by rw [aeven.property]; change i_d1.val < 8; omega) (by omega)
          have htw_eq : (aeven1.val[r]'(by rw [aeven1.property]; exact hr8)).val[j]'(by have := haev1_len r hr8; omega) =
              dst1.val[j]'(by rw [hdst1_l, show d.val + 2 = r + 1 by omega]; exact hj) := by
            simp only [hel]
          dsimp only; rw [htw_eq]
          have hres := hdst1_inv j (by rw [show d.val + 2 = r + 1 by omega]; exact hj)
          simpa only [hreq] using hres
        · have hel : aeven1.val[r]'(by rw [aeven1.property]; exact hr8) = aeven.val[r]'(by rw [aeven.property]; exact hr8) := by
            simp only [haeven1_v]
            exact list_getElem_set_ne aeven.val i_d1.val r dst1 (by rw [aeven.property]; exact hr8) (by omega)
          have htw_eq : (aeven1.val[r]'(by rw [aeven1.property]; exact hr8)).val[j]'(by have := haev1_len r hr8; omega) =
              (aeven.val[r]'(by rw [aeven.property]; exact hr8)).val[j]'(by have := haev r hr8; omega) := by
            simp only [hel]
          dsimp only; rw [htw_eq]; exact hev_inv r (by omega) hr8 j hj
      obtain ⟨aeven', vtmp', hrest, h1, h2, h3⟩ :=
        ih d1 (by omega) aeven1 vtmp1 next_len (by rw [hd1]; exact hnl)
          hvtmp1_l haev1_len (by simpa [hd1] using htmp1_inv) hev1_inv
      refine ⟨aeven', vtmp', ?_, h1, h2, h3⟩
      have hbody : f5w24_prover.BlockDomainF5.fill_block_loop1.body
          { start := d, «end» := 7#usize } aeven vtmp cur_len =
          Result.ok (ControlFlow.cont ({ start := d1, «end» := 7#usize }, aeven1, vtmp1, next_len)) := by
        unfold f5w24_prover.BlockDomainF5.fill_block_loop1.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, bind_lift, ha_mut, prod_bind_ok, hin_ok, prod_bind_ok]
      conv_lhs => unfold f5w24_prover.BlockDomainF5.fill_block_loop1; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨aeven1, vtmp1, hloop1_ok, hvtmp1_l, haev1_len, hev1_inv⟩ :=
    hloop1 7 0#usize (by change 0 + 7 = 7; rfl) aeven0 vtmp0 dom.len
      (by rw [hshape.len_eq]; simp) hvtmp0_len haev0_len
      (by intro j hj; simpa using htmp0_inv j (by simpa using hj))
      (by intro r hr _ j hj; have hr0 : r = 0 := by change r ≤ 0 at hr; omega
          subst hr0; simpa using hev0_inv j (by simpa using hj))
  refine ⟨{ dom with xy := vxy0, lvl_even := aeven1, lvl_tmp := vtmp1 }, ?_, ?_⟩
  · unfold f5w24_prover.BlockDomainF5.fill_block
    rw [hgn, bind_ok, bind_lift, hrb, bind_ok, bind_lift, bind_lift, bind_lift,
        show U64.wrapping_mul 512#u64 (U64.wrapping_shr (UScalar.cast .U64 rb_u32) 11#u32) = exp64 from rfl,
        hhi_eq, bind_ok, hloop0_ok, prod_bind_ok]
    change (do let (a1, v2) ← f5w24_prover.BlockDomainF5.fill_block_loop1
                 ({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Usize) aeven0 vtmp0 dom.len
               Result.ok ({ len := dom.len, xy := vxy0, lvl_even := a1, lvl_tmp := v2 } : f5w24_prover.BlockDomainF5)) = _
    rw [hloop1_ok]; simp [Bind.bind]
  · exact ⟨⟨hshape.len_eq, hvxy0_len, hvtmp1_l, haev1_len⟩, hxy0_inv, hev1_inv⟩

/-! ### 5. 8-Stage Circle FFT (`eval_256_m31x4`) Refinement -/

/-- Suffix product of `Concrete.line` starting at bit `d` (of length `8 - d`). -/
def lineTail (x0 : M) (d r : ℕ) : M :=
  ∏ k ∈ Finset.Ico d 8, if r.testBit (k - d) then sqMap^[k] x0 else 1

theorem lineTail_zero (x0 : M) (r : ℕ) :
    lineTail x0 0 r = V2.ZK3.Concrete.line x0 r 8 := by
  unfold lineTail V2.ZK3.Concrete.line sqMap
  have hIco : Finset.Ico 0 8 = Finset.range 8 := rfl
  rw [hIco]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Nat.sub_zero]

theorem lineTail_seven_zero (x0 : M) : lineTail x0 7 0 = 1 := by
  unfold lineTail
  have h7 : Finset.Ico 7 8 = {7} := by decide
  rw [h7, Finset.prod_singleton]; simp

theorem lineTail_seven_one (x0 : M) : lineTail x0 7 1 = sqMap^[7] x0 := by
  unfold lineTail
  have h7 : Finset.Ico 7 8 = {7} := by decide
  rw [h7, Finset.prod_singleton]; simp

private theorem testBit_two_mul_zero' (q : ℕ) : (2 * q).testBit 0 = false := by
  simp [Nat.testBit, Nat.shiftRight_zero]

private theorem testBit_two_mul_add_one_zero' (q : ℕ) : (2 * q + 1).testBit 0 = true := by
  simp [Nat.testBit, Nat.shiftRight_zero]

private theorem testBit_two_mul_shift (q t : ℕ) (ht : 0 < t) :
    (2 * q).testBit t = q.testBit (t - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.succ_sub_one]
  rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

private theorem testBit_two_mul_add_one_shift (q t : ℕ) (ht : 0 < t) :
    (2 * q + 1).testBit t = q.testBit (t - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨m, rfl⟩
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.succ_sub_one]
  have hdiv : (2 * q + 1) / 2 ^ (m + 1) = q / 2 ^ m := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * q + 1) / 2 = q by omega]
  rw [hdiv]

theorem lineTail_two_mul (x0 : M) (d q : ℕ) (hd : d < 7) :
    lineTail x0 d (2 * q) = lineTail x0 (d + 1) q := by
  unfold lineTail
  have hins : Finset.Ico d 8 = insert d (Finset.Ico (d + 1) 8) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hins, Finset.prod_insert (by simp)]
  simp only [Nat.sub_self, testBit_two_mul_zero', Bool.false_eq_true, ↓reduceIte, one_mul]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  rw [testBit_two_mul_shift q (k - d) (by omega), show k - d - 1 = k - (d + 1) by omega]

theorem lineTail_two_mul_add_one (x0 : M) (d q : ℕ) (hd : d < 7) :
    lineTail x0 d (2 * q + 1) = sqMap^[d] x0 * lineTail x0 (d + 1) q := by
  unfold lineTail
  have hins : Finset.Ico d 8 = insert d (Finset.Ico (d + 1) 8) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hins, Finset.prod_insert (by simp)]
  simp only [Nat.sub_self, testBit_two_mul_add_one_zero', ↓reduceIte]
  apply congrArg (sqMap^[d] x0 * ·)
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  rw [testBit_two_mul_add_one_shift q (k - d) (by omega), show k - d - 1 = k - (d + 1) by omega]

/-- Exact mathematical value at stage `d ∈ [0..7]`, group `g < 2^d`, position `p < len / 2^d`. -/
def fftStageVal (c : ℕ → M) (start d g p : ℕ) : M :=
  ∑ r ∈ Finset.range (2 ^ (8 - d)),
    c (V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ d * r) *
      lineTail (fibreX0 (start + 2 ^ d * p)) d r

private theorem sum_range_two_mul {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ r ∈ Finset.range (2 * n), f r =
      (∑ q ∈ Finset.range n, f (2 * q)) + ∑ q ∈ Finset.range n, f (2 * q + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
    abel

theorem fftStageVal_seven_even (c : ℕ → M) (start g j : ℕ) :
    fftStageVal c start 7 g (2 * j) =
      c (bitRev8 (2 * g)) + c (bitRev8 (2 * g + 1)) * sqMap^[7] (fibreX0 (start + 256 * j)) := by
  unfold fftStageVal
  rw [show 2 ^ (8 - 7) = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  rw [lineTail_seven_zero, lineTail_seven_one, mul_one, mul_zero, add_zero, mul_one]
  have h0 : bitRev8 (2 * g) = V2.ZK3.Honest.Trial.Domain.rev 7 g := domain_rev_mul_two 7 g
  have h1 : bitRev8 (2 * g + 1) = 2 ^ 7 + V2.ZK3.Honest.Trial.Domain.rev 7 g := domain_rev_mul_two_add_one 7 g
  rw [h0, h1, add_comm (2 ^ 7), show 2 ^ 7 * (2 * j) = 256 * j by ring]

theorem fftStageVal_seven_odd (c : ℕ → M) (start g j : ℕ) (hdvd : 256 ∣ start) :
    fftStageVal c start 7 g (2 * j + 1) =
      c (bitRev8 (2 * g)) - c (bitRev8 (2 * g + 1)) * sqMap^[7] (fibreX0 (start + 256 * j)) := by
  obtain ⟨q0, rfl⟩ := hdvd
  unfold fftStageVal
  rw [show 2 ^ (8 - 7) = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  rw [lineTail_seven_zero, lineTail_seven_one, mul_one, mul_zero, add_zero, mul_one]
  have h0 : bitRev8 (2 * g) = V2.ZK3.Honest.Trial.Domain.rev 7 g := domain_rev_mul_two 7 g
  have h1 : bitRev8 (2 * g + 1) = 2 ^ 7 + V2.ZK3.Honest.Trial.Domain.rev 7 g := domain_rev_mul_two_add_one 7 g
  have hflip : sqMap^[7] (fibreX0 (256 * q0 + 2 ^ 7 * (2 * j + 1))) =
      -(sqMap^[7] (fibreX0 (256 * q0 + 256 * j))) := by
    have e1 : 256 * q0 + 2 ^ 7 * (2 * j + 1) = 2 ^ 7 * (2 * (q0 + j) + 1) := by ring
    have e2 : 256 * q0 + 256 * j = 2 ^ 7 * (2 * (q0 + j)) := by ring
    rw [e1, e2]; exact sqMap_iter_fibreX0_flip_self 7 (q0 + j) (by decide)
  rw [h0, h1, add_comm (2 ^ 7), hflip]; ring

theorem fftStageVal_step_even (c : ℕ → M) (start d g j : ℕ) (hd : d < 7) :
    fftStageVal c start d g (2 * j) =
      fftStageVal c start (d + 1) (2 * g) j +
        fftStageVal c start (d + 1) (2 * g + 1) j *
          sqMap^[d] (fibreX0 (start + 2 ^ (d + 1) * j)) := by
  unfold fftStageVal
  have hpow : 2 ^ (8 - d) = 2 * 2 ^ (8 - (d + 1)) := by
    rw [show 8 - d = (8 - (d + 1)) + 1 by omega, pow_succ']
  rw [hpow, sum_range_two_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl; intro q _
    rw [domain_rev_mul_two, lineTail_two_mul _ d q hd]
    have hc : V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ d * (2 * q) =
        V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ (d + 1) * q := by rw [pow_succ]; ring
    have hx : start + 2 ^ d * (2 * j) = start + 2 ^ (d + 1) * j := by rw [pow_succ]; ring
    rw [hc, hx]
  · apply Finset.sum_congr rfl; intro q _
    rw [domain_rev_mul_two_add_one, lineTail_two_mul_add_one _ d q hd]
    have hc : V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ d * (2 * q + 1) =
        2 ^ d + V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ (d + 1) * q := by rw [pow_succ]; ring
    have hx : start + 2 ^ d * (2 * j) = start + 2 ^ (d + 1) * j := by rw [pow_succ]; ring
    rw [hc, hx]; ring

theorem fftStageVal_step_odd (c : ℕ → M) (start d g j : ℕ) (hd : d < 7) (hdvd : 256 ∣ start) :
    fftStageVal c start d g (2 * j + 1) =
      fftStageVal c start (d + 1) (2 * g) j -
        fftStageVal c start (d + 1) (2 * g + 1) j *
          sqMap^[d] (fibreX0 (start + 2 ^ (d + 1) * j)) := by
  have hdvd_d1 : 2 ^ (d + 1) ∣ start :=
    (Nat.pow_dvd_pow 2 (by omega : d + 1 ≤ 8)).trans hdvd
  obtain ⟨q0, rfl⟩ := hdvd_d1
  unfold fftStageVal
  have hpow : 2 ^ (8 - d) = 2 * 2 ^ (8 - (d + 1)) := by
    rw [show 8 - d = (8 - (d + 1)) + 1 by omega, pow_succ']
  rw [hpow, sum_range_two_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have he1 : 2 ^ (d + 1) * q0 + 2 ^ d * (2 * j + 1) = 2 ^ d * (2 * (q0 + j) + 1) := by
    rw [pow_succ]; ring
  have he2 : 2 ^ (d + 1) * q0 + 2 ^ (d + 1) * j = 2 ^ d * (2 * (q0 + j)) := by
    rw [pow_succ]; ring
  have hltail_inv : ∀ q : ℕ,
      lineTail (fibreX0 (2 ^ (d + 1) * q0 + 2 ^ d * (2 * j + 1))) (d + 1) q =
        lineTail (fibreX0 (2 ^ (d + 1) * q0 + 2 ^ (d + 1) * j)) (d + 1) q := by
    intro q; unfold lineTail
    apply Finset.prod_congr rfl; intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [he1, he2, sqMap_iter_fibreX0_invariant d k (q0 + j) (by omega) hk.2]
  have hflip : sqMap^[d] (fibreX0 (2 ^ (d + 1) * q0 + 2 ^ d * (2 * j + 1))) =
      -(sqMap^[d] (fibreX0 (2 ^ (d + 1) * q0 + 2 ^ (d + 1) * j))) := by
    rw [he1, he2]; exact sqMap_iter_fibreX0_flip_self d (q0 + j) (by omega)
  congr 1
  · apply Finset.sum_congr rfl; intro q _
    rw [domain_rev_mul_two, lineTail_two_mul _ d q hd, hltail_inv]
    have hc : V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ d * (2 * q) =
        V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ (d + 1) * q := by rw [pow_succ]; ring
    rw [hc]
  · apply Finset.sum_congr rfl; intro q _
    rw [domain_rev_mul_two_add_one, lineTail_two_mul_add_one _ d q hd, hltail_inv, hflip]
    have hc : V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ d * (2 * q + 1) =
        2 ^ d + V2.ZK3.Honest.Trial.Domain.rev d g + 2 ^ (d + 1) * q := by rw [pow_succ]; ring
    rw [hc]; ring

theorem fftStageVal_zero (c : ℕ → M) (start lo : ℕ) :
    fftStageVal c start 0 0 lo =
      ∑ r : Fin 256, c r.val * V2.ZK3.Concrete.line (fibreX0 (start + lo)) r.val 8 := by
  unfold fftStageVal
  rw [Fin.sum_univ_eq_sum_range (fun r => c r * V2.ZK3.Concrete.line (fibreX0 (start + lo)) r 8) 256]
  apply Finset.sum_congr rfl; intro r _
  simp [V2.ZK3.Honest.Trial.Domain.rev, lineTail_zero]

theorem slice_update_ok {T : Type} (s : Slice T) (i : Usize) (v : T) (hi : i.val < s.val.length) :
    ∃ s' : Slice T, Slice.update s i v = Result.ok s' ∧ s'.val = s.val.set i.val v := by
  simp [Slice.update, hi]

theorem slice_subslice_ok {T : Type} (s : Slice T) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ sub : Slice T,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } =
        Result.ok sub ∧
      sub.val = s.val.slice a.val b.val := by
  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.length, hab, hb]

theorem slice_subslice_mut_ok {T : Type} (s : Slice T) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ sub : Slice T, ∃ back : Slice T → Slice T,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } =
        Result.ok (sub, back) ∧
      sub.val = s.val.slice a.val b.val ∧
      ∀ sub' : Slice T, sub'.val.length = b.val - a.val →
        (back sub').val = s.val.take a.val ++ sub'.val ++ s.val.drop b.val := by
  simp [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Slice.length, hab, hb]
  intro sub' hsub'
  have hle : sub'.val.length ≤ s.val.length - a.val := by omega
  have heq : a.val + sub'.val.length = b.val := by omega
  simp [List.setSlice!, List.append_assoc, hle, heq]

theorem list_length_slice {T : Type} (l : List T) (a b : ℕ)
    (_hab : a ≤ b) (hb : b ≤ l.length) :
    (l.slice a b).length = b - a := by
  simp [List.slice, List.length_take, List.length_drop]; omega

theorem list_getElem_slice {T : Type} (l : List T) (a b k : ℕ)
    (hab : a ≤ b) (hb : b ≤ l.length) (hk : k < b - a) :
    (l.slice a b)[k]'(by rw [list_length_slice l a b hab hb]; exact hk) = l[a + k]'(by omega) := by
  simp [List.slice, List.getElem_take, List.getElem_drop]

theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  have h1 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d ha
  have h2 : a * d + d = (a + 1) * d := by ring
  omega

theorem length_splice {T : Type} (l s : List T) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ l.length) (hs : s.length = b - a) :
    (l.take a ++ s ++ l.drop b).length = l.length := by
  simp only [List.length_append, List.length_take, List.length_drop, hs]
  omega

/-- Uniform refinement of `eval_256_m31x4.stage` for any `d ∈ [0..6]`. -/
private theorem eval_256_stage_refines
    (len start d : ℕ) (hlen : len = 256 ∨ len = 1024) (hdvd : len ∣ start) (hd : d < 7)
    (c : Fin 4 → ℕ → M)
    (nU dU : Usize) (hnU : nU.val = len) (hdU : dU.val = d)
    (tw : Slice U32) (htw_len : tw.val.length = len / 2 ^ (d + 1))
    (htw_eq : ∀ (j : ℕ) (hj : j < len / 2 ^ (d + 1)),
      let t := tw.val[j]'(by omega)
      CanonM31 t ∧ absM31 t = sqMap^[d] (fibreX0 (start + 2 ^ (d + 1) * j)))
    (src dst : Slice M31x4) (hsrc_len : src.val.length = len) (hdst_len : dst.val.length = len)
    (hsrc_inv : ∀ (g p : ℕ) (hg : g < 2 ^ (d + 1)) (hp : p < len / 2 ^ (d + 1)),
      let idx := g * (len / 2 ^ (d + 1)) + p
      have hidx : idx < src.val.length := by
        rw [hsrc_len]
        have hmul : 2 ^ (d + 1) * (len / 2 ^ (d + 1)) = len :=
          Nat.mul_div_cancel' ((Nat.pow_dvd_pow 2 (by omega : d + 1 ≤ 8)).trans (by rcases hlen with rfl | rfl <;> omega))
        rw [← hmul]; exact mul_add_lt_mul hg hp
      CanonM31x4 (src.val[idx]'hidx) ∧
        ∀ l : Fin 4, absM31x4 (src.val[idx]'hidx) l = fftStageVal (c l) start (d + 1) g p) :
    ∃ dst' : Slice M31x4,
      f5w24_prover.BlockDomainF5.eval_256_m31x4.stage nU dU tw src dst = Result.ok dst' ∧
      ∃ hdst'_l : dst'.val.length = len,
      ∀ (g p : ℕ) (hg : g < 2 ^ d) (hp : p < len / 2 ^ d),
        let idx := g * (len / 2 ^ d) + p
        have hidx : idx < dst'.val.length := by
          rw [hdst'_l]
          have hmul : 2 ^ d * (len / 2 ^ d) = len :=
            Nat.mul_div_cancel' ((Nat.pow_dvd_pow 2 (by omega : d ≤ 8)).trans (by rcases hlen with rfl | rfl <;> omega))
          rw [← hmul]; exact mul_add_lt_mul hg hp
        CanonM31x4 (dst'.val[idx]'hidx) ∧
          ∀ l : Fin 4, absM31x4 (dst'.val[idx]'hidx) l = fftStageVal (c l) start d g p := by
  have h256_start : 256 ∣ start := by
    rcases hlen with rfl | rfl
    · exact hdvd
    · exact (by decide : 256 ∣ 1024).trans hdvd
  have hpow_dvd_d : 2 ^ d ∣ len :=
    (Nat.pow_dvd_pow 2 (by omega : d ≤ 8)).trans (by rcases hlen with rfl | rfl <;> omega)
  have hpow_dvd_d1 : 2 ^ (d + 1) ∣ len :=
    (Nat.pow_dvd_pow 2 (by omega : d + 1 ≤ 8)).trans (by rcases hlen with rfl | rfl <;> omega)
  have hchunk_eq : len / 2 ^ d = 2 * (len / 2 ^ (d + 1)) := by
    obtain ⟨q, hq⟩ := hpow_dvd_d1
    have h1 : len / 2 ^ d = 2 * q := by
      rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos d)]
    have h2 : len / 2 ^ (d + 1) = q := by
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos (d + 1))]
    rw [h1, h2]
  have hmul_chunk : 2 ^ d * (len / 2 ^ d) = len := Nat.mul_div_cancel' hpow_dvd_d
  have hmul_half : 2 ^ (d + 1) * (len / 2 ^ (d + 1)) = len := Nat.mul_div_cancel' hpow_dvd_d1
  have hlen_le : len ≤ 1024 := by omega
  have hhalf_le : len / 2 ^ (d + 1) ≤ len := Nat.div_le_self len _
  have hchunk_le : len / 2 ^ d ≤ len := Nat.div_le_self len _
  have h2d_le : 2 ^ d ≤ 128 := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : d ≤ 7); omega
  let d32 := UScalar.cast .U32 dU
  have hd32 : d32.val = d := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change dU.val < 2 ^ 32; omega), hdU]
  let num_groups := Usize.wrapping_shl 1#usize d32
  have hng : num_groups.val = 2 ^ d := by
    rw [usize_shl_val 1#usize d32 (by omega) (by rw [hd32]; change 1 * 2 ^ d ≤ 2 ^ 30; omega), hd32]
    change 1 * 2 ^ d = _; ring
  let chunk_len := Usize.wrapping_shr nU d32
  have hcl : chunk_len.val = len / 2 ^ d := by
    rw [usize_shr_val nU d32 (by omega), hnU, hd32]
  let half_len := Usize.wrapping_shr chunk_len 1#u32
  have hhl : half_len.val = len / 2 ^ (d + 1) := by
    rw [usize_shr_val chunk_len 1#u32 (by decide), hcl, pow_succ, ← Nat.div_div_eq_div_mul]; rfl
  -- Inner loop for a fixed group `g < 2^d`
  have hinner : ∀ (g : ℕ) (hg : g < 2 ^ d) (a b out : Slice M31x4)
      (ha_len : a.val.length = half_len.val) (hb_len : b.val.length = half_len.val)
      (hout_len : out.val.length = chunk_len.val)
      (ha_eq : ∀ (j : ℕ) (hj : j < half_len.val),
        CanonM31x4 (a.val[j]'(by omega)) ∧
          ∀ l : Fin 4, absM31x4 (a.val[j]'(by omega)) l = fftStageVal (c l) start (d + 1) (2 * g) j)
      (hb_eq : ∀ (j : ℕ) (hj : j < half_len.val),
        CanonM31x4 (b.val[j]'(by omega)) ∧
          ∀ l : Fin 4, absM31x4 (b.val[j]'(by omega)) l = fftStageVal (c l) start (d + 1) (2 * g + 1) j),
      ∃ out' : Slice M31x4,
        f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0 { start := 0#usize, «end» := half_len } tw a b out =
          Result.ok out' ∧
        ∃ hout'_l : out'.val.length = chunk_len.val,
        ∀ (p : ℕ) (hp : p < chunk_len.val),
          CanonM31x4 (out'.val[p]'(by omega)) ∧
            ∀ l : Fin 4, absM31x4 (out'.val[p]'(by omega)) l = fftStageVal (c l) start d g p := by
    intro g hg a b out0 ha_l hb_l hout0_l ha_i hb_i
    have haux : ∀ (k : ℕ) (j : Usize) (_ : j.val + k = half_len.val) (out : Slice M31x4)
        (hout_l : out.val.length = chunk_len.val)
        (_ : ∀ (p : ℕ) (hp : p < 2 * j.val),
          CanonM31x4 (out.val[p]'(by omega)) ∧
            ∀ l : Fin 4, absM31x4 (out.val[p]'(by omega)) l = fftStageVal (c l) start d g p),
        ∃ out' : Slice M31x4,
          f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0 { start := j, «end» := half_len } tw a b out =
            Result.ok out' ∧
          ∃ hout'_l : out'.val.length = chunk_len.val,
          ∀ (p : ℕ) (hp : p < chunk_len.val),
            CanonM31x4 (out'.val[p]'(by omega)) ∧
              ∀ l : Fin 4, absM31x4 (out'.val[p]'(by omega)) l = fftStageVal (c l) start d g p := by
      intro k; induction k with
      | zero =>
        intro j hj out hout_l hinv
        have hjeq : j = half_len := UScalar.val_eq_imp _ _ (by omega)
        subst hjeq
        refine ⟨out, ?_, hout_l, fun p hp => hinv p (by omega)⟩
        conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body tw a b
            { start := half_len, «end» := half_len } out = Result.ok (ControlFlow.done out) := by
          unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body
          rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ k ih =>
        intro j hj out hout_l hinv
        have hj_lt : j.val < half_len.val := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
        have hj1 : j1.val = j.val + 1 := rfl
        have hnext := usize_step_next_lt_w j half_len hj_lt (by omega)
        let aj := a.val[j.val]'(by omega)
        let bj := b.val[j.val]'(by omega)
        let twj := tw.val[j.val]'(by omega)
        have haj_get : Slice.index_usize a j = Result.ok aj := slice_index_usize_eq a j (by omega)
        have hbj_get : Slice.index_usize b j = Result.ok bj := slice_index_usize_eq b j (by omega)
        have htwj_get : Slice.index_usize tw j = Result.ok twj := slice_index_usize_eq tw j (by omega)
        obtain ⟨haj_c, haj_a⟩ := ha_i j.val hj_lt
        obtain ⟨hbj_c, hbj_a⟩ := hb_i j.val hj_lt
        obtain ⟨htwj_c, htwj_a⟩ := htw_eq j.val (by omega)
        obtain ⟨t, ht_eq, ht_c, ht_a⟩ := m31x4_mul_scalar_refines bj twj hbj_c htwj_c
        obtain ⟨mx1, hmx1_eq, hmx1_c, hmx1_a⟩ := m31x4_add_refines aj t haj_c ht_c
        obtain ⟨mx2, hmx2_eq, hmx2_c, hmx2_a⟩ := m31x4_sub_refines aj t haj_c ht_c
        let i1 := Usize.wrapping_mul 2#usize j
        have hi1 : i1.val = 2 * j.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          change (2 * j.val) % 2 ^ UScalarTy.Usize.numBits = 2 * j.val
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let i3 := Usize.wrapping_add i1 1#usize
        have hi3 : i3.val = 2 * j.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi1]
          change (2 * j.val + 1) % 2 ^ UScalarTy.Usize.numBits = 2 * j.val + 1
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        obtain ⟨out1, hout1_eq, hout1_v⟩ := slice_update_ok out i1 mx1 (by omega)
        have hout1_l : out1.val.length = chunk_len.val := by rw [hout1_v, List.length_set, hout_l]
        obtain ⟨out2, hout2_eq, hout2_v⟩ := slice_update_ok out1 i3 mx2 (by omega)
        have hout2_l : out2.val.length = chunk_len.val := by rw [hout2_v, List.length_set, hout1_l]
        have hinv2 : ∀ (p : ℕ) (hp : p < 2 * j1.val),
            CanonM31x4 (out2.val[p]'(by omega)) ∧
              ∀ l : Fin 4, absM31x4 (out2.val[p]'(by omega)) l = fftStageVal (c l) start d g p := by
          intro p hp
          by_cases hp1 : p = 2 * j.val + 1
          · have hel : out2.val[p]'(by omega) = mx2 := by
              simp only [hout2_v]
              exact list_getElem_set_eq out1.val i3.val p mx2 (by omega) (by omega)
            rw [hel, hp1]; refine ⟨hmx2_c, fun l => ?_⟩
            rw [hmx2_a, haj_a, ht_a, hbj_a, htwj_a, ← fftStageVal_step_odd (c l) start d g j.val hd h256_start]
          · by_cases hp0 : p = 2 * j.val
            · have hel : out2.val[p]'(by omega) = mx1 := by
                simp only [hout2_v]
                rw [list_getElem_set_ne out1.val i3.val p mx2 (by omega) (by omega)]
                simp only [hout1_v]
                exact list_getElem_set_eq out.val i1.val p mx1 (by omega) (by omega)
              rw [hel, hp0]; refine ⟨hmx1_c, fun l => ?_⟩
              rw [hmx1_a, haj_a, ht_a, hbj_a, htwj_a, ← fftStageVal_step_even (c l) start d g j.val hd]
            · have hel : out2.val[p]'(by omega) = out.val[p]'(by omega) := by
                simp only [hout2_v]
                rw [list_getElem_set_ne out1.val i3.val p mx2 (by omega) (by omega)]
                simp only [hout1_v]
                exact list_getElem_set_ne out.val i1.val p mx1 (by omega) (by omega)
              rw [hel]; exact hinv p (by omega)
        obtain ⟨out', hrest, h1, h2⟩ := ih j1 (by omega) out2 hout2_l hinv2
        refine ⟨out', ?_, h1, h2⟩
        have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body tw a b
            { start := j, «end» := half_len } out =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := half_len }, out2)) := by
          unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [haj_get, bind_ok, hbj_get, bind_ok, htwj_get, bind_ok,
              ht_eq, bind_ok, hmx1_eq, bind_ok, bind_lift, hout1_eq, bind_ok, hmx2_eq, bind_ok,
              bind_lift, bind_lift, hout2_eq, bind_ok]
        conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux half_len.val 0#usize (by change 0 + half_len.val = half_len.val; omega) out0 hout0_l
      (fun _ hp => by change _ < 0 at hp; omega)
  -- Outer loop over groups g = 0 .. 2^d - 1
  have houter : ∀ (k : ℕ) (g : Usize) (_ : g.val + k = num_groups.val) (cur_dst : Slice M31x4)
      (hcd_l : cur_dst.val.length = len)
      (_ : ∀ (g0 p : ℕ) (hg0 : g0 < g.val) (hp : p < len / 2 ^ d),
        let idx := g0 * (len / 2 ^ d) + p
        have hidx : idx < cur_dst.val.length := by
          rw [hcd_l, ← hmul_chunk]; exact mul_add_lt_mul (by omega) hp
        CanonM31x4 (cur_dst.val[idx]'hidx) ∧
          ∀ l : Fin 4, absM31x4 (cur_dst.val[idx]'hidx) l = fftStageVal (c l) start d g0 p),
      ∃ dst' : Slice M31x4,
        f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0
          { start := g, «end» := num_groups } tw src cur_dst chunk_len half_len = Result.ok dst' ∧
        ∃ hdst'_l : dst'.val.length = len,
        ∀ (g0 p : ℕ) (hg0 : g0 < 2 ^ d) (hp : p < len / 2 ^ d),
          let idx := g0 * (len / 2 ^ d) + p
          have hidx : idx < dst'.val.length := by
            rw [hdst'_l, ← hmul_chunk]; exact mul_add_lt_mul hg0 hp
          CanonM31x4 (dst'.val[idx]'hidx) ∧
            ∀ l : Fin 4, absM31x4 (dst'.val[idx]'hidx) l = fftStageVal (c l) start d g0 p := by
    intro k; induction k with
    | zero =>
      intro g hg cur_dst hcd_l hinv
      have hgeq : g = num_groups := UScalar.val_eq_imp _ _ (by omega)
      subst hgeq
      refine ⟨cur_dst, ?_, hcd_l, fun g0 p hg0 hp => hinv g0 p (by omega) hp⟩
      conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0; rw [loop]
      have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body tw src chunk_len half_len
          { start := num_groups, «end» := num_groups } cur_dst = Result.ok (ControlFlow.done cur_dst) := by
        unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro g hg cur_dst hcd_l hinv
      have hg_lt : g.val < 2 ^ d := by omega
      let g1 : Usize := UScalar.ofNatCore (g.val + 1) (usize_lt_pow_w _ (by omega))
      have hg1 : g1.val = g.val + 1 := rfl
      have hnext := usize_step_next_lt_w g num_groups (by omega) (by omega)
      have hle_src0 : (2 * g.val) * half_len.val ≤ len := by
        rw [hhl]; exact (Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)).trans_eq hmul_half
      have hle_src1 : (2 * g.val + 1) * half_len.val ≤ len := by
        rw [hhl]; exact (Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)).trans_eq hmul_half
      have hle_src2 : (2 * g.val + 2) * half_len.val ≤ len := by
        rw [hhl]; exact (Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)).trans_eq hmul_half
      have hle_dst0 : g.val * chunk_len.val ≤ len := by
        rw [hcl]; exact (Nat.mul_le_mul_right _ (by omega : g.val ≤ 2 ^ d)).trans_eq hmul_chunk
      have hle_dst : (g.val + 1) * chunk_len.val ≤ len := by
        rw [hcl]; exact (Nat.mul_le_mul_right _ (by omega : g.val + 1 ≤ 2 ^ d)).trans_eq hmul_chunk
      let i1 := Usize.wrapping_mul (Usize.wrapping_mul 2#usize g) half_len
      let i4 := Usize.wrapping_mul (Usize.wrapping_add (Usize.wrapping_mul 2#usize g) 1#usize) half_len
      let i10 := Usize.wrapping_mul (Usize.wrapping_add (Usize.wrapping_mul 2#usize g) 2#usize) half_len
      let i11 := Usize.wrapping_mul g chunk_len
      let i13 := Usize.wrapping_mul (Usize.wrapping_add g 1#usize) chunk_len
      have h2g : (Usize.wrapping_mul 2#usize g).val = 2 * g.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        change (2 * g.val) % 2 ^ UScalarTy.Usize.numBits = 2 * g.val
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have h2g1 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize g) 1#usize).val = 2 * g.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h2g]
        change (2 * g.val + 1) % 2 ^ UScalarTy.Usize.numBits = 2 * g.val + 1
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have h2g2 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize g) 2#usize).val = 2 * g.val + 2 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h2g]
        change (2 * g.val + 2) % 2 ^ UScalarTy.Usize.numBits = 2 * g.val + 2
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hg1_w : (Usize.wrapping_add g 1#usize).val = g.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        change (g.val + 1) % 2 ^ UScalarTy.Usize.numBits = g.val + 1
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hi1 : i1.val = (2 * g.val) * half_len.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, h2g]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hi4 : i4.val = (2 * g.val + 1) * half_len.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, h2g1]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hi10 : i10.val = (2 * g.val + 2) * half_len.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, h2g2]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hi11 : i11.val = g.val * chunk_len.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hi13 : i13.val = (g.val + 1) * chunk_len.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hg1_w]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hi1_le_i4 : i1.val ≤ i4.val := by rw [hi1, hi4]; exact Nat.mul_le_mul_right _ (by omega)
      have hi4_le_i10 : i4.val ≤ i10.val := by rw [hi4, hi10]; exact Nat.mul_le_mul_right _ (by omega)
      have hi11_le_i13 : i11.val ≤ i13.val := by rw [hi11, hi13]; exact Nat.mul_le_mul_right _ (by omega)
      have hi4_sub : i4.val - i1.val = half_len.val := by
        rw [hi4, hi1, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have hi10_sub : i10.val - i4.val = half_len.val := by
        have : (2 * g.val + 2) * half_len.val = (2 * g.val + 1) * half_len.val + half_len.val := by ring
        rw [hi10, hi4, this, Nat.add_sub_cancel_left]
      have hi13_sub : i13.val - i11.val = chunk_len.val := by
        rw [hi13, hi11, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      obtain ⟨sa, hsa_ok, hsa_v⟩ := slice_subslice_ok src i1 i4 hi1_le_i4 (by omega)
      obtain ⟨sb, hsb_ok, hsb_v⟩ := slice_subslice_ok src i4 i10 hi4_le_i10 (by omega)
      obtain ⟨sout, back_dst, hsout_ok, hsout_v, hsout_back⟩ := slice_subslice_mut_ok cur_dst i11 i13 hi11_le_i13 (by omega)
      have hsa_l : sa.val.length = half_len.val := by
        rw [hsa_v, list_length_slice _ _ _ hi1_le_i4 (by omega), hi4_sub]
      have hsb_l : sb.val.length = half_len.val := by
        rw [hsb_v, list_length_slice _ _ _ hi4_le_i10 (by omega), hi10_sub]
      have hsout_l : sout.val.length = chunk_len.val := by
        rw [hsout_v, list_length_slice _ _ _ hi11_le_i13 (by omega), hi13_sub]
      have hsa_i : ∀ (j : ℕ) (hj : j < half_len.val),
          CanonM31x4 (sa.val[j]'(by omega)) ∧
            ∀ l : Fin 4, absM31x4 (sa.val[j]'(by omega)) l = fftStageVal (c l) start (d + 1) (2 * g.val) j := by
        intro j hj
        have h2g_lt : 2 * g.val < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have hlt_src : 2 * g.val * (len / 2 ^ (d + 1)) + j < src.val.length := by
          rw [hsrc_len]; exact (mul_add_lt_mul h2g_lt (by omega)).trans_eq hmul_half
        have hel : sa.val[j]'(by omega) = src.val[2 * g.val * (len / 2 ^ (d + 1)) + j]'hlt_src := by
          simp only [hsa_v]
          have := list_getElem_slice src.val i1.val i4.val j hi1_le_i4 (by omega) (by omega)
          simpa only [hi1, hhl] using this
        rw [hel]; exact hsrc_inv (2 * g.val) j h2g_lt (by omega)
      have hsb_i : ∀ (j : ℕ) (hj : j < half_len.val),
          CanonM31x4 (sb.val[j]'(by omega)) ∧
            ∀ l : Fin 4, absM31x4 (sb.val[j]'(by omega)) l = fftStageVal (c l) start (d + 1) (2 * g.val + 1) j := by
        intro j hj
        have h2g1_lt : 2 * g.val + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have hlt_src : (2 * g.val + 1) * (len / 2 ^ (d + 1)) + j < src.val.length := by
          rw [hsrc_len]; exact (mul_add_lt_mul h2g1_lt (by omega)).trans_eq hmul_half
        have hel : sb.val[j]'(by omega) = src.val[(2 * g.val + 1) * (len / 2 ^ (d + 1)) + j]'hlt_src := by
          simp only [hsb_v]
          have := list_getElem_slice src.val i4.val i10.val j hi4_le_i10 (by omega) (by omega)
          simpa only [hi4, hhl] using this
        rw [hel]; exact hsrc_inv (2 * g.val + 1) j h2g1_lt (by omega)
      obtain ⟨out1, hout1_ok, hout1_l, hout1_i⟩ := hinner g.val hg_lt sa sb sout hsa_l hsb_l hsout_l hsa_i hsb_i
      let dst1 := back_dst out1
      have hdst1_v : dst1.val = cur_dst.val.take i11.val ++ out1.val ++ cur_dst.val.drop i13.val :=
        hsout_back out1 (by rw [hout1_l, hi13_sub])
      have hdst1_l : dst1.val.length = len := by
        rw [hdst1_v, length_splice _ _ _ _ hi11_le_i13 (by omega) (by rw [hout1_l, hi13_sub]), hcd_l]
      have hinv1 : ∀ (g0 p : ℕ) (hg0 : g0 < g1.val) (hp : p < len / 2 ^ d),
          let idx := g0 * (len / 2 ^ d) + p
          have hidx : idx < dst1.val.length := by
            rw [hdst1_l]; exact (mul_add_lt_mul (by omega : g0 < 2 ^ d) hp).trans_eq hmul_chunk
          CanonM31x4 (dst1.val[idx]'hidx) ∧
            ∀ l : Fin 4, absM31x4 (dst1.val[idx]'hidx) l = fftStageVal (c l) start d g0 p := by
        intro g0 p hg0 hp
        by_cases heq : g0 = g.val
        · subst heq
          have hlt1 : g.val * (len / 2 ^ d) + p < dst1.val.length := by
            rw [hdst1_l]; exact (mul_add_lt_mul hg_lt hp).trans_eq hmul_chunk
          have hlt_i13 : g.val * (len / 2 ^ d) + p < i13.val := by
            rw [hi13, hcl, Nat.add_mul, one_mul]; omega
          have hel : dst1.val[g.val * (len / 2 ^ d) + p]'hlt1 = out1.val[p]'(by omega) := by
            simp only [hdst1_v]
            have := getElem_splice_in cur_dst.val out1.val i11.val i13.val (g.val * (len / 2 ^ d) + p)
              hi11_le_i13 (by omega) (by rw [hout1_l, hi13_sub])
              (by rw [hi11, hcl]; omega) hlt_i13
            simpa only [hi11, hcl, Nat.add_sub_cancel_left] using this
          dsimp only; rw [hel]; exact hout1_i p (by omega)
        · have hlt1 : g0 * (len / 2 ^ d) + p < dst1.val.length := by
            rw [hdst1_l]; exact (mul_add_lt_mul (by omega : g0 < 2 ^ d) hp).trans_eq hmul_chunk
          have hlt0 : g0 * (len / 2 ^ d) + p < cur_dst.val.length := by
            rw [hcd_l]; exact (mul_add_lt_mul (by omega : g0 < 2 ^ d) hp).trans_eq hmul_chunk
          have hel : dst1.val[g0 * (len / 2 ^ d) + p]'hlt1 = cur_dst.val[g0 * (len / 2 ^ d) + p]'hlt0 := by
            simp only [hdst1_v]
            exact getElem_splice_out cur_dst.val out1.val i11.val i13.val (g0 * (len / 2 ^ d) + p)
              hi11_le_i13 (by omega) (by rw [hout1_l, hi13_sub]) hlt0
              (Or.inl (by rw [hi11, hcl]; exact mul_add_lt_mul (by omega) hp))
          dsimp only; rw [hel]; exact hinv g0 p (by omega) hp
      obtain ⟨dst', hrest, h1, h2⟩ := ih g1 (by omega) dst1 hdst1_l hinv1
      refine ⟨dst', ?_, h1, h2⟩
      have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body tw src chunk_len half_len
          { start := g, «end» := num_groups } cur_dst =
          Result.ok (ControlFlow.cont ({ start := g1, «end» := num_groups }, dst1)) := by
        unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; simp only [bind_lift]
        rw [hsa_ok, bind_ok, hsb_ok, bind_ok, hsout_ok, prod_bind_ok, hout1_ok, bind_ok]
      conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨dst', hout, h1, h2⟩ := houter num_groups.val 0#usize (by change 0 + num_groups.val = num_groups.val; omega)
    dst hdst_len (fun _ _ hg0 _ => by change _ < 0 at hg0; omega)
  refine ⟨dst', ?_, h1, h2⟩
  unfold f5w24_prover.BlockDomainF5.eval_256_m31x4.stage
  simp only [bind_lift]; exact hout

/-- Stage 7 (initial butterfly loop) refinement for `eval_256_m31x4`. -/
private theorem eval_256_loop0_refines (hrev8 : U8ReverseBitsExactSpec)
    (len start : ℕ) (hlen : len = 256 ∨ len = 1024) (hdvd : len ∣ start)
    (coeffs : Array M31x4 256#usize)
    (hcoeffs : ∀ j : Fin 256, CanonM31x4 (coeffs.val[j.val]'(by rw [coeffs.property]; exact j.isLt)))
    (mU : Usize) (hmU : mU.val = len / 256)
    (tw7 : alloc.vec.Vec U32) (htw7_len : tw7.val.length = len / 256)
    (htw7_eq : ∀ (j : ℕ) (hj : j < len / 256),
      let t := tw7.val[j]'(by omega)
      CanonM31 t ∧ absM31 t = sqMap^[7] (fibreX0 (start + 256 * j)))
    (buf_b : Slice M31x4) (hbuf_len : buf_b.val.length = len) :
    let c : Fin 4 → ℕ → M := fun l j =>
      if hj : j < 256 then absM31x4 (coeffs.val[j]'(by rw [coeffs.property]; exact hj)) l else 0
    ∃ buf_b1 : Slice M31x4,
      f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0
        { start := 0#usize, «end» := 128#usize } coeffs buf_b mU tw7 = Result.ok buf_b1 ∧
      ∃ hb1_l : buf_b1.val.length = len,
      ∀ (g p : ℕ) (hg : g < 128) (hp : p < len / 128),
        let idx := g * (len / 128) + p
        have hidx : idx < buf_b1.val.length := by
          rw [hb1_l]
          have hmul : 128 * (len / 128) = len := by rcases hlen with rfl | rfl <;> decide
          rw [← hmul]; exact mul_add_lt_mul hg hp
        CanonM31x4 (buf_b1.val[idx]'hidx) ∧
          ∀ l : Fin 4, absM31x4 (buf_b1.val[idx]'hidx) l = fftStageVal (c l) start 7 g p := by
  dsimp only
  let c : Fin 4 → ℕ → M := fun l j =>
    if hj : j < 256 then absM31x4 (coeffs.val[j]'(by rw [coeffs.property]; exact hj)) l else 0
  have h256_start : 256 ∣ start := by
    rcases hlen with rfl | rfl
    · exact hdvd
    · exact (by decide : 256 ∣ 1024).trans hdvd
  have h2m : 2 * mU.val = len / 128 := by rw [hmU]; rcases hlen with rfl | rfl <;> decide
  have h128_mul : 128 * (len / 128) = len := by rcases hlen with rfl | rfl <;> decide
  -- Inner loop over j = 0 .. m - 1 for fixed group g < 128
  have hinner : ∀ (g : ℕ) (hg : g < 128) (aj bj : M31x4) (out0 : Slice M31x4)
      (haj_c : CanonM31x4 aj) (hbj_c : CanonM31x4 bj) (hout0_l : out0.val.length = 2 * mU.val)
      (haj_a : ∀ l : Fin 4, absM31x4 aj l = c l (bitRev8 (2 * g)))
      (hbj_a : ∀ l : Fin 4, absM31x4 bj l = c l (bitRev8 (2 * g + 1))),
      ∃ out' : Slice M31x4,
        f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0 { start := 0#usize, «end» := mU } tw7 aj bj out0 =
          Result.ok out' ∧
        ∃ hout'_l : out'.val.length = 2 * mU.val,
        ∀ (p : ℕ) (hp : p < 2 * mU.val),
          CanonM31x4 (out'.val[p]'(by omega)) ∧
            ∀ l : Fin 4, absM31x4 (out'.val[p]'(by omega)) l = fftStageVal (c l) start 7 g p := by
    intro g hg aj bj out0 haj_c hbj_c hout0_l haj_a hbj_a
    have haux : ∀ (k : ℕ) (j : Usize) (_ : j.val + k = mU.val) (out : Slice M31x4)
        (hout_l : out.val.length = 2 * mU.val)
        (_ : ∀ (p : ℕ) (hp : p < 2 * j.val),
          CanonM31x4 (out.val[p]'(by omega)) ∧
            ∀ l : Fin 4, absM31x4 (out.val[p]'(by omega)) l = fftStageVal (c l) start 7 g p),
        ∃ out' : Slice M31x4,
          f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0 { start := j, «end» := mU } tw7 aj bj out =
            Result.ok out' ∧
          ∃ hout'_l : out'.val.length = 2 * mU.val,
          ∀ (p : ℕ) (hp : p < 2 * mU.val),
            CanonM31x4 (out'.val[p]'(by omega)) ∧
              ∀ l : Fin 4, absM31x4 (out'.val[p]'(by omega)) l = fftStageVal (c l) start 7 g p := by
      intro k; induction k with
      | zero =>
        intro j hj out hout_l hinv
        have hjeq : j = mU := UScalar.val_eq_imp _ _ (by omega)
        refine ⟨out, ?_, hout_l, fun p hp => hinv p (by omega)⟩
        rw [hjeq]
        conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body tw7 aj bj
            { start := mU, «end» := mU } out = Result.ok (ControlFlow.done out) := by
          unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ k ih =>
        intro j hj out hout_l hinv
        have hj_lt : j.val < mU.val := by omega
        let j1 : Usize := UScalar.ofNatCore (j.val + 1) (usize_lt_pow_w _ (by omega))
        have hj1 : j1.val = j.val + 1 := rfl
        have hnext := usize_step_next_lt_w j mU hj_lt (by omega)
        let twj := tw7.val[j.val]'(by omega)
        have htwj_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) tw7 j = Result.ok twj :=
          vec_index_usize_eq tw7 j (by omega)
        obtain ⟨htwj_c, htwj_a⟩ := htw7_eq j.val (by omega)
        obtain ⟨t, ht_eq, ht_c, ht_a⟩ := m31x4_mul_scalar_refines bj twj hbj_c htwj_c
        obtain ⟨mx1, hmx1_eq, hmx1_c, hmx1_a⟩ := m31x4_add_refines aj t haj_c ht_c
        obtain ⟨mx2, hmx2_eq, hmx2_c, hmx2_a⟩ := m31x4_sub_refines aj t haj_c ht_c
        let i1 := Usize.wrapping_mul 2#usize j
        have hi1 : i1.val = 2 * j.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          change (2 * j.val) % 2 ^ UScalarTy.Usize.numBits = 2 * j.val
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let i3 := Usize.wrapping_add i1 1#usize
        have hi3 : i3.val = 2 * j.val + 1 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hi1]
          change (2 * j.val + 1) % 2 ^ UScalarTy.Usize.numBits = 2 * j.val + 1
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        obtain ⟨out1, hout1_eq, hout1_v⟩ := slice_update_ok out i1 mx1 (by omega)
        have hout1_l : out1.val.length = 2 * mU.val := by rw [hout1_v, List.length_set, hout_l]
        obtain ⟨out2, hout2_eq, hout2_v⟩ := slice_update_ok out1 i3 mx2 (by omega)
        have hout2_l : out2.val.length = 2 * mU.val := by rw [hout2_v, List.length_set, hout1_l]
        have hinv2 : ∀ (p : ℕ) (hp : p < 2 * j1.val),
            CanonM31x4 (out2.val[p]'(by omega)) ∧
              ∀ l : Fin 4, absM31x4 (out2.val[p]'(by omega)) l = fftStageVal (c l) start 7 g p := by
          intro p hp
          by_cases hp1 : p = 2 * j.val + 1
          · have hel : out2.val[p]'(by omega) = mx2 := by
              simp only [hout2_v]
              exact list_getElem_set_eq out1.val i3.val p mx2 (by omega) (by omega)
            rw [hel, hp1]; refine ⟨hmx2_c, fun l => ?_⟩
            rw [hmx2_a, haj_a, ht_a, hbj_a, htwj_a, ← fftStageVal_seven_odd (c l) start g j.val h256_start]
          · by_cases hp0 : p = 2 * j.val
            · have hel : out2.val[p]'(by omega) = mx1 := by
                simp only [hout2_v]
                rw [list_getElem_set_ne out1.val i3.val p mx2 (by omega) (by omega)]
                simp only [hout1_v]
                exact list_getElem_set_eq out.val i1.val p mx1 (by omega) (by omega)
              rw [hel, hp0]; refine ⟨hmx1_c, fun l => ?_⟩
              rw [hmx1_a, haj_a, ht_a, hbj_a, htwj_a, ← fftStageVal_seven_even (c l) start g j.val]
            · have hel : out2.val[p]'(by omega) = out.val[p]'(by omega) := by
                simp only [hout2_v]
                rw [list_getElem_set_ne out1.val i3.val p mx2 (by omega) (by omega)]
                simp only [hout1_v]
                exact list_getElem_set_ne out.val i1.val p mx1 (by omega) (by omega)
              rw [hel]; exact hinv p (by omega)
        obtain ⟨out', hrest, h1, h2⟩ := ih j1 (by omega) out2 hout2_l hinv2
        refine ⟨out', ?_, h1, h2⟩
        have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body tw7 aj bj
            { start := j, «end» := mU } out =
            Result.ok (ControlFlow.cont ({ start := j1, «end» := mU }, out2)) := by
          unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [htwj_get, bind_ok, ht_eq, bind_ok, hmx1_eq, bind_ok,
              bind_lift, hout1_eq, bind_ok, hmx2_eq, bind_ok, bind_lift, bind_lift, hout2_eq, bind_ok]
        conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux mU.val 0#usize (by change 0 + mU.val = mU.val; omega) out0 hout0_l
      (fun _ hp => by change _ < 0 at hp; omega)
  -- Outer loop over g = 0 .. 127
  have houter : ∀ (k : ℕ) (g : Usize) (_ : g.val + k = 128) (cur : Slice M31x4)
      (hcur_l : cur.val.length = len)
      (_ : ∀ (g0 p : ℕ) (hg0 : g0 < g.val) (hp : p < len / 128),
        let idx := g0 * (len / 128) + p
        have hidx : idx < cur.val.length := by
          rw [hcur_l, ← h128_mul]; exact mul_add_lt_mul (by omega) hp
        CanonM31x4 (cur.val[idx]'hidx) ∧
          ∀ l : Fin 4, absM31x4 (cur.val[idx]'hidx) l = fftStageVal (c l) start 7 g0 p),
      ∃ buf_b1 : Slice M31x4,
        f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0 { start := g, «end» := 128#usize } coeffs cur mU tw7 =
          Result.ok buf_b1 ∧
        ∃ hb1_l : buf_b1.val.length = len,
        ∀ (g0 p : ℕ) (hg0 : g0 < 128) (hp : p < len / 128),
          let idx := g0 * (len / 128) + p
          have hidx : idx < buf_b1.val.length := by
            rw [hb1_l, ← h128_mul]; exact mul_add_lt_mul hg0 hp
          CanonM31x4 (buf_b1.val[idx]'hidx) ∧
            ∀ l : Fin 4, absM31x4 (buf_b1.val[idx]'hidx) l = fftStageVal (c l) start 7 g0 p := by
    intro k; induction k with
    | zero =>
      intro g hg cur hcur_l hinv
      have hgeq : g = 128#usize := UScalar.val_eq_imp _ _ (by change g.val = 128; omega)
      refine ⟨cur, ?_, hcur_l, fun g0 p hg0 hp => hinv g0 p (by omega) hp⟩
      rw [hgeq]
      conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0; rw [loop]
      have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body coeffs mU tw7
          { start := 128#usize, «end» := 128#usize } cur = Result.ok (ControlFlow.done cur) := by
        unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro g hg cur hcur_l hinv
      have hg_lt : g.val < 128 := by omega
      let g1 : Usize := UScalar.ofNatCore (g.val + 1) (usize_lt_pow_w _ (by omega))
      have hg1 : g1.val = g.val + 1 := rfl
      have hnext := usize_step_next_lt_w g 128#usize (by change g.val < 128; exact hg_lt) (by decide)
      have h2g : (Usize.wrapping_mul 2#usize g).val = 2 * g.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        change (2 * g.val) % 2 ^ UScalarTy.Usize.numBits = 2 * g.val
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have h2g1 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize g) 1#usize).val = 2 * g.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, h2g]
        change (2 * g.val + 1) % 2 ^ UScalarTy.Usize.numBits = 2 * g.val + 1
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      let i1 := UScalar.cast .U8 (Usize.wrapping_mul 2#usize g)
      have hi1 : i1.val = 2 * g.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change (Usize.wrapping_mul 2#usize g).val < 2 ^ 8; omega), h2g]
      let i6 := UScalar.cast .U8 (Usize.wrapping_add (Usize.wrapping_mul 2#usize g) 1#usize)
      have hi6 : i6.val = 2 * g.val + 1 := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change (Usize.wrapping_add _ 1#usize).val < 2 ^ 8; omega), h2g1]
      have hrb0 := hrev8 i1
      have hrb1 := hrev8 i6
      let rb0_u8 : U8 := UScalar.ofNatCore (bitRev8 i1.val) (bitRev8_lt i1.val)
      let rb1_u8 : U8 := UScalar.ofNatCore (bitRev8 i6.val) (bitRev8_lt i6.val)
      let i3 := UScalar.cast .Usize rb0_u8
      have hi3 : i3.val = bitRev8 (2 * g.val) := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_w _ (by have := bitRev8_lt i1.val; change bitRev8 i1.val ≤ 2 ^ 31; omega))]
        change bitRev8 i1.val = _; rw [hi1]
      let i8 := UScalar.cast .Usize rb1_u8
      have hi8 : i8.val = bitRev8 (2 * g.val + 1) := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_w _ (by have := bitRev8_lt i6.val; change bitRev8 i6.val ≤ 2 ^ 31; omega))]
        change bitRev8 i6.val = _; rw [hi6]
      have hlt0 : bitRev8 (2 * g.val) < 256 := bitRev8_lt _
      have hlt1 : bitRev8 (2 * g.val + 1) < 256 := bitRev8_lt _
      let aj := coeffs.val[bitRev8 (2 * g.val)]'(by rw [coeffs.property]; exact hlt0)
      let bj := coeffs.val[bitRev8 (2 * g.val + 1)]'(by rw [coeffs.property]; exact hlt1)
      have haj_get : Array.index_usize coeffs i3 = Result.ok aj := by
        have hok := array_index_usize_eq coeffs i3 (by rw [coeffs.property, hi3]; exact hlt0)
        simpa only [hi3] using hok
      have hbj_get : Array.index_usize coeffs i8 = Result.ok bj := by
        have hok := array_index_usize_eq coeffs i8 (by rw [coeffs.property, hi8]; exact hlt1)
        simpa only [hi8] using hok
      have hle_len0 : g.val * (len / 128) ≤ len := by
        have := Nat.mul_le_mul_right (len / 128) (by omega : g.val ≤ 128); rw [h128_mul] at this; exact this
      have hle_len : (g.val + 1) * (len / 128) ≤ len := by
        have := Nat.mul_le_mul_right (len / 128) (by omega : g.val + 1 ≤ 128); rw [h128_mul] at this; exact this
      let i9 := Usize.wrapping_mul 2#usize mU
      have hi9 : i9.val = len / 128 := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        have : (2#usize).val * mU.val = len / 128 := by change 2 * mU.val = _; exact h2m
        rw [this]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      let i10 := Usize.wrapping_mul g i9
      have hi10 : i10.val = g.val * (len / 128) := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hi9]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      let i11 := Usize.wrapping_add g 1#usize
      have hi11 : i11.val = g.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def]
        change (g.val + 1) % 2 ^ UScalarTy.Usize.numBits = g.val + 1
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      let i13 := Usize.wrapping_mul i11 i9
      have hi13 : i13.val = (g.val + 1) * (len / 128) := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hi11, hi9]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      have hi10_le_i13 : i10.val ≤ i13.val := by rw [hi10, hi13]; exact Nat.mul_le_mul_right _ (by omega)
      have hi13_sub : i13.val - i10.val = len / 128 := by
        rw [hi13, hi10, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      obtain ⟨sout, back_cur, hsout_ok, hsout_v, hsout_back⟩ :=
        slice_subslice_mut_ok cur i10 i13 hi10_le_i13 (by omega)
      have hsout_l : sout.val.length = 2 * mU.val := by
        rw [hsout_v, list_length_slice _ _ _ hi10_le_i13 (by omega), hi13_sub, h2m]
      obtain ⟨out1, hout1_ok, hout1_l, hout1_i⟩ :=
        hinner g.val hg_lt aj bj sout (hcoeffs ⟨bitRev8 (2 * g.val), hlt0⟩)
          (hcoeffs ⟨bitRev8 (2 * g.val + 1), hlt1⟩) hsout_l
          (fun l => by simp only [c, hlt0, ↓reduceDIte]; rfl)
          (fun l => by simp only [c, hlt1, ↓reduceDIte]; rfl)
      let cur1 := back_cur out1
      have hcur1_v : cur1.val = cur.val.take i10.val ++ out1.val ++ cur.val.drop i13.val :=
        hsout_back out1 (by rw [hout1_l, hi13_sub, h2m])
      have hcur1_l : cur1.val.length = len := by
        rw [hcur1_v, length_splice _ _ _ _ hi10_le_i13 (by omega) (by rw [hout1_l, hi13_sub, h2m]), hcur_l]
      have hinv1 : ∀ (g0 p : ℕ) (hg0 : g0 < g1.val) (hp : p < len / 128),
          let idx := g0 * (len / 128) + p
          have hidx : idx < cur1.val.length := by
            rw [hcur1_l]; exact (mul_add_lt_mul (by omega : g0 < 128) hp).trans_eq h128_mul
          CanonM31x4 (cur1.val[idx]'hidx) ∧
            ∀ l : Fin 4, absM31x4 (cur1.val[idx]'hidx) l = fftStageVal (c l) start 7 g0 p := by
        intro g0 p hg0 hp
        by_cases heq : g0 = g.val
        · subst heq
          have hlt1 : g.val * (len / 128) + p < cur1.val.length := by
            rw [hcur1_l]; exact (mul_add_lt_mul hg_lt hp).trans_eq h128_mul
          have hlt_i13 : g.val * (len / 128) + p < i13.val := by
            rw [hi13, Nat.add_mul, one_mul]; omega
          have hel : cur1.val[g.val * (len / 128) + p]'hlt1 = out1.val[p]'(by omega) := by
            simp only [hcur1_v]
            have := getElem_splice_in cur.val out1.val i10.val i13.val (g.val * (len / 128) + p)
              hi10_le_i13 (by omega) (by rw [hout1_l, hi13_sub, h2m])
              (by rw [hi10]; omega) hlt_i13
            simpa only [hi10, Nat.add_sub_cancel_left] using this
          dsimp only; rw [hel]; exact hout1_i p (by omega)
        · have hlt1 : g0 * (len / 128) + p < cur1.val.length := by
            rw [hcur1_l]; exact (mul_add_lt_mul (by omega : g0 < 128) hp).trans_eq h128_mul
          have hlt0 : g0 * (len / 128) + p < cur.val.length := by
            rw [hcur_l]; exact (mul_add_lt_mul (by omega : g0 < 128) hp).trans_eq h128_mul
          have hel : cur1.val[g0 * (len / 128) + p]'hlt1 = cur.val[g0 * (len / 128) + p]'hlt0 := by
            simp only [hcur1_v]
            exact getElem_splice_out cur.val out1.val i10.val i13.val (g0 * (len / 128) + p)
              hi10_le_i13 (by omega) (by rw [hout1_l, hi13_sub, h2m]) hlt0
              (Or.inl (by rw [hi10]; exact mul_add_lt_mul (by omega) hp))
          dsimp only; rw [hel]; exact hinv g0 p (by omega) hp
      obtain ⟨buf_b1, hrest, h1, h2⟩ := ih g1 (by omega) cur1 hcur1_l hinv1
      refine ⟨buf_b1, ?_, h1, h2⟩
      have hbody : f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body coeffs mU tw7
          { start := g, «end» := 128#usize } cur =
          Result.ok (ControlFlow.cont ({ start := g1, «end» := 128#usize }, cur1)) := by
        unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only; simp only [bind_lift]
        rw [hrb0, bind_ok, haj_get, bind_ok, hrb1, bind_ok, hbj_get, bind_ok,
            hsout_ok, prod_bind_ok, hout1_ok, bind_ok]
      conv_lhs => unfold f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  exact houter 128 0#usize (by change 0 + 128 = 128; rfl) buf_b hbuf_len
    (fun _ _ hg0 _ => by change _ < 0 at hg0; omega)

/-- Complete refinement of `BlockDomainF5.eval_256_m31x4` to `V2.ZK3.Concrete.line`:
for every fibre `lo < len` and SIMD lane `l : Fin 4`, lane `l` of `out_a[lo]` equals
`∑ j : Fin 256, coeffs[j][l] * Concrete.line (fibreX0 (start + lo)) j 8`. -/
theorem block_domain_eval_256_m31x4_refines (hrev8 : U8ReverseBitsExactSpec)
    (len start : ℕ) (hlen : len = 256 ∨ len = 1024) (hdvd : len ∣ start)
    (dom : f5w24_prover.BlockDomainF5) (hdom : BlockDomainInv len start dom)
    (coeffs : Array M31x4 256#usize)
    (hcoeffs : ∀ j : Fin 256, CanonM31x4 (coeffs.val[j.val]'(by rw [coeffs.property]; exact j.isLt)))
    (buf_a buf_b : Slice M31x4) (hba : buf_a.val.length = len) (hbb : buf_b.val.length = len) :
    ∃ out_a out_b : Slice M31x4,
      f5w24_prover.BlockDomainF5.eval_256_m31x4 dom coeffs buf_a buf_b = Result.ok (out_a, out_b) ∧
      ∃ hoa_l : out_a.val.length = len,
      out_b.val.length = len ∧
      ∀ (lo : ℕ) (hlo : lo < len),
        let y := out_a.val[lo]'(by omega)
        CanonM31x4 y ∧
        ∀ l : Fin 4,
          absM31x4 y l =
            ∑ j : Fin 256,
              absM31x4 (coeffs.val[j.val]'(by rw [coeffs.property]; exact j.isLt)) l *
                V2.ZK3.Concrete.line (fibreX0 (start + lo)) j.val 8 := by
  let c : Fin 4 → ℕ → M := fun l j =>
    if hj : j < 256 then absM31x4 (coeffs.val[j]'(by rw [coeffs.property]; exact hj)) l else 0
  let mU := Usize.wrapping_shr dom.len 8#u32
  have hmU : mU.val = len / 256 := by
    rw [usize_shr_val dom.len 8#u32 (by decide), hdom.shape.len_eq]; rfl
  have hev_get : ∀ (d : Usize) (n : ℕ) (hd : d.val = n) (hn : n < 8),
      Array.index_usize dom.lvl_even d = Result.ok (dom.lvl_even.val[n]'(by rw [dom.lvl_even.property]; exact hn)) := by
    intro d n hd hn
    have hok := array_index_usize_eq dom.lvl_even d (by rw [dom.lvl_even.property, hd]; exact hn)
    simpa only [hd] using hok
  have htw_spec : ∀ (d : ℕ) (hd : d < 8),
      let v := dom.lvl_even.val[d]'(by rw [dom.lvl_even.property]; exact hd)
      let s := alloc.vec.Vec.deref v
      s.val.length = len / 2 ^ (d + 1) ∧
      ∀ (j : ℕ) (hj : j < len / 2 ^ (d + 1)),
        let t := s.val[j]'(by rw [vec_deref_val, hdom.shape.even_len d hd]; exact hj)
        CanonM31 t ∧ absM31 t = sqMap^[d] (fibreX0 (start + 2 ^ (d + 1) * j)) := by
    intro d hd; refine ⟨by rw [vec_deref_val]; exact hdom.shape.even_len d hd, ?_⟩
    intro j hj; simpa [vec_deref_val] using hdom.even_eq d hd j hj
  obtain ⟨b1, hb1_ok, hb1_l, hb1_i⟩ :=
    eval_256_loop0_refines hrev8 len start hlen hdvd coeffs hcoeffs mU hmU
      (dom.lvl_even.val[7]'(by rw [dom.lvl_even.property]; decide))
      (by simpa using hdom.shape.even_len 7 (by decide))
      (by intro j hj; simpa using hdom.even_eq 7 (by decide) j hj)
      buf_b hbb
  obtain ⟨a1, ha1_ok, ha1_l, ha1_i⟩ :=
    eval_256_stage_refines len start 6 hlen hdvd (by decide) c dom.len 6#usize hdom.shape.len_eq rfl
      _ (htw_spec 6 (by decide)).1 (htw_spec 6 (by decide)).2 b1 buf_a hb1_l hba hb1_i
  obtain ⟨b2, hb2_ok, hb2_l, hb2_i⟩ :=
    eval_256_stage_refines len start 5 hlen hdvd (by decide) c dom.len 5#usize hdom.shape.len_eq rfl
      _ (htw_spec 5 (by decide)).1 (htw_spec 5 (by decide)).2 a1 b1 ha1_l hb1_l ha1_i
  obtain ⟨a2, ha2_ok, ha2_l, ha2_i⟩ :=
    eval_256_stage_refines len start 4 hlen hdvd (by decide) c dom.len 4#usize hdom.shape.len_eq rfl
      _ (htw_spec 4 (by decide)).1 (htw_spec 4 (by decide)).2 b2 a1 hb2_l ha1_l hb2_i
  obtain ⟨b3, hb3_ok, hb3_l, hb3_i⟩ :=
    eval_256_stage_refines len start 3 hlen hdvd (by decide) c dom.len 3#usize hdom.shape.len_eq rfl
      _ (htw_spec 3 (by decide)).1 (htw_spec 3 (by decide)).2 a2 b2 ha2_l hb2_l ha2_i
  obtain ⟨a3, ha3_ok, ha3_l, ha3_i⟩ :=
    eval_256_stage_refines len start 2 hlen hdvd (by decide) c dom.len 2#usize hdom.shape.len_eq rfl
      _ (htw_spec 2 (by decide)).1 (htw_spec 2 (by decide)).2 b3 a2 hb3_l ha2_l hb3_i
  obtain ⟨b4, hb4_ok, hb4_l, hb4_i⟩ :=
    eval_256_stage_refines len start 1 hlen hdvd (by decide) c dom.len 1#usize hdom.shape.len_eq rfl
      _ (htw_spec 1 (by decide)).1 (htw_spec 1 (by decide)).2 a3 b3 ha3_l hb3_l ha3_i
  obtain ⟨a4, ha4_ok, ha4_l, ha4_i⟩ :=
    eval_256_stage_refines len start 0 hlen hdvd (by decide) c dom.len 0#usize hdom.shape.len_eq rfl
      _ (htw_spec 0 (by decide)).1 (htw_spec 0 (by decide)).2 b4 a3 hb4_l ha3_l hb4_i
  refine ⟨a4, b4, ?_, ha4_l, hb4_l, ?_⟩
  · unfold f5w24_prover.BlockDomainF5.eval_256_m31x4
    dsimp only [mU] at hb1_ok
    dsimp +zetaHave only
    rw [bind_lift, hev_get 7#usize 7 rfl (by decide), bind_ok, hb1_ok, bind_ok,
        hev_get 6#usize 6 rfl (by decide), bind_ok, ha1_ok, bind_ok,
        hev_get 5#usize 5 rfl (by decide), bind_ok, hb2_ok, bind_ok,
        hev_get 4#usize 4 rfl (by decide), bind_ok, ha2_ok, bind_ok,
        hev_get 3#usize 3 rfl (by decide), bind_ok, hb3_ok, bind_ok,
        hev_get 2#usize 2 rfl (by decide), bind_ok, ha3_ok, bind_ok,
        hev_get 1#usize 1 rfl (by decide), bind_ok, hb4_ok, bind_ok,
        hev_get 0#usize 0 rfl (by decide), bind_ok, ha4_ok, bind_ok]
  · intro lo hlo
    obtain ⟨hc, ha⟩ := ha4_i 0 lo (by decide) (by simpa using hlo)
    refine ⟨by simpa using hc, fun l => ?_⟩
    have h0 := ha l
    simp only [Nat.zero_mul, Nat.zero_add] at h0
    rw [h0, fftStageVal_zero]
    apply Finset.sum_congr rfl; intro j _
    simp only [c, j.isLt, ↓reduceDIte]

#print axioms block_domain_new_refines
#print axioms block_domain_fill_block_refines
#print axioms block_domain_eval_256_m31x4_refines

end
end V2.ProverRefine4
