import BlockDomainRefine

/-!
# SharedLoPoints, C1, and C2 Commitment & Subtree-Leaf Refinement (Pass 4, Module 3a)

Refines the C1 and C2 Merkle commitment and subtree-recomputation pipelines in
`AspisV2Prover/Funs.lean` (`4dced9af`) against `V2.ZK3.Campaign.Seeded.Online`
(`Priv/P11/Leaves.lean`) and `TreeCommitted` (`MerkleTreeRefine.lean`):

- `SharedLoPoints.new` → `SharedLoPointsInv` (for `256` and `1024`)
- `reduce_subtree_root` (`fast_sha = true`) → `fullMerkleLayer O leaves 8 sid`
- `pack_c1_channel_coeffs`, `encode_c1_block_into`, `commit_c1_f5`, `subtree_c1_leaves`
- `pack_c2_channel_coeffs`, `encode_c2_block_into`, `commit_c2_f5`, `subtree_c2_leaves`
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace V2.ProverRefine4

open Aeneas Aeneas.Std Aeneas.Std.WP
open AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2
open V2.ProverRefine3
open V2.ZK3.Campaign.Seeded

noncomputable section

private abbrev M := V2.Sound.M
private abbrev M31 := aspis_core.field.M31
private abbrev CM31 := aspis_core.field.CM31
private abbrev Quintic := aspis_core.field.quintic.Quintic
private abbrev M31x4 := speed_kernels.m31_simd.M31x4

theorem spec_elim {α : Type} {x : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec x P) : ∃ a, x = Result.ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (Aeneas.Std.WP.spec_ok a).mp h⟩
  | vis e k => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

abbrev zeroBlock : Block := Array.repeat 32#usize 0#u8

theorem usize_div_eq (x y q : Usize) (hy : y.val ≠ 0) (hq : x.val / y.val = q.val) :
    (x / y : Result Usize) = Result.ok q := by
  have hbv : y.bv ≠ 0 := fun h => hy (by change y.bv.toNat = 0; rw [h]; rfl)
  change UScalar.div x y = Result.ok q
  unfold UScalar.div
  simp only [bne_iff_ne, ne_eq, hbv, not_false_eq_true, ↓reduceIte, BitVec.udiv_eq]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change (x.bv / y.bv).toNat = q.val
  rw [BitVec.toNat_udiv]
  exact hq

private theorem sound_N_eq : V2.Sound.N = 2097152 := rfl

private theorem rok_bind {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← Result.ok x; f y) = f x := by simp only [bind_ok]

private theorem rlift_bind {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← lift x; f y) = f x := by simp only [bind_lift]

private theorem lift_prod_bind {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← lift (x, y); f a b) = f x y := by simp only [bind_lift]; rfl

private theorem prod4_bind_ok {α β γ δ ε : Type} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ε) :
    (do let (x, y, z, w) ← Result.ok (a, b, c, d); f x y z w) = f a b c d := by simp only [bind_ok]; rfl

private theorem prod5_bind_ok {α β γ δ ε ζ : Type} (a : α) (b : β) (c : γ) (d : δ) (e : ε)
    (f : α → β → γ → δ → ε → Result ζ) :
    (do let (x, y, z, w, v) ← Result.ok (a, b, c, d, e); f x y z w v) = f a b c d e := by simp only [bind_ok]; rfl

/-! ### 1. Shared helpers (`from_elem`, `SharedLoPoints.new`, `reduce_subtree_root` fast) -/

theorem vec_from_elem_u8_ok (x : U8) (n : Usize) :
    ∃ v : alloc.vec.Vec U8,
      alloc.vec.from_elem core.clone.CloneU8 x n = Result.ok v ∧
      v.val = List.replicate n.val x := by
  have hx : core.clone.CloneU8.clone x = Result.ok x := rfl
  obtain ⟨v, hv, hrep⟩ := spec_elim (alloc.vec.from_elem_spec core.clone.CloneU8 x n hx)
  exact ⟨v, hv, hrep.1⟩

theorem vec_from_elem_m31x4_ok (x : M31x4) (n : Usize) :
    ∃ v : alloc.vec.Vec M31x4,
      alloc.vec.from_elem speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone x n = Result.ok v ∧
      v.val = List.replicate n.val x := by
  have hx : speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone.clone x = Result.ok x := rfl
  obtain ⟨v, hv, hrep⟩ := spec_elim (alloc.vec.from_elem_spec speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone x n hx)
  exact ⟨v, hv, hrep.1⟩

theorem vec_from_elem_block_ok (x : Block) (n : Usize) :
    ∃ v : alloc.vec.Vec Block,
      alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) x n = Result.ok v ∧
      v.val = List.replicate n.val x := by
  have hu : ∀ b : U8, core.clone.CloneU8.clone b = Result.ok b := fun _ => rfl
  have hx : (core.clone.CloneArray 32#usize core.clone.CloneU8).clone x = Result.ok x := by
    unfold core.clone.CloneArray; dsimp only
    obtain ⟨a', ha', heq⟩ := spec_elim (core.array.CloneArray.clone_spec core.clone.CloneU8 x (fun b _ => hu b))
    rw [ha', ← heq]
  obtain ⟨v, hv, hrep⟩ := spec_elim (alloc.vec.from_elem_spec
    (core.clone.CloneArray 32#usize core.clone.CloneU8) x n hx)
  exact ⟨v, hv, hrep.1⟩

theorem vec_deref_mut_ok {T : Type} (v : alloc.vec.Vec T) :
    ∃ s : Slice T, ∃ back : Slice T → alloc.vec.Vec T,
      alloc.vec.Vec.deref_mut v = (s, back) ∧ s.val = v.val ∧ ∀ s', (back s').val = s'.val :=
  ⟨v.slice, fun s' => { slice := s' }, rfl, rfl, fun _ => rfl⟩

theorem vec_index_range_block_ok (v : alloc.vec.Vec Block) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    ∃ sub : Slice Block,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Block) v { start := a, «end» := b } =
        Result.ok sub ∧
      sub.val = v.val.slice a.val b.val := by
  have hb' : b.val ≤ v.slice.val.length := hb
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length, hab, hb']; rfl

theorem slice_copy_block_full (dst src : Slice Block) (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) dst src =
      Result.ok src := by
  simp [core.slice.Slice.copy_from_slice, hlen]

theorem shared_lo_points_new_refines (hrev : U32ReverseBitsExactSpec)
    (len : Usize) (hlen : len.val = 256 ∨ len.val = 1024) :
    ∃ shared : f5w24_prover.SharedLoPoints,
      f5w24_prover.SharedLoPoints.new len = Result.ok (core.result.Result.Ok shared) ∧
      SharedLoPointsInv len.val shared := by
  let g : CM31 := { a := 2#u32, b := 1268011823#u32 }
  have hgn : aspis_core.field.CM31.new 2#u32 1268011823#u32 = Result.ok g := rfl
  have hg_c : CanonCM31 g := ⟨by unfold CanonM31 p; decide, by unfold CanonM31 p; decide⟩
  have hg_a : absCM31 g = V2.ZK3.Honest.Trial.Domain.g := rfl
  have hloop : ∀ (k : ℕ) (lo : Usize) (_ : lo.val + k = len.val)
      (acc : alloc.vec.Vec CM31) (hacc_l : acc.val.length = lo.val)
      (hacc_i : ∀ (j : ℕ) (hj : j < lo.val),
        let c := acc.val[j]'(by omega)
        CanonCM31 c ∧ absCM31 c = V2.ZK3.Honest.Trial.Domain.power (128 + 512 * V2.ZK3.Honest.Trial.Domain.rev 21 j)),
      ∃ out : alloc.vec.Vec CM31,
        f5w24_prover.SharedLoPoints.new_loop { start := lo, «end» := len } g acc = Result.ok out ∧
        ∃ hout_l : out.val.length = len.val,
        ∀ (j : ℕ) (hj : j < len.val),
          let c := out.val[j]'(by omega)
          CanonCM31 c ∧ absCM31 c = V2.ZK3.Honest.Trial.Domain.power (128 + 512 * V2.ZK3.Honest.Trial.Domain.rev 21 j) := by
    intro k; induction k with
    | zero =>
      intro lo hlo acc hacc_l hacc_i
      have hlo_eq : lo = len := UScalar.val_eq_imp _ _ (by omega)
      refine ⟨acc, ?_, by omega, fun j hj => hacc_i j (by omega)⟩
      rw [hlo_eq]
      conv_lhs => unfold f5w24_prover.SharedLoPoints.new_loop; rw [loop]
      have hbody : f5w24_prover.SharedLoPoints.new_loop.body g { start := len, «end» := len } acc =
          Result.ok (ControlFlow.done acc) := by
        unfold f5w24_prover.SharedLoPoints.new_loop.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ k ih =>
      intro lo hlo acc hacc_l hacc_i
      have hlo_lt : lo.val < len.val := by omega
      let lo1 : Usize := UScalar.ofNatCore (lo.val + 1) (usize_lt_pow_w _ (by omega))
      have hlo1 : lo1.val = lo.val + 1 := rfl
      have hnext := usize_step_next_lt_w lo len hlo_lt (by omega)
      let u_lo := UScalar.cast .U32 lo
      have hu_lo : u_lo.val = lo.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change lo.val < 2 ^ 32; omega)
      have hrb := hrev u_lo
      let rb_u32 : U32 := UScalar.ofNatCore (bitRev32 u_lo.val) (bitRev32_lt u_lo.val)
      let rb_u64 := UScalar.cast .U64 rb_u32
      have hrb64 : rb_u64.val = bitRev32 lo.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
          change bitRev32 u_lo.val < 2 ^ 64; exact (bitRev32_lt _).trans (by decide))]
        change bitRev32 u_lo.val = _; rw [hu_lo]
      let r_lo := U64.wrapping_shr rb_u64 11#u32
      have hr_lo : r_lo.val = V2.ZK3.Honest.Trial.Domain.rev 21 lo.val := by
        rw [u64_shr_val _ 11#u32 (by decide), Nat.shiftRight_eq_div_pow, hrb64]
        exact bitRev32_shr11_rev21 lo.val (by omega)
      have hr_lt : r_lo.val < 2 ^ 21 := by rw [hr_lo]; exact domain_rev_lt 21 lo.val
      let i3 := U64.wrapping_mul 512#u64 r_lo
      have hi3 : i3.val = 512 * V2.ZK3.Honest.Trial.Domain.rev 21 lo.val := by
        rw [u64_mul_no_wrap _ _ (by change 512 * r_lo.val < 2 ^ 64; omega), hr_lo]; rfl
      let i4 := U64.wrapping_add 128#u64 i3
      have hi4 : i4.val = 128 + 512 * V2.ZK3.Honest.Trial.Domain.rev 21 lo.val := by
        rw [U64.wrapping_add_val_eq, UScalar.size_def, hi3]
        change (128 + 512 * V2.ZK3.Honest.Trial.Domain.rev 21 lo.val) % 2 ^ 64 = _
        have := domain_rev_lt 21 lo.val
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨c, hc_eq, hc_c, hc_a⟩ := cm31_pow_refines g hg_c i4
      rw [hg_a, ptPow_g_eq_power, hi4] at hc_a
      obtain ⟨acc1, hpush, hacc1_v⟩ := push_vec_ok acc c (by omega)
      have hacc1_l : acc1.val.length = lo1.val := by rw [hacc1_v, List.length_append, hacc_l]; simp [hlo1]
      have hacc1_i : ∀ (j : ℕ) (hj : j < lo1.val),
          let c' := acc1.val[j]'(by omega)
          CanonCM31 c' ∧ absCM31 c' = V2.ZK3.Honest.Trial.Domain.power (128 + 512 * V2.ZK3.Honest.Trial.Domain.rev 21 j) := by
        intro j hj
        by_cases heq : j = lo.val
        · have hel : acc1.val[j]'(by omega) = c := by
            simp only [hacc1_v, heq, ← hacc_l, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          dsimp only; rw [hel, heq]; exact ⟨hc_c, hc_a⟩
        · have hel : acc1.val[j]'(by omega) = acc.val[j]'(by omega) := by
            simp only [hacc1_v]; exact List.getElem_append_left (by omega)
          dsimp only; rw [hel]; exact hacc_i j (by omega)
      obtain ⟨out, hrest, h1, h2⟩ := ih lo1 (by omega) acc1 hacc1_l hacc1_i
      refine ⟨out, ?_, h1, h2⟩
      have hbody : f5w24_prover.SharedLoPoints.new_loop.body g { start := lo, «end» := len } acc =
          Result.ok (ControlFlow.cont ({ start := lo1, «end» := len }, acc1)) := by
        unfold f5w24_prover.SharedLoPoints.new_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [bind_lift, hrb, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift]
        have heq_i4 : U64.wrapping_add 128#u64 (U64.wrapping_mul 512#u64 (U64.wrapping_shr (UScalar.cast .U64 rb_u32) 11#u32)) = i4 := rfl
        rw [heq_i4, hc_eq, bind_ok, hpush, bind_ok]
      conv_lhs => unfold f5w24_prover.SharedLoPoints.new_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨pts, hpts_ok, hpts_l, hpts_i⟩ :=
    hloop len.val 0#usize (by change 0 + len.val = len.val; omega)
      (alloc.vec.Vec.with_capacity CM31 len) (by simp [alloc.vec.Vec.with_capacity])
      (fun _ hj => by change _ < 0 at hj; omega)
  have hpts_i' : ∀ (j : ℕ) (hj : j < len.val),
      let c := pts.val[j]'(by rw [hpts_l]; exact hj)
      CanonCM31 c ∧
        absCM31 c = V2.ZK3.Honest.Trial.Domain.power
          (128 + 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 j * 1024)) := by
    intro j hj
    obtain ⟨hc, ha⟩ := hpts_i j hj
    refine ⟨hc, ?_⟩
    rw [ha]
    apply congrArg V2.ZK3.Honest.Trial.Domain.power
    have hrev := V2.ZK3.Honest.Trial.Domain.revAdd 11 10 j
    have hdiv : j / 2 ^ 11 = 0 := Nat.div_eq_of_lt (by omega)
    have hzero : V2.ZK3.Honest.Trial.Domain.rev 10 0 = 0 := by decide
    rw [hdiv, hzero] at hrev
    rw [show (21 : ℕ) = 11 + 10 by decide, hrev]
    ring
  refine ⟨{ len := len, lo_pts := pts }, ?_, { len_eq := rfl, pts_len := hpts_l, pts_eq := hpts_i' }⟩
  unfold f5w24_prover.SharedLoPoints.new
  rw [hgn, bind_ok]; dsimp +zetaHave only; rw [hpts_ok, bind_ok]

/-- Fast-SHA `reduce_subtree_root` reduces 256 leaves of subtree `sid` to `fullMerkleLayer O leaves 8 sid`
for any `Digest32` instance `inst` and `hash`, requiring only `FastOracle O`. -/
theorem reduce_subtree_root_fast_fullLayer {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hF : FastOracle O)
    (leaves : ℕ → Block) (sid : ℕ)
    (buf : Slice Block) (hbuf_len : buf.val.length = 256)
    (hbuf_eq : ∀ (u : ℕ) (hu : u < 256), buf.val[u]'(by omega) = leaves (256 * sid + u)) :
    ∃ buf' : Slice Block,
      f5w24_prover.reduce_subtree_root inst hash buf true =
        Result.ok (fullMerkleLayer O leaves 8 sid, buf') ∧
      buf'.val.length = 256 := by
  have har : f5w24_prover.TREE_ARITY_LOCAL = 2#usize := by unfold f5w24_prover.TREE_ARITY_LOCAL; rfl
  have hkeep : f5w24_prover.KEEP_LEVEL = 8#usize := by unfold f5w24_prover.KEEP_LEVEL; rfl
  have hloop : ∀ (k : ℕ) (d : Usize) (_ : d.val + k = 8)
      (cur : Slice Block) (cur_len : Usize)
      (hcur_l : cur.val.length = 256) (hcl : cur_len.val = 2 ^ (8 - d.val))
      (hinv : ∀ (j : ℕ) (hj : j < 2 ^ (8 - d.val)),
        cur.val[j]'(by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 - d.val ≤ 8); omega) =
          fullMerkleLayer O leaves d.val (2 ^ (8 - d.val) * sid + j)),
      ∃ out : Slice Block,
        speed_kernels.reduce_subtree_root_fast_loop { start := d, «end» := 8#usize } cur 2#usize cur_len =
          Result.ok out ∧
        ∃ hout_l : out.val.length = 256,
        out.val[0]'(by omega) = fullMerkleLayer O leaves 8 sid := by
    intro k; induction k with
    | zero =>
      intro d hd cur cur_len hcur_l hcl hinv
      have hdeq : d = 8#usize := UScalar.val_eq_imp _ _ (by change d.val = 8; omega)
      refine ⟨cur, ?_, hcur_l, ?_⟩
      · rw [hdeq]
        conv_lhs => unfold speed_kernels.reduce_subtree_root_fast_loop; rw [loop]
        have hbody : speed_kernels.reduce_subtree_root_fast_loop.body 2#usize
            { start := 8#usize, «end» := 8#usize } cur cur_len = Result.ok (ControlFlow.done cur) := by
          unfold speed_kernels.reduce_subtree_root_fast_loop.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      · have h0 := hinv 0 (by rw [show 8 - d.val = 0 by omega]; decide)
        simpa [show 8 - d.val = 0 by omega, show d.val = 8 by omega] using h0
    | succ k ih =>
      intro d hd cur cur_len hcur_l hcl hinv
      have hd_lt : d.val < 8 := by omega
      let d1 : Usize := UScalar.ofNatCore (d.val + 1) (usize_lt_pow_w _ (by omega))
      have hd1 : d1.val = d.val + 1 := rfl
      have hnext := usize_step_next_lt_w d 8#usize (by change d.val < 8; exact hd_lt) (by decide)
      have hpow_split : 2 ^ (8 - d.val) = 2 * 2 ^ (8 - (d.val + 1)) := by
        rw [show 8 - d.val = (8 - (d.val + 1)) + 1 by omega, pow_succ']
      let next_len : Usize := UScalar.ofNatCore (2 ^ (8 - (d.val + 1))) (usize_lt_pow_w _ (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 - (d.val + 1) ≤ 8); omega))
      have hnl : next_len.val = 2 ^ (8 - (d.val + 1)) := rfl
      have hdiv : cur_len / 2#usize = Result.ok next_len := by
        have hne : (2#usize).val ≠ 0 := by decide
        have hq : cur_len.val / (2#usize).val = next_len.val := by
          change cur_len.val / 2 = 2 ^ (8 - (d.val + 1))
          rw [hcl, hpow_split, Nat.mul_div_cancel_left _ (by decide)]
        exact usize_div_eq cur_len 2#usize next_len hne hq
      have h2nl_le : 2 * next_len.val ≤ cur.val.length := by
        rw [hcur_l, hnl, ← hpow_split]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 - d.val ≤ 8)
      obtain ⟨cur1, hred, hcur1_v⟩ :=
        reduce_binary_level_inplace_refines_wide O hF cur next_len h2nl_le (by omega)
      have hcur1_l : cur1.val.length = 256 := by
        rw [hcur1_v]; unfold partialLevelW; simp; omega
      have hinv1 : ∀ (j : ℕ) (hj : j < 2 ^ (8 - d1.val)),
          cur1.val[j]'(by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 - d1.val ≤ 8); omega) =
            fullMerkleLayer O leaves d1.val (2 ^ (8 - d1.val) * sid + j) := by
        intro j hj
        have hj' : j < next_len.val := by rw [hnl]; exact hj
        have hcur1_j : cur1.val[j]'(by omega) =
            merkleNode O (cur.val[2 * j]'(by omega)) (cur.val[2 * j + 1]'(by omega)) := by
          simp only [hcur1_v]; unfold partialLevelW
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hcur1_j]
        have h2j : 2 * j < 2 ^ (8 - d.val) := by rw [hpow_split]; omega
        have h2j1 : 2 * j + 1 < 2 ^ (8 - d.val) := by rw [hpow_split]; omega
        rw [hinv (2 * j) h2j, hinv (2 * j + 1) h2j1, hd1, fullMerkleLayer]
        have ha : 2 ^ (8 - d.val) * sid + 2 * j = 2 * (2 ^ (8 - (d.val + 1)) * sid + j) := by
          rw [hpow_split]; ring
        have hb : 2 ^ (8 - d.val) * sid + (2 * j + 1) = 2 * (2 ^ (8 - (d.val + 1)) * sid + j) + 1 := by
          rw [hpow_split]; ring
        rw [ha, hb]
      obtain ⟨out, hrest, h1, h2⟩ := ih d1 (by omega) cur1 next_len (by omega) (by rw [hd1]; exact hnl) hinv1
      refine ⟨out, ?_, h1, h2⟩
      have hbody : speed_kernels.reduce_subtree_root_fast_loop.body 2#usize
          { start := d, «end» := 8#usize } cur cur_len =
          Result.ok (ControlFlow.cont ({ start := d1, «end» := 8#usize }, cur1, next_len)) := by
        unfold speed_kernels.reduce_subtree_root_fast_loop.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hdiv, bind_ok]; simp only [↓reduceIte]; rw [hred, bind_ok]
      conv_lhs => unfold speed_kernels.reduce_subtree_root_fast_loop; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  have hlen_u : Slice.len buf = 256#usize := UScalar.val_eq_imp _ _ (by change buf.val.length = 256; exact hbuf_len)
  obtain ⟨out, hout_ok, hout_l, hout_0⟩ :=
    hloop 8 0#usize (by change 0 + 8 = 8; rfl) buf 256#usize hbuf_len rfl (fun j hj => by
      have hj' : j < 256 := hj
      simpa [fullMerkleLayer] using hbuf_eq j hj')
  refine ⟨out, ?_, hout_l⟩
  unfold f5w24_prover.reduce_subtree_root
  simp only [↓reduceIte, har, hkeep]
  unfold speed_kernels.reduce_subtree_root_fast
  rw [hlen_u]; dsimp +zetaHave only
  rw [hout_ok, bind_ok, slice_index_usize_eq out 0#usize (by change 0 < out.val.length; omega), bind_ok]
  exact congrArg (fun x => Result.ok (x, out)) hout_0

/-! ### 2. C1 Packing, Block Encoding, Commitment, and Subtree Leaves -/

/-- Mathematical 32 base-field columns of C1 (27 trace columns + 5 limbs of `D`). -/
def c1Col32 (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize) : Fin 32 → Online.Column := fun c j =>
  if hc : c.val < 27 then
    absM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact hc)).val[j.val]'(by
      rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact hc)).property]; exact j.isLt))
  else
    absM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[c.val - 27]'(by
      rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; change c.val - 27 < 5; omega))

/-- 512-byte C1 leaf payload for fibre `u < 2^21` matching `Online.leafBytes` for tree `(i, 0)`. -/
def c1LeafBytes (col32 : Fin 32 → Online.Column) (u : ℕ) (hu : u < V2.Sound.N) : Bytes :=
  List.ofFn fun k : Fin 512 =>
    Online.octet (Online.valueAt ⟨u, hu⟩ (col32 (Fin.ofNat 32 (k.val / 4))) (k.val / 128)) k.val

/-- C1 leaf digest at fibre `u`. -/
def c1LeafDigest (O : Bytes → Block) (salt_seed : Block) (col32 : Fin 32 → Online.Column) (u : ℕ) : Block :=
  if hu : u < V2.Sound.N then
    leafDigest O aspis_core.r0.merkle.C1_TAG salt_seed u (c1LeafBytes col32 u hu)
  else zeroBlock

/-- Packed C1 channel coefficients invariant: `c1_packed[group][s][j]` has lane `l` equal to
`col32 (4 * group + l) (4 * j + s)`. -/
def C1PackedInv (col32 : Fin 32 → Online.Column)
    (c1_packed : Array (Array (Array M31x4 256#usize) 4#usize) 8#usize) : Prop :=
  ∀ (group : Fin 8) (s : Fin 4) (j : Fin 256),
    let v := ((c1_packed.val[group.val]'(by rw [c1_packed.property]; exact group.isLt)).val[s.val]'(by
      rw [(c1_packed.val[group.val]'(by rw [c1_packed.property]; exact group.isLt)).property]; exact s.isLt)).val[j.val]'(by
      rw [((c1_packed.val[group.val]'(by rw [c1_packed.property]; exact group.isLt)).val[s.val]'(by
        rw [(c1_packed.val[group.val]'(by rw [c1_packed.property]; exact group.isLt)).property]; exact s.isLt)).property]; exact j.isLt)
    CanonM31x4 v ∧ ∀ l : Fin 4,
      absM31x4 v l = col32 ⟨4 * group.val + l.val, by omega⟩ ⟨4 * j.val + s.val, by omega⟩

theorem pack_c1_channel_coeffs_refines
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))
    (hd : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (group s : Usize) (hg : group.val < 8) (hs : s.val < 4) :
    ∃ a : Array M31x4 256#usize,
      f5w24_prover.pack_c1_channel_coeffs base_coeffs d_coeffs group s = Result.ok a ∧
      ∀ (j : Fin 256),
        let v := a.val[j.val]'(by rw [a.property]; exact j.isLt)
        CanonM31x4 v ∧ ∀ l : Fin 4,
          absM31x4 v l = c1Col32 base_coeffs d_coeffs ⟨4 * group.val + l.val, by omega⟩ ⟨4 * j.val + s.val, by omega⟩ := by
  have hidx_4j : ∀ (i : Usize), i.val < 256 →
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s).val = 4 * i.val + s.val := by
    intro i hi
    have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      change (4 * i.val) % 2 ^ UScalarTy.Usize.numBits = 4 * i.val
      exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
  unfold f5w24_prover.pack_c1_channel_coeffs
  rw [bind_lift]
  by_cases hlt6 : group < 6#usize
  · have hg6 : group.val < 6 := hlt6
    let c0 := Usize.wrapping_mul group 4#usize
    have hc0 : c0.val = 4 * group.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      change (group.val * 4) % 2 ^ UScalarTy.Usize.numBits = 4 * group.val
      rw [mul_comm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
    let i0 := Usize.wrapping_add c0 1#usize
    let i1 := Usize.wrapping_add c0 2#usize
    let i2 := Usize.wrapping_add c0 3#usize
    have hi0 : i0.val = 4 * group.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, hc0]
      change (4 * group.val + 1) % 2 ^ UScalarTy.Usize.numBits = _
      exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
    have hi1 : i1.val = 4 * group.val + 2 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, hc0]
      change (4 * group.val + 2) % 2 ^ UScalarTy.Usize.numBits = _
      exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
    have hi2 : i2.val = 4 * group.val + 3 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def, hc0]
      change (4 * group.val + 3) % 2 ^ UScalarTy.Usize.numBits = _
      exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
    have hb0 := array_index_usize_eq base_coeffs c0 (by rw [base_coeffs.property, hc0]; change 4 * group.val < 27; omega)
    have hb1 := array_index_usize_eq base_coeffs i0 (by rw [base_coeffs.property, hi0]; change 4 * group.val + 1 < 27; omega)
    have hb2 := array_index_usize_eq base_coeffs i1 (by rw [base_coeffs.property, hi1]; change 4 * group.val + 2 < 27; omega)
    have hb3 := array_index_usize_eq base_coeffs i2 (by rw [base_coeffs.property, hi2]; change 4 * group.val + 3 < 27; omega)
    let b0 := base_coeffs.val[c0.val]'(by rw [base_coeffs.property, hc0]; change 4 * group.val < 27; omega)
    let b1 := base_coeffs.val[i0.val]'(by rw [base_coeffs.property, hi0]; change 4 * group.val + 1 < 27; omega)
    let b2 := base_coeffs.val[i1.val]'(by rw [base_coeffs.property, hi1]; change 4 * group.val + 2 < 27; omega)
    let b3 := base_coeffs.val[i2.val]'(by rw [base_coeffs.property, hi2]; change 4 * group.val + 3 < 27; omega)
    have hsp := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_c1_channel_coeffs.closure)
      256#usize f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
      (s, b0, b1, b2, b3) (fun _ g => g = (s, b0, b1, b2, b3))
      (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
        absM31x4 v l = c1Col32 base_coeffs d_coeffs ⟨4 * group.val + l.val, by omega⟩ ⟨4 * j + s.val, by omega⟩)
      rfl (fun i g hi hgeq => by
        subst hgeq
        have hi' : i.val < 256 := hi
        let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s
        have hidx : idx.val = 4 * i.val + s.val := hidx_4j i hi'
        have hm0 := array_index_usize_eq b0 idx (by rw [b0.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        have hm1 := array_index_usize_eq b1 idx (by rw [b1.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        have hm2 := array_index_usize_eq b2 idx (by rw [b2.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        have hm3 := array_index_usize_eq b3 idx (by rw [b3.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        let m0 := b0.val[idx.val]'(by rw [b0.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        let m1 := b1.val[idx.val]'(by rw [b1.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        let m2 := b2.val[idx.val]'(by rw [b2.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        let m3 := b3.val[idx.val]'(by rw [b3.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        have hcan : ∀ l : Fin 4, CanonM31 ((Array.make 4#usize [m0, m1, m2, m3]).val[l.val]'(by rw [Array.property]; exact l.isLt)) := by
          intro l; fin_cases l
          · simpa only [Array.make_val, List.getElem_cons_zero, m0, b0, hc0, hidx] using hbase ⟨4 * group.val, by omega⟩ ⟨4 * i.val + s.val, by omega⟩
          · simpa only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, m1, b1, hi0, hidx] using hbase ⟨4 * group.val + 1, by omega⟩ ⟨4 * i.val + s.val, by omega⟩
          · simpa only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, m2, b2, hi1, hidx] using hbase ⟨4 * group.val + 2, by omega⟩ ⟨4 * i.val + s.val, by omega⟩
          · simpa only [Array.make_val, List.getElem_cons_succ, List.getElem_cons_zero, m3, b3, hi2, hidx] using hbase ⟨4 * group.val + 3, by omega⟩ ⟨4 * i.val + s.val, by omega⟩
        let mx : M31x4 := Array.make 4#usize [m0, m1, m2, m3]
        obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hcan
        have hcall : f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
            (s, b0, b1, b2, b3) i = Result.ok (mx, (s, b0, b1, b2, b3)) := by
          unfold f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
          change (do
            let i1 ← lift (Usize.wrapping_mul 4#usize i)
            let idx' ← lift (Usize.wrapping_add i1 s)
            let m ← Array.index_usize b0 idx'
            let m1 ← Array.index_usize b1 idx'
            let m2 ← Array.index_usize b2 idx'
            let m3 ← Array.index_usize b3 idx'
            let mx' ← speed_kernels.m31_simd.M31x4.from_array (Array.make 4#usize [m, m1, m2, m3])
            Result.ok (mx', ((s, b0, b1, b2, b3) : f5w24_prover.pack_c1_channel_coeffs.closure))) = _
          refine Eq.trans (bind_lift _ _) (Eq.trans (bind_lift _ _) ?_); rw [hm0]; refine Eq.trans (bind_ok _ _) ?_; rw [hm1]; refine Eq.trans (bind_ok _ _) ?_; rw [hm2]; refine Eq.trans (bind_ok _ _) ?_; rw [hm3]; refine Eq.trans (bind_ok _ _) ?_; exact bind_ok mx _
        change Aeneas.Std.WP.spec (f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut (s, b0, b1, b2, b3) i) _
        rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
        refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
        rw [hmx_a l]; fin_cases l
        · simp [c1Col32, show 4 * group.val < 27 by omega, mx, m0, b0, hc0, hidx]
        · simp [c1Col32, show 4 * group.val + 1 < 27 by omega, mx, m1, b1, hi0, hidx]
        · simp [c1Col32, show 4 * group.val + 2 < 27 by omega, mx, m2, b2, hi1, hidx]
        · simp [c1Col32, show 4 * group.val + 3 < 27 by omega, mx, m3, b3, hi2, hidx])
    obtain ⟨a, ha_ok, ha_i⟩ := spec_elim hsp
    refine ⟨a, ?_, fun j => ha_i j.val (by rw [a.property]; exact j.isLt) j.isLt⟩
    simp only [hlt6, ↓reduceIte]
    rw [hb0, bind_ok, bind_lift, hb1, bind_ok, bind_lift, hb2, bind_ok, bind_lift, hb3, bind_ok, ha_ok]
  · by_cases heq6 : group = 6#usize
    · have hg6 : group.val = 6 := by rw [heq6]; rfl
      have hb0 : Array.index_usize base_coeffs 24#usize = Result.ok (base_coeffs.val[24]'(by rw [base_coeffs.property]; decide)) :=
        array_index_usize_eq base_coeffs 24#usize (by rw [base_coeffs.property]; decide)
      have hb1 : Array.index_usize base_coeffs 25#usize = Result.ok (base_coeffs.val[25]'(by rw [base_coeffs.property]; decide)) :=
        array_index_usize_eq base_coeffs 25#usize (by rw [base_coeffs.property]; decide)
      have hb2 : Array.index_usize base_coeffs 26#usize = Result.ok (base_coeffs.val[26]'(by rw [base_coeffs.property]; decide)) :=
        array_index_usize_eq base_coeffs 26#usize (by rw [base_coeffs.property]; decide)
      let b0 := base_coeffs.val[24]'(by rw [base_coeffs.property]; decide)
      let b1 := base_coeffs.val[25]'(by rw [base_coeffs.property]; decide)
      let b2 := base_coeffs.val[26]'(by rw [base_coeffs.property]; decide)
      have hsp := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_c1_channel_coeffs.closure_1)
        256#usize f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
        (s, b0, b1, b2, d_coeffs) (fun _ g => g = (s, b0, b1, b2, d_coeffs))
        (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
          absM31x4 v l = c1Col32 base_coeffs d_coeffs ⟨4 * group.val + l.val, by omega⟩ ⟨4 * j + s.val, by omega⟩)
        rfl (fun i g hi hgeq => by
          subst hgeq
          have hi' : i.val < 256 := hi
          let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s
          have hidx : idx.val = 4 * i.val + s.val := hidx_4j i hi'
          have hm0 := array_index_usize_eq b0 idx (by rw [b0.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hm1 := array_index_usize_eq b1 idx (by rw [b1.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hm2 := array_index_usize_eq b2 idx (by rw [b2.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hq := array_index_usize_eq d_coeffs idx (by rw [d_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let q := d_coeffs.val[idx.val]'(by rw [d_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hq0 := array_index_usize_eq q 0#usize (by rw [q.property]; decide)
          let m0 := b0.val[idx.val]'(by rw [b0.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let m1 := b1.val[idx.val]'(by rw [b1.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let m2 := b2.val[idx.val]'(by rw [b2.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let m3 := q.val[0]'(by rw [q.property]; decide)
          have hcan : ∀ l : Fin 4, CanonM31 ((Array.make 4#usize [m0, m1, m2, m3]).val[l.val]'(by rw [Array.property]; exact l.isLt)) := by
            intro l; fin_cases l
            · simpa [m0, b0, hidx] using hbase ⟨24, by decide⟩ ⟨4 * i.val + s.val, by omega⟩
            · simpa [m1, b1, hidx] using hbase ⟨25, by decide⟩ ⟨4 * i.val + s.val, by omega⟩
            · simpa [m2, b2, hidx] using hbase ⟨26, by decide⟩ ⟨4 * i.val + s.val, by omega⟩
            · simpa [m3, q, hidx] using hd ⟨4 * i.val + s.val, by omega⟩ ⟨0, by decide⟩
          let mx : M31x4 := Array.make 4#usize [m0, m1, m2, m3]
          obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hcan
          have hcall : f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
              (s, b0, b1, b2, d_coeffs) i = Result.ok (mx, (s, b0, b1, b2, d_coeffs)) := by
            unfold f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
            change (do
              let i1 ← lift (Usize.wrapping_mul 4#usize i)
              let idx' ← lift (Usize.wrapping_add i1 s)
              let m ← Array.index_usize b0 idx'
              let m1 ← Array.index_usize b1 idx'
              let m2 ← Array.index_usize b2 idx'
              let q' ← Array.index_usize d_coeffs idx'
              let m3 ← Array.index_usize q' 0#usize
              let mx' ← speed_kernels.m31_simd.M31x4.from_array (Array.make 4#usize [m, m1, m2, m3])
              Result.ok (mx', ((s, b0, b1, b2, d_coeffs) : f5w24_prover.pack_c1_channel_coeffs.closure_1))) = _
            refine Eq.trans (bind_lift _ _) (Eq.trans (bind_lift _ _) ?_); rw [hm0]; refine Eq.trans (bind_ok _ _) ?_; rw [hm1]; refine Eq.trans (bind_ok _ _) ?_; rw [hm2]; refine Eq.trans (bind_ok _ _) ?_; rw [hq]; refine Eq.trans (bind_ok _ _) ?_; rw [hq0]; refine Eq.trans (bind_ok _ _) ?_; exact bind_ok mx _
          change Aeneas.Std.WP.spec (f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut (s, b0, b1, b2, d_coeffs) i) _
          rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
          refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
          rw [hmx_a l]; fin_cases l <;> simp [c1Col32, hg6, mx, m0, m1, m2, m3, b0, b1, b2, q, hidx])
      obtain ⟨a, ha_ok, ha_i⟩ := spec_elim hsp
      refine ⟨a, ?_, fun j => ha_i j.val (by rw [a.property]; exact j.isLt) j.isLt⟩
      rw [ite_eq_right hlt6, ite_eq_left heq6]
      rw [hb0, rok_bind, hb1, rok_bind, hb2, rok_bind, ha_ok]
    · have hg7 : group.val = 7 := by
        have h1 : ¬ group.val < 6 := hlt6
        have h2 : group.val ≠ 6 := fun h => heq6 (UScalar.val_eq_imp _ _ h)
        omega
      have hsp := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_c1_channel_coeffs.closure_2)
        256#usize f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
        (s, d_coeffs) (fun _ g => g = (s, d_coeffs))
        (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
          absM31x4 v l = c1Col32 base_coeffs d_coeffs ⟨4 * group.val + l.val, by omega⟩ ⟨4 * j + s.val, by omega⟩)
        rfl (fun i g hi hgeq => by
          subst hgeq
          have hi' : i.val < 256 := hi
          let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s
          have hidx : idx.val = 4 * i.val + s.val := hidx_4j i hi'
          have hq := array_index_usize_eq d_coeffs idx (by rw [d_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let q := d_coeffs.val[idx.val]'(by rw [d_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hq1 := array_index_usize_eq q 1#usize (by rw [q.property]; decide)
          have hq2 := array_index_usize_eq q 2#usize (by rw [q.property]; decide)
          have hq3 := array_index_usize_eq q 3#usize (by rw [q.property]; decide)
          have hq4 := array_index_usize_eq q 4#usize (by rw [q.property]; decide)
          let m0 := q.val[1]'(by rw [q.property]; decide)
          let m1 := q.val[2]'(by rw [q.property]; decide)
          let m2 := q.val[3]'(by rw [q.property]; decide)
          let m3 := q.val[4]'(by rw [q.property]; decide)
          have hcan : ∀ l : Fin 4, CanonM31 ((Array.make 4#usize [m0, m1, m2, m3]).val[l.val]'(by rw [Array.property]; exact l.isLt)) := by
            intro l; fin_cases l
            · simpa [m0, q, hidx] using hd ⟨4 * i.val + s.val, by omega⟩ ⟨1, by decide⟩
            · simpa [m1, q, hidx] using hd ⟨4 * i.val + s.val, by omega⟩ ⟨2, by decide⟩
            · simpa [m2, q, hidx] using hd ⟨4 * i.val + s.val, by omega⟩ ⟨3, by decide⟩
            · simpa [m3, q, hidx] using hd ⟨4 * i.val + s.val, by omega⟩ ⟨4, by decide⟩
          let mx : M31x4 := Array.make 4#usize [m0, m1, m2, m3]
          obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hcan
          have hcall : f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
              (s, d_coeffs) i = Result.ok (mx, (s, d_coeffs)) := by
            unfold f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
            change (do
              let i1 ← lift (Usize.wrapping_mul 4#usize i)
              let idx' ← lift (Usize.wrapping_add i1 s)
              let q' ← Array.index_usize d_coeffs idx'
              let m ← Array.index_usize q' 1#usize
              let m1 ← Array.index_usize q' 2#usize
              let m2 ← Array.index_usize q' 3#usize
              let m3 ← Array.index_usize q' 4#usize
              let mx' ← speed_kernels.m31_simd.M31x4.from_array (Array.make 4#usize [m, m1, m2, m3])
              Result.ok (mx', ((s, d_coeffs) : f5w24_prover.pack_c1_channel_coeffs.closure_2))) = _
            refine Eq.trans (bind_lift _ _) (Eq.trans (bind_lift _ _) ?_); rw [hq]; refine Eq.trans (bind_ok _ _) ?_; rw [hq1]; refine Eq.trans (bind_ok _ _) ?_; rw [hq2]; refine Eq.trans (bind_ok _ _) ?_; rw [hq3]; refine Eq.trans (bind_ok _ _) ?_; rw [hq4]; refine Eq.trans (bind_ok _ _) ?_; exact bind_ok mx _
          change Aeneas.Std.WP.spec (f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut (s, d_coeffs) i) _
          rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
          refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
          rw [hmx_a l]; fin_cases l <;> simp [c1Col32, hg7, mx, m0, m1, m2, m3, q, hidx])
      obtain ⟨a, ha_ok, ha_i⟩ := spec_elim hsp
      refine ⟨a, ?_, fun j => ha_i j.val (by rw [a.property]; exact j.isLt) j.isLt⟩
      simp only [hlt6, heq6, ↓reduceIte]
      exact ha_ok

/-- Refinement of `encode_c1_block_into` (`fast_sha = true`): encodes all `len` C1 leaves
in `[start .. start + len)` matching `c1LeafBytes` and hashes them into `out_leaves` matching
`c1LeafDigest O salt_seed col32 (start + u)`. -/
theorem encode_c1_block_into_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hF : FastOracle O)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (len : ℕ) (hlen : len = 256 ∨ len = 1024)
    (shared : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv len shared)
    (dom : f5w24_prover.BlockDomainF5) (hshape : BlockDomainShape len dom)
    (start : Usize) (hdvd : len ∣ start.val) (hstart : start.val + len ≤ 2 ^ 21)
    (col32 : Fin 32 → Online.Column)
    (c1_packed : Array (Array (Array M31x4 256#usize) 4#usize) 8#usize)
    (hpack : C1PackedInv col32 c1_packed)
    (salt_seed : Block)
    (leaf_bufs : Slice U8) (hlb : leaf_bufs.val.length = len * 512)
    (ch : Array (alloc.vec.Vec M31x4) 4#usize)
    (hch : ∀ (s : ℕ) (hs : s < 4), (ch.val[s]'(by rw [ch.property]; exact hs)).val.length = len)
    (scratch : Slice M31x4) (hscr : scratch.val.length = len)
    (out_leaves : Slice Block) (hol : out_leaves.val.length = len) :
    ∃ dom' leaf_bufs' ch' scratch' out_leaves',
      f5w24_prover.encode_c1_block_into inst hash true shared dom start c1_packed salt_seed
        leaf_bufs ch scratch out_leaves = Result.ok (dom', leaf_bufs', ch', scratch', out_leaves') ∧
      BlockDomainShape len dom' ∧
      leaf_bufs'.val.length = len * 512 ∧
      (∀ (s : ℕ) (hs : s < 4), (ch'.val[s]'(by rw [ch'.property]; exact hs)).val.length = len) ∧
      scratch'.val.length = len ∧
      ∃ hol' : out_leaves'.val.length = len,
      ∀ (u : ℕ) (hu : u < len),
        out_leaves'.val[u]'(by omega) = c1LeafDigest O salt_seed col32 (start.val + u) := by
  have hN : V2.Sound.N = 2097152 := sound_N_eq
  obtain ⟨dom1, hfill, hdom1⟩ := block_domain_fill_block_refines hrev len hlen dom hshape shared hsh start hdvd hstart
  have hdom1_len : dom1.len = dom.len := by
    apply UScalar.val_eq_imp; rw [hdom1.shape.len_eq, hshape.len_eq]
  -- Inner loop 0: evaluate 4 channels for a fixed group `g < 8`
  have heval_ch : ∀ (group : Usize) (hg : group.val < 8)
      (ch0 : Array (alloc.vec.Vec M31x4) 4#usize)
      (hch0 : ∀ (s : ℕ) (hs : s < 4), (ch0.val[s]'(by rw [ch0.property]; exact hs)).val.length = len)
      (scr0 : Slice M31x4) (hscr0 : scr0.val.length = len),
      ∃ ch1 scr1,
        f5w24_prover.encode_c1_block_into_loop0_loop0 { start := 0#usize, «end» := 4#usize }
          dom1 c1_packed ch0 scr0 group = Result.ok (ch1, scr1) ∧
        ∃ hch1 : (∀ (s : ℕ) (hs : s < 4), (ch1.val[s]'(by rw [ch1.property]; exact hs)).val.length = len),
        scr1.val.length = len ∧
        ∀ (s : Fin 4) (u : ℕ) (hu : u < len),
          let y := (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)).val[u]'(by rw [hch1 s.val s.isLt]; exact hu)
          CanonM31x4 y ∧ ∀ l : Fin 4,
            absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col32 ⟨4 * group.val + l.val, by omega⟩) s := by
    intro group hg ch0 hch0 scr0 hscr0
    have haux : ∀ (k : ℕ) (s : Usize) (_ : s.val + k = 4)
        (cur_ch : Array (alloc.vec.Vec M31x4) 4#usize) (cur_scr : Slice M31x4)
        (hc_l : ∀ (r : ℕ) (hr : r < 4), (cur_ch.val[r]'(by rw [cur_ch.property]; exact hr)).val.length = len)
        (hs_l : cur_scr.val.length = len)
        (hinv : ∀ (r : Fin 4) (_ : r.val < s.val) (u : ℕ) (hu : u < len),
          let y := (cur_ch.val[r.val]'(by rw [cur_ch.property]; exact r.isLt)).val[u]'(by rw [hc_l r.val r.isLt]; exact hu)
          CanonM31x4 y ∧ ∀ l : Fin 4,
            absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col32 ⟨4 * group.val + l.val, by omega⟩) r),
        ∃ ch1 scr1,
          f5w24_prover.encode_c1_block_into_loop0_loop0 { start := s, «end» := 4#usize }
            dom1 c1_packed cur_ch cur_scr group = Result.ok (ch1, scr1) ∧
          ∃ hch1 : (∀ (r : ℕ) (hr : r < 4), (ch1.val[r]'(by rw [ch1.property]; exact hr)).val.length = len),
          scr1.val.length = len ∧
          ∀ (r : Fin 4) (u : ℕ) (hu : u < len),
            let y := (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1 r.val r.isLt]; exact hu)
            CanonM31x4 y ∧ ∀ l : Fin 4,
              absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col32 ⟨4 * group.val + l.val, by omega⟩) r := by
      intro k; induction k with
      | zero =>
        intro s hs cur_ch cur_scr hc_l hs_l hinv
        have hseq : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
        refine ⟨cur_ch, cur_scr, ?_, hc_l, hs_l, fun r u hu => hinv r (by omega) u hu⟩
        rw [hseq]
        conv_lhs => unfold f5w24_prover.encode_c1_block_into_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.encode_c1_block_into_loop0_loop0.body dom1 c1_packed group
            { start := 4#usize, «end» := 4#usize } cur_ch cur_scr = Result.ok (ControlFlow.done (cur_ch, cur_scr)) := by
          unfold f5w24_prover.encode_c1_block_into_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ k ih =>
        intro s hs cur_ch cur_scr hc_l hs_l hinv
        have hs_lt : s.val < 4 := by omega
        let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega))
        have hs1 : s1.val = s.val + 1 := rfl
        have hnext := usize_step_next_lt_w s 4#usize (by change s.val < 4; exact hs_lt) (by decide)
        have hcg := array_index_usize_eq c1_packed group (by rw [c1_packed.property]; change group.val < 8; exact hg)
        let cg := c1_packed.val[group.val]'(by rw [c1_packed.property]; exact hg)
        have hcs := array_index_usize_eq cg s (by rw [cg.property]; change s.val < 4; exact hs_lt)
        let cs := cg.val[s.val]'(by rw [cg.property]; exact hs_lt)
        obtain ⟨vs, back_ch, hch_mut, hvs_eq, hch_back⟩ := array_index_mut_usize_ok cur_ch s (by change s.val < 4; exact hs_lt)
        obtain ⟨s_buf, back_vs, hdm, hs_buf_v, hback_vs⟩ := vec_deref_mut_ok vs
        have hbuf_l : s_buf.val.length = len := by rw [hs_buf_v, hvs_eq]; exact hc_l s.val hs_lt
        obtain ⟨out_a, out_b, heval, hoa_l, hob_l, hoa_i⟩ :=
          block_domain_eval_256_m31x4_refines hrev8 len start.val hlen hdvd dom1 hdom1 cs
            (fun j => (hpack ⟨group.val, hg⟩ ⟨s.val, hs_lt⟩ j).1) s_buf cur_scr hbuf_l hs_l
        let vs1 := back_vs out_a
        let ch1 := back_ch vs1
        have hch1_v : ch1.val = cur_ch.val.set s.val vs1 := hch_back vs1
        have hvs1_v : vs1.val = out_a.val := hback_vs out_a
        have hch1_l : ∀ (r : ℕ) (hr : r < 4), (ch1.val[r]'(by rw [ch1.property]; exact hr)).val.length = len := by
          intro r hr
          by_cases hreq : r = s.val
          · have hel : ch1.val[r]'(by rw [ch1.property]; exact hr) = vs1 := by
              simp only [hch1_v]; exact list_getElem_set_eq cur_ch.val s.val r vs1 (by rw [cur_ch.property]; exact hs_lt) hreq.symm
            rw [hel, hvs1_v, hoa_l]
          · have hel : ch1.val[r]'(by rw [ch1.property]; exact hr) = cur_ch.val[r]'(by rw [cur_ch.property]; exact hr) := by
              simp only [hch1_v]; exact list_getElem_set_ne cur_ch.val s.val r vs1 (by rw [cur_ch.property]; exact hr) (Ne.symm hreq)
            rw [hel]; exact hc_l r hr
        have hinv1 : ∀ (r : Fin 4) (_ : r.val < s1.val) (u : ℕ) (hu : u < len),
            let y := (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1_l r.val r.isLt]; exact hu)
            CanonM31x4 y ∧ ∀ l : Fin 4,
              absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col32 ⟨4 * group.val + l.val, by omega⟩) r := by
          intro r hr u hu
          by_cases hreq : r.val = s.val
          · have hreq_fin : r = ⟨s.val, hs_lt⟩ := Fin.ext hreq
            have hel : ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt) = vs1 := by
              simp only [hch1_v]; exact list_getElem_set_eq cur_ch.val s.val r.val vs1 (by rw [cur_ch.property]; exact hs_lt) hreq.symm
            have hyv : (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1_l r.val r.isLt]; exact hu) =
                out_a.val[u]'(by omega) := by
              simp only [hel, hvs1_v]
            dsimp only; rw [hyv]
            obtain ⟨hy_c, hy_a⟩ := hoa_i u hu
            refine ⟨hy_c, fun l => ?_⟩
            rw [hy_a l, hreq_fin]; unfold Online.channel
            apply Finset.sum_congr rfl; intro j _
            rw [(hpack ⟨group.val, hg⟩ ⟨s.val, hs_lt⟩ j).2 l]; rfl
          · have hel : ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt) = cur_ch.val[r.val]'(by rw [cur_ch.property]; exact r.isLt) := by
              simp only [hch1_v]; exact list_getElem_set_ne cur_ch.val s.val r.val vs1 (by rw [cur_ch.property]; exact r.isLt) (Ne.symm hreq)
            have hyv : (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1_l r.val r.isLt]; exact hu) =
                (cur_ch.val[r.val]'(by rw [cur_ch.property]; exact r.isLt)).val[u]'(by rw [hc_l r.val r.isLt]; exact hu) := by
              simp only [hel]
            dsimp only; rw [hyv]; exact hinv r (by omega) u hu
        obtain ⟨ch', scr', hrest, h1, h2, h3⟩ := ih s1 (by omega) ch1 out_b hch1_l hob_l hinv1
        refine ⟨ch', scr', ?_, h1, h2, h3⟩
        have hbody : f5w24_prover.encode_c1_block_into_loop0_loop0.body dom1 c1_packed group
            { start := s, «end» := 4#usize } cur_ch cur_scr =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, ch1, out_b)) := by
          unfold f5w24_prover.encode_c1_block_into_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hcg, rok_bind, hcs, rok_bind, hch_mut, prod_bind_ok, hdm, lift_prod_bind, heval, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.encode_c1_block_into_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux 4 0#usize (by change 0 + 4 = 4; rfl) ch0 scr0 hch0 hscr0 (fun _ hr => by change _ < 0 at hr; omega)
  -- Inner loop 1: scatter 4 points × 16 bytes for a fixed group `g < 8` across `u = 0 .. len - 1`
  have hscatter : ∀ (group : ℕ) (hg : group < 8) (col_off : Usize) (hco : col_off.val = 16 * group)
      (ch1 : Array (alloc.vec.Vec M31x4) 4#usize)
      (hch1 : ∀ (s : ℕ) (hs : s < 4), (ch1.val[s]'(by rw [ch1.property]; exact hs)).val.length = len)
      (hch1_i : ∀ (s : Fin 4) (u : ℕ) (hu : u < len),
        let y := (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)).val[u]'(by rw [hch1 s.val s.isLt]; exact hu)
        CanonM31x4 y ∧ ∀ l : Fin 4,
          absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col32 ⟨4 * group + l.val, by omega⟩) s)
      (lb0 : Slice U8) (hlb0 : lb0.val.length = len * 512)
      (hlb_prev : ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 512),
        (k % 128) / 16 < group →
        (lb0.val[u * 512 + k]'(by omega)).val.toUInt8 =
          Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k),
      ∃ lb1 : Slice U8,
        f5w24_prover.encode_c1_block_into_loop0_loop1 { start := 0#usize, «end» := dom.len } dom1 lb0 ch1 col_off =
          Result.ok (dom1, lb1) ∧
        ∃ hlb1 : lb1.val.length = len * 512,
        ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 512),
          (k % 128) / 16 ≤ group →
          (lb1.val[u * 512 + k]'(by omega)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
    intro group hg col_off hco ch1 hch1 hch1_i lb0 hlb0 hlb_prev
    have haux : ∀ (rem : ℕ) (u : Usize) (_ : u.val + rem = len) (cur : Slice U8)
        (hcur_l : cur.val.length = len * 512)
        (hinv : ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 512),
          ((k % 128) / 16 < group ∨ (u0 < u.val ∧ (k % 128) / 16 = group)) →
          (cur.val[u0 * 512 + k]'(by omega)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k),
        ∃ lb1 : Slice U8,
          f5w24_prover.encode_c1_block_into_loop0_loop1 { start := u, «end» := dom.len } dom1 cur ch1 col_off =
            Result.ok (dom1, lb1) ∧
          ∃ hlb1 : lb1.val.length = len * 512,
          ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 512),
            (k % 128) / 16 ≤ group →
            (lb1.val[u0 * 512 + k]'(by omega)).val.toUInt8 =
              Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
      intro rem; induction rem with
      | zero =>
        intro u hu cur hcur_l hinv
        have hueq : u = dom.len := UScalar.val_eq_imp _ _ (by rw [hshape.len_eq]; omega)
        refine ⟨cur, ?_, hcur_l, fun u0 hu0 k hk hle => hinv u0 hu0 k hk (by omega)⟩
        rw [hueq]
        conv_lhs => unfold f5w24_prover.encode_c1_block_into_loop0_loop1; rw [loop]
        have hbody : f5w24_prover.encode_c1_block_into_loop0_loop1.body dom1 ch1 col_off
            { start := dom.len, «end» := dom.len } cur = Result.ok (ControlFlow.done (dom1, cur)) := by
          unfold f5w24_prover.encode_c1_block_into_loop0_loop1.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ rem ih =>
        intro u hu cur hcur_l hinv
        have hu_lt : u.val < len := by omega
        let u1 : Usize := UScalar.ofNatCore (u.val + 1) (usize_lt_pow_w _ (by omega))
        have hu1 : u1.val = u.val + 1 := rfl
        have hnext := usize_step_next_lt_w u dom.len (by rw [hshape.len_eq]; exact hu_lt) (by rw [hshape.len_eq]; omega)
        let pt := dom1.xy.val[u.val]'(by rw [hdom1.shape.xy_len]; exact hu_lt)
        have hpt_get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (aspis_core.r0.domain.Point M31)) dom1.xy u = Result.ok pt :=
          vec_index_usize_eq dom1.xy u (by rw [hdom1.shape.xy_len]; exact hu_lt)
        obtain ⟨hpt_xc, hpt_yc, hpt_fac⟩ := hdom1.xy_eq u.val hu_lt
        have hv0 : Array.index_usize ch1 0#usize = Result.ok (ch1.val[0]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 0#usize (by rw [ch1.property]; decide)
        have hv1 : Array.index_usize ch1 1#usize = Result.ok (ch1.val[1]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 1#usize (by rw [ch1.property]; decide)
        have hv2 : Array.index_usize ch1 2#usize = Result.ok (ch1.val[2]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 2#usize (by rw [ch1.property]; decide)
        have hv3 : Array.index_usize ch1 3#usize = Result.ok (ch1.val[3]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 3#usize (by rw [ch1.property]; decide)
        let v0 := ch1.val[0]'(by rw [ch1.property]; decide)
        let v1 := ch1.val[1]'(by rw [ch1.property]; decide)
        let v2 := ch1.val[2]'(by rw [ch1.property]; decide)
        let v3 := ch1.val[3]'(by rw [ch1.property]; decide)
        have hmx0 := vec_index_usize_eq v0 u (by rw [hch1 0 (by decide)]; exact hu_lt)
        have hmx1 := vec_index_usize_eq v1 u (by rw [hch1 1 (by decide)]; exact hu_lt)
        have hmx2 := vec_index_usize_eq v2 u (by rw [hch1 2 (by decide)]; exact hu_lt)
        have hmx3 := vec_index_usize_eq v3 u (by rw [hch1 3 (by decide)]; exact hu_lt)
        let mx0 := v0.val[u.val]'(by rw [hch1 0 (by decide)]; exact hu_lt)
        let mx1 := v1.val[u.val]'(by rw [hch1 1 (by decide)]; exact hu_lt)
        let mx2 := v2.val[u.val]'(by rw [hch1 2 (by decide)]; exact hu_lt)
        let mx3 := v3.val[u.val]'(by rw [hch1 3 (by decide)]; exact hu_lt)
        let ch_arr := Array.make 4#usize [mx0, mx1, mx2, mx3]
        have hch_can : ∀ s : Fin 4, CanonM31x4 (ch_arr.val[s.val]'(by rw [ch_arr.property]; exact s.isLt)) := by
          intro s; fin_cases s
          · exact (hch1_i 0 u.val hu_lt).1
          · exact (hch1_i 1 u.val hu_lt).1
          · exact (hch1_i 2 u.val hu_lt).1
          · exact (hch1_i 3 u.val hu_lt).1
        obtain ⟨vals, hvals, hvals_c, hvals_a⟩ := phi_inverse_m31x4_refines pt.x pt.y hpt_xc hpt_yc ch_arr hch_can
        have hvals_val : ∀ (s l : Fin 4),
            absM31x4 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt)) l =
              Online.valueAt ⟨start.val + u.val, by omega⟩ (col32 ⟨4 * group + l.val, by omega⟩) s.val := by
          intro s l
          rw [hvals_a s l]
          have hxy : V2.ZK3.Honest.Trial.Domain.factored (start.val + u.val) = (absM31 pt.x, absM31 pt.y) := hpt_fac.symm
          have hc0 : absM31x4 (ch_arr.val[0]'(by rw [ch_arr.property]; decide)) l = Online.channel ⟨start.val + u.val, by omega⟩ (col32 ⟨4 * group + l.val, by omega⟩) 0 :=
            (hch1_i 0 u.val hu_lt).2 l
          have hc1 : absM31x4 (ch_arr.val[1]'(by rw [ch_arr.property]; decide)) l = Online.channel ⟨start.val + u.val, by omega⟩ (col32 ⟨4 * group + l.val, by omega⟩) 1 :=
            (hch1_i 1 u.val hu_lt).2 l
          have hc2 : absM31x4 (ch_arr.val[2]'(by rw [ch_arr.property]; decide)) l = Online.channel ⟨start.val + u.val, by omega⟩ (col32 ⟨4 * group + l.val, by omega⟩) 2 :=
            (hch1_i 2 u.val hu_lt).2 l
          have hc3 : absM31x4 (ch_arr.val[3]'(by rw [ch_arr.property]; decide)) l = Online.channel ⟨start.val + u.val, by omega⟩ (col32 ⟨4 * group + l.val, by omega⟩) 3 :=
            (hch1_i 3 u.val hu_lt).2 l
          unfold Online.valueAt; rw [hxy]; dsimp only
          rw [hc0, hc1, hc2, hc3]
        -- Compute the 4 write ranges: [base + 128*s .. base + 128*s + 16)
        let base := Usize.wrapping_add (Usize.wrapping_mul u 512#usize) col_off
        have hbase : base.val = u.val * 512 + 16 * group := by
          have hm : (Usize.wrapping_mul u 512#usize).val = u.val * 512 := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
            change (u.val * 512) % 2 ^ UScalarTy.Usize.numBits = _
            exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm, hco]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let off0 := base
        have hoff0 : off0.val = base.val := rfl
        let end0 := Usize.wrapping_add base 16#usize
        let off1 := Usize.wrapping_add base 128#usize
        let end1 := Usize.wrapping_add off1 16#usize
        let off2 := Usize.wrapping_add base (Usize.wrapping_mul 2#usize 128#usize)
        let end2 := Usize.wrapping_add off2 16#usize
        let off3 := Usize.wrapping_add base (Usize.wrapping_mul 3#usize 128#usize)
        let end3 := Usize.wrapping_add off3 16#usize
        have hend0 : end0.val = base.val + 16 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 16 ≤ 2 ^ 31; omega))
        have hoff1 : off1.val = base.val + 128 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 128 ≤ 2 ^ 31; omega))
        have hend1 : end1.val = base.val + 144 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff1]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 128 + 16 ≤ 2 ^ 31; omega))
        have hm2128 : (Usize.wrapping_mul 2#usize 128#usize).val = 256 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
        have hoff2 : off2.val = base.val + 256 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm2128]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hend2 : end2.val = base.val + 272 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff2]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 256 + 16 ≤ 2 ^ 31; omega))
        have hm3128 : (Usize.wrapping_mul 3#usize 128#usize).val = 384 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
        have hoff3 : off3.val = base.val + 384 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm3128]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hend3 : end3.val = base.val + 400 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff3]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 384 + 16 ≤ 2 ^ 31; omega))
        -- 4 sequential store_le_16 writes
        have hvv0 : Array.index_usize vals 0#usize = Result.ok (vals.val[(0 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 0#usize (by rw [vals.property]; decide)
        have hvv1 : Array.index_usize vals 1#usize = Result.ok (vals.val[(1 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 1#usize (by rw [vals.property]; decide)
        have hvv2 : Array.index_usize vals 2#usize = Result.ok (vals.val[(2 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 2#usize (by rw [vals.property]; decide)
        have hvv3 : Array.index_usize vals 3#usize = Result.ok (vals.val[(3 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 3#usize (by rw [vals.property]; decide)
        obtain ⟨s0, b0, hm_0, hsv0, hb_0⟩ := slice_subslice_mut_ok cur off0 end0 (by omega) (by omega)
        obtain ⟨s0', hst0, hs0'l, hs0'i⟩ := m31x4_store_le_16_refines _ (hvals_c 0) s0 (by rw [hsv0, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur1 := b0 s0'
        have hcur1_v : cur1.val = cur.val.take off0.val ++ s0'.val ++ cur.val.drop end0.val := hb_0 s0' (by omega)
        have hcur1_l : cur1.val.length = len * 512 := by rw [hcur1_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur_l]
        obtain ⟨s1, b1, hm_1, hsv1, hb_1⟩ := slice_subslice_mut_ok cur1 off1 end1 (by omega) (by omega)
        obtain ⟨s1', hst1, hs1'l, hs1'i⟩ := m31x4_store_le_16_refines _ (hvals_c 1) s1 (by rw [hsv1, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur2 := b1 s1'
        have hcur2_v : cur2.val = cur1.val.take off1.val ++ s1'.val ++ cur1.val.drop end1.val := hb_1 s1' (by omega)
        have hcur2_l : cur2.val.length = len * 512 := by rw [hcur2_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur1_l]
        obtain ⟨s2, b2, hm_2, hsv2, hb_2⟩ := slice_subslice_mut_ok cur2 off2 end2 (by omega) (by omega)
        obtain ⟨s2', hst2, hs2'l, hs2'i⟩ := m31x4_store_le_16_refines _ (hvals_c 2) s2 (by rw [hsv2, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur3 := b2 s2'
        have hcur3_v : cur3.val = cur2.val.take off2.val ++ s2'.val ++ cur2.val.drop end2.val := hb_2 s2' (by omega)
        have hcur3_l : cur3.val.length = len * 512 := by rw [hcur3_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur2_l]
        obtain ⟨s3, b3, hm_3, hsv3, hb_3⟩ := slice_subslice_mut_ok cur3 off3 end3 (by omega) (by omega)
        obtain ⟨s3', hst3, hs3'l, hs3'i⟩ := m31x4_store_le_16_refines _ (hvals_c 3) s3 (by rw [hsv3, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur4 := b3 s3'
        have hcur4_v : cur4.val = cur3.val.take off3.val ++ s3'.val ++ cur3.val.drop end3.val := hb_3 s3' (by omega)
        have hcur4_l : cur4.val.length = len * 512 := by rw [hcur4_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur3_l]
        have hinv4 : ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 512),
            ((k % 128) / 16 < group ∨ (u0 < u1.val ∧ (k % 128) / 16 = group)) →
            (cur4.val[u0 * 512 + k]'(by omega)).val.toUInt8 =
              Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
          intro u0 hu0 k hk hcond
          let pos := u0 * 512 + k
          have hfin32 : (k % 128) / 16 = group →
              Fin.ofNat 32 (k / 4) = ⟨4 * group + (k % 16) / 4, by omega⟩ := by
            intro hgp; apply Fin.ext; change (k / 4) % 32 = 4 * group + (k % 16) / 4; omega
          by_cases hme : u0 = u.val ∧ (k % 128) / 16 = group
          · rcases hme with ⟨rfl, hgp⟩
            have hcol_eq := hfin32 hgp
            have hrem16 : k % 16 < 16 := Nat.mod_lt k (by decide)
            have hpt_cases : k / 128 = 0 ∨ k / 128 = 1 ∨ k / 128 = 2 ∨ k / 128 = 3 := by omega
            rcases hpt_cases with hs0 | hs1 | hs2 | hs3
            · have hpos : pos = off0.val + (k % 16) := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
                simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
                simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h10 : cur1.val[pos]'(by omega) = s0'.val[k % 16]'(by omega) := by
                simp only [hcur1_v]
                have := getElem_splice_in cur.val s0'.val off0.val end0.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off0.val = k % 16 by omega] using this
              rw [h43, h32, h21, h10, hs0'i (k % 16) hrem16, hvals_val 0 ⟨(k % 16) / 4, by omega⟩, hcol_eq, hs0]
              unfold Online.octet; rw [show (k % 16) % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off1.val + (k % 16) := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
                simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h21 : cur2.val[pos]'(by omega) = s1'.val[k % 16]'(by omega) := by
                simp only [hcur2_v]
                have := getElem_splice_in cur1.val s1'.val off1.val end1.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off1.val = k % 16 by omega] using this
              rw [h43, h32, h21, hs1'i (k % 16) hrem16, hvals_val 1 ⟨(k % 16) / 4, by omega⟩, hcol_eq, hs1]
              unfold Online.octet; rw [show (k % 16) % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off2.val + (k % 16) := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = s2'.val[k % 16]'(by omega) := by
                simp only [hcur3_v]
                have := getElem_splice_in cur2.val s2'.val off2.val end2.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off2.val = k % 16 by omega] using this
              rw [h43, h32, hs2'i (k % 16) hrem16, hvals_val 2 ⟨(k % 16) / 4, by omega⟩, hcol_eq, hs2]
              unfold Online.octet; rw [show (k % 16) % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off3.val + (k % 16) := by omega
              have h43 : cur4.val[pos]'(by omega) = s3'.val[k % 16]'(by omega) := by
                simp only [hcur4_v]
                have := getElem_splice_in cur3.val s3'.val off3.val end3.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off3.val = k % 16 by omega] using this
              rw [h43, hs3'i (k % 16) hrem16, hvals_val 3 ⟨(k % 16) / 4, by omega⟩, hcol_eq, hs3]
              unfold Online.octet; rw [show (k % 16) % 4 = k % 4 by omega]; rfl
          · have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
              simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
              simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
              simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h10 : cur1.val[pos]'(by omega) = cur.val[pos]'(by omega) := by
              simp only [hcur1_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            rw [h43, h32, h21, h10]; exact hinv u0 hu0 k hk (by omega)
        obtain ⟨lb1, hrest, h1, h2⟩ := ih u1 (by omega) cur4 hcur4_l hinv4
        refine ⟨lb1, ?_, h1, h2⟩
        have hbody : f5w24_prover.encode_c1_block_into_loop0_loop1.body dom1 ch1 col_off
            { start := u, «end» := dom.len } cur =
            Result.ok (ControlFlow.cont ({ start := u1, «end» := dom.len }, cur4)) := by
          unfold f5w24_prover.encode_c1_block_into_loop0_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hpt_get, bind_ok, hv0, bind_ok, hmx0, bind_ok, hv1, bind_ok, hmx1, bind_ok,
              hv2, bind_ok, hmx2, bind_ok, hv3, bind_ok, hmx3, bind_ok, hvals, bind_ok,
              c1_leaf_bytes_eq, bind_ok, bind_lift, bind_lift, hvv0, bind_ok, bind_lift,
              hm_0, prod_bind_ok, hst0, bind_ok, hvv1, bind_ok, c1_point_bytes_eq, bind_ok,
              bind_lift, bind_lift, bind_lift, hm_1, prod_bind_ok, hst1, bind_ok,
              hvv2, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift,
              hm_2, prod_bind_ok, hst2, bind_ok, hvv3, bind_ok,
              bind_lift, bind_lift, bind_lift, bind_lift, bind_lift,
              hm_3, prod_bind_ok, hst3, bind_ok]
        conv_lhs => unfold f5w24_prover.encode_c1_block_into_loop0_loop1; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux len 0#usize (by change 0 + len = len; omega) lb0 hlb0
      (fun u0 hu0 k hk hcond => hlb_prev u0 hu0 k hk (by rcases hcond with h | ⟨h0, _⟩; exact h; change u0 < 0 at h0; omega))
  -- Outer loop over groups g = 0 .. 7
  have houter : ∀ (rem : ℕ) (g : Usize) (_ : g.val + rem = 8)
      (cur_lb : Slice U8) (cur_ch : Array (alloc.vec.Vec M31x4) 4#usize) (cur_scr : Slice M31x4)
      (hlb_l : cur_lb.val.length = len * 512)
      (hch_l : ∀ (s : ℕ) (hs : s < 4), (cur_ch.val[s]'(by rw [cur_ch.property]; exact hs)).val.length = len)
      (hscr_l : cur_scr.val.length = len)
      (hinv : ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 512),
        (k % 128) / 16 < g.val →
        (cur_lb.val[u * 512 + k]'(by omega)).val.toUInt8 =
          Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k),
      ∃ lb' ch' scr',
        f5w24_prover.encode_c1_block_into_loop0 { start := g, «end» := 8#usize }
          dom1 c1_packed cur_lb cur_ch cur_scr dom.len = Result.ok (dom1, lb', ch', scr') ∧
        ∃ hlb' : lb'.val.length = len * 512,
        (∀ (s : ℕ) (hs : s < 4), (ch'.val[s]'(by rw [ch'.property]; exact hs)).val.length = len) ∧
        scr'.val.length = len ∧
        ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 512),
          (lb'.val[u * 512 + k]'(by omega)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col32 (Fin.ofNat 32 (k / 4))) (k / 128)) k := by
    intro rem; induction rem with
    | zero =>
      intro g hg cur_lb cur_ch cur_scr hlb_l hch_l hscr_l hinv
      have hgeq : g = 8#usize := UScalar.val_eq_imp _ _ (by change g.val = 8; omega)
      refine ⟨cur_lb, cur_ch, cur_scr, ?_, hlb_l, hch_l, hscr_l, fun u hu k hk => hinv u hu k hk (by omega)⟩
      rw [hgeq]
      conv_lhs => unfold f5w24_prover.encode_c1_block_into_loop0; rw [loop]
      have hbody : f5w24_prover.encode_c1_block_into_loop0.body c1_packed dom.len
          { start := 8#usize, «end» := 8#usize } dom1 cur_lb cur_ch cur_scr =
          Result.ok (ControlFlow.done (dom1, cur_lb, cur_ch, cur_scr)) := by
        unfold f5w24_prover.encode_c1_block_into_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ rem ih =>
      intro g hg cur_lb cur_ch cur_scr hlb_l hch_l hscr_l hinv
      have hg_lt : g.val < 8 := by omega
      let g1 : Usize := UScalar.ofNatCore (g.val + 1) (usize_lt_pow_w _ (by omega))
      have hg1 : g1.val = g.val + 1 := rfl
      have hnext := usize_step_next_lt_w g 8#usize (by change g.val < 8; exact hg_lt) (by decide)
      obtain ⟨ch1, scr1, hev, hch1_l, hscr1_l, hch1_i⟩ := heval_ch g hg_lt cur_ch hch_l cur_scr hscr_l
      let col_off := Usize.wrapping_mul g 16#usize
      have hco : col_off.val = 16 * g.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
        change (g.val * 16) % 2 ^ UScalarTy.Usize.numBits = 16 * g.val
        rw [mul_comm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      obtain ⟨lb1, hsc, hlb1_l, hlb1_i⟩ := hscatter g.val hg_lt col_off hco ch1 hch1_l hch1_i cur_lb hlb_l hinv
      obtain ⟨lb', ch', scr', hrest, h1, h2, h3, h4⟩ :=
        ih g1 (by omega) lb1 ch1 scr1 hlb1_l hch1_l hscr1_l (fun u hu k hk hlt => hlb1_i u hu k hk (by omega))
      refine ⟨lb', ch', scr', ?_, h1, h2, h3, h4⟩
      have hbody : f5w24_prover.encode_c1_block_into_loop0.body c1_packed dom.len
          { start := g, «end» := 8#usize } dom1 cur_lb cur_ch cur_scr =
          Result.ok (ControlFlow.cont ({ start := g1, «end» := 8#usize }, dom1, lb1, ch1, scr1)) := by
        unfold f5w24_prover.encode_c1_block_into_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [hev, prod_bind_ok, bind_lift, hsc, prod_bind_ok]
      conv_lhs => unfold f5w24_prover.encode_c1_block_into_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  obtain ⟨lb', ch', scr', hloop0, hlb'_l, hch'_l, hscr'_l, hlb'_i⟩ :=
    houter 8 0#usize (by change 0 + 8 = 8; rfl) leaf_bufs ch scratch hlb hch hscr
      (fun _ _ _ _ hlt => by change _ < 0 at hlt; omega)
  obtain ⟨out', hhash, hout'_l, hout'_i⟩ :=
    hash_c1_leaves_batch_refines O hF aspis_core.r0.merkle.C1_TAG salt_seed start lb' out_leaves
      (by omega) (by rw [hlb'_l, hol]; ring)
  refine ⟨dom1, lb', ch', scr', out', ?_, hdom1.shape, hlb'_l, hch'_l, hscr'_l, by omega, ?_⟩
  · unfold f5w24_prover.encode_c1_block_into
    rw [hfill, rok_bind, hloop0, prod4_bind_ok]; simp only [↓reduceIte]; rw [hhash, rok_bind]
  · intro u hu
    rw [hout'_i u (by omega)]
    have hu_n : start.val + u < V2.Sound.N := by change start.val + u < 2 ^ 21; omega
    simp only [c1LeafDigest, hu_n, ↓reduceDIte]
    apply congrArg (leafDigest O aspis_core.r0.merkle.C1_TAG salt_seed (start.val + u))
    apply List.ext_getElem
    · simp only [ProverRefine2.bytes, List.length_map, list_length_slice lb'.val (512 * u) (512 * (u + 1)) (by omega) (by omega), c1LeafBytes, List.length_ofFn]; omega
    · intro k hk1 hk2
      have hk : k < 512 := by simp only [c1LeafBytes, List.length_ofFn] at hk2; exact hk2
      simp only [ProverRefine2.bytes, List.getElem_map, c1LeafBytes, List.getElem_ofFn]
      have hget := list_getElem_slice lb'.val (512 * u) (512 * (u + 1)) k (by omega) (by omega) (by omega)
      have hidx_eq : 512 * u + k = u * 512 + k := by ring
      have hel : (lb'.val.slice (512 * u) (512 * (u + 1)))[k]'(by rw [list_length_slice lb'.val (512 * u) (512 * (u + 1)) (by omega) (by omega)]; omega) =
          lb'.val[u * 512 + k]'(by omega) := by
        rw [hget]; simp only [hidx_eq]
      rw [hel]; exact hlb'_i u hu k hk

/-- Helper: nested `core.array.from_fn` packing all 8×4 C1 channels (for `commit_c1_f5` & `subtree_c1_leaves`). -/
private theorem pack_c1_from_fn_refines
    {F8 : Type} (inst8 : core.ops.function.FnMut F8 Usize (Array (Array M31x4 256#usize) 4#usize))
    (c8 : F8)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize)
    (hcall8 : ∀ (g : Usize) (_hg : g.val < 8),
      ∃ a4 : Array (Array M31x4 256#usize) 4#usize,
        inst8.call_mut c8 g = Result.ok (a4, c8) ∧
        ∀ (s : Fin 4) (j : Fin 256),
          let v := (a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).val[j.val]'(by
            rw [(a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).property]; exact j.isLt)
          CanonM31x4 v ∧ ∀ l : Fin 4,
            absM31x4 v l = c1Col32 base_coeffs d_coeffs ⟨4 * g.val + l.val, by omega⟩ ⟨4 * j.val + s.val, by omega⟩) :
    ∃ packed : Array (Array (Array M31x4 256#usize) 4#usize) 8#usize,
      core.array.from_fn 8#usize inst8 c8 = Result.ok packed ∧
      C1PackedInv (c1Col32 base_coeffs d_coeffs) packed := by
  have hsp := core.array.from_fn.spec (T := Array (Array M31x4 256#usize) 4#usize) (F := F8)
    8#usize inst8 c8 (fun _ g => g = c8)
    (fun g a4 => ∀ hg : g < 8, ∀ (s : Fin 4) (j : Fin 256),
      let v := (a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).val[j.val]'(by
        rw [(a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).property]; exact j.isLt)
      CanonM31x4 v ∧ ∀ l : Fin 4,
        absM31x4 v l = c1Col32 base_coeffs d_coeffs ⟨4 * g + l.val, by omega⟩ ⟨4 * j.val + s.val, by omega⟩)
    rfl (fun i st hi hst => by
      subst hst
      obtain ⟨a4, hok, ha4⟩ := hcall8 i hi
      simp only [hok, spec_ok]
      exact ⟨fun _ => ha4, rfl⟩)
  obtain ⟨packed, hok, hp⟩ := spec_elim hsp
  exact ⟨packed, hok, fun g s j => hp g.val (by rw [packed.property]; exact g.isLt) g.isLt s j⟩

/-- **Headline C1 commitment refinement**: `commit_c1_f5` (`fast_sha = true`) produces a
`PrunedArityTree` satisfying `TreeCommitted O (c1LeafDigest O salt_seed col32)`. -/
theorem commit_c1_f5_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (shared : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv 1024 shared)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))
    (hd : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (salt_seed : Block) :
    ∃ tree : f5w24_prover.PrunedArityTree,
      f5w24_prover.commit_c1_f5 inst hash true shared base_coeffs d_coeffs salt_seed =
        Result.ok (core.result.Result.Ok tree) ∧
      TreeCommitted O (c1LeafDigest O salt_seed (c1Col32 base_coeffs d_coeffs)) tree := by
  let col32 := c1Col32 base_coeffs d_coeffs
  let leaves := c1LeafDigest O salt_seed col32
  have hsh_len : shared.len = 1024#usize := UScalar.val_eq_imp _ _ (by rw [hsh.len_eq]; rfl)
  -- Pack 8×4×256 C1 channels
  obtain ⟨packed, hpack_ok, hpack_inv⟩ := pack_c1_from_fn_refines
    (f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 inst)
    (base_coeffs, d_coeffs) base_coeffs d_coeffs (fun g hg => by
      have hsp4 := core.array.from_fn.spec (T := Array M31x4 256#usize)
        (F := f5w24_prover.commit_c1_f5.closure.closure H)
        4#usize (f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
        (base_coeffs, d_coeffs, g) (fun _ st => st = (base_coeffs, d_coeffs, g))
        (fun s a256 => ∀ hs : s < 4, ∀ j : Fin 256,
          let v := a256.val[j.val]'(by rw [a256.property]; exact j.isLt)
          CanonM31x4 v ∧ ∀ l : Fin 4,
            absM31x4 v l = col32 ⟨4 * g.val + l.val, by omega⟩ ⟨4 * j.val + s, by omega⟩)
        rfl (fun s st hs hst => by
          subst hst
          obtain ⟨a256, ha256, hi256⟩ := pack_c1_channel_coeffs_refines base_coeffs d_coeffs hbase hd g s hg hs
          have hcall : (f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst).call_mut
              (base_coeffs, d_coeffs, g) s = Result.ok (a256, (base_coeffs, d_coeffs, g)) := by
            unfold f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
              f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
            change (do
              let a2 ← f5w24_prover.pack_c1_channel_coeffs base_coeffs d_coeffs g s
              Result.ok (a2, ((base_coeffs, d_coeffs, g) : f5w24_prover.commit_c1_f5.closure.closure H))) = _
            rw [ha256]; exact bind_ok a256 _
          rw [hcall]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨fun _ => hi256, rfl⟩)
      obtain ⟨a4, ha4_ok, ha4_i⟩ := spec_elim hsp4
      refine ⟨a4, ?_, fun s j => ha4_i s.val (by rw [a4.property]; exact s.isLt) s.isLt j⟩
      unfold f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
        f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
      change (do
        let a2 ← core.array.from_fn 4#usize
          (f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
          ((base_coeffs, d_coeffs, g) : f5w24_prover.commit_c1_f5.closure.closure H)
        Result.ok (a2, ((base_coeffs, d_coeffs) : f5w24_prover.commit_c1_f5.closure H))) = _
      rw [ha4_ok]; exact bind_ok a4 _)
  -- Allocate top_leaves (8192) and BlockDomainF5(1024) and scratch buffers
  have hcl_blk : (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8).cloneInst.clone zeroBlock = Result.ok zeroBlock := by
    have hu : ∀ b : U8, core.clone.CloneU8.clone b = Result.ok b := fun _ => rfl
    change (core.clone.CloneArray 32#usize core.clone.CloneU8).clone zeroBlock = Result.ok zeroBlock
    unfold core.clone.CloneArray; dsimp only
    obtain ⟨a', ha', heq⟩ := spec_elim (core.array.CloneArray.clone_spec core.clone.CloneU8 zeroBlock (fun b _ => hu b))
    rw [ha', ← heq]
  obtain ⟨top0, htop0_ok, htop0_val⟩ := heap_filled_ok _ htr .block32 8192#usize (by decide) zeroBlock hcl_blk
  have htop0_l : top0.val.length = 8192 := by rw [htop0_val, List.length_replicate]; rfl
  obtain ⟨dom0, hdom0_ok, hdom0_sh⟩ := block_domain_new_refines htr shared.len (Or.inr hsh.len_eq)
  rw [hsh.len_eq] at hdom0_sh
  obtain ⟨lb0, hlb0_ok, hlb0_v⟩ := vec_from_elem_u8_ok 0#u8 (Usize.wrapping_mul shared.len 512#usize)
  have hlb0_l : lb0.val.length = 1024 * 512 := by
    rw [hlb0_v, List.length_replicate, Usize.wrapping_mul_val_eq, UScalar.size_def, hsh.len_eq]
    change (1024 * 512) % 2 ^ UScalarTy.Usize.numBits = 1024 * 512
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
  obtain ⟨mxz, hmxz, _⟩ := m31x4_zero_refines
  obtain ⟨v0, hv0_ok, hv0_v⟩ := vec_from_elem_m31x4_ok mxz shared.len
  obtain ⟨blk0, hblk0_ok, hblk0_v⟩ := vec_from_elem_block_ok zeroBlock shared.len
  obtain ⟨sub0, hsub0_ok, hsub0_v⟩ := vec_from_elem_block_ok zeroBlock 256#usize
  have hv0_l : v0.val.length = 1024 := by rw [hv0_v, List.length_replicate, hsh.len_eq]
  have hblk0_l : blk0.val.length = 1024 := by rw [hblk0_v, List.length_replicate, hsh.len_eq]
  have hsub0_l : sub0.val.length = 256 := by rw [hsub0_v, List.length_replicate]; rfl
  -- Inner loop: reduce 4 subtrees per 1024-fibre block
  have hsub_loop : ∀ (blk_idx : ℕ) (hblk_lt : blk_idx < 2048) (start : Usize) (hstart : start.val = 1024 * blk_idx)
      (block_leaves : alloc.vec.Vec Block) (hbl_l : block_leaves.val.length = 1024)
      (hbl_i : ∀ (u : ℕ) (hu : u < 1024), block_leaves.val[u]'(by omega) = leaves (start.val + u))
      (cur_top : alloc.vec.Vec Block) (hct_l : cur_top.val.length = 8192)
      (hct_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk_idx),
        cur_top.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid)
      (cur_sub : alloc.vec.Vec Block) (hcs_l : cur_sub.val.length = 256),
      ∃ top1 sub1,
        f5w24_prover.commit_c1_f5_loop0_loop0 inst 256#usize { start := 0#usize, «end» := 4#usize }
          hash true cur_top block_leaves cur_sub start = Result.ok (top1, sub1) ∧
        ∃ htop1_l : top1.val.length = 8192,
        sub1.val.length = 256 ∧
        ∀ (sid : ℕ) (hsid : sid < 4 * (blk_idx + 1)),
          top1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
    intro blk_idx hblk_lt start hstart block_leaves hbl_l hbl_i cur_top hct_l hct_i cur_sub hcs_l
    have haux : ∀ (rem : ℕ) (sub : Usize) (_ : sub.val + rem = 4)
        (tcur : alloc.vec.Vec Block) (scur : alloc.vec.Vec Block)
        (ht_l : tcur.val.length = 8192) (hs_l : scur.val.length = 256)
        (ht_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk_idx + sub.val),
          tcur.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid),
        ∃ top1 sub1,
          f5w24_prover.commit_c1_f5_loop0_loop0 inst 256#usize { start := sub, «end» := 4#usize }
            hash true tcur block_leaves scur start = Result.ok (top1, sub1) ∧
          ∃ htop1_l : top1.val.length = 8192,
          sub1.val.length = 256 ∧
          ∀ (sid : ℕ) (hsid : sid < 4 * (blk_idx + 1)),
            top1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
      intro rem; induction rem with
      | zero =>
        intro sub hsub tcur scur ht_l hs_l ht_i
        have hseq : sub = 4#usize := UScalar.val_eq_imp _ _ (by change sub.val = 4; omega)
        refine ⟨tcur, scur, ?_, ht_l, hs_l, fun sid hsid => ht_i sid (by omega)⟩
        rw [hseq]
        conv_lhs => unfold f5w24_prover.commit_c1_f5_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.commit_c1_f5_loop0_loop0.body inst 256#usize hash true block_leaves start
            { start := 4#usize, «end» := 4#usize } tcur scur = Result.ok (ControlFlow.done (tcur, scur)) := by
          unfold f5w24_prover.commit_c1_f5_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ rem ih =>
        intro sub hsub tcur scur ht_l hs_l ht_i
        have hsub_lt : sub.val < 4 := by omega
        let sub1 : Usize := UScalar.ofNatCore (sub.val + 1) (usize_lt_pow_w _ (by omega))
        have hsub1 : sub1.val = sub.val + 1 := rfl
        have hnext := usize_step_next_lt_w sub 4#usize (by change sub.val < 4; exact hsub_lt) (by decide)
        let off := Usize.wrapping_mul sub 256#usize
        have hoff : off.val = 256 * sub.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          change (sub.val * 256) % 2 ^ UScalarTy.Usize.numBits = _
          rw [mul_comm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let off_end := Usize.wrapping_add off 256#usize
        have hoff_end : off_end.val = 256 * sub.val + 256 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff]
          change (256 * sub.val + 256) % 2 ^ UScalarTy.Usize.numBits = _
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        obtain ⟨s_sub, back_sub0, hdm0, hs_sub_v, hback_sub0⟩ := vec_deref_mut_ok scur
        obtain ⟨s_src, hsrc_ok, hsrc_v⟩ := vec_index_range_block_ok block_leaves off off_end (by omega) (by omega)
        have hsrc_l : s_src.val.length = 256 := by rw [hsrc_v, list_length_slice _ _ _ (by omega) (by omega)]; omega
        have hcp := slice_copy_block_full s_sub s_src (by rw [hs_sub_v, hs_l, hsrc_l])
        let scur1 := back_sub0 s_src
        have hscur1_v : scur1.val = s_src.val := hback_sub0 s_src
        obtain ⟨s_sub1, back_sub1, hdm1, hs_sub1_v, hback_sub1⟩ := vec_deref_mut_ok scur1
        obtain ⟨s_sub2, hred, hs_sub2_l⟩ := reduce_subtree_root_fast_fullLayer inst hash O hO.fast leaves
          (4 * blk_idx + sub.val) s_sub1 (by rw [hs_sub1_v, hscur1_v, hsrc_l]) (fun u hu => by
            have hget := list_getElem_slice block_leaves.val off.val off_end.val u (by omega) (by omega) (by omega)
            have h1 : s_sub1.val[u]'(by rw [hs_sub1_v, hscur1_v, hsrc_l]; exact hu) =
                block_leaves.val[off.val + u]'(by omega) := by
              simp only [hs_sub1_v, hscur1_v, hsrc_v]; exact hget
            rw [h1, hbl_i (off.val + u) (by omega)]
            apply congrArg leaves; omega)
        let sid_u := Usize.wrapping_shr (Usize.wrapping_add start off) (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS)
        have hsb8 : (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS).val = 8 := by
          unfold f5w24_prover.SUBTREE_BITS
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
        have hsid_u : sid_u.val = 4 * blk_idx + sub.val := by
          have hadd : (Usize.wrapping_add start off).val = 1024 * blk_idx + 256 * sub.val := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def, hstart, hoff]
            exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          rw [usize_shr_val _ _ (by omega), hadd, hsb8]; omega
        obtain ⟨_, back_top, htop_mut, _, htop_back⟩ := vec_index_mut_usize_ok tcur sid_u (by omega)
        let tcur1 := back_top (fullMerkleLayer O leaves 8 (4 * blk_idx + sub.val))
        let scur2 := back_sub1 s_sub2
        have htcur1_v : tcur1.val = tcur.val.set sid_u.val (fullMerkleLayer O leaves 8 (4 * blk_idx + sub.val)) := htop_back _
        have htcur1_l : tcur1.val.length = 8192 := by rw [htcur1_v, List.length_set, ht_l]
        have hscur2_l : scur2.val.length = 256 := by rw [hback_sub1, hs_sub2_l]
        have ht1_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk_idx + sub1.val),
            tcur1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
          intro sid hsid
          by_cases heq : sid = 4 * blk_idx + sub.val
          · have hel : tcur1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 (4 * blk_idx + sub.val) := by
              simp only [htcur1_v]; exact list_getElem_set_eq tcur.val sid_u.val sid _ (by omega) (by omega)
            rw [hel, heq]
          · have hel : tcur1.val[sid]'(by omega) = tcur.val[sid]'(by omega) := by
              simp only [htcur1_v]; exact list_getElem_set_ne tcur.val sid_u.val sid _ (by omega) (by omega)
            rw [hel]; exact ht_i sid (by omega)
        obtain ⟨top1, s1_out, hrest, h1, h2, h3⟩ := ih sub1 (by omega) tcur1 scur2 htcur1_l hscur2_l ht1_i
        refine ⟨top1, s1_out, ?_, h1, h2, h3⟩
        have hbody : f5w24_prover.commit_c1_f5_loop0_loop0.body inst 256#usize hash true block_leaves start
            { start := sub, «end» := 4#usize } tcur scur =
            Result.ok (ControlFlow.cont ({ start := sub1, «end» := 4#usize }, tcur1, scur2)) := by
          unfold f5w24_prover.commit_c1_f5_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, hdm0, lift_prod_bind, rlift_bind, hsrc_ok, rok_bind, hcp, rok_bind, hdm1, lift_prod_bind, hred, prod_bind_ok, rlift_bind, rlift_bind, rlift_bind, htop_mut, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.commit_c1_f5_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux 4 0#usize (by change 0 + 4 = 4; rfl) cur_top cur_sub hct_l hcs_l (fun sid hsid => hct_i sid (by change sid < 4 * blk_idx + 0 at hsid; omega))
  -- Outer loop: 2048 blocks of 1024 fibres
  have hblk_loop : ∀ (rem : ℕ) (blk : Usize) (_ : blk.val + rem = 2048)
      (tcur : alloc.vec.Vec Block) (dcur : f5w24_prover.BlockDomainF5)
      (lbcur : alloc.vec.Vec U8) (chcur : Array (alloc.vec.Vec M31x4) 4#usize)
      (scrcur : alloc.vec.Vec M31x4) (blcur : alloc.vec.Vec Block) (subcur : alloc.vec.Vec Block)
      (ht_l : tcur.val.length = 8192) (hd_sh : BlockDomainShape 1024 dcur)
      (hlb_l : lbcur.val.length = 1024 * 512)
      (hch_l : ∀ (s : ℕ) (hs : s < 4), (chcur.val[s]'(by rw [chcur.property]; exact hs)).val.length = 1024)
      (hscr_l : scrcur.val.length = 1024) (hbl_l : blcur.val.length = 1024) (hsub_l : subcur.val.length = 256)
      (ht_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk.val),
        tcur.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid),
      ∃ top_out : alloc.vec.Vec Block,
        f5w24_prover.commit_c1_f5_loop0 inst 256#usize { start := blk, «end» := 2048#usize }
          hash true shared.len shared.lo_pts salt_seed packed tcur shared.len 4#usize
          dcur lbcur chcur scrcur blcur subcur = Result.ok top_out ∧
        ∃ hto_l : top_out.val.length = 8192,
        ∀ (sid : ℕ) (hsid : sid < 8192),
          top_out.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
    intro rem; induction rem with
    | zero =>
      intro blk hblk tcur dcur lbcur chcur scrcur blcur subcur ht_l _ _ _ _ _ _ ht_i
      have hbeq : blk = 2048#usize := UScalar.val_eq_imp _ _ (by change blk.val = 2048; omega)
      refine ⟨tcur, ?_, ht_l, fun sid hsid => ht_i sid (by omega)⟩
      rw [hbeq]
      conv_lhs => unfold f5w24_prover.commit_c1_f5_loop0; rw [loop]
      have hbody : f5w24_prover.commit_c1_f5_loop0.body inst 256#usize hash true shared.len shared.lo_pts
          salt_seed packed shared.len 4#usize { start := 2048#usize, «end» := 2048#usize }
          tcur dcur lbcur chcur scrcur blcur subcur = Result.ok (ControlFlow.done tcur) := by
        unfold f5w24_prover.commit_c1_f5_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ rem ih =>
      intro blk hblk tcur dcur lbcur chcur scrcur blcur subcur ht_l hd_sh hlb_l hch_l hscr_l hbl_l hsub_l ht_i
      have hblk_lt : blk.val < 2048 := by omega
      let blk1 : Usize := UScalar.ofNatCore (blk.val + 1) (usize_lt_pow_w _ (by omega))
      have hblk1 : blk1.val = blk.val + 1 := rfl
      have hnext := usize_step_next_lt_w blk 2048#usize (by change blk.val < 2048; exact hblk_lt) (by decide)
      let start := Usize.wrapping_mul blk shared.len
      have hstart : start.val = 1024 * blk.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hsh.len_eq, mul_comm]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      obtain ⟨s_lb, back_lb, hdm_lb, hslb_v, hblb⟩ := vec_deref_mut_ok lbcur
      obtain ⟨s_scr, back_scr, hdm_scr, hsscr_v, hbscr⟩ := vec_deref_mut_ok scrcur
      obtain ⟨s_bl, back_bl, hdm_bl, hsbl_v, hbbl⟩ := vec_deref_mut_ok blcur
      have hsh_eq : ({ len := shared.len, lo_pts := shared.lo_pts } : f5w24_prover.SharedLoPoints) = shared := by
        cases shared; rfl
      obtain ⟨d1, s_lb1, ch1, s_scr1, s_bl1, henc, hd1_sh, hslb1_l, hch1_l, hsscr1_l, hsbl1_l, hsbl1_i⟩ :=
        encode_c1_block_into_refines inst hash O hO.fast hrev hrev8 1024 (Or.inr rfl)
          shared hsh dcur hd_sh start ⟨blk.val, hstart⟩ (by omega) col32 packed hpack_inv salt_seed
          s_lb (by rw [hslb_v]; exact hlb_l) chcur hch_l s_scr (by rw [hsscr_v]; exact hscr_l)
          s_bl (by rw [hsbl_v]; exact hbl_l)
      let bl1 := back_bl s_bl1
      let scr1 := back_scr s_scr1
      let lb1 := back_lb s_lb1
      obtain ⟨t1, sub1, hsub_ok, ht1_l, hsub1_l, ht1_i⟩ :=
        hsub_loop blk.val hblk_lt start hstart bl1 (by rw [hbbl]; exact hsbl1_l)
          (fun u hu => by simp only [bl1, hbbl]; exact hsbl1_i u hu)
          tcur ht_l ht_i subcur hsub_l
      obtain ⟨top_out, hrest, h1, h2⟩ :=
        ih blk1 (by omega) t1 d1 lb1 ch1 scr1 bl1 sub1 ht1_l hd1_sh
          (by rw [hblb]; exact hslb1_l) hch1_l (by rw [hbscr]; exact hsscr1_l) (by rw [hbbl]; exact hsbl1_l) hsub1_l
          (fun sid hsid => ht1_i sid (by omega))
      refine ⟨top_out, ?_, h1, h2⟩
      have hbody : f5w24_prover.commit_c1_f5_loop0.body inst 256#usize hash true shared.len shared.lo_pts
          salt_seed packed shared.len 4#usize { start := blk, «end» := 2048#usize }
          tcur dcur lbcur chcur scrcur blcur subcur =
          Result.ok (ControlFlow.cont ({ start := blk1, «end» := 2048#usize }, t1, d1, lb1, ch1, scr1, bl1, sub1)) := by
        unfold f5w24_prover.commit_c1_f5_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [rlift_bind, hdm_lb, lift_prod_bind, hdm_scr, lift_prod_bind, hdm_bl, lift_prod_bind, hsh_eq, henc, prod5_bind_ok, hsub_ok, prod_bind_ok]
      conv_lhs => unfold f5w24_prover.commit_c1_f5_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  let ch0 := Array.make 4#usize [v0, v0, v0, v0]
  have hch0_l : ∀ (s : ℕ) (hs : s < 4), (ch0.val[s]'(by rw [ch0.property]; exact hs)).val.length = 1024 := by
    intro s hs; interval_cases s <;> exact hv0_l
  obtain ⟨top_out, htop_loop, htop_l, htop_i⟩ :=
    hblk_loop 2048 0#usize (by change 0 + 2048 = 2048; rfl)
      top0 dom0 lb0 ch0 v0 blk0 sub0 htop0_l hdom0_sh hlb0_l hch0_l hv0_l hblk0_l hsub0_l
      (fun _ hsid => by change _ < 0 at hsid; omega)
  have htop_row : top_out.val = fullMerkleRow O leaves 8 0 8192 := by
    apply List.ext_getElem (by rw [htop_l]; simp [fullMerkleRow])
    intro sid hsid _
    rw [htop_i sid (by omega)]; simp [fullMerkleRow]
  obtain ⟨tree, htree_ok, htree_inv⟩ := from_top_leaves_refines inst hash O hO htrunc leaves top_out true htop_row
  refine ⟨tree, ?_, htree_inv⟩
  have hdiv_sub : shared.len / 256#usize = Result.ok 4#usize := by
    rw [hsh_len]; exact usize_div_eq 1024#usize 256#usize 4#usize (by decide) (by decide)
  have hdiv_blk : 2097152#usize / shared.len = Result.ok 2048#usize := by
    rw [hsh_len]; exact usize_div_eq 2097152#usize 1024#usize 2048#usize (by decide) (by decide)
  have hme : ∀ {T C : Type} (finst : core.ops.function.FnOnce C aspis_core.r0.Error verifier.Error) (c : C) (x : T),
      core.result.Result.map_err finst (core.result.Result.Ok x) c = Result.ok (core.result.Result.Ok x) := fun _ _ _ => rfl
  have hbr : ∀ {T : Type} (x : T),
      core.result.Result.Insts.CoreOpsTry.branch (E := verifier.Error) (core.result.Result.Ok x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  unfold f5w24_prover.commit_c1_f5
  rw [hpack_ok, bind_ok, top_leaves_eq, bind_ok, htop0_ok, bind_ok, hme, bind_ok, hbr, bind_ok]
  dsimp only
  rw [subtree_leaves_eq, bind_ok, hdiv_sub, bind_ok, fibre_count_eq, bind_ok, hdiv_blk, bind_ok,
      hdom0_ok, bind_ok, hbr, bind_ok]
  dsimp only
  rw [c1_leaf_bytes_eq, rok_bind, rlift_bind, hlb0_ok, rok_bind, hmxz, rok_bind,
      hv0_ok, rok_bind, rok_bind, rok_bind, rok_bind, rok_bind,
      hblk0_ok, rok_bind, hsub0_ok, rok_bind, htop_loop, rok_bind, htree_ok, rok_bind]

/-- Refinement of `subtree_c1_leaves` (`fast_sha = true`): returns the exact 256 leaves of C1
subtree `sid < 8192`, matching `c1LeafDigest O salt_seed col32 (256 * sid + u)`. -/
theorem subtree_c1_leaves_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hF : FastOracle O)
    (htr : TryReserveExactSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (shared256 : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv 256 shared256)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (d_coeffs : Array Quintic 1024#usize)
    (hbase : ∀ (c : Fin 27) (j : Fin 1024),
      CanonM31 ((base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).val[j.val]'(by
        rw [(base_coeffs.val[c.val]'(by rw [base_coeffs.property]; exact c.isLt)).property]; exact j.isLt)))
    (hd : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (salt_seed : Block) (sid : U32) (hsid : sid.val < 8192) :
    ∃ leaves_vec : alloc.vec.Vec Block,
      f5w24_prover.subtree_c1_leaves inst hash true shared256 base_coeffs d_coeffs salt_seed sid =
        Result.ok (core.result.Result.Ok leaves_vec) ∧
      ∃ hlen : leaves_vec.val.length = 256,
      ∀ (u : ℕ) (hu : u < 256),
        leaves_vec.val[u]'(by omega) =
          c1LeafDigest O salt_seed (c1Col32 base_coeffs d_coeffs) (256 * sid.val + u) := by
  let col32 := c1Col32 base_coeffs d_coeffs
  obtain ⟨packed, hpack_ok, hpack_inv⟩ := pack_c1_from_fn_refines
    (f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 inst)
    (base_coeffs, d_coeffs) base_coeffs d_coeffs (fun g hg => by
      have hsp4 := core.array.from_fn.spec (T := Array M31x4 256#usize)
        (F := f5w24_prover.subtree_c1_leaves.closure.closure H)
        4#usize (f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
        (base_coeffs, d_coeffs, g) (fun _ st => st = (base_coeffs, d_coeffs, g))
        (fun s a256 => ∀ hs : s < 4, ∀ j : Fin 256,
          let v := a256.val[j.val]'(by rw [a256.property]; exact j.isLt)
          CanonM31x4 v ∧ ∀ l : Fin 4,
            absM31x4 v l = col32 ⟨4 * g.val + l.val, by omega⟩ ⟨4 * j.val + s, by omega⟩)
        rfl (fun s st hs hst => by
          subst hst
          obtain ⟨a256, ha256, hi256⟩ := pack_c1_channel_coeffs_refines base_coeffs d_coeffs hbase hd g s hg hs
          have hcall : (f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst).call_mut
              (base_coeffs, d_coeffs, g) s = Result.ok (a256, (base_coeffs, d_coeffs, g)) := by
            unfold f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
              f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
            change (do
              let a2 ← f5w24_prover.pack_c1_channel_coeffs base_coeffs d_coeffs g s
              Result.ok (a2, ((base_coeffs, d_coeffs, g) : f5w24_prover.subtree_c1_leaves.closure.closure H))) = _
            rw [ha256]; exact bind_ok a256 _
          rw [hcall]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨fun _ => hi256, rfl⟩)
      obtain ⟨a4, ha4_ok, ha4_i⟩ := spec_elim hsp4
      refine ⟨a4, ?_, fun s j => ha4_i s.val (by rw [a4.property]; exact s.isLt) s.isLt j⟩
      unfold f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
        f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
      change (do
        let a2 ← core.array.from_fn 4#usize
          (f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
          ((base_coeffs, d_coeffs, g) : f5w24_prover.subtree_c1_leaves.closure.closure H)
        Result.ok (a2, ((base_coeffs, d_coeffs) : f5w24_prover.subtree_c1_leaves.closure H))) = _
      rw [ha4_ok]; exact bind_ok a4 _)
  let start := Usize.wrapping_shl (UScalar.cast .Usize sid) (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS)
  have hsid_u : (UScalar.cast .Usize sid).val = sid.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_w _ (by omega))
  have hsb8 : (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS).val = 8 := by
    unfold f5w24_prover.SUBTREE_BITS
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
  have hstart : start.val = 256 * sid.val := by
    rw [usize_shl_val _ _ (by omega) (by rw [hsid_u, hsb8]; omega), hsid_u, hsb8]; ring
  obtain ⟨dom0, hdom0_ok, hdom0_sh⟩ := block_domain_new_refines htr 256#usize (Or.inl rfl)
  obtain ⟨lb0, hlb0_ok, hlb0_v⟩ := vec_from_elem_u8_ok 0#u8 (Usize.wrapping_mul 256#usize 512#usize)
  have hlb0_l : lb0.val.length = 256 * 512 := by
    rw [hlb0_v, List.length_replicate, Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
  obtain ⟨mxz, hmxz, _⟩ := m31x4_zero_refines
  obtain ⟨v0, hv0_ok, hv0_v⟩ := vec_from_elem_m31x4_ok mxz 256#usize
  obtain ⟨blk0, hblk0_ok, hblk0_v⟩ := vec_from_elem_block_ok zeroBlock 256#usize
  have hv0_l : v0.val.length = 256 := by rw [hv0_v, List.length_replicate]; rfl
  have hblk0_l : blk0.val.length = 256 := by rw [hblk0_v, List.length_replicate]; rfl
  obtain ⟨s_lb, _, hdm_lb, hslb_v, _⟩ := vec_deref_mut_ok lb0
  obtain ⟨s_scr, _, hdm_scr, hsscr_v, _⟩ := vec_deref_mut_ok v0
  obtain ⟨s_bl, back_bl, hdm_bl, hsbl_v, hbbl⟩ := vec_deref_mut_ok blk0
  let ch0 := Array.make 4#usize [v0, v0, v0, v0]
  have hch0_l : ∀ (s : ℕ) (hs : s < 4), (ch0.val[s]'(by rw [ch0.property]; exact hs)).val.length = 256 := by
    intro s hs; interval_cases s <;> exact hv0_l
  obtain ⟨_, _, _, _, s_bl1, henc, _, _, _, _, hsbl1_l, hsbl1_i⟩ :=
    encode_c1_block_into_refines inst hash O hF hrev hrev8 256 (Or.inl rfl)
      shared256 hsh dom0 hdom0_sh start ⟨sid.val, hstart⟩ (by omega) col32 packed hpack_inv salt_seed
      s_lb (by rw [hslb_v]; exact hlb0_l) ch0 hch0_l s_scr (by rw [hsscr_v]; exact hv0_l)
      s_bl (by rw [hsbl_v]; exact hblk0_l)
  let out := back_bl s_bl1
  refine ⟨out, ?_, by rw [hbbl]; exact hsbl1_l, fun u hu => by
    simp only [out, hbbl]; rw [hsbl1_i u hu, hstart]⟩
  have hbr : ∀ {T : Type} (x : T),
      core.result.Result.Insts.CoreOpsTry.branch (E := verifier.Error) (core.result.Result.Ok x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  unfold f5w24_prover.subtree_c1_leaves
  rw [subtree_leaves_eq, bind_ok, bind_lift, bind_lift, bind_lift, hpack_ok, bind_ok,
      hdom0_ok, bind_ok, hbr, bind_ok]
  dsimp only
  rw [c1_leaf_bytes_eq, rok_bind, rlift_bind, hlb0_ok, rok_bind, hmxz, rok_bind,
      hv0_ok, rok_bind, rok_bind, rok_bind, rok_bind, rok_bind,
      hblk0_ok, rok_bind, hdm_lb, lift_prod_bind, hdm_scr, lift_prod_bind, hdm_bl, lift_prod_bind,
      henc, prod5_bind_ok]

/-! ### 3. C2 Packing, Block Encoding, Commitment, and Subtree Leaves -/

/-- Mathematical 10 base-field columns of C2 (5 limbs of `h1` + 5 limbs of `h2`). -/
def c2Col10 (h1_coeffs h2_coeffs : Array Quintic 1024#usize) : Fin 10 → Online.Column := fun c j =>
  if hc : c.val < 5 then
    absM31 ((h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).val[c.val]'(by
      rw [(h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).property]; exact hc))
  else
    absM31 ((h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).val[c.val - 5]'(by
      rw [(h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).property]; change c.val - 5 < 5; omega))

/-- 160-byte C2 leaf payload for fibre `u < 2^21` matching `Online.leafBytes` for tree `(i, 1)`. -/
def c2LeafBytes (col10 : Fin 10 → Online.Column) (u : ℕ) (hu : u < V2.Sound.N) : Bytes :=
  List.ofFn fun k : Fin 160 =>
    Online.octet (Online.valueAt ⟨u, hu⟩ (col10 (Fin.ofNat 10 (k.val / 4))) (k.val / 40)) k.val

/-- C2 leaf digest at fibre `u`. -/
def c2LeafDigest (O : Bytes → Block) (salt_seed : Block) (col10 : Fin 10 → Online.Column) (u : ℕ) : Block :=
  if hu : u < V2.Sound.N then
    leafDigest O aspis_core.r0.merkle.C2_TAG salt_seed u (c2LeafBytes col10 u hu)
  else zeroBlock

/-- Packed C2 channel coefficients invariant: `c2_packed[group][s][j]` has lane `l` equal to
`col10 (4 * group + l) (4 * j + s)` whenever `4 * group + l < 10` (and `0` otherwise). -/
def C2PackedInv (col10 : Fin 10 → Online.Column)
    (c2_packed : Array (Array (Array M31x4 256#usize) 4#usize) 3#usize) : Prop :=
  ∀ (group : Fin 3) (s : Fin 4) (j : Fin 256),
    let v := ((c2_packed.val[group.val]'(by rw [c2_packed.property]; exact group.isLt)).val[s.val]'(by
      rw [(c2_packed.val[group.val]'(by rw [c2_packed.property]; exact group.isLt)).property]; exact s.isLt)).val[j.val]'(by
      rw [((c2_packed.val[group.val]'(by rw [c2_packed.property]; exact group.isLt)).val[s.val]'(by
        rw [(c2_packed.val[group.val]'(by rw [c2_packed.property]; exact group.isLt)).property]; exact s.isLt)).property]; exact j.isLt)
    CanonM31x4 v ∧ ∀ l : Fin 4,
      absM31x4 v l =
        if hlt : 4 * group.val + l.val < 10 then
          col10 ⟨4 * group.val + l.val, hlt⟩ ⟨4 * j.val + s.val, by omega⟩
        else 0

theorem pack_c2_channel_coeffs_refines
    (h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (hh1 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (hh2 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (group s : Usize) (hg : group.val < 3) (hs : s.val < 4) :
    ∃ a : Array M31x4 256#usize,
      f5w24_prover.pack_c2_channel_coeffs h1_coeffs h2_coeffs group s = Result.ok a ∧
      ∀ (j : Fin 256),
        let v := a.val[j.val]'(by rw [a.property]; exact j.isLt)
        CanonM31x4 v ∧ ∀ l : Fin 4,
          absM31x4 v l =
            if hlt : 4 * group.val + l.val < 10 then
              c2Col10 h1_coeffs h2_coeffs ⟨4 * group.val + l.val, hlt⟩ ⟨4 * j.val + s.val, by omega⟩
            else 0 := by
  have hidx_4j : ∀ (i : Usize), i.val < 256 →
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s).val = 4 * i.val + s.val := by
    intro i hi
    have h4i : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      change (4 * i.val) % 2 ^ UScalarTy.Usize.numBits = 4 * i.val
      exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
    rw [Usize.wrapping_add_val_eq, UScalar.size_def, h4i]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
  unfold f5w24_prover.pack_c2_channel_coeffs
  by_cases hg0 : group = 0#usize
  · have hg0v : group.val = 0 := by rw [hg0]; rfl
    have hsp := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_c2_channel_coeffs.closure)
      256#usize f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
      (h1_coeffs, s) (fun _ g => g = (h1_coeffs, s))
      (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
        absM31x4 v l = if hlt : 4 * group.val + l.val < 10 then
          c2Col10 h1_coeffs h2_coeffs ⟨4 * group.val + l.val, hlt⟩ ⟨4 * j + s.val, by omega⟩ else 0)
      rfl (fun i st hi hst => by
        subst hst
        have hi' : i.val < 256 := hi
        let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s
        have hidx : idx.val = 4 * i.val + s.val := hidx_4j i hi'
        have hq := array_index_usize_eq h1_coeffs idx (by rw [h1_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        let q := h1_coeffs.val[idx.val]'(by rw [h1_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
        have hq0 := array_index_usize_eq q 0#usize (by rw [q.property]; decide)
        have hq1 := array_index_usize_eq q 1#usize (by rw [q.property]; decide)
        have hq2 := array_index_usize_eq q 2#usize (by rw [q.property]; decide)
        have hq3 := array_index_usize_eq q 3#usize (by rw [q.property]; decide)
        let m0 := q.val[0]'(by rw [q.property]; decide)
        let m1 := q.val[1]'(by rw [q.property]; decide)
        let m2 := q.val[2]'(by rw [q.property]; decide)
        let m3 := q.val[3]'(by rw [q.property]; decide)
        have hcan : ∀ l : Fin 4, CanonM31 ((Array.make 4#usize [m0, m1, m2, m3]).val[l.val]'(by rw [Array.property]; exact l.isLt)) := by
          intro l; fin_cases l
          · simpa [m0, q, hidx] using hh1 ⟨4 * i.val + s.val, by omega⟩ ⟨0, by decide⟩
          · simpa [m1, q, hidx] using hh1 ⟨4 * i.val + s.val, by omega⟩ ⟨1, by decide⟩
          · simpa [m2, q, hidx] using hh1 ⟨4 * i.val + s.val, by omega⟩ ⟨2, by decide⟩
          · simpa [m3, q, hidx] using hh1 ⟨4 * i.val + s.val, by omega⟩ ⟨3, by decide⟩
        let mx : M31x4 := Array.make 4#usize [m0, m1, m2, m3]
        obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hcan
        have hcall : f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
            (h1_coeffs, s) i = Result.ok (mx, (h1_coeffs, s)) := by
          unfold f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
          change (do
            let i1 ← lift (Usize.wrapping_mul 4#usize i)
            let idx' ← lift (Usize.wrapping_add i1 s)
            let q' ← Array.index_usize h1_coeffs idx'
            let m ← Array.index_usize q' 0#usize
            let m1 ← Array.index_usize q' 1#usize
            let m2 ← Array.index_usize q' 2#usize
            let m3 ← Array.index_usize q' 3#usize
            let mx' ← speed_kernels.m31_simd.M31x4.from_array (Array.make 4#usize [m, m1, m2, m3])
            Result.ok (mx', ((h1_coeffs, s) : f5w24_prover.pack_c2_channel_coeffs.closure))) = _
          refine Eq.trans (bind_lift _ _) (Eq.trans (bind_lift _ _) ?_); rw [hq]; refine Eq.trans (bind_ok _ _) ?_; rw [hq0]; refine Eq.trans (bind_ok _ _) ?_; rw [hq1]; refine Eq.trans (bind_ok _ _) ?_; rw [hq2]; refine Eq.trans (bind_ok _ _) ?_; rw [hq3]; refine Eq.trans (bind_ok _ _) ?_; exact bind_ok mx _
        change Aeneas.Std.WP.spec (f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut (h1_coeffs, s) i) _
        rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
        refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
        rw [hmx_a l]; fin_cases l <;> simp [c2Col10, hg0v, mx, m0, m1, m2, m3, q, hidx])
    obtain ⟨a, ha_ok, ha_i⟩ := spec_elim hsp
    exact ⟨a, by simp only [hg0, ↓reduceIte]; exact ha_ok, fun j => ha_i j.val (by rw [a.property]; exact j.isLt) j.isLt⟩
  · by_cases hg1 : group = 1#usize
    · have hg1v : group.val = 1 := by rw [hg1]; rfl
      have hsp := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_c2_channel_coeffs.closure_1)
        256#usize f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
        (s, h1_coeffs, h2_coeffs) (fun _ g => g = (s, h1_coeffs, h2_coeffs))
        (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
          absM31x4 v l = if hlt : 4 * group.val + l.val < 10 then
            c2Col10 h1_coeffs h2_coeffs ⟨4 * group.val + l.val, hlt⟩ ⟨4 * j + s.val, by omega⟩ else 0)
        rfl (fun i st hi hst => by
          subst hst
          have hi' : i.val < 256 := hi
          let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s
          have hidx : idx.val = 4 * i.val + s.val := hidx_4j i hi'
          have hq := array_index_usize_eq h1_coeffs idx (by rw [h1_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hq' := array_index_usize_eq h2_coeffs idx (by rw [h2_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let q := h1_coeffs.val[idx.val]'(by rw [h1_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let q1 := h2_coeffs.val[idx.val]'(by rw [h2_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hq4 := array_index_usize_eq q 4#usize (by rw [q.property]; decide)
          have hq10 := array_index_usize_eq q1 0#usize (by rw [q1.property]; decide)
          have hq11 := array_index_usize_eq q1 1#usize (by rw [q1.property]; decide)
          have hq12 := array_index_usize_eq q1 2#usize (by rw [q1.property]; decide)
          let m0 := q.val[4]'(by rw [q.property]; decide)
          let m1 := q1.val[0]'(by rw [q1.property]; decide)
          let m2 := q1.val[1]'(by rw [q1.property]; decide)
          let m3 := q1.val[2]'(by rw [q1.property]; decide)
          have hcan : ∀ l : Fin 4, CanonM31 ((Array.make 4#usize [m0, m1, m2, m3]).val[l.val]'(by rw [Array.property]; exact l.isLt)) := by
            intro l; fin_cases l
            · simpa [m0, q, hidx] using hh1 ⟨4 * i.val + s.val, by omega⟩ ⟨4, by decide⟩
            · simpa [m1, q1, hidx] using hh2 ⟨4 * i.val + s.val, by omega⟩ ⟨0, by decide⟩
            · simpa [m2, q1, hidx] using hh2 ⟨4 * i.val + s.val, by omega⟩ ⟨1, by decide⟩
            · simpa [m3, q1, hidx] using hh2 ⟨4 * i.val + s.val, by omega⟩ ⟨2, by decide⟩
          let mx : M31x4 := Array.make 4#usize [m0, m1, m2, m3]
          obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hcan
          have hcall : f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
              (s, h1_coeffs, h2_coeffs) i = Result.ok (mx, (s, h1_coeffs, h2_coeffs)) := by
            unfold f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
            change (do
              let i1 ← lift (Usize.wrapping_mul 4#usize i)
              let idx' ← lift (Usize.wrapping_add i1 s)
              let q' ← Array.index_usize h1_coeffs idx'
              let q1' ← Array.index_usize h2_coeffs idx'
              let m ← Array.index_usize q' 4#usize
              let m1 ← Array.index_usize q1' 0#usize
              let m2 ← Array.index_usize q1' 1#usize
              let m3 ← Array.index_usize q1' 2#usize
              let mx' ← speed_kernels.m31_simd.M31x4.from_array (Array.make 4#usize [m, m1, m2, m3])
              Result.ok (mx', ((s, h1_coeffs, h2_coeffs) : f5w24_prover.pack_c2_channel_coeffs.closure_1))) = _
            refine Eq.trans (bind_lift _ _) (Eq.trans (bind_lift _ _) ?_); rw [hq]; refine Eq.trans (bind_ok _ _) ?_; rw [hq']; refine Eq.trans (bind_ok _ _) ?_; rw [hq4]; refine Eq.trans (bind_ok _ _) ?_; rw [hq10]; refine Eq.trans (bind_ok _ _) ?_; rw [hq11]; refine Eq.trans (bind_ok _ _) ?_; rw [hq12]; refine Eq.trans (bind_ok _ _) ?_; exact bind_ok mx _
          change Aeneas.Std.WP.spec (f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut (s, h1_coeffs, h2_coeffs) i) _
          rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
          refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
          rw [hmx_a l]; fin_cases l <;> simp [c2Col10, hg1v, mx, m0, m1, m2, m3, q, q1, hidx])
      obtain ⟨a, ha_ok, ha_i⟩ := spec_elim hsp
      exact ⟨a, by rw [ite_eq_right hg0, ite_eq_left hg1]; exact ha_ok, fun j => ha_i j.val (by rw [a.property]; exact j.isLt) j.isLt⟩
    · have hg2v : group.val = 2 := by
        have h0 : group.val ≠ 0 := fun h => hg0 (UScalar.val_eq_imp _ _ h)
        have h1 : group.val ≠ 1 := fun h => hg1 (UScalar.val_eq_imp _ _ h)
        omega
      have hsp := core.array.from_fn.spec (T := M31x4) (F := f5w24_prover.pack_c2_channel_coeffs.closure_2)
        256#usize f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
        (h2_coeffs, s) (fun _ g => g = (h2_coeffs, s))
        (fun j v => ∀ hj : j < 256, CanonM31x4 v ∧ ∀ l : Fin 4,
          absM31x4 v l = if hlt : 4 * group.val + l.val < 10 then
            c2Col10 h1_coeffs h2_coeffs ⟨4 * group.val + l.val, hlt⟩ ⟨4 * j + s.val, by omega⟩ else 0)
        rfl (fun i st hi hst => by
          subst hst
          have hi' : i.val < 256 := hi
          let idx := Usize.wrapping_add (Usize.wrapping_mul 4#usize i) s
          have hidx : idx.val = 4 * i.val + s.val := hidx_4j i hi'
          have hq := array_index_usize_eq h2_coeffs idx (by rw [h2_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          let q := h2_coeffs.val[idx.val]'(by rw [h2_coeffs.property, hidx]; change 4 * i.val + s.val < 1024; omega)
          have hq3 := array_index_usize_eq q 3#usize (by rw [q.property]; decide)
          have hq4 := array_index_usize_eq q 4#usize (by rw [q.property]; decide)
          let m0 := q.val[3]'(by rw [q.property]; decide)
          let m1 := q.val[4]'(by rw [q.property]; decide)
          have hcan : ∀ l : Fin 4, CanonM31 ((Array.make 4#usize [m0, m1, 0#u32, 0#u32]).val[l.val]'(by rw [Array.property]; exact l.isLt)) := by
            intro l; fin_cases l
            · simpa [m0, q, hidx] using hh2 ⟨4 * i.val + s.val, by omega⟩ ⟨3, by decide⟩
            · simpa [m1, q, hidx] using hh2 ⟨4 * i.val + s.val, by omega⟩ ⟨4, by decide⟩
            · unfold CanonM31 p; simp
            · unfold CanonM31 p; simp
          let mx : M31x4 := Array.make 4#usize [m0, m1, 0#u32, 0#u32]
          obtain ⟨hmx, hmx_c, hmx_a⟩ := m31x4_from_array_refines mx hcan
          have hcall : f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
              (h2_coeffs, s) i = Result.ok (mx, (h2_coeffs, s)) := by
            unfold f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
            change (do
              let i1 ← lift (Usize.wrapping_mul 4#usize i)
              let idx' ← lift (Usize.wrapping_add i1 s)
              let q' ← Array.index_usize h2_coeffs idx'
              let m ← Array.index_usize q' 3#usize
              let m1 ← Array.index_usize q' 4#usize
              let mx' ← speed_kernels.m31_simd.M31x4.from_array (Array.make 4#usize [m, m1, 0#u32, 0#u32])
              Result.ok (mx', ((h2_coeffs, s) : f5w24_prover.pack_c2_channel_coeffs.closure_2))) = _
            refine Eq.trans (bind_lift _ _) (Eq.trans (bind_lift _ _) ?_); rw [hq]; refine Eq.trans (bind_ok _ _) ?_; rw [hq3]; refine Eq.trans (bind_ok _ _) ?_; rw [hq4]; refine Eq.trans (bind_ok _ _) ?_; exact bind_ok mx _
          change Aeneas.Std.WP.spec (f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut (h2_coeffs, s) i) _
          rw [hcall]; apply (Aeneas.Std.WP.spec_ok _).mpr
          refine ⟨fun _ => ⟨hmx_c, fun l => ?_⟩, rfl⟩
          rw [hmx_a l]; fin_cases l <;> simp [c2Col10, hg2v, mx, m0, m1, q, hidx, absM31])
      obtain ⟨a, ha_ok, ha_i⟩ := spec_elim hsp
      exact ⟨a, by simp only [hg0, hg1, ↓reduceIte]; exact ha_ok, fun j => ha_i j.val (by rw [a.property]; exact j.isLt) j.isLt⟩

/-- Refinement of `encode_c2_block_into` (`fast_sha = true`): encodes all `len` C2 leaves
in `[start .. start + len)` matching `c2LeafBytes` and hashes them into `out_leaves` matching
`c2LeafDigest O salt_seed col10 (start + u)`. -/
theorem encode_c2_block_into_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hF : FastOracle O)
    (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (len : ℕ) (hlen : len = 256 ∨ len = 1024)
    (shared : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv len shared)
    (dom : f5w24_prover.BlockDomainF5) (hshape : BlockDomainShape len dom)
    (start : Usize) (hdvd : len ∣ start.val) (hstart : start.val + len ≤ 2 ^ 21)
    (col10 : Fin 10 → Online.Column)
    (c2_packed : Array (Array (Array M31x4 256#usize) 4#usize) 3#usize)
    (hpack : C2PackedInv col10 c2_packed)
    (salt_seed : Block)
    (leaf_bufs : Slice U8) (hlb : leaf_bufs.val.length = len * 160)
    (ch : Array (alloc.vec.Vec M31x4) 4#usize)
    (hch : ∀ (s : ℕ) (hs : s < 4), (ch.val[s]'(by rw [ch.property]; exact hs)).val.length = len)
    (scratch : Slice M31x4) (hscr : scratch.val.length = len)
    (out_leaves : Slice Block) (hol : out_leaves.val.length = len) :
    ∃ dom' leaf_bufs' ch' scratch' out_leaves',
      f5w24_prover.encode_c2_block_into inst hash true shared dom start c2_packed salt_seed
        leaf_bufs ch scratch out_leaves = Result.ok (dom', leaf_bufs', ch', scratch', out_leaves') ∧
      BlockDomainShape len dom' ∧
      leaf_bufs'.val.length = len * 160 ∧
      (∀ (s : ℕ) (hs : s < 4), (ch'.val[s]'(by rw [ch'.property]; exact hs)).val.length = len) ∧
      scratch'.val.length = len ∧
      ∃ hol' : out_leaves'.val.length = len,
      ∀ (u : ℕ) (hu : u < len),
        out_leaves'.val[u]'(by omega) = c2LeafDigest O salt_seed col10 (start.val + u) := by
  have hN : V2.Sound.N = 2097152 := sound_N_eq
  obtain ⟨dom1, hfill, hdom1⟩ := block_domain_fill_block_refines hrev len hlen dom hshape shared hsh start hdvd hstart
  -- Evaluate 4 channels for group g < 3
  have heval_ch : ∀ (group : Usize) (hg : group.val < 3)
      (ch0 : Array (alloc.vec.Vec M31x4) 4#usize)
      (hch0 : ∀ (s : ℕ) (hs : s < 4), (ch0.val[s]'(by rw [ch0.property]; exact hs)).val.length = len)
      (scr0 : Slice M31x4) (hscr0 : scr0.val.length = len),
      ∃ ch1 scr1,
        f5w24_prover.encode_c2_block_into_loop0_loop0 { start := 0#usize, «end» := 4#usize }
          dom1 c2_packed ch0 scr0 group = Result.ok (ch1, scr1) ∧
        ∃ hch1 : (∀ (s : ℕ) (hs : s < 4), (ch1.val[s]'(by rw [ch1.property]; exact hs)).val.length = len),
        scr1.val.length = len ∧
        ∀ (s : Fin 4) (u : ℕ) (hu : u < len),
          let y := (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)).val[u]'(by rw [hch1 s.val s.isLt]; exact hu)
          CanonM31x4 y ∧ ∀ (l : Fin 4) (hlt : 4 * group.val + l.val < 10),
            absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col10 ⟨4 * group.val + l.val, hlt⟩) s := by
    intro group hg ch0 hch0 scr0 hscr0
    have haux : ∀ (k : ℕ) (s : Usize) (_ : s.val + k = 4)
        (cur_ch : Array (alloc.vec.Vec M31x4) 4#usize) (cur_scr : Slice M31x4)
        (hc_l : ∀ (r : ℕ) (hr : r < 4), (cur_ch.val[r]'(by rw [cur_ch.property]; exact hr)).val.length = len)
        (hs_l : cur_scr.val.length = len)
        (hinv : ∀ (r : Fin 4) (_ : r.val < s.val) (u : ℕ) (hu : u < len),
          let y := (cur_ch.val[r.val]'(by rw [cur_ch.property]; exact r.isLt)).val[u]'(by rw [hc_l r.val r.isLt]; exact hu)
          CanonM31x4 y ∧ ∀ (l : Fin 4) (hlt : 4 * group.val + l.val < 10),
            absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col10 ⟨4 * group.val + l.val, hlt⟩) r),
        ∃ ch1 scr1,
          f5w24_prover.encode_c2_block_into_loop0_loop0 { start := s, «end» := 4#usize }
            dom1 c2_packed cur_ch cur_scr group = Result.ok (ch1, scr1) ∧
          ∃ hch1 : (∀ (r : ℕ) (hr : r < 4), (ch1.val[r]'(by rw [ch1.property]; exact hr)).val.length = len),
          scr1.val.length = len ∧
          ∀ (r : Fin 4) (u : ℕ) (hu : u < len),
            let y := (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1 r.val r.isLt]; exact hu)
            CanonM31x4 y ∧ ∀ (l : Fin 4) (hlt : 4 * group.val + l.val < 10),
              absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col10 ⟨4 * group.val + l.val, hlt⟩) r := by
      intro k; induction k with
      | zero =>
        intro s hs cur_ch cur_scr hc_l hs_l hinv
        have hseq : s = 4#usize := UScalar.val_eq_imp _ _ (by change s.val = 4; omega)
        refine ⟨cur_ch, cur_scr, ?_, hc_l, hs_l, fun r u hu => hinv r (by omega) u hu⟩
        rw [hseq]
        conv_lhs => unfold f5w24_prover.encode_c2_block_into_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.encode_c2_block_into_loop0_loop0.body dom1 c2_packed group
            { start := 4#usize, «end» := 4#usize } cur_ch cur_scr = Result.ok (ControlFlow.done (cur_ch, cur_scr)) := by
          unfold f5w24_prover.encode_c2_block_into_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ k ih =>
        intro s hs cur_ch cur_scr hc_l hs_l hinv
        have hs_lt : s.val < 4 := by omega
        let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow_w _ (by omega))
        have hs1 : s1.val = s.val + 1 := rfl
        have hnext := usize_step_next_lt_w s 4#usize (by change s.val < 4; exact hs_lt) (by decide)
        have hcg := array_index_usize_eq c2_packed group (by rw [c2_packed.property]; change group.val < 3; exact hg)
        let cg := c2_packed.val[group.val]'(by rw [c2_packed.property]; exact hg)
        have hcs := array_index_usize_eq cg s (by rw [cg.property]; change s.val < 4; exact hs_lt)
        let cs := cg.val[s.val]'(by rw [cg.property]; exact hs_lt)
        obtain ⟨vs, back_ch, hch_mut, hvs_eq, hch_back⟩ := array_index_mut_usize_ok cur_ch s (by change s.val < 4; exact hs_lt)
        obtain ⟨s_buf, back_vs, hdm, hs_buf_v, hback_vs⟩ := vec_deref_mut_ok vs
        have hbuf_l : s_buf.val.length = len := by rw [hs_buf_v, hvs_eq]; exact hc_l s.val hs_lt
        obtain ⟨out_a, out_b, heval, hoa_l, hob_l, hoa_i⟩ :=
          block_domain_eval_256_m31x4_refines hrev8 len start.val hlen hdvd dom1 hdom1 cs
            (fun j => (hpack ⟨group.val, hg⟩ ⟨s.val, hs_lt⟩ j).1) s_buf cur_scr hbuf_l hs_l
        let vs1 := back_vs out_a
        let ch1 := back_ch vs1
        have hch1_v : ch1.val = cur_ch.val.set s.val vs1 := hch_back vs1
        have hvs1_v : vs1.val = out_a.val := hback_vs out_a
        have hch1_l : ∀ (r : ℕ) (hr : r < 4), (ch1.val[r]'(by rw [ch1.property]; exact hr)).val.length = len := by
          intro r hr
          by_cases hreq : r = s.val
          · have hel : ch1.val[r]'(by rw [ch1.property]; exact hr) = vs1 := by
              simp only [hch1_v]; exact list_getElem_set_eq cur_ch.val s.val r vs1 (by rw [cur_ch.property]; exact hs_lt) hreq.symm
            rw [hel, hvs1_v, hoa_l]
          · have hel : ch1.val[r]'(by rw [ch1.property]; exact hr) = cur_ch.val[r]'(by rw [cur_ch.property]; exact hr) := by
              simp only [hch1_v]; exact list_getElem_set_ne cur_ch.val s.val r vs1 (by rw [cur_ch.property]; exact hr) (Ne.symm hreq)
            rw [hel]; exact hc_l r hr
        have hinv1 : ∀ (r : Fin 4) (_ : r.val < s1.val) (u : ℕ) (hu : u < len),
            let y := (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1_l r.val r.isLt]; exact hu)
            CanonM31x4 y ∧ ∀ (l : Fin 4) (hlt : 4 * group.val + l.val < 10),
              absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col10 ⟨4 * group.val + l.val, hlt⟩) r := by
          intro r hr u hu
          by_cases hreq : r.val = s.val
          · have hreq_fin : r = ⟨s.val, hs_lt⟩ := Fin.ext hreq
            have hel : ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt) = vs1 := by
              simp only [hch1_v]; exact list_getElem_set_eq cur_ch.val s.val r.val vs1 (by rw [cur_ch.property]; exact hs_lt) hreq.symm
            have hyv : (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1_l r.val r.isLt]; exact hu) =
                out_a.val[u]'(by omega) := by
              simp only [hel, hvs1_v]
            dsimp only; rw [hyv]
            obtain ⟨hy_c, hy_a⟩ := hoa_i u hu
            refine ⟨hy_c, fun l hlt => ?_⟩
            rw [hy_a l, hreq_fin]; unfold Online.channel
            apply Finset.sum_congr rfl; intro j _
            rw [(hpack ⟨group.val, hg⟩ ⟨s.val, hs_lt⟩ j).2 l, dite_eq_left hlt]; rfl
          · have hel : ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt) = cur_ch.val[r.val]'(by rw [cur_ch.property]; exact r.isLt) := by
              simp only [hch1_v]; exact list_getElem_set_ne cur_ch.val s.val r.val vs1 (by rw [cur_ch.property]; exact r.isLt) (Ne.symm hreq)
            have hyv : (ch1.val[r.val]'(by rw [ch1.property]; exact r.isLt)).val[u]'(by rw [hch1_l r.val r.isLt]; exact hu) =
                (cur_ch.val[r.val]'(by rw [cur_ch.property]; exact r.isLt)).val[u]'(by rw [hc_l r.val r.isLt]; exact hu) := by
              simp only [hel]
            dsimp only; rw [hyv]; exact hinv r (by omega) u hu
        obtain ⟨ch', scr', hrest, h1, h2, h3⟩ := ih s1 (by omega) ch1 out_b hch1_l hob_l hinv1
        refine ⟨ch', scr', ?_, h1, h2, h3⟩
        have hbody : f5w24_prover.encode_c2_block_into_loop0_loop0.body dom1 c2_packed group
            { start := s, «end» := 4#usize } cur_ch cur_scr =
            Result.ok (ControlFlow.cont ({ start := s1, «end» := 4#usize }, ch1, out_b)) := by
          unfold f5w24_prover.encode_c2_block_into_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hcg, rok_bind, hcs, rok_bind, hch_mut, prod_bind_ok, hdm, lift_prod_bind, heval, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.encode_c2_block_into_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux 4 0#usize (by change 0 + 4 = 4; rfl) ch0 scr0 hch0 hscr0 (fun _ hr => by change _ < 0 at hr; omega)
  -- Scatter loop1 (groups 0, 1: store_le_16) and loop2 (group 2: store_le_8)
  have hscatter16 : ∀ (group : ℕ) (hg : group < 2) (col_off : Usize) (hco : col_off.val = 16 * group)
      (ch1 : Array (alloc.vec.Vec M31x4) 4#usize)
      (hch1 : ∀ (s : ℕ) (hs : s < 4), (ch1.val[s]'(by rw [ch1.property]; exact hs)).val.length = len)
      (hch1_i : ∀ (s : Fin 4) (u : ℕ) (hu : u < len),
        let y := (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)).val[u]'(by rw [hch1 s.val s.isLt]; exact hu)
        CanonM31x4 y ∧ ∀ (l : Fin 4) (hlt : 4 * group + l.val < 10),
          absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col10 ⟨4 * group + l.val, hlt⟩) s)
      (lb0 : Slice U8) (hlb0 : lb0.val.length = len * 160)
      (hlb_prev : ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 160),
        (k % 40) / 16 < group →
        (lb0.val[u * 160 + k]'(by omega)).val.toUInt8 =
          Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k),
      ∃ lb1 : Slice U8,
        f5w24_prover.encode_c2_block_into_loop0_loop1 { start := 0#usize, «end» := dom.len } dom1 lb0 ch1 col_off =
          Result.ok (dom1, lb1) ∧
        ∃ hlb1 : lb1.val.length = len * 160,
        ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 160),
          (k % 40) / 16 ≤ group →
          (lb1.val[u * 160 + k]'(by omega)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
    intro group hg col_off hco ch1 hch1 hch1_i lb0 hlb0 hlb_prev
    have haux : ∀ (rem : ℕ) (u : Usize) (_ : u.val + rem = len) (cur : Slice U8)
        (hcur_l : cur.val.length = len * 160)
        (hinv : ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 160),
          ((k % 40) / 16 < group ∨ (u0 < u.val ∧ (k % 40) / 16 = group)) →
          (cur.val[u0 * 160 + k]'(by omega)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k),
        ∃ lb1 : Slice U8,
          f5w24_prover.encode_c2_block_into_loop0_loop1 { start := u, «end» := dom.len } dom1 cur ch1 col_off =
            Result.ok (dom1, lb1) ∧
          ∃ hlb1 : lb1.val.length = len * 160,
          ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 160),
            (k % 40) / 16 ≤ group →
            (lb1.val[u0 * 160 + k]'(by omega)).val.toUInt8 =
              Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
      intro rem; induction rem with
      | zero =>
        intro u hu cur hcur_l hinv
        have hueq : u = dom.len := UScalar.val_eq_imp _ _ (by rw [hshape.len_eq]; omega)
        refine ⟨cur, ?_, hcur_l, fun u0 hu0 k hk hle => hinv u0 hu0 k hk (by omega)⟩
        rw [hueq]
        conv_lhs => unfold f5w24_prover.encode_c2_block_into_loop0_loop1; rw [loop]
        have hbody : f5w24_prover.encode_c2_block_into_loop0_loop1.body dom1 ch1 col_off
            { start := dom.len, «end» := dom.len } cur = Result.ok (ControlFlow.done (dom1, cur)) := by
          unfold f5w24_prover.encode_c2_block_into_loop0_loop1.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ rem ih =>
        intro u hu cur hcur_l hinv
        have hu_lt : u.val < len := by omega
        let u1 : Usize := UScalar.ofNatCore (u.val + 1) (usize_lt_pow_w _ (by omega))
        have hu1 : u1.val = u.val + 1 := rfl
        have hnext := usize_step_next_lt_w u dom.len (by rw [hshape.len_eq]; exact hu_lt) (by rw [hshape.len_eq]; omega)
        let pt := dom1.xy.val[u.val]'(by rw [hdom1.shape.xy_len]; exact hu_lt)
        have hpt_get := vec_index_usize_eq dom1.xy u (by rw [hdom1.shape.xy_len]; exact hu_lt)
        obtain ⟨hpt_xc, hpt_yc, hpt_fac⟩ := hdom1.xy_eq u.val hu_lt
        have hv0 : Array.index_usize ch1 0#usize = Result.ok (ch1.val[0]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 0#usize (by rw [ch1.property]; decide)
        have hv1 : Array.index_usize ch1 1#usize = Result.ok (ch1.val[1]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 1#usize (by rw [ch1.property]; decide)
        have hv2 : Array.index_usize ch1 2#usize = Result.ok (ch1.val[2]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 2#usize (by rw [ch1.property]; decide)
        have hv3 : Array.index_usize ch1 3#usize = Result.ok (ch1.val[3]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 3#usize (by rw [ch1.property]; decide)
        let v0 := ch1.val[0]'(by rw [ch1.property]; decide)
        let v1 := ch1.val[1]'(by rw [ch1.property]; decide)
        let v2 := ch1.val[2]'(by rw [ch1.property]; decide)
        let v3 := ch1.val[3]'(by rw [ch1.property]; decide)
        have hmx0 := vec_index_usize_eq v0 u (by rw [hch1 0 (by decide)]; exact hu_lt)
        have hmx1 := vec_index_usize_eq v1 u (by rw [hch1 1 (by decide)]; exact hu_lt)
        have hmx2 := vec_index_usize_eq v2 u (by rw [hch1 2 (by decide)]; exact hu_lt)
        have hmx3 := vec_index_usize_eq v3 u (by rw [hch1 3 (by decide)]; exact hu_lt)
        let ch_arr := Array.make 4#usize [v0.val[u.val]'(by rw [hch1 0 (by decide)]; exact hu_lt),
          v1.val[u.val]'(by rw [hch1 1 (by decide)]; exact hu_lt),
          v2.val[u.val]'(by rw [hch1 2 (by decide)]; exact hu_lt),
          v3.val[u.val]'(by rw [hch1 3 (by decide)]; exact hu_lt)]
        have hch_can : ∀ s : Fin 4, CanonM31x4 (ch_arr.val[s.val]'(by rw [ch_arr.property]; exact s.isLt)) := by
          intro s; fin_cases s
          · exact (hch1_i 0 u.val hu_lt).1
          · exact (hch1_i 1 u.val hu_lt).1
          · exact (hch1_i 2 u.val hu_lt).1
          · exact (hch1_i 3 u.val hu_lt).1
        obtain ⟨vals, hvals, hvals_c, hvals_a⟩ := phi_inverse_m31x4_refines pt.x pt.y hpt_xc hpt_yc ch_arr hch_can
        have hvals_val : ∀ (s l : Fin 4),
            absM31x4 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt)) l =
              Online.valueAt ⟨start.val + u.val, by omega⟩ (col10 ⟨4 * group + l.val, by omega⟩) s.val := by
          intro s l
          rw [hvals_a s l]
          have hxy : V2.ZK3.Honest.Trial.Domain.factored (start.val + u.val) = (absM31 pt.x, absM31 pt.y) := hpt_fac.symm
          have hc0 := (hch1_i 0 u.val hu_lt).2 l (by omega)
          have hc1 := (hch1_i 1 u.val hu_lt).2 l (by omega)
          have hc2 := (hch1_i 2 u.val hu_lt).2 l (by omega)
          have hc3 := (hch1_i 3 u.val hu_lt).2 l (by omega)
          unfold Online.valueAt; rw [hxy]; dsimp only
          change _ = _
          rw [show absM31x4 (ch_arr.val[0]'(by rw [ch_arr.property]; decide)) l = _ from hc0,
              show absM31x4 (ch_arr.val[1]'(by rw [ch_arr.property]; decide)) l = _ from hc1,
              show absM31x4 (ch_arr.val[2]'(by rw [ch_arr.property]; decide)) l = _ from hc2,
              show absM31x4 (ch_arr.val[3]'(by rw [ch_arr.property]; decide)) l = _ from hc3]
        let base := Usize.wrapping_add (Usize.wrapping_mul u 160#usize) col_off
        have hbase : base.val = u.val * 160 + 16 * group := by
          have hm : (Usize.wrapping_mul u 160#usize).val = u.val * 160 := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
            change (u.val * 160) % 2 ^ UScalarTy.Usize.numBits = _
            exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm, hco]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let off0 := base
        have hoff0 : off0.val = base.val := rfl
        let end0 := Usize.wrapping_add base 16#usize
        let off1 := Usize.wrapping_add base 40#usize
        let end1 := Usize.wrapping_add off1 16#usize
        let off2 := Usize.wrapping_add base (Usize.wrapping_mul 2#usize 40#usize)
        let end2 := Usize.wrapping_add off2 16#usize
        let off3 := Usize.wrapping_add base (Usize.wrapping_mul 3#usize 40#usize)
        let end3 := Usize.wrapping_add off3 16#usize
        have hend0 : end0.val = base.val + 16 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 16 ≤ 2 ^ 31; omega))
        have hoff1 : off1.val = base.val + 40 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 40 ≤ 2 ^ 31; omega))
        have hend1 : end1.val = base.val + 56 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff1]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 40 + 16 ≤ 2 ^ 31; omega))
        have hm240 : (Usize.wrapping_mul 2#usize 40#usize).val = 80 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
        have hoff2 : off2.val = base.val + 80 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm240]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hend2 : end2.val = base.val + 96 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff2]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 80 + 16 ≤ 2 ^ 31; omega))
        have hm340 : (Usize.wrapping_mul 3#usize 40#usize).val = 120 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
        have hoff3 : off3.val = base.val + 120 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm340]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hend3 : end3.val = base.val + 136 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff3]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 120 + 16 ≤ 2 ^ 31; omega))
        have hvv0 : Array.index_usize vals 0#usize = Result.ok (vals.val[(0 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 0#usize (by rw [vals.property]; decide)
        have hvv1 : Array.index_usize vals 1#usize = Result.ok (vals.val[(1 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 1#usize (by rw [vals.property]; decide)
        have hvv2 : Array.index_usize vals 2#usize = Result.ok (vals.val[(2 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 2#usize (by rw [vals.property]; decide)
        have hvv3 : Array.index_usize vals 3#usize = Result.ok (vals.val[(3 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 3#usize (by rw [vals.property]; decide)
        obtain ⟨s0, b0, hm_0, hsv0, hb_0⟩ := slice_subslice_mut_ok cur off0 end0 (by omega) (by omega)
        obtain ⟨s0', hst0, hs0'l, hs0'i⟩ := m31x4_store_le_16_refines _ (hvals_c 0) s0 (by rw [hsv0, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur1 := b0 s0'
        have hcur1_v : cur1.val = cur.val.take off0.val ++ s0'.val ++ cur.val.drop end0.val := hb_0 s0' (by omega)
        have hcur1_l : cur1.val.length = len * 160 := by rw [hcur1_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur_l]
        obtain ⟨s1, b1, hm_1, hsv1, hb_1⟩ := slice_subslice_mut_ok cur1 off1 end1 (by omega) (by omega)
        obtain ⟨s1', hst1, hs1'l, hs1'i⟩ := m31x4_store_le_16_refines _ (hvals_c 1) s1 (by rw [hsv1, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur2 := b1 s1'
        have hcur2_v : cur2.val = cur1.val.take off1.val ++ s1'.val ++ cur1.val.drop end1.val := hb_1 s1' (by omega)
        have hcur2_l : cur2.val.length = len * 160 := by rw [hcur2_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur1_l]
        obtain ⟨s2, b2, hm_2, hsv2, hb_2⟩ := slice_subslice_mut_ok cur2 off2 end2 (by omega) (by omega)
        obtain ⟨s2', hst2, hs2'l, hs2'i⟩ := m31x4_store_le_16_refines _ (hvals_c 2) s2 (by rw [hsv2, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur3 := b2 s2'
        have hcur3_v : cur3.val = cur2.val.take off2.val ++ s2'.val ++ cur2.val.drop end2.val := hb_2 s2' (by omega)
        have hcur3_l : cur3.val.length = len * 160 := by rw [hcur3_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur2_l]
        obtain ⟨s3, b3, hm_3, hsv3, hb_3⟩ := slice_subslice_mut_ok cur3 off3 end3 (by omega) (by omega)
        obtain ⟨s3', hst3, hs3'l, hs3'i⟩ := m31x4_store_le_16_refines _ (hvals_c 3) s3 (by rw [hsv3, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur4 := b3 s3'
        have hcur4_v : cur4.val = cur3.val.take off3.val ++ s3'.val ++ cur3.val.drop end3.val := hb_3 s3' (by omega)
        have hcur4_l : cur4.val.length = len * 160 := by rw [hcur4_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur3_l]
        have hinv4 : ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 160),
            ((k % 40) / 16 < group ∨ (u0 < u1.val ∧ (k % 40) / 16 = group)) →
            (cur4.val[u0 * 160 + k]'(by omega)).val.toUInt8 =
              Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
          intro u0 hu0 k hk hcond
          let pos := u0 * 160 + k
          have hfin10 : (k % 40) / 16 = group →
              Fin.ofNat 10 (k / 4) = ⟨4 * group + ((k % 40) % 16) / 4, by omega⟩ := by
            intro hgp; apply Fin.ext; change (k / 4) % 10 = 4 * group + ((k % 40) % 16) / 4; omega
          by_cases hme : u0 = u.val ∧ (k % 40) / 16 = group
          · rcases hme with ⟨rfl, hgp⟩
            have hcol_eq := hfin10 hgp
            let r := (k % 40) % 16
            have hr16 : r < 16 := Nat.mod_lt _ (by decide)
            have hpt_cases : k / 40 = 0 ∨ k / 40 = 1 ∨ k / 40 = 2 ∨ k / 40 = 3 := by omega
            rcases hpt_cases with hs0 | hs1 | hs2 | hs3
            · have hpos : pos = off0.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
                simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
                simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h10 : cur1.val[pos]'(by omega) = s0'.val[r]'(by omega) := by
                simp only [hcur1_v]
                have := getElem_splice_in cur.val s0'.val off0.val end0.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off0.val = r by omega] using this
              rw [h43, h32, h21, h10, hs0'i r hr16, hvals_val 0 ⟨r / 4, by omega⟩, hcol_eq, hs0]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off1.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
                simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h21 : cur2.val[pos]'(by omega) = s1'.val[r]'(by omega) := by
                simp only [hcur2_v]
                have := getElem_splice_in cur1.val s1'.val off1.val end1.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off1.val = r by omega] using this
              rw [h43, h32, h21, hs1'i r hr16, hvals_val 1 ⟨r / 4, by omega⟩, hcol_eq, hs1]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off2.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = s2'.val[r]'(by omega) := by
                simp only [hcur3_v]
                have := getElem_splice_in cur2.val s2'.val off2.val end2.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off2.val = r by omega] using this
              rw [h43, h32, hs2'i r hr16, hvals_val 2 ⟨r / 4, by omega⟩, hcol_eq, hs2]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off3.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = s3'.val[r]'(by omega) := by
                simp only [hcur4_v]
                have := getElem_splice_in cur3.val s3'.val off3.val end3.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off3.val = r by omega] using this
              rw [h43, hs3'i r hr16, hvals_val 3 ⟨r / 4, by omega⟩, hcol_eq, hs3]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
          · have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
              simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
              simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
              simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h10 : cur1.val[pos]'(by omega) = cur.val[pos]'(by omega) := by
              simp only [hcur1_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            rw [h43, h32, h21, h10]; exact hinv u0 hu0 k hk (by omega)
        obtain ⟨lb1, hrest, h1, h2⟩ := ih u1 (by omega) cur4 hcur4_l hinv4
        refine ⟨lb1, ?_, h1, h2⟩
        have hbody : f5w24_prover.encode_c2_block_into_loop0_loop1.body dom1 ch1 col_off
            { start := u, «end» := dom.len } cur =
            Result.ok (ControlFlow.cont ({ start := u1, «end» := dom.len }, cur4)) := by
          unfold f5w24_prover.encode_c2_block_into_loop0_loop1.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hpt_get, bind_ok, hv0, bind_ok, hmx0, bind_ok, hv1, bind_ok, hmx1, bind_ok,
              hv2, bind_ok, hmx2, bind_ok, hv3, bind_ok, hmx3, bind_ok, hvals, bind_ok,
              c2_leaf_bytes_eq, bind_ok, bind_lift, bind_lift, hvv0, bind_ok, bind_lift,
              hm_0, prod_bind_ok, hst0, bind_ok, hvv1, bind_ok, c2_point_bytes_eq, bind_ok,
              bind_lift, bind_lift, bind_lift, hm_1, prod_bind_ok, hst1, bind_ok,
              hvv2, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift,
              hm_2, prod_bind_ok, hst2, bind_ok, hvv3, bind_ok,
              bind_lift, bind_lift, bind_lift, bind_lift, bind_lift,
              hm_3, prod_bind_ok, hst3, bind_ok]
        conv_lhs => unfold f5w24_prover.encode_c2_block_into_loop0_loop1; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux len 0#usize (by change 0 + len = len; omega) lb0 hlb0
      (fun u0 hu0 k hk hcond => hlb_prev u0 hu0 k hk (by rcases hcond with h | ⟨h0, _⟩; exact h; change u0 < 0 at h0; omega))
  -- Scatter loop2 (group = 2, col_off = 32, store_le_8)
  have hscatter8 : ∀ (col_off : Usize) (hco : col_off.val = 32)
      (ch1 : Array (alloc.vec.Vec M31x4) 4#usize)
      (hch1 : ∀ (s : ℕ) (hs : s < 4), (ch1.val[s]'(by rw [ch1.property]; exact hs)).val.length = len)
      (hch1_i : ∀ (s : Fin 4) (u : ℕ) (hu : u < len),
        let y := (ch1.val[s.val]'(by rw [ch1.property]; exact s.isLt)).val[u]'(by rw [hch1 s.val s.isLt]; exact hu)
        CanonM31x4 y ∧ ∀ (l : Fin 4) (hlt : 8 + l.val < 10),
          absM31x4 y l = Online.channel ⟨start.val + u, by omega⟩ (col10 ⟨8 + l.val, hlt⟩) s)
      (lb0 : Slice U8) (hlb0 : lb0.val.length = len * 160)
      (hlb_prev : ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 160),
        (k % 40) / 16 < 2 →
        (lb0.val[u * 160 + k]'(by omega)).val.toUInt8 =
          Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k),
      ∃ lb1 : Slice U8,
        f5w24_prover.encode_c2_block_into_loop0_loop2 { start := 0#usize, «end» := dom.len } dom1 lb0 ch1 col_off =
          Result.ok (dom1, lb1) ∧
        ∃ hlb1 : lb1.val.length = len * 160,
        ∀ (u : ℕ) (hu : u < len) (k : ℕ) (hk : k < 160),
          (lb1.val[u * 160 + k]'(by omega)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨start.val + u, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
    intro col_off hco ch1 hch1 hch1_i lb0 hlb0 hlb_prev
    have haux : ∀ (rem : ℕ) (u : Usize) (_ : u.val + rem = len) (cur : Slice U8)
        (hcur_l : cur.val.length = len * 160)
        (hinv : ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 160),
          ((k % 40) / 16 < 2 ∨ u0 < u.val) →
          (cur.val[u0 * 160 + k]'(by omega)).val.toUInt8 =
            Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k),
        ∃ lb1 : Slice U8,
          f5w24_prover.encode_c2_block_into_loop0_loop2 { start := u, «end» := dom.len } dom1 cur ch1 col_off =
            Result.ok (dom1, lb1) ∧
          ∃ hlb1 : lb1.val.length = len * 160,
          ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 160),
            (lb1.val[u0 * 160 + k]'(by omega)).val.toUInt8 =
              Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
      intro rem; induction rem with
      | zero =>
        intro u hu cur hcur_l hinv
        have hueq : u = dom.len := UScalar.val_eq_imp _ _ (by rw [hshape.len_eq]; omega)
        refine ⟨cur, ?_, hcur_l, fun u0 hu0 k hk => hinv u0 hu0 k hk (Or.inr (by omega))⟩
        rw [hueq]
        conv_lhs => unfold f5w24_prover.encode_c2_block_into_loop0_loop2; rw [loop]
        have hbody : f5w24_prover.encode_c2_block_into_loop0_loop2.body dom1 ch1 col_off
            { start := dom.len, «end» := dom.len } cur = Result.ok (ControlFlow.done (dom1, cur)) := by
          unfold f5w24_prover.encode_c2_block_into_loop0_loop2.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ rem ih =>
        intro u hu cur hcur_l hinv
        have hu_lt : u.val < len := by omega
        let u1 : Usize := UScalar.ofNatCore (u.val + 1) (usize_lt_pow_w _ (by omega))
        have hu1 : u1.val = u.val + 1 := rfl
        have hnext := usize_step_next_lt_w u dom.len (by rw [hshape.len_eq]; exact hu_lt) (by rw [hshape.len_eq]; omega)
        let pt := dom1.xy.val[u.val]'(by rw [hdom1.shape.xy_len]; exact hu_lt)
        have hpt_get := vec_index_usize_eq dom1.xy u (by rw [hdom1.shape.xy_len]; exact hu_lt)
        obtain ⟨hpt_xc, hpt_yc, hpt_fac⟩ := hdom1.xy_eq u.val hu_lt
        have hv0 : Array.index_usize ch1 0#usize = Result.ok (ch1.val[0]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 0#usize (by rw [ch1.property]; decide)
        have hv1 : Array.index_usize ch1 1#usize = Result.ok (ch1.val[1]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 1#usize (by rw [ch1.property]; decide)
        have hv2 : Array.index_usize ch1 2#usize = Result.ok (ch1.val[2]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 2#usize (by rw [ch1.property]; decide)
        have hv3 : Array.index_usize ch1 3#usize = Result.ok (ch1.val[3]'(by rw [ch1.property]; decide)) := array_index_usize_eq ch1 3#usize (by rw [ch1.property]; decide)
        let v0 := ch1.val[0]'(by rw [ch1.property]; decide)
        let v1 := ch1.val[1]'(by rw [ch1.property]; decide)
        let v2 := ch1.val[2]'(by rw [ch1.property]; decide)
        let v3 := ch1.val[3]'(by rw [ch1.property]; decide)
        have hmx0 := vec_index_usize_eq v0 u (by rw [hch1 0 (by decide)]; exact hu_lt)
        have hmx1 := vec_index_usize_eq v1 u (by rw [hch1 1 (by decide)]; exact hu_lt)
        have hmx2 := vec_index_usize_eq v2 u (by rw [hch1 2 (by decide)]; exact hu_lt)
        have hmx3 := vec_index_usize_eq v3 u (by rw [hch1 3 (by decide)]; exact hu_lt)
        let ch_arr := Array.make 4#usize [v0.val[u.val]'(by rw [hch1 0 (by decide)]; exact hu_lt),
          v1.val[u.val]'(by rw [hch1 1 (by decide)]; exact hu_lt),
          v2.val[u.val]'(by rw [hch1 2 (by decide)]; exact hu_lt),
          v3.val[u.val]'(by rw [hch1 3 (by decide)]; exact hu_lt)]
        have hch_can : ∀ s : Fin 4, CanonM31x4 (ch_arr.val[s.val]'(by rw [ch_arr.property]; exact s.isLt)) := by
          intro s; fin_cases s
          · exact (hch1_i 0 u.val hu_lt).1
          · exact (hch1_i 1 u.val hu_lt).1
          · exact (hch1_i 2 u.val hu_lt).1
          · exact (hch1_i 3 u.val hu_lt).1
        obtain ⟨vals, hvals, hvals_c, hvals_a⟩ := phi_inverse_m31x4_refines pt.x pt.y hpt_xc hpt_yc ch_arr hch_can
        have hvals_val : ∀ (s : Fin 4) (l : Fin 4) (hl : l.val < 2),
            absM31x4 (vals.val[s.val]'(by rw [vals.property]; exact s.isLt)) l =
              Online.valueAt ⟨start.val + u.val, by omega⟩ (col10 ⟨8 + l.val, by omega⟩) s.val := by
          intro s l hl
          rw [hvals_a s l]
          have hxy : V2.ZK3.Honest.Trial.Domain.factored (start.val + u.val) = (absM31 pt.x, absM31 pt.y) := hpt_fac.symm
          have hc0 := (hch1_i 0 u.val hu_lt).2 l (by omega)
          have hc1 := (hch1_i 1 u.val hu_lt).2 l (by omega)
          have hc2 := (hch1_i 2 u.val hu_lt).2 l (by omega)
          have hc3 := (hch1_i 3 u.val hu_lt).2 l (by omega)
          unfold Online.valueAt; rw [hxy]; dsimp only
          rw [show absM31x4 (ch_arr.val[0]'(by rw [ch_arr.property]; decide)) l = _ from hc0,
              show absM31x4 (ch_arr.val[1]'(by rw [ch_arr.property]; decide)) l = _ from hc1,
              show absM31x4 (ch_arr.val[2]'(by rw [ch_arr.property]; decide)) l = _ from hc2,
              show absM31x4 (ch_arr.val[3]'(by rw [ch_arr.property]; decide)) l = _ from hc3]
        let base := Usize.wrapping_add (Usize.wrapping_mul u 160#usize) col_off
        have hbase : base.val = u.val * 160 + 32 := by
          have hm : (Usize.wrapping_mul u 160#usize).val = u.val * 160 := by
            rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
            change (u.val * 160) % 2 ^ UScalarTy.Usize.numBits = _
            exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm, hco]
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let off0 := base
        have hoff0 : off0.val = base.val := rfl
        let end0 := Usize.wrapping_add base 8#usize
        let off1 := Usize.wrapping_add base 40#usize
        let end1 := Usize.wrapping_add off1 8#usize
        let off2 := Usize.wrapping_add base (Usize.wrapping_mul 2#usize 40#usize)
        let end2 := Usize.wrapping_add off2 8#usize
        let off3 := Usize.wrapping_add base (Usize.wrapping_mul 3#usize 40#usize)
        let end3 := Usize.wrapping_add off3 8#usize
        have hend0 : end0.val = base.val + 8 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 8 ≤ 2 ^ 31; omega))
        have hoff1 : off1.val = base.val + 40 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 40 ≤ 2 ^ 31; omega))
        have hend1 : end1.val = base.val + 48 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff1]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 40 + 8 ≤ 2 ^ 31; omega))
        have hm240 : (Usize.wrapping_mul 2#usize 40#usize).val = 80 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
        have hoff2 : off2.val = base.val + 80 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm240]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hend2 : end2.val = base.val + 88 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff2]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 80 + 8 ≤ 2 ^ 31; omega))
        have hm340 : (Usize.wrapping_mul 3#usize 40#usize).val = 120 := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
        have hoff3 : off3.val = base.val + 120 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hm340]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        have hend3 : end3.val = base.val + 128 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff3]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by change base.val + 120 + 8 ≤ 2 ^ 31; omega))
        have hvv0 : Array.index_usize vals 0#usize = Result.ok (vals.val[(0 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 0#usize (by rw [vals.property]; decide)
        have hvv1 : Array.index_usize vals 1#usize = Result.ok (vals.val[(1 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 1#usize (by rw [vals.property]; decide)
        have hvv2 : Array.index_usize vals 2#usize = Result.ok (vals.val[(2 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 2#usize (by rw [vals.property]; decide)
        have hvv3 : Array.index_usize vals 3#usize = Result.ok (vals.val[(3 : Fin 4).val]'(by rw [vals.property]; decide)) := array_index_usize_eq vals 3#usize (by rw [vals.property]; decide)
        obtain ⟨s0, b0, hm_0, hsv0, hb_0⟩ := slice_subslice_mut_ok cur off0 end0 (by omega) (by omega)
        obtain ⟨s0', hst0, hs0'l, hs0'i⟩ := m31x4_store_le_8_refines _ (hvals_c 0) s0 (by rw [hsv0, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur1 := b0 s0'
        have hcur1_v : cur1.val = cur.val.take off0.val ++ s0'.val ++ cur.val.drop end0.val := hb_0 s0' (by omega)
        have hcur1_l : cur1.val.length = len * 160 := by rw [hcur1_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur_l]
        obtain ⟨s1, b1, hm_1, hsv1, hb_1⟩ := slice_subslice_mut_ok cur1 off1 end1 (by omega) (by omega)
        obtain ⟨s1', hst1, hs1'l, hs1'i⟩ := m31x4_store_le_8_refines _ (hvals_c 1) s1 (by rw [hsv1, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur2 := b1 s1'
        have hcur2_v : cur2.val = cur1.val.take off1.val ++ s1'.val ++ cur1.val.drop end1.val := hb_1 s1' (by omega)
        have hcur2_l : cur2.val.length = len * 160 := by rw [hcur2_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur1_l]
        obtain ⟨s2, b2, hm_2, hsv2, hb_2⟩ := slice_subslice_mut_ok cur2 off2 end2 (by omega) (by omega)
        obtain ⟨s2', hst2, hs2'l, hs2'i⟩ := m31x4_store_le_8_refines _ (hvals_c 2) s2 (by rw [hsv2, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur3 := b2 s2'
        have hcur3_v : cur3.val = cur2.val.take off2.val ++ s2'.val ++ cur2.val.drop end2.val := hb_2 s2' (by omega)
        have hcur3_l : cur3.val.length = len * 160 := by rw [hcur3_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur2_l]
        obtain ⟨s3, b3, hm_3, hsv3, hb_3⟩ := slice_subslice_mut_ok cur3 off3 end3 (by omega) (by omega)
        obtain ⟨s3', hst3, hs3'l, hs3'i⟩ := m31x4_store_le_8_refines _ (hvals_c 3) s3 (by rw [hsv3, list_length_slice _ _ _ (by omega) (by omega)]; omega)
        let cur4 := b3 s3'
        have hcur4_v : cur4.val = cur3.val.take off3.val ++ s3'.val ++ cur3.val.drop end3.val := hb_3 s3' (by omega)
        have hcur4_l : cur4.val.length = len * 160 := by rw [hcur4_v, length_splice _ _ _ _ (by omega) (by omega) (by omega), hcur3_l]
        have hinv4 : ∀ (u0 : ℕ) (hu0 : u0 < len) (k : ℕ) (hk : k < 160),
            ((k % 40) / 16 < 2 ∨ u0 < u1.val) →
            (cur4.val[u0 * 160 + k]'(by omega)).val.toUInt8 =
              Online.octet (Online.valueAt ⟨start.val + u0, by omega⟩ (col10 (Fin.ofNat 10 (k / 4))) (k / 40)) k := by
          intro u0 hu0 k hk hcond
          let pos := u0 * 160 + k
          by_cases hme : u0 = u.val ∧ 32 ≤ k % 40
          · rcases hme with ⟨rfl, hge32⟩
            let r := k % 40 - 32
            have hr_def : r = k % 40 - 32 := rfl
            have hr8 : r < 8 := by omega
            have hcol_eq : Fin.ofNat 10 (k / 4) = ⟨8 + r / 4, by omega⟩ := by
              apply Fin.ext; change (k / 4) % 10 = 8 + r / 4; omega
            have hpt_cases : k / 40 = 0 ∨ k / 40 = 1 ∨ k / 40 = 2 ∨ k / 40 = 3 := by omega
            rcases hpt_cases with hs0 | hs1 | hs2 | hs3
            · have hpos : pos = off0.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
                simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
                simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h10 : cur1.val[pos]'(by omega) = s0'.val[r]'(by omega) := by
                simp only [hcur1_v]
                have := getElem_splice_in cur.val s0'.val off0.val end0.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off0.val = r by omega] using this
              rw [h43, h32, h21, h10, hs0'i r hr8, hvals_val 0 ⟨r / 4, by omega⟩ (by dsimp only; omega), hcol_eq, hs0]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off1.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
                simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h21 : cur2.val[pos]'(by omega) = s1'.val[r]'(by omega) := by
                simp only [hcur2_v]
                have := getElem_splice_in cur1.val s1'.val off1.val end1.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off1.val = r by omega] using this
              rw [h43, h32, h21, hs1'i r hr8, hvals_val 1 ⟨r / 4, by omega⟩ (by dsimp only; omega), hcol_eq, hs1]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off2.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
                simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
              have h32 : cur3.val[pos]'(by omega) = s2'.val[r]'(by omega) := by
                simp only [hcur3_v]
                have := getElem_splice_in cur2.val s2'.val off2.val end2.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off2.val = r by omega] using this
              rw [h43, h32, hs2'i r hr8, hvals_val 2 ⟨r / 4, by omega⟩ (by dsimp only; omega), hcol_eq, hs2]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
            · have hpos : pos = off3.val + r := by omega
              have h43 : cur4.val[pos]'(by omega) = s3'.val[r]'(by omega) := by
                simp only [hcur4_v]
                have := getElem_splice_in cur3.val s3'.val off3.val end3.val pos (by omega) (by omega) (by omega) (by omega) (by omega)
                simpa only [show pos - off3.val = r by omega] using this
              rw [h43, hs3'i r hr8, hvals_val 3 ⟨r / 4, by omega⟩ (by dsimp only; omega), hcol_eq, hs3]
              unfold Online.octet; rw [show r % 4 = k % 4 by omega]; rfl
          · have h43 : cur4.val[pos]'(by omega) = cur3.val[pos]'(by omega) := by
              simp only [hcur4_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h32 : cur3.val[pos]'(by omega) = cur2.val[pos]'(by omega) := by
              simp only [hcur3_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h21 : cur2.val[pos]'(by omega) = cur1.val[pos]'(by omega) := by
              simp only [hcur2_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            have h10 : cur1.val[pos]'(by omega) = cur.val[pos]'(by omega) := by
              simp only [hcur1_v]; exact getElem_splice_out _ _ _ _ pos (by omega) (by omega) (by omega) (by omega) (by omega)
            rw [h43, h32, h21, h10]; exact hinv u0 hu0 k hk (by omega)
        obtain ⟨lb1, hrest, h1, h2⟩ := ih u1 (by omega) cur4 hcur4_l hinv4
        refine ⟨lb1, ?_, h1, h2⟩
        have hbody : f5w24_prover.encode_c2_block_into_loop0_loop2.body dom1 ch1 col_off
            { start := u, «end» := dom.len } cur =
            Result.ok (ControlFlow.cont ({ start := u1, «end» := dom.len }, cur4)) := by
          unfold f5w24_prover.encode_c2_block_into_loop0_loop2.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [hpt_get, bind_ok, hv0, bind_ok, hmx0, bind_ok, hv1, bind_ok, hmx1, bind_ok,
              hv2, bind_ok, hmx2, bind_ok, hv3, bind_ok, hmx3, bind_ok, hvals, bind_ok,
              c2_leaf_bytes_eq, bind_ok, bind_lift, bind_lift, hvv0, bind_ok, bind_lift,
              hm_0, prod_bind_ok, hst0, bind_ok, hvv1, bind_ok, c2_point_bytes_eq, bind_ok,
              bind_lift, bind_lift, bind_lift, hm_1, prod_bind_ok, hst1, bind_ok,
              hvv2, bind_ok, bind_lift, bind_lift, bind_lift, bind_lift, bind_lift,
              hm_2, prod_bind_ok, hst2, bind_ok, hvv3, bind_ok,
              bind_lift, bind_lift, bind_lift, bind_lift, bind_lift,
              hm_3, prod_bind_ok, hst3, bind_ok]
        conv_lhs => unfold f5w24_prover.encode_c2_block_into_loop0_loop2; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux len 0#usize (by change 0 + len = len; omega) lb0 hlb0
      (fun u0 hu0 k hk hcond => hlb_prev u0 hu0 k hk (by rcases hcond with h | h0; exact h; change u0 < 0 at h0; omega))
  -- Unroll the 3-group outer loop directly (g = 0, 1, 2)
  obtain ⟨ch1, scr1, hev0, hch1_l, hscr1_l, hch1_i⟩ := heval_ch 0#usize (by decide) ch hch scratch hscr
  obtain ⟨lb1, hsc0, hlb1_l, hlb1_i⟩ := hscatter16 0 (by decide) (Usize.wrapping_mul 0#usize 16#usize)
    (by rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; rfl) ch1 hch1_l hch1_i leaf_bufs hlb (fun _ _ _ _ h => by omega)
  obtain ⟨ch2, scr2, hev1, hch2_l, hscr2_l, hch2_i⟩ := heval_ch 1#usize (by decide) ch1 hch1_l scr1 hscr1_l
  obtain ⟨lb2, hsc1, hlb2_l, hlb2_i⟩ := hscatter16 1 (by decide) (Usize.wrapping_mul 1#usize 16#usize)
    (by rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide)))
    ch2 hch2_l hch2_i lb1 hlb1_l (fun u hu k hk h => hlb1_i u hu k hk (by omega))
  obtain ⟨ch3, scr3, hev2, hch3_l, hscr3_l, hch3_i⟩ := heval_ch 2#usize (by decide) ch2 hch2_l scr2 hscr2_l
  obtain ⟨lb3, hsc2, hlb3_l, hlb3_i⟩ := hscatter8 (Usize.wrapping_mul 2#usize 16#usize)
    (by rw [Usize.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide)))
    ch3 hch3_l (fun s u hu => by simpa using hch3_i s u hu) lb2 hlb2_l (fun u hu k hk h => hlb2_i u hu k hk (by omega))
  have hloop0 : f5w24_prover.encode_c2_block_into_loop0 { start := 0#usize, «end» := 3#usize }
      dom1 c2_packed leaf_bufs ch scratch dom.len = Result.ok (dom1, lb3, ch3, scr3) := by
    have hn0 := usize_step_next_lt_w 0#usize 3#usize (by decide) (by decide)
    have hn1 := usize_step_next_lt_w 1#usize 3#usize (by decide) (by decide)
    have hn2 := usize_step_next_lt_w 2#usize 3#usize (by decide) (by decide)
    conv_lhs => unfold f5w24_prover.encode_c2_block_into_loop0; rw [loop]
    have hb0 : f5w24_prover.encode_c2_block_into_loop0.body c2_packed dom.len { start := 0#usize, «end» := 3#usize }
        dom1 leaf_bufs ch scratch = Result.ok (ControlFlow.cont ({ start := 1#usize, «end» := 3#usize }, dom1, lb1, ch1, scr1)) := by
      unfold f5w24_prover.encode_c2_block_into_loop0.body
      rw [hn0, prod_bind_ok]; dsimp only
      rw [hev0, prod_bind_ok, bind_lift]; simp only [show (0#usize < 2#usize) from by decide, ↓reduceIte]
      rw [hsc0, prod_bind_ok]; rfl
    have hb1 : f5w24_prover.encode_c2_block_into_loop0.body c2_packed dom.len { start := 1#usize, «end» := 3#usize }
        dom1 lb1 ch1 scr1 = Result.ok (ControlFlow.cont ({ start := 2#usize, «end» := 3#usize }, dom1, lb2, ch2, scr2)) := by
      unfold f5w24_prover.encode_c2_block_into_loop0.body
      rw [hn1, prod_bind_ok]; dsimp only
      rw [hev1, prod_bind_ok, bind_lift]; simp only [show (1#usize < 2#usize) from by decide, ↓reduceIte]
      rw [hsc1, prod_bind_ok]; rfl
    have hb2 : f5w24_prover.encode_c2_block_into_loop0.body c2_packed dom.len { start := 2#usize, «end» := 3#usize }
        dom1 lb2 ch2 scr2 = Result.ok (ControlFlow.cont ({ start := 3#usize, «end» := 3#usize }, dom1, lb3, ch3, scr3)) := by
      unfold f5w24_prover.encode_c2_block_into_loop0.body
      rw [hn2, prod_bind_ok]; dsimp only
      rw [hev2, prod_bind_ok, bind_lift]; simp only [show ¬ (2#usize < 2#usize) from by decide, ↓reduceIte]
      rw [hsc2, prod_bind_ok]; rfl
    have hb3 : f5w24_prover.encode_c2_block_into_loop0.body c2_packed dom.len { start := 3#usize, «end» := 3#usize }
        dom1 lb3 ch3 scr3 = Result.ok (ControlFlow.done (dom1, lb3, ch3, scr3)) := by
      unfold f5w24_prover.encode_c2_block_into_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
    dsimp only; rw [hb0, bind_ok]; dsimp only
    conv_lhs => rw [loop]
    dsimp only; rw [hb1, bind_ok]; dsimp only
    conv_lhs => rw [loop]
    dsimp only; rw [hb2, bind_ok]; dsimp only
    conv_lhs => rw [loop]
    dsimp only; rw [hb3, bind_ok]
  obtain ⟨out', hhash, hout'_l, hout'_i⟩ :=
    hash_c2_leaves_batch_refines O hF aspis_core.r0.merkle.C2_TAG salt_seed start lb3 out_leaves
      (by omega) (by rw [hlb3_l, hol]; ring)
  refine ⟨dom1, lb3, ch3, scr3, out', ?_, hdom1.shape, hlb3_l, hch3_l, hscr3_l, by omega, ?_⟩
  · unfold f5w24_prover.encode_c2_block_into
    rw [hfill, rok_bind, hloop0, prod4_bind_ok]; simp only [↓reduceIte]; rw [hhash, rok_bind]
  · intro u hu
    rw [hout'_i u (by omega)]
    have hu_n : start.val + u < V2.Sound.N := by change start.val + u < 2 ^ 21; omega
    simp only [c2LeafDigest, hu_n, ↓reduceDIte]
    apply congrArg (leafDigest O aspis_core.r0.merkle.C2_TAG salt_seed (start.val + u))
    apply List.ext_getElem
    · simp only [ProverRefine2.bytes, List.length_map, list_length_slice lb3.val (160 * u) (160 * (u + 1)) (by omega) (by omega), c2LeafBytes, List.length_ofFn]; omega
    · intro k hk1 hk2
      have hk : k < 160 := by simp only [c2LeafBytes, List.length_ofFn] at hk2; exact hk2
      simp only [ProverRefine2.bytes, List.getElem_map, c2LeafBytes, List.getElem_ofFn]
      have hget := list_getElem_slice lb3.val (160 * u) (160 * (u + 1)) k (by omega) (by omega) (by omega)
      have hidx_eq : 160 * u + k = u * 160 + k := by ring
      have hel : (lb3.val.slice (160 * u) (160 * (u + 1)))[k]'(by rw [list_length_slice lb3.val (160 * u) (160 * (u + 1)) (by omega) (by omega)]; omega) =
          lb3.val[u * 160 + k]'(by omega) := by
        rw [hget]; simp only [hidx_eq]
      rw [hel]; exact hlb3_i u hu k hk

private theorem pack_c2_from_fn_refines
    {F3 : Type} (inst3 : core.ops.function.FnMut F3 Usize (Array (Array M31x4 256#usize) 4#usize))
    (c3 : F3)
    (h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (hcall3 : ∀ (g : Usize) (_hg : g.val < 3),
      ∃ a4 : Array (Array M31x4 256#usize) 4#usize,
        inst3.call_mut c3 g = Result.ok (a4, c3) ∧
        ∀ (s : Fin 4) (j : Fin 256),
          let v := (a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).val[j.val]'(by
            rw [(a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).property]; exact j.isLt)
          CanonM31x4 v ∧ ∀ l : Fin 4,
            absM31x4 v l = if hlt : 4 * g.val + l.val < 10 then
              c2Col10 h1_coeffs h2_coeffs ⟨4 * g.val + l.val, hlt⟩ ⟨4 * j.val + s.val, by omega⟩ else 0) :
    ∃ packed : Array (Array (Array M31x4 256#usize) 4#usize) 3#usize,
      core.array.from_fn 3#usize inst3 c3 = Result.ok packed ∧
      C2PackedInv (c2Col10 h1_coeffs h2_coeffs) packed := by
  have hsp := core.array.from_fn.spec (T := Array (Array M31x4 256#usize) 4#usize) (F := F3)
    3#usize inst3 c3 (fun _ g => g = c3)
    (fun g a4 => ∀ hg : g < 3, ∀ (s : Fin 4) (j : Fin 256),
      let v := (a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).val[j.val]'(by
        rw [(a4.val[s.val]'(by rw [a4.property]; exact s.isLt)).property]; exact j.isLt)
      CanonM31x4 v ∧ ∀ l : Fin 4,
        absM31x4 v l = if hlt : 4 * g + l.val < 10 then
          c2Col10 h1_coeffs h2_coeffs ⟨4 * g + l.val, hlt⟩ ⟨4 * j.val + s.val, by omega⟩ else 0)
    rfl (fun i st hi hst => by
      subst hst
      obtain ⟨a4, hok, ha4⟩ := hcall3 i hi
      simp only [hok, spec_ok]
      exact ⟨fun _ => ha4, rfl⟩)
  obtain ⟨packed, hok, hp⟩ := spec_elim hsp
  exact ⟨packed, hok, fun g s j => hp g.val (by rw [packed.property]; exact g.isLt) g.isLt s j⟩

/-- **Headline C2 commitment refinement**: `commit_c2_f5` (`fast_sha = true`) produces a
`PrunedArityTree` satisfying `TreeCommitted O (c2LeafDigest O salt_seed col10)`. -/
theorem commit_c2_f5_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : SingleOracle inst hash O)
    (htr : TryReserveExactSpec) (htrunc : VecTruncateSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (shared : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv 1024 shared)
    (h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (hh1 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (hh2 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (salt_seed : Block) :
    ∃ tree : f5w24_prover.PrunedArityTree,
      f5w24_prover.commit_c2_f5 inst hash true shared h1_coeffs h2_coeffs salt_seed =
        Result.ok (core.result.Result.Ok tree) ∧
      TreeCommitted O (c2LeafDigest O salt_seed (c2Col10 h1_coeffs h2_coeffs)) tree := by
  let col10 := c2Col10 h1_coeffs h2_coeffs
  let leaves := c2LeafDigest O salt_seed col10
  have hsh_len : shared.len = 1024#usize := UScalar.val_eq_imp _ _ (by rw [hsh.len_eq]; rfl)
  obtain ⟨packed, hpack_ok, hpack_inv⟩ := pack_c2_from_fn_refines
    (f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 inst)
    (h1_coeffs, h2_coeffs) h1_coeffs h2_coeffs (fun g hg => by
      have hsp4 := core.array.from_fn.spec (T := Array M31x4 256#usize)
        (F := f5w24_prover.commit_c2_f5.closure.closure H)
        4#usize (f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
        (h1_coeffs, h2_coeffs, g) (fun _ st => st = (h1_coeffs, h2_coeffs, g))
        (fun s a256 => ∀ hs : s < 4, ∀ j : Fin 256,
          let v := a256.val[j.val]'(by rw [a256.property]; exact j.isLt)
          CanonM31x4 v ∧ ∀ l : Fin 4,
            absM31x4 v l = if hlt : 4 * g.val + l.val < 10 then
              col10 ⟨4 * g.val + l.val, hlt⟩ ⟨4 * j.val + s, by omega⟩ else 0)
        rfl (fun s st hs hst => by
          subst hst
          obtain ⟨a256, ha256, hi256⟩ := pack_c2_channel_coeffs_refines h1_coeffs h2_coeffs hh1 hh2 g s hg hs
          have hcall : (f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst).call_mut
              (h1_coeffs, h2_coeffs, g) s = Result.ok (a256, (h1_coeffs, h2_coeffs, g)) := by
            unfold f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
              f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
            change (do
              let a2 ← f5w24_prover.pack_c2_channel_coeffs h1_coeffs h2_coeffs g s
              Result.ok (a2, ((h1_coeffs, h2_coeffs, g) : f5w24_prover.commit_c2_f5.closure.closure H))) = _
            rw [ha256]; exact bind_ok a256 _
          rw [hcall]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨fun _ => hi256, rfl⟩)
      obtain ⟨a4, ha4_ok, ha4_i⟩ := spec_elim hsp4
      refine ⟨a4, ?_, fun s j => ha4_i s.val (by rw [a4.property]; exact s.isLt) s.isLt j⟩
      unfold f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
        f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
      change (do
        let a2 ← core.array.from_fn 4#usize
          (f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
          ((h1_coeffs, h2_coeffs, g) : f5w24_prover.commit_c2_f5.closure.closure H)
        Result.ok (a2, ((h1_coeffs, h2_coeffs) : f5w24_prover.commit_c2_f5.closure H))) = _
      rw [ha4_ok]; exact bind_ok a4 _)
  have hcl_blk : (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8).cloneInst.clone zeroBlock = Result.ok zeroBlock := by
    have hu : ∀ b : U8, core.clone.CloneU8.clone b = Result.ok b := fun _ => rfl
    change (core.clone.CloneArray 32#usize core.clone.CloneU8).clone zeroBlock = Result.ok zeroBlock
    unfold core.clone.CloneArray; dsimp only
    obtain ⟨a', ha', heq⟩ := spec_elim (core.array.CloneArray.clone_spec core.clone.CloneU8 zeroBlock (fun b _ => hu b))
    rw [ha', ← heq]
  obtain ⟨top0, htop0_ok, htop0_val⟩ := heap_filled_ok _ htr .block32 8192#usize (by decide) zeroBlock hcl_blk
  have htop0_l : top0.val.length = 8192 := by rw [htop0_val, List.length_replicate]; rfl
  obtain ⟨dom0, hdom0_ok, hdom0_sh⟩ := block_domain_new_refines htr shared.len (Or.inr hsh.len_eq)
  rw [hsh.len_eq] at hdom0_sh
  obtain ⟨lb0, hlb0_ok, hlb0_v⟩ := vec_from_elem_u8_ok 0#u8 (Usize.wrapping_mul shared.len 160#usize)
  have hlb0_l : lb0.val.length = 1024 * 160 := by
    rw [hlb0_v, List.length_replicate, Usize.wrapping_mul_val_eq, UScalar.size_def, hsh.len_eq]
    change (1024 * 160) % 2 ^ UScalarTy.Usize.numBits = 1024 * 160
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
  obtain ⟨mxz, hmxz, _⟩ := m31x4_zero_refines
  obtain ⟨v0, hv0_ok, hv0_v⟩ := vec_from_elem_m31x4_ok mxz shared.len
  obtain ⟨blk0, hblk0_ok, hblk0_v⟩ := vec_from_elem_block_ok zeroBlock shared.len
  obtain ⟨sub0, hsub0_ok, hsub0_v⟩ := vec_from_elem_block_ok zeroBlock 256#usize
  have hv0_l : v0.val.length = 1024 := by rw [hv0_v, List.length_replicate, hsh.len_eq]
  have hblk0_l : blk0.val.length = 1024 := by rw [hblk0_v, List.length_replicate, hsh.len_eq]
  have hsub0_l : sub0.val.length = 256 := by rw [hsub0_v, List.length_replicate]; rfl
  have hsub_loop : ∀ (blk_idx : ℕ) (hblk_lt : blk_idx < 2048) (start : Usize) (hstart : start.val = 1024 * blk_idx)
      (block_leaves : alloc.vec.Vec Block) (hbl_l : block_leaves.val.length = 1024)
      (hbl_i : ∀ (u : ℕ) (hu : u < 1024), block_leaves.val[u]'(by omega) = leaves (start.val + u))
      (cur_top : alloc.vec.Vec Block) (hct_l : cur_top.val.length = 8192)
      (hct_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk_idx),
        cur_top.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid)
      (cur_sub : alloc.vec.Vec Block) (hcs_l : cur_sub.val.length = 256),
      ∃ top1 sub1,
        f5w24_prover.commit_c2_f5_loop0_loop0 inst 256#usize { start := 0#usize, «end» := 4#usize }
          hash true cur_top block_leaves cur_sub start = Result.ok (top1, sub1) ∧
        ∃ htop1_l : top1.val.length = 8192,
        sub1.val.length = 256 ∧
        ∀ (sid : ℕ) (hsid : sid < 4 * (blk_idx + 1)),
          top1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
    intro blk_idx hblk_lt start hstart block_leaves hbl_l hbl_i cur_top hct_l hct_i cur_sub hcs_l
    have haux : ∀ (rem : ℕ) (sub : Usize) (_ : sub.val + rem = 4)
        (tcur : alloc.vec.Vec Block) (scur : alloc.vec.Vec Block)
        (ht_l : tcur.val.length = 8192) (hs_l : scur.val.length = 256)
        (ht_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk_idx + sub.val),
          tcur.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid),
        ∃ top1 sub1,
          f5w24_prover.commit_c2_f5_loop0_loop0 inst 256#usize { start := sub, «end» := 4#usize }
            hash true tcur block_leaves scur start = Result.ok (top1, sub1) ∧
          ∃ htop1_l : top1.val.length = 8192,
          sub1.val.length = 256 ∧
          ∀ (sid : ℕ) (hsid : sid < 4 * (blk_idx + 1)),
            top1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
      intro rem; induction rem with
      | zero =>
        intro sub hsub tcur scur ht_l hs_l ht_i
        have hseq : sub = 4#usize := UScalar.val_eq_imp _ _ (by change sub.val = 4; omega)
        refine ⟨tcur, scur, ?_, ht_l, hs_l, fun sid hsid => ht_i sid (by omega)⟩
        rw [hseq]
        conv_lhs => unfold f5w24_prover.commit_c2_f5_loop0_loop0; rw [loop]
        have hbody : f5w24_prover.commit_c2_f5_loop0_loop0.body inst 256#usize hash true block_leaves start
            { start := 4#usize, «end» := 4#usize } tcur scur = Result.ok (ControlFlow.done (tcur, scur)) := by
          unfold f5w24_prover.commit_c2_f5_loop0_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
        dsimp only; rw [hbody, bind_ok]
      | succ rem ih =>
        intro sub hsub tcur scur ht_l hs_l ht_i
        have hsub_lt : sub.val < 4 := by omega
        let sub1 : Usize := UScalar.ofNatCore (sub.val + 1) (usize_lt_pow_w _ (by omega))
        have hsub1 : sub1.val = sub.val + 1 := rfl
        have hnext := usize_step_next_lt_w sub 4#usize (by change sub.val < 4; exact hsub_lt) (by decide)
        let off := Usize.wrapping_mul sub 256#usize
        have hoff : off.val = 256 * sub.val := by
          rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
          change (sub.val * 256) % 2 ^ UScalarTy.Usize.numBits = _
          rw [mul_comm]; exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        let off_end := Usize.wrapping_add off 256#usize
        have hoff_end : off_end.val = 256 * sub.val + 256 := by
          rw [Usize.wrapping_add_val_eq, UScalar.size_def, hoff]
          change (256 * sub.val + 256) % 2 ^ UScalarTy.Usize.numBits = _
          exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
        obtain ⟨s_sub, back_sub0, hdm0, hs_sub_v, hback_sub0⟩ := vec_deref_mut_ok scur
        obtain ⟨s_src, hsrc_ok, hsrc_v⟩ := vec_index_range_block_ok block_leaves off off_end (by omega) (by omega)
        have hsrc_l : s_src.val.length = 256 := by rw [hsrc_v, list_length_slice _ _ _ (by omega) (by omega)]; omega
        have hcp := slice_copy_block_full s_sub s_src (by rw [hs_sub_v, hs_l, hsrc_l])
        let scur1 := back_sub0 s_src
        have hscur1_v : scur1.val = s_src.val := hback_sub0 s_src
        obtain ⟨s_sub1, back_sub1, hdm1, hs_sub1_v, hback_sub1⟩ := vec_deref_mut_ok scur1
        obtain ⟨s_sub2, hred, hs_sub2_l⟩ := reduce_subtree_root_fast_fullLayer inst hash O hO.fast leaves
          (4 * blk_idx + sub.val) s_sub1 (by rw [hs_sub1_v, hscur1_v, hsrc_l]) (fun u hu => by
            have hget := list_getElem_slice block_leaves.val off.val off_end.val u (by omega) (by omega) (by omega)
            have h1 : s_sub1.val[u]'(by rw [hs_sub1_v, hscur1_v, hsrc_l]; exact hu) =
                block_leaves.val[off.val + u]'(by omega) := by
              simp only [hs_sub1_v, hscur1_v, hsrc_v]; exact hget
            rw [h1, hbl_i (off.val + u) (by omega)]
            apply congrArg leaves; omega)
        let sid_u := Usize.wrapping_shr (Usize.wrapping_add start off) (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS)
        have hsb8 : (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS).val = 8 := by
          unfold f5w24_prover.SUBTREE_BITS
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
        have hsid_u : sid_u.val = 4 * blk_idx + sub.val := by
          have hadd : (Usize.wrapping_add start off).val = 1024 * blk_idx + 256 * sub.val := by
            rw [Usize.wrapping_add_val_eq, UScalar.size_def, hstart, hoff]
            exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
          rw [usize_shr_val _ _ (by omega), hadd, hsb8]; omega
        obtain ⟨_, back_top, htop_mut, _, htop_back⟩ := vec_index_mut_usize_ok tcur sid_u (by omega)
        let tcur1 := back_top (fullMerkleLayer O leaves 8 (4 * blk_idx + sub.val))
        let scur2 := back_sub1 s_sub2
        have htcur1_v : tcur1.val = tcur.val.set sid_u.val (fullMerkleLayer O leaves 8 (4 * blk_idx + sub.val)) := htop_back _
        have htcur1_l : tcur1.val.length = 8192 := by rw [htcur1_v, List.length_set, ht_l]
        have hscur2_l : scur2.val.length = 256 := by rw [hback_sub1, hs_sub2_l]
        have ht1_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk_idx + sub1.val),
            tcur1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
          intro sid hsid
          by_cases heq : sid = 4 * blk_idx + sub.val
          · have hel : tcur1.val[sid]'(by omega) = fullMerkleLayer O leaves 8 (4 * blk_idx + sub.val) := by
              simp only [htcur1_v]; exact list_getElem_set_eq tcur.val sid_u.val sid _ (by omega) (by omega)
            rw [hel, heq]
          · have hel : tcur1.val[sid]'(by omega) = tcur.val[sid]'(by omega) := by
              simp only [htcur1_v]; exact list_getElem_set_ne tcur.val sid_u.val sid _ (by omega) (by omega)
            rw [hel]; exact ht_i sid (by omega)
        obtain ⟨top1, s1_out, hrest, h1, h2, h3⟩ := ih sub1 (by omega) tcur1 scur2 htcur1_l hscur2_l ht1_i
        refine ⟨top1, s1_out, ?_, h1, h2, h3⟩
        have hbody : f5w24_prover.commit_c2_f5_loop0_loop0.body inst 256#usize hash true block_leaves start
            { start := sub, «end» := 4#usize } tcur scur =
            Result.ok (ControlFlow.cont ({ start := sub1, «end» := 4#usize }, tcur1, scur2)) := by
          unfold f5w24_prover.commit_c2_f5_loop0_loop0.body
          rw [hnext, prod_bind_ok]; dsimp only
          rw [rlift_bind, hdm0, lift_prod_bind, rlift_bind, hsrc_ok, rok_bind, hcp, rok_bind, hdm1, lift_prod_bind, hred, prod_bind_ok, rlift_bind, rlift_bind, rlift_bind, htop_mut, prod_bind_ok]
        conv_lhs => unfold f5w24_prover.commit_c2_f5_loop0_loop0; rw [loop]
        dsimp only; rw [hbody, bind_ok]; exact hrest
    exact haux 4 0#usize (by change 0 + 4 = 4; rfl) cur_top cur_sub hct_l hcs_l (fun sid hsid => hct_i sid (by change sid < 4 * blk_idx + 0 at hsid; omega))
  have hblk_loop : ∀ (rem : ℕ) (blk : Usize) (_ : blk.val + rem = 2048)
      (tcur : alloc.vec.Vec Block) (dcur : f5w24_prover.BlockDomainF5)
      (lbcur : alloc.vec.Vec U8) (chcur : Array (alloc.vec.Vec M31x4) 4#usize)
      (scrcur : alloc.vec.Vec M31x4) (blcur : alloc.vec.Vec Block) (subcur : alloc.vec.Vec Block)
      (ht_l : tcur.val.length = 8192) (hd_sh : BlockDomainShape 1024 dcur)
      (hlb_l : lbcur.val.length = 1024 * 160)
      (hch_l : ∀ (s : ℕ) (hs : s < 4), (chcur.val[s]'(by rw [chcur.property]; exact hs)).val.length = 1024)
      (hscr_l : scrcur.val.length = 1024) (hbl_l : blcur.val.length = 1024) (hsub_l : subcur.val.length = 256)
      (ht_i : ∀ (sid : ℕ) (hsid : sid < 4 * blk.val),
        tcur.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid),
      ∃ top_out : alloc.vec.Vec Block,
        f5w24_prover.commit_c2_f5_loop0 inst 256#usize { start := blk, «end» := 2048#usize }
          hash true shared.len shared.lo_pts salt_seed packed tcur shared.len 4#usize
          dcur lbcur chcur scrcur blcur subcur = Result.ok top_out ∧
        ∃ hto_l : top_out.val.length = 8192,
        ∀ (sid : ℕ) (hsid : sid < 8192),
          top_out.val[sid]'(by omega) = fullMerkleLayer O leaves 8 sid := by
    intro rem; induction rem with
    | zero =>
      intro blk hblk tcur dcur lbcur chcur scrcur blcur subcur ht_l _ _ _ _ _ _ ht_i
      have hbeq : blk = 2048#usize := UScalar.val_eq_imp _ _ (by change blk.val = 2048; omega)
      refine ⟨tcur, ?_, ht_l, fun sid hsid => ht_i sid (by omega)⟩
      rw [hbeq]
      conv_lhs => unfold f5w24_prover.commit_c2_f5_loop0; rw [loop]
      have hbody : f5w24_prover.commit_c2_f5_loop0.body inst 256#usize hash true shared.len shared.lo_pts
          salt_seed packed shared.len 4#usize { start := 2048#usize, «end» := 2048#usize }
          tcur dcur lbcur chcur scrcur blcur subcur = Result.ok (ControlFlow.done tcur) := by
        unfold f5w24_prover.commit_c2_f5_loop0.body; rw [usize_step_next_eq_w, prod_bind_ok]
      dsimp only; rw [hbody, bind_ok]
    | succ rem ih =>
      intro blk hblk tcur dcur lbcur chcur scrcur blcur subcur ht_l hd_sh hlb_l hch_l hscr_l hbl_l hsub_l ht_i
      have hblk_lt : blk.val < 2048 := by omega
      let blk1 : Usize := UScalar.ofNatCore (blk.val + 1) (usize_lt_pow_w _ (by omega))
      have hblk1 : blk1.val = blk.val + 1 := rfl
      have hnext := usize_step_next_lt_w blk 2048#usize (by change blk.val < 2048; exact hblk_lt) (by decide)
      let start := Usize.wrapping_mul blk shared.len
      have hstart : start.val = 1024 * blk.val := by
        rw [Usize.wrapping_mul_val_eq, UScalar.size_def, hsh.len_eq, mul_comm]
        exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by omega))
      obtain ⟨s_lb, back_lb, hdm_lb, hslb_v, hblb⟩ := vec_deref_mut_ok lbcur
      obtain ⟨s_scr, back_scr, hdm_scr, hsscr_v, hbscr⟩ := vec_deref_mut_ok scrcur
      obtain ⟨s_bl, back_bl, hdm_bl, hsbl_v, hbbl⟩ := vec_deref_mut_ok blcur
      have hsh_eq : ({ len := shared.len, lo_pts := shared.lo_pts } : f5w24_prover.SharedLoPoints) = shared := by
        cases shared; rfl
      obtain ⟨d1, s_lb1, ch1, s_scr1, s_bl1, henc, hd1_sh, hslb1_l, hch1_l, hsscr1_l, hsbl1_l, hsbl1_i⟩ :=
        encode_c2_block_into_refines inst hash O hO.fast hrev hrev8 1024 (Or.inr rfl)
          shared hsh dcur hd_sh start ⟨blk.val, hstart⟩ (by omega) col10 packed hpack_inv salt_seed
          s_lb (by rw [hslb_v]; exact hlb_l) chcur hch_l s_scr (by rw [hsscr_v]; exact hscr_l)
          s_bl (by rw [hsbl_v]; exact hbl_l)
      let bl1 := back_bl s_bl1
      let scr1 := back_scr s_scr1
      let lb1 := back_lb s_lb1
      obtain ⟨t1, sub1, hsub_ok, ht1_l, hsub1_l, ht1_i⟩ :=
        hsub_loop blk.val hblk_lt start hstart bl1 (by rw [hbbl]; exact hsbl1_l)
          (fun u hu => by simp only [bl1, hbbl]; exact hsbl1_i u hu)
          tcur ht_l ht_i subcur hsub_l
      obtain ⟨top_out, hrest, h1, h2⟩ :=
        ih blk1 (by omega) t1 d1 lb1 ch1 scr1 bl1 sub1 ht1_l hd1_sh
          (by rw [hblb]; exact hslb1_l) hch1_l (by rw [hbscr]; exact hsscr1_l) (by rw [hbbl]; exact hsbl1_l) hsub1_l
          (fun sid hsid => ht1_i sid (by omega))
      refine ⟨top_out, ?_, h1, h2⟩
      have hbody : f5w24_prover.commit_c2_f5_loop0.body inst 256#usize hash true shared.len shared.lo_pts
          salt_seed packed shared.len 4#usize { start := blk, «end» := 2048#usize }
          tcur dcur lbcur chcur scrcur blcur subcur =
          Result.ok (ControlFlow.cont ({ start := blk1, «end» := 2048#usize }, t1, d1, lb1, ch1, scr1, bl1, sub1)) := by
        unfold f5w24_prover.commit_c2_f5_loop0.body
        rw [hnext, prod_bind_ok]; dsimp only
        rw [rlift_bind, hdm_lb, lift_prod_bind, hdm_scr, lift_prod_bind, hdm_bl, lift_prod_bind, hsh_eq, henc, prod5_bind_ok, hsub_ok, prod_bind_ok]
      conv_lhs => unfold f5w24_prover.commit_c2_f5_loop0; rw [loop]
      dsimp only; rw [hbody, bind_ok]; exact hrest
  let ch0 := Array.make 4#usize [v0, v0, v0, v0]
  have hch0_l : ∀ (s : ℕ) (hs : s < 4), (ch0.val[s]'(by rw [ch0.property]; exact hs)).val.length = 1024 := by
    intro s hs; interval_cases s <;> exact hv0_l
  obtain ⟨top_out, htop_loop, htop_l, htop_i⟩ :=
    hblk_loop 2048 0#usize (by change 0 + 2048 = 2048; rfl)
      top0 dom0 lb0 ch0 v0 blk0 sub0 htop0_l hdom0_sh hlb0_l hch0_l hv0_l hblk0_l hsub0_l
      (fun _ hsid => by change _ < 0 at hsid; omega)
  have htop_row : top_out.val = fullMerkleRow O leaves 8 0 8192 := by
    apply List.ext_getElem (by rw [htop_l]; simp [fullMerkleRow])
    intro sid hsid _
    rw [htop_i sid (by omega)]; simp [fullMerkleRow]
  obtain ⟨tree, htree_ok, htree_inv⟩ := from_top_leaves_refines inst hash O hO htrunc leaves top_out true htop_row
  refine ⟨tree, ?_, htree_inv⟩
  have hdiv_sub : shared.len / 256#usize = Result.ok 4#usize := by
    rw [hsh_len]; exact usize_div_eq 1024#usize 256#usize 4#usize (by decide) (by decide)
  have hdiv_blk : 2097152#usize / shared.len = Result.ok 2048#usize := by
    rw [hsh_len]; exact usize_div_eq 2097152#usize 1024#usize 2048#usize (by decide) (by decide)
  have hme : ∀ {T C : Type} (finst : core.ops.function.FnOnce C aspis_core.r0.Error verifier.Error) (c : C) (x : T),
      core.result.Result.map_err finst (core.result.Result.Ok x) c = Result.ok (core.result.Result.Ok x) := fun _ _ _ => rfl
  have hbr : ∀ {T : Type} (x : T),
      core.result.Result.Insts.CoreOpsTry.branch (E := verifier.Error) (core.result.Result.Ok x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  unfold f5w24_prover.commit_c2_f5
  rw [hpack_ok, bind_ok, top_leaves_eq, bind_ok, htop0_ok, bind_ok, hme, bind_ok, hbr, bind_ok]
  dsimp only
  rw [subtree_leaves_eq, bind_ok, hdiv_sub, bind_ok, fibre_count_eq, bind_ok, hdiv_blk, bind_ok,
      hdom0_ok, bind_ok, hbr, bind_ok]
  dsimp only
  rw [c2_leaf_bytes_eq, rok_bind, rlift_bind, hlb0_ok, rok_bind, hmxz, rok_bind,
      hv0_ok, rok_bind, rok_bind, rok_bind, rok_bind, rok_bind,
      hblk0_ok, rok_bind, hsub0_ok, rok_bind, htop_loop, rok_bind, htree_ok, rok_bind]

/-- Refinement of `subtree_c2_leaves` (`fast_sha = true`): returns the exact 256 leaves of C2
subtree `sid < 8192`, matching `c2LeafDigest O salt_seed col10 (256 * sid + u)`. -/
theorem subtree_c2_leaves_refines {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hF : FastOracle O)
    (htr : TryReserveExactSpec) (hrev : U32ReverseBitsExactSpec) (hrev8 : U8ReverseBitsExactSpec)
    (shared256 : f5w24_prover.SharedLoPoints) (hsh : SharedLoPointsInv 256 shared256)
    (h1_coeffs h2_coeffs : Array Quintic 1024#usize)
    (hh1 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(h1_coeffs.val[j.val]'(by rw [h1_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (hh2 : ∀ (j : Fin 1024) (k : Fin 5),
      CanonM31 ((h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).val[k.val]'(by
        rw [(h2_coeffs.val[j.val]'(by rw [h2_coeffs.property]; exact j.isLt)).property]; exact k.isLt)))
    (salt_seed : Block) (sid : U32) (hsid : sid.val < 8192) :
    ∃ leaves_vec : alloc.vec.Vec Block,
      f5w24_prover.subtree_c2_leaves inst hash true shared256 h1_coeffs h2_coeffs salt_seed sid =
        Result.ok (core.result.Result.Ok leaves_vec) ∧
      ∃ hlen : leaves_vec.val.length = 256,
      ∀ (u : ℕ) (hu : u < 256),
        leaves_vec.val[u]'(by omega) =
          c2LeafDigest O salt_seed (c2Col10 h1_coeffs h2_coeffs) (256 * sid.val + u) := by
  let col10 := c2Col10 h1_coeffs h2_coeffs
  obtain ⟨packed, hpack_ok, hpack_inv⟩ := pack_c2_from_fn_refines
    (f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 inst)
    (h1_coeffs, h2_coeffs) h1_coeffs h2_coeffs (fun g hg => by
      have hsp4 := core.array.from_fn.spec (T := Array M31x4 256#usize)
        (F := f5w24_prover.subtree_c2_leaves.closure.closure H)
        4#usize (f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
        (h1_coeffs, h2_coeffs, g) (fun _ st => st = (h1_coeffs, h2_coeffs, g))
        (fun s a256 => ∀ hs : s < 4, ∀ j : Fin 256,
          let v := a256.val[j.val]'(by rw [a256.property]; exact j.isLt)
          CanonM31x4 v ∧ ∀ l : Fin 4,
            absM31x4 v l = if hlt : 4 * g.val + l.val < 10 then
              col10 ⟨4 * g.val + l.val, hlt⟩ ⟨4 * j.val + s, by omega⟩ else 0)
        rfl (fun s st hs hst => by
          subst hst
          obtain ⟨a256, ha256, hi256⟩ := pack_c2_channel_coeffs_refines h1_coeffs h2_coeffs hh1 hh2 g s hg hs
          have hcall : (f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst).call_mut
              (h1_coeffs, h2_coeffs, g) s = Result.ok (a256, (h1_coeffs, h2_coeffs, g)) := by
            unfold f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
              f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
            change (do
              let a2 ← f5w24_prover.pack_c2_channel_coeffs h1_coeffs h2_coeffs g s
              Result.ok (a2, ((h1_coeffs, h2_coeffs, g) : f5w24_prover.subtree_c2_leaves.closure.closure H))) = _
            rw [ha256]; exact bind_ok a256 _
          rw [hcall]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨fun _ => hi256, rfl⟩)
      obtain ⟨a4, ha4_ok, ha4_i⟩ := spec_elim hsp4
      refine ⟨a4, ?_, fun s j => ha4_i s.val (by rw [a4.property]; exact s.isLt) s.isLt j⟩
      unfold f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
        f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
      change (do
        let a2 ← core.array.from_fn 4#usize
          (f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 inst)
          ((h1_coeffs, h2_coeffs, g) : f5w24_prover.subtree_c2_leaves.closure.closure H)
        Result.ok (a2, ((h1_coeffs, h2_coeffs) : f5w24_prover.subtree_c2_leaves.closure H))) = _
      rw [ha4_ok]; exact bind_ok a4 _)
  let start := Usize.wrapping_shl (UScalar.cast .Usize sid) (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS)
  have hsid_u : (UScalar.cast .Usize sid).val = sid.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt_pow_w _ (by omega))
  have hsb8 : (UScalar.cast .U32 f5w24_prover.SUBTREE_BITS).val = 8 := by
    unfold f5w24_prover.SUBTREE_BITS
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
  have hstart : start.val = 256 * sid.val := by
    rw [usize_shl_val _ _ (by omega) (by rw [hsid_u, hsb8]; omega), hsid_u, hsb8]; ring
  obtain ⟨dom0, hdom0_ok, hdom0_sh⟩ := block_domain_new_refines htr 256#usize (Or.inl rfl)
  obtain ⟨lb0, hlb0_ok, hlb0_v⟩ := vec_from_elem_u8_ok 0#u8 (Usize.wrapping_mul 256#usize 160#usize)
  have hlb0_l : lb0.val.length = 256 * 160 := by
    rw [hlb0_v, List.length_replicate, Usize.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ (by decide))
  obtain ⟨mxz, hmxz, _⟩ := m31x4_zero_refines
  obtain ⟨v0, hv0_ok, hv0_v⟩ := vec_from_elem_m31x4_ok mxz 256#usize
  obtain ⟨blk0, hblk0_ok, hblk0_v⟩ := vec_from_elem_block_ok zeroBlock 256#usize
  have hv0_l : v0.val.length = 256 := by rw [hv0_v, List.length_replicate]; rfl
  have hblk0_l : blk0.val.length = 256 := by rw [hblk0_v, List.length_replicate]; rfl
  obtain ⟨s_lb, _, hdm_lb, hslb_v, _⟩ := vec_deref_mut_ok lb0
  obtain ⟨s_scr, _, hdm_scr, hsscr_v, _⟩ := vec_deref_mut_ok v0
  obtain ⟨s_bl, back_bl, hdm_bl, hsbl_v, hbbl⟩ := vec_deref_mut_ok blk0
  let ch0 := Array.make 4#usize [v0, v0, v0, v0]
  have hch0_l : ∀ (s : ℕ) (hs : s < 4), (ch0.val[s]'(by rw [ch0.property]; exact hs)).val.length = 256 := by
    intro s hs; interval_cases s <;> exact hv0_l
  obtain ⟨_, _, _, _, s_bl1, henc, _, _, _, _, hsbl1_l, hsbl1_i⟩ :=
    encode_c2_block_into_refines inst hash O hF hrev hrev8 256 (Or.inl rfl)
      shared256 hsh dom0 hdom0_sh start ⟨sid.val, hstart⟩ (by omega) col10 packed hpack_inv salt_seed
      s_lb (by rw [hslb_v]; exact hlb0_l) ch0 hch0_l s_scr (by rw [hsscr_v]; exact hv0_l)
      s_bl (by rw [hsbl_v]; exact hblk0_l)
  let out := back_bl s_bl1
  refine ⟨out, ?_, by rw [hbbl]; exact hsbl1_l, fun u hu => by
    simp only [out, hbbl]; rw [hsbl1_i u hu, hstart]⟩
  have hbr : ∀ {T : Type} (x : T),
      core.result.Result.Insts.CoreOpsTry.branch (E := verifier.Error) (core.result.Result.Ok x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x) := fun _ => rfl
  unfold f5w24_prover.subtree_c2_leaves
  rw [subtree_leaves_eq, bind_ok, bind_lift, bind_lift, bind_lift, hpack_ok, bind_ok,
      hdom0_ok, bind_ok, hbr, bind_ok]
  dsimp only
  rw [c2_leaf_bytes_eq, rok_bind, rlift_bind, hlb0_ok, rok_bind, hmxz, rok_bind,
      hv0_ok, rok_bind, rok_bind, rok_bind, rok_bind, rok_bind,
      hblk0_ok, rok_bind, hdm_lb, lift_prod_bind, hdm_scr, lift_prod_bind, hdm_bl, lift_prod_bind,
      henc, prod5_bind_ok]

#print axioms shared_lo_points_new_refines
#print axioms reduce_subtree_root_fast_fullLayer
#print axioms commit_c1_f5_refines
#print axioms subtree_c1_leaves_refines
#print axioms commit_c2_f5_refines
#print axioms subtree_c2_leaves_refines

end
end V2.ProverRefine4
