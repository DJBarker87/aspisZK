import AspisTraceLinkMergeCols
import AspisTraceLinkBlock
import AspisTraceLinkNode
import AspisTraceLinkSponge
import AspisTraceLinkPathBlock
import AspisTraceLinkValueBlock

/-! Emitted `pair_forest_copy_builder.node_kind`, `zero_kind`, `rust_writer_chain`,
`in_rec`, `out_rec`, `inv_r`, `parts_loop`, and `parts` specifications for the
pinned `ProverAspis` extraction. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_statement.pool_v1.pair_forest_copy_builder
open ProverAspis.aspis_r0_writer_copies

def isNodeBlock (h : Nat) : Bool :=
  decide ((4 ≤ h ∧ h ≤ 24) ∨ (33 ≤ h ∧ h ≤ 56))

def isZeroBlock (transfer : Bool) (h : Nat) : Bool :=
  if transfer then false else decide (27 ≤ h ∧ h ≤ 29)

theorem node_kind_spec (h : Usize) :
    node_kind h = ok (isNodeBlock h.val) := by
  unfold node_kind isNodeBlock
  by_cases h1 : 4#usize ≤ h <;> by_cases h2 : h ≤ 24#usize <;>
    by_cases h3 : 33#usize ≤ h <;> by_cases h4 : h ≤ 56#usize <;>
    simp [h1, h2, h3, h4,
      show 4 ≤ h.val ↔ 4#usize ≤ h from Iff.rfl,
      show h.val ≤ 24 ↔ h ≤ 24#usize from Iff.rfl,
      show 33 ≤ h.val ↔ 33#usize ≤ h from Iff.rfl,
      show h.val ≤ 56 ↔ h ≤ 56#usize from Iff.rfl]

theorem zero_kind_spec (p : RP) (h : Usize) :
    zero_kind p h = ok (isZeroBlock p.transfer h.val) := by
  unfold zero_kind isZeroBlock
  cases ht : p.transfer <;> by_cases h1 : 27#usize ≤ h <;> by_cases h2 : h ≤ 29#usize <;>
    simp [ht, h1, h2,
      show 27 ≤ h.val ↔ 27#usize ≤ h from Iff.rfl,
      show h.val ≤ 29 ↔ h ≤ 29#usize from Iff.rfl]

theorem rust_writer_chain_node_spec
    (w : RW) (p : RP) (h : Usize) (hn : isNodeBlock h.val = true)
    (l r : Array U32 8#usize) (hch : children w p h = ok (l, r))
    (pre ab : Array U32 16#usize)
    (hpre : ProverAspis.aspis_r0_block_writer_copies.node_pre r = ok pre)
    (hab : ProverAspis.aspis_r0_block_writer_copies.node_absorb l = ok ab)
    (rounds : Array (Array U32 16#usize) 11#usize)
    (hperm : perm pre ab = ok rounds) :
    ∃ blk, rust_writer_chain w p h = ok blk ∧
      ∀ k, blk.val[k]! = BlockVal pre ab rounds k := by
  obtain ⟨blk, hblk, hspec⟩ := block_spec pre ab rounds
  refine ⟨blk, ?_, hspec⟩
  unfold rust_writer_chain
  rw [node_kind_spec h, hn]
  simp [hch, hpre, hab, hperm, hblk]

theorem rust_writer_chain_zero_spec
    (w : RW) (p : RP) (h : Usize)
    (hn : isNodeBlock h.val = false) (hz : isZeroBlock p.transfer h.val = true)
    (rounds : Array (Array U32 16#usize) 11#usize)
    (hperm : perm (Array.repeat 16#usize 0#u32) (Array.repeat 16#usize 0#u32) = ok rounds) :
    ∃ blk, rust_writer_chain w p h = ok blk ∧
      ∀ k, blk.val[k]! = BlockVal (Array.repeat 16#usize 0#u32) (Array.repeat 16#usize 0#u32) rounds k := by
  unfold rust_writer_chain
  rw [node_kind_spec h, hn]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [zero_kind_spec p h, hz]; simp only [bind_ok, ↓reduceIte]
  rw [hperm]; simp only [bind_ok]
  exact block_spec (Array.repeat 16#usize 0#u32) (Array.repeat 16#usize 0#u32) rounds

theorem rust_writer_chain_sponge_spec
    (w : RW) (p : RP) (h : Usize)
    (hn : isNodeBlock h.val = false) (hz : isZeroBlock p.transfer h.val = false)
    (pre : Array U32 16#usize) (hpre : sponge_pre w p h = ok pre)
    (chunk : Array U32 8#usize) (hch : schunk w p h = ok chunk)
    (len : Usize) (hlen : sclen h = ok len)
    (ab : Array U32 16#usize)
    (hab : ProverAspis.aspis_r0_block_writer_copies.sponge_absorb chunk len = ok ab)
    (rounds : Array (Array U32 16#usize) 11#usize)
    (hperm : perm pre ab = ok rounds) :
    ∃ blk, rust_writer_chain w p h = ok blk ∧
      ∀ k, blk.val[k]! = BlockVal pre ab rounds k := by
  unfold rust_writer_chain
  rw [node_kind_spec h, hn]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [zero_kind_spec p h, hz]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [hpre]; simp only [bind_ok]
  rw [hch]; simp only [bind_ok]
  rw [hlen]; simp only [bind_ok]
  rw [hab]; simp only [bind_ok]
  rw [hperm]; simp only [bind_ok]
  exact block_spec pre ab rounds

theorem in_rec_spec (w : RW) :
    in_rec w = ok {
      occupied := w.pair_occupied,
      inverse := w.pair_inverse,
      commitment := w.pair_second,
      selected := w.bits.val[0]!,
      has_selected := true
    } := by
  unfold in_rec
  rw [index_ok w.bits 0#usize (by simp)]
  simp

theorem out_rec_withdrawal_spec (w : RW) (p : RP) (ht : p.transfer = false) :
    out_rec w p = ok {
      occupied := 0#u32,
      inverse := 0#u32,
      commitment := ZERO8,
      selected := 0#u32,
      has_selected := false
    } := by
  unfold out_rec
  simp [ht]

theorem out_rec_transfer_spec (w : RW) (p : RP) (ht : p.transfer = true)
    (c : Array U32 8#usize) (hc : change_dr w p = ok c)
    (inv : U32) (hinv : inv_r (c.val[7]!) = ok inv) :
    out_rec w p = ok {
      occupied := 1#u32,
      inverse := inv,
      commitment := c,
      selected := 0#u32,
      has_selected := false
    } := by
  unfold out_rec
  rw [if_pos ht, hc]; simp only [bind_ok]
  have h7 : Array.index_usize c 7#usize = ok (c.val[7]!) := by
    simpa using index_ok c 7#usize (by simp)
  rw [h7]; simp only [bind_ok, hinv]

private theorem field_p_val : ProverAspis.aspis_core.field.P.val = 2147483647 := by
  rw [ProverAspis.aspis_core.field.P]; simp

private theorem inv_r_loop_spec :
    ∀ (k : Nat) (b e acc : U64),
      e.val < 2 ^ k → b.val < 2147483647 → acc.val < 2147483647 →
      ∃ out : U64, inv_r_loop b e acc = ok out ∧
        out.val = (acc.val * b.val ^ e.val) % 2147483647
  | 0, b, e, acc, he, hb, hacc => by
      have he0 : e.val = 0 := by omega
      refine ⟨acc, ?_, ?_⟩
      · rw [inv_r_loop, loop]
        have hgt : ¬ e > 0#u64 := by
          intro h; have : 0#u64 < e := h; rw [UScalar.lt_equiv] at this; simp [he0] at this
        simp [inv_r_loop.body, hgt]
      · simp [he0, Nat.mod_eq_of_lt hacc]
  | k + 1, b, e, acc, he, hb, hacc => by
      by_cases he0 : e.val = 0
      · refine ⟨acc, ?_, ?_⟩
        · rw [inv_r_loop, loop]
          have hgt : ¬ e > 0#u64 := by
            intro h; have : 0#u64 < e := h; rw [UScalar.lt_equiv] at this; simp [he0] at this
          simp [inv_r_loop.body, hgt]
        · simp [he0, Nat.mod_eq_of_lt hacc]
      · have hgt : e > 0#u64 := by
          change 0#u64 < e; rw [UScalar.lt_equiv]; simp; omega
        have hp64 : (UScalar.cast .U64 ProverAspis.aspis_core.field.P).val = 2147483647 := by
          simp [UScalar.cast_val_eq, field_p_val]
        have hp_nz : (UScalar.cast .U64 ProverAspis.aspis_core.field.P).val ≠ 0 := by
          rw [hp64]; omega
        have hbit : (e &&& 1#u64).val = e.val % 2 := by
          simp [UScalar.val_and, Nat.and_one_is_mod]
        have hacc1 : ∃ acc1 : U64,
            (if (e &&& 1#u64) = 1#u64 then do
              let i1 ← lift (U64.wrapping_mul acc b)
              let i2 ← lift (UScalar.cast .U64 ProverAspis.aspis_core.field.P)
              i1 % i2
            else ok acc) = ok acc1 ∧
            acc1.val = (if e.val % 2 = 1 then (acc.val * b.val) % 2147483647 else acc.val) ∧
            acc1.val < 2147483647 := by
          by_cases hodd : e.val % 2 = 1
          · have heq1 : (e &&& 1#u64) = 1#u64 := UScalar.eq_of_val_eq (by simp [hbit, hodd])
            rw [if_pos heq1]; simp only [lift, bind_ok]
            obtain ⟨m, hm, hmv⟩ := result_of_spec _ _
              (UScalar.rem_spec (U64.wrapping_mul acc b) (y := UScalar.cast .U64 ProverAspis.aspis_core.field.P) hp_nz)
            have hmul : (U64.wrapping_mul acc b).val = acc.val * b.val := by
              have hlt64 : acc.val * b.val < 18446744073709551616 := by nlinarith
              change (acc.bv * b.bv).toNat = acc.val * b.val
              simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt64]
            have hmv' : m.val = (acc.val * b.val) % 2147483647 := by rw [hmv, hmul, hp64]
            exact ⟨m, hm, by simp [hodd, hmv'], by rw [hmv']; exact Nat.mod_lt _ (by omega)⟩
          · have hne1 : (e &&& 1#u64) ≠ 1#u64 := by
              intro h; have := congrArg UScalar.val h; rw [hbit] at this; simp at this; omega
            rw [if_neg hne1]
            exact ⟨acc, rfl, by simp [hodd], hacc⟩
        obtain ⟨acc1, hacc1_eq, hacc1_val, hacc1_lt⟩ := hacc1
        obtain ⟨b1, hb1_eq, hb1_mv⟩ := result_of_spec _ _
          (UScalar.rem_spec (U64.wrapping_mul b b) (y := UScalar.cast .U64 ProverAspis.aspis_core.field.P) hp_nz)
        have hbmul : (U64.wrapping_mul b b).val = b.val * b.val := by
          have hlt64 : b.val * b.val < 18446744073709551616 := by nlinarith
          change (b.bv * b.bv).toNat = b.val * b.val
          simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt64]
        have hb1_val : b1.val = (b.val * b.val) % 2147483647 := by rw [hb1_mv, hbmul, hp64]
        have hb1_lt : b1.val < 2147483647 := by rw [hb1_val]; exact Nat.mod_lt _ (by omega)
        set e1 : U64 := U64.wrapping_shr e 1#u32
        have he1_val : e1.val = e.val / 2 := by
          change (e.bv >>> ((1#u32).val % 64)).toNat = e.val / 2
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have he1_lt : e1.val < 2 ^ k := by
          rw [he1_val]; have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        obtain ⟨out, hout, hout_val⟩ := inv_r_loop_spec k b1 e1 acc1 he1_lt hb1_lt hacc1_lt
        refine ⟨out, ?_, ?_⟩
        · rw [inv_r_loop, loop]
          have hbody : inv_r_loop.body b e acc = ok (ControlFlow.cont (b1, e1, acc1)) := by
            unfold inv_r_loop.body
            rw [if_pos hgt]
            simp only [lift, bind_ok] at hacc1_eq ⊢
            rw [hacc1_eq]; simp only [bind_ok]
            rw [hb1_eq]; simp only [bind_ok]
            rfl
          simp only [hbody, bind_ok]
          exact hout
        · rw [hout_val, hacc1_val, hb1_val, he1_val]
          have hpow : (b.val * b.val % 2147483647) ^ (e.val / 2) % 2147483647 =
              (b.val * b.val) ^ (e.val / 2) % 2147483647 :=
            (Nat.pow_mod (b.val * b.val) (e.val / 2) 2147483647).symm
          by_cases hodd : e.val % 2 = 1
          · rw [if_pos hodd]
            have he_split : e.val = 2 * (e.val / 2) + 1 := by omega
            calc ((acc.val * b.val) % 2147483647 * (b.val * b.val % 2147483647) ^ (e.val / 2)) % 2147483647
                = ((acc.val * b.val) % 2147483647 * ((b.val * b.val % 2147483647) ^ (e.val / 2) % 2147483647)) % 2147483647 := by
                    rw [Nat.mul_mod, Nat.mod_mod]
              _ = ((acc.val * b.val) % 2147483647 * ((b.val * b.val) ^ (e.val / 2) % 2147483647)) % 2147483647 := by
                    rw [hpow]
              _ = (acc.val * b.val * (b.val * b.val) ^ (e.val / 2)) % 2147483647 := by
                    rw [← Nat.mul_mod]
              _ = (acc.val * b.val ^ e.val) % 2147483647 := by
                    congr 1
                    conv_rhs => rw [he_split, pow_succ, pow_mul, sq]
                    ac_rfl
          · rw [if_neg hodd]
            have he_split : e.val = 2 * (e.val / 2) := by omega
            calc (acc.val * (b.val * b.val % 2147483647) ^ (e.val / 2)) % 2147483647
                = (acc.val % 2147483647 * ((b.val * b.val % 2147483647) ^ (e.val / 2) % 2147483647)) % 2147483647 := by
                    rw [Nat.mul_mod]
              _ = (acc.val % 2147483647 * ((b.val * b.val) ^ (e.val / 2) % 2147483647)) % 2147483647 := by
                    rw [hpow]
              _ = (acc.val * (b.val * b.val) ^ (e.val / 2)) % 2147483647 := by
                    rw [← Nat.mul_mod]
              _ = (acc.val * b.val ^ e.val) % 2147483647 := by
                    congr 1; conv_rhs => rw [he_split]; rw [pow_mul, sq]

theorem inv_r_spec (x : U32) :
    ∃ out : U32, inv_r x = ok out ∧ out.val = (x.val ^ 2147483645) % 2147483647 := by
  unfold inv_r
  simp only [lift, bind_ok]
  have hp64 : (UScalar.cast .U64 ProverAspis.aspis_core.field.P).val = 2147483647 := by
    simp [UScalar.cast_val_eq, field_p_val]
  have hp_nz : (UScalar.cast .U64 ProverAspis.aspis_core.field.P).val ≠ 0 := by
    rw [hp64]; omega
  obtain ⟨b, hb, hbv⟩ := result_of_spec _ _
    (UScalar.rem_spec (UScalar.cast .U64 x) (y := UScalar.cast .U64 ProverAspis.aspis_core.field.P) hp_nz)
  have hx64 : x.val < 18446744073709551616 := by
    have := x.hBounds; simp [UScalar.size] at this; omega
  have hbv' : b.val = x.val % 2147483647 := by
    rw [hbv, hp64]; simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hx64]
  have hb_lt : b.val < 2147483647 := by rw [hbv']; exact Nat.mod_lt _ (by omega)
  have he_val : (UScalar.cast .U64 (U32.wrapping_sub ProverAspis.aspis_core.field.P 2#u32)).val = 2147483645 := by
    rw [UScalar.cast_val_eq]
    have hsub : (U32.wrapping_sub ProverAspis.aspis_core.field.P 2#u32).val = 2147483645 := by
      rw [ProverAspis.aspis_core.field.P]; decide
    rw [hsub]; simp
  obtain ⟨acc, hacc, hacc_val⟩ := inv_r_loop_spec 31 b
    (UScalar.cast .U64 (U32.wrapping_sub ProverAspis.aspis_core.field.P 2#u32)) 1#u64
    (by rw [he_val]; norm_num) hb_lt (by simp)
  rw [hb]; simp only [bind_ok]
  rw [hacc]; simp only [bind_ok]
  refine ⟨UScalar.cast .U32 acc, rfl, ?_⟩
  have hacc_lt : acc.val < 2147483647 := by rw [hacc_val]; exact Nat.mod_lt _ (by omega)
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega), hacc_val, hbv', he_val]
  simp only [UScalar.ofNatCore_val_eq, one_mul]
  exact (Nat.pow_mod x.val 2147483645 2147483647).symm

theorem parts_loop_spec (w : RW) (p : RP) (f : Nat → Array U32 256#usize)
    (hchain : ∀ h : Usize, h.val < 57 → rust_writer_chain w p h = ok (f h.val)) :
    ∀ (n : Nat) (h : Usize) (blocks : alloc.vec.Vec (Array U32 256#usize)),
      h.val + n = 57 → blocks.val.length = h.val →
      (∀ k < h.val, blocks.val[k]! = f k) →
      ∃ blocks', parts_loop w p blocks h = ok blocks' ∧
        blocks'.val.length = 57 ∧
        ∀ k < 57, blocks'.val[k]! = f k
  | 0, h, blocks, hh, hlen, hblk => by
      have hh' : h.val = 57 := by omega
      refine ⟨blocks, ?_, by omega, fun k hk => hblk k (by omega)⟩
      rw [parts_loop, loop]
      have hlt : ¬ h < 57#usize := by rw [UScalar.lt_equiv]; simp [hh']
      have hb : parts_loop.body w p blocks h = ok (ControlFlow.done blocks) := by
        unfold parts_loop.body; rw [if_neg hlt]
      simp only [hb, bind_ok]
  | n + 1, h, blocks, hh, hlen, hblk => by
      have hh_lt : h.val < 57 := by omega
      have hmax : blocks.val.length < Usize.max := by
        have h1 := (57#usize).hBounds
        have h2 : (57#usize).val = 57 := by simp
        simp only [Usize.max, UScalar.max, UScalar.cMax] at *
        have h3 := System.Platform.numBits_eq
        rcases h3 with h3 | h3 <;> simp [Usize.numBits, h3] at * <;> omega
      obtain ⟨blocks1, hpush, hblocks1⟩ := result_of_spec _ _ (alloc.vec.Vec.push_spec blocks (f h.val) hmax)
      have hadd : (Usize.wrapping_add h 1#usize).val = h.val + 1 := by
        rw [uadd h 1#usize (by simp; omega)]; simp
      obtain ⟨blocks', hloop', hlen', hspec'⟩ := parts_loop_spec w p f hchain n
        (Usize.wrapping_add h 1#usize) blocks1
        (by omega) (by rw [hblocks1]; simp [hlen, hadd])
        (by
          intro k hk
          rw [hadd] at hk
          rw [hblocks1]
          have hlt_app : k < (blocks.val ++ [f h.val]).length := by simp [hlen]; omega
          rw [getElem!_pos (blocks.val ++ [f h.val]) k hlt_app]
          by_cases hkh : k < h.val
          · rw [List.getElem_append_left (by omega)]
            have hbk := hblk k hkh
            rwa [getElem!_pos blocks.val k (by omega)] at hbk
          · have hkeq : k = h.val := by omega
            subst hkeq
            rw [List.getElem_append_right (by omega)]
            simp [hlen])
      refine ⟨blocks', ?_, hlen', hspec'⟩
      rw [parts_loop, loop]
      have hb : parts_loop.body w p blocks h = ok (ControlFlow.cont (blocks1, Usize.wrapping_add h 1#usize)) := by
        unfold parts_loop.body
        have hlt : h < 57#usize := by rw [UScalar.lt_equiv]; simp [hh_lt]
        rw [if_pos hlt, hchain h hh_lt]; simp only [bind_ok]
        rw [hpush]; simp only [bind_ok, lift]
      simp only [hb, bind_ok]
      exact hloop'

theorem parts_spec (w : RW) (p : RP) (f : Nat → Array U32 256#usize)
    (hchain : ∀ h : Usize, h.val < 57 → rust_writer_chain w p h = ok (f h.val))
    (cur l r : Array (Array U32 8#usize) 24#usize)
    (hpa : path_arrays w p = ok (cur, l, r))
    (or1 : OccRecord) (hor1 : out_rec w p = ok or1) :
    ∃ pt : Parts, ∃ psub : U32,
      parts w p = ok pt ∧
      pt.blocks.val.length = 57 ∧
      (∀ h < 57, pt.blocks.val[h]! = f h) ∧
      (∀ k, pt.path.val[k]! = if InWin k then
        PV (w.bits.val[lvl k]!) (cur.val[lvl k]!) (l.val[lvl k]!) (r.val[lvl k]!) (lvl k) 0#u32 k
        else 0#u32) ∧
      m31_sub w.input_value w.output_value = ok psub ∧
      (∀ k, (pt.aux.val[k]!).val = auxBlockCell
        (Array.make 3#usize [w.input_value, w.output_value, w.change_value])
        { occupied := w.pair_occupied, inverse := w.pair_inverse,
          commitment := w.pair_second, selected := w.bits.val[0]!, has_selected := true }
        or1 psub k) := by
  unfold parts
  obtain ⟨blocks1, hbl, hbl_len, hbl_spec⟩ := parts_loop_spec w p f hchain 57 0#usize
    (alloc.vec.Vec.with_capacity (Array U32 256#usize) 57#usize)
    (by simp) (by simp [alloc.vec.Vec.with_capacity]) (by intro k hk; simp at hk)
  obtain ⟨pathb, hpath, hpath_spec⟩ := path_block_spec w.bits cur l r
  let inr : OccRecord := {
    occupied := w.pair_occupied, inverse := w.pair_inverse,
    commitment := w.pair_second, selected := w.bits.val[0]!, has_selected := true
  }
  let vals : Array U32 3#usize := Array.make 3#usize [w.input_value, w.output_value, w.change_value]
  obtain ⟨auxb, psub, haux, hpsub, haux_spec⟩ := aux_block_spec vals inr or1
  have hpsub' : m31_sub w.input_value w.output_value = ok psub := by
    simpa [vals] using hpsub
  refine ⟨{ blocks := blocks1, path := pathb, aux := auxb }, psub, ?_, hbl_len, hbl_spec, hpath_spec, hpsub', haux_spec⟩
  dsimp only
  rw [hbl]; simp only [bind_ok]
  rw [hpa]; simp only [bind_ok]
  change (do
    let a ← write_path_block w.bits cur l r
    let or ← in_rec w
    let or1 ← out_rec w p
    let aux ← write_aux_block vals or or1
    ok ({ blocks := blocks1, path := a, aux } : Parts)) =
    ok ({ blocks := blocks1, path := pathb, aux := auxb } : Parts)
  rw [hpath]; simp only [bind_ok]
  rw [in_rec_spec w]; simp only [bind_ok]
  rw [hor1]; simp only [bind_ok]
  rw [haux]; simp only [bind_ok]

#print axioms node_kind_spec
#print axioms zero_kind_spec
#print axioms rust_writer_chain_node_spec
#print axioms rust_writer_chain_zero_spec
#print axioms rust_writer_chain_sponge_spec
#print axioms in_rec_spec
#print axioms out_rec_withdrawal_spec
#print axioms out_rec_transfer_spec
#print axioms inv_r_spec
#print axioms parts_spec
end AspisRefine.TraceLink
