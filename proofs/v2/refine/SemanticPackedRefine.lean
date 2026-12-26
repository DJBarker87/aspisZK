import SelectorsRefine

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_copy
open aspis_statement.pool_v1.f5w24_terminal aspis_statement.pool_v1.f5w24_poseidon
set_option maxRecDepth 4096

/-! ### 1. Packed-lane invariant and helper primitives -/

def PackedOK (packed : Array Quintic 24#usize) (f : ℕ → F) : Prop :=
  ∀ g : Fin 24, ∃ q, packed.val[g.val]? = some q ∧ CanonF q ∧ absF q = Payment.pack f g.val

theorem packed_zero : PackedOK (Array.repeat 24#usize Quintic.ZERO) (fun _ => 0) := by
  intro g
  refine ⟨Quintic.ZERO, ?_, canon_quintic_zero, ?_⟩
  · change (List.replicate (24#usize).val Quintic.ZERO)[g.val]? = some Quintic.ZERO
    simp only [UScalar.ofNatCore_val_eq, List.getElem?_replicate, ite_eq_left g.isLt]
  · simp [absF_zero, Payment.pack]

theorem pack_add (f₁ f₂ : ℕ → F) (g : ℕ) :
    Payment.pack (fun i => f₁ i + f₂ i) g = Payment.pack f₁ g + Payment.pack f₂ g := by
  unfold Payment.pack
  simp only [mul_add, Finset.sum_add_distrib]

theorem pack_smul (c : F) (f : ℕ → F) (g : ℕ) :
    Payment.pack (fun i => c * f i) g = c * Payment.pack f g := by
  unfold Payment.pack
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pack_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → F) (g : ℕ) :
    Payment.pack (fun i => ∑ r ∈ s, f r i) g = ∑ r ∈ s, Payment.pack (f r) g := by
  unfold Payment.pack
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem pack_congr {f₁ f₂ : ℕ → F} {g : ℕ}
    (h : ∀ s < 4, f₁ (4 * g + s) = f₂ (4 * g + s)) :
    Payment.pack f₁ g = Payment.pack f₂ g := by
  unfold Payment.pack
  apply Finset.sum_congr rfl
  intro s _
  rw [h s.val s.isLt]

theorem pack_four_val (q0 q1 q2 q3 : Quintic)
    (c0 : CanonF q0) (c1 : CanonF q1) (c2 : CanonF q2) (c3 : CanonF q3) :
    ∃ z, pack_base4 (Array.to_slice (Array.make 4#usize [q0, q1, q2, q3])) = Result.ok z ∧
      CanonF z ∧
      absF z = absF q0 + (AdjoinRoot.root V2.Sound.quintic) * absF q1 +
        (AdjoinRoot.root V2.Sound.quintic) ^ 2 * absF q2 +
        (AdjoinRoot.root V2.Sound.quintic) ^ 3 * absF q3 := by
  apply pack_base4_refines _ q0 q1 q2 q3 _ _ _ _ c0 c1 c2 c3
  · simp [Slice.index_usize, Array.to_slice, Array.make]
  · simp [Slice.index_usize, Array.to_slice, Array.make]
  · simp [Slice.index_usize, Array.to_slice, Array.make]
  · simp [Slice.index_usize, Array.to_slice, Array.make]

theorem pack_single_lane (slot : Fin 4) (v : F) :
    (∑ s : Fin 4, (AdjoinRoot.root V2.Sound.quintic) ^ s.val * (if s.val = slot.val then v else 0)) =
      (AdjoinRoot.root V2.Sound.quintic) ^ slot.val * v := by
  rw [Finset.sum_eq_single slot]
  · simp
  · intro s _ hs; simp [show s.val ≠ slot.val from fun h => hs (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ slot) h

theorem pack_val_four (f : ℕ → F) (g : ℕ) :
    Payment.pack f g =
      f (4 * g) + (AdjoinRoot.root V2.Sound.quintic) * f (4 * g + 1) +
      (AdjoinRoot.root V2.Sound.quintic) ^ 2 * f (4 * g + 2) +
      (AdjoinRoot.root V2.Sound.quintic) ^ 3 * f (4 * g + 3) := by
  unfold Payment.pack
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    pow_zero, one_mul, pow_one, add_zero]

theorem usize_shr2_val (a : Usize) : (Usize.wrapping_shr a 2#u32).val = a.val / 4 := by
  have hbits : 2 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  change (a.bv >>> (2 % System.Platform.numBits)).toNat = a.val / 4
  rw [Nat.mod_eq_of_lt hbits, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem pack_base4_slice_ok (p : Array Quintic 4#usize) (v : ℕ → F)
    (hp : ∀ s < 4, ∃ q, p.val[s]? = some q ∧ CanonF q ∧ absF q = v s) :
    ∃ z, pack_base4 (Array.to_slice p) = Result.ok z ∧ CanonF z ∧
      absF z = v 0 + (AdjoinRoot.root V2.Sound.quintic) * v 1 +
        (AdjoinRoot.root V2.Sound.quintic) ^ 2 * v 2 +
        (AdjoinRoot.root V2.Sound.quintic) ^ 3 * v 3 := by
  obtain ⟨q0, h0, c0, v0⟩ := hp 0 (by decide)
  obtain ⟨q1, h1, c1, v1⟩ := hp 1 (by decide)
  obtain ⟨q2, h2, c2, v2⟩ := hp 2 (by decide)
  obtain ⟨q3, h3, c3, v3⟩ := hp 3 (by decide)
  obtain ⟨z, ez, cz, vz⟩ := pack_base4_refines (Array.to_slice p) q0 q1 q2 q3
    (slice_index_of_getElem? (Array.to_slice p) 0#usize (by simpa [Array.to_slice] using h0))
    (slice_index_of_getElem? (Array.to_slice p) 1#usize (by simpa [Array.to_slice] using h1))
    (slice_index_of_getElem? (Array.to_slice p) 2#usize (by simpa [Array.to_slice] using h2))
    (slice_index_of_getElem? (Array.to_slice p) 3#usize (by simpa [Array.to_slice] using h3))
    c0 c1 c2 c3
  exact ⟨z, ez, cz, by rw [vz, v0, v1, v2, v3]⟩

private theorem add_preweighted_loop_refines (offset : Usize) (vals : Slice Quintic)
    (v : ℕ → F) (hlen : offset.val + vals.val.length ≤ 96)
    (hvals : ∀ j < vals.val.length, ∃ q, vals.val[j]? = some q ∧ CanonF q ∧ absF q = v j)
    (packed : Array Quintic 24#usize) (f : ℕ → F) (hpack : PackedOK packed f)
    (i : Usize) (hi : i.val ≤ vals.val.length) :
    ∃ out, add_preweighted_loop packed offset vals i = Result.ok out ∧
      PackedOK out (fun lane => f lane +
        if offset.val + i.val ≤ lane ∧ lane < offset.val + vals.val.length then
          v (lane - offset.val) else 0) := by
  have hS := usize_size_ge
  induction hd : vals.val.length - i.val generalizing packed f i with
  | zero =>
    have hnot : ¬ (i < Slice.len vals) := by change ¬ (i.val < vals.val.length); omega
    refine ⟨packed, ?_, ?_⟩
    · unfold add_preweighted_loop; rw [loop]; simp [add_preweighted_loop.body, hnot]
    · intro g
      obtain ⟨q, hq, cq, vq⟩ := hpack g
      refine ⟨q, hq, cq, ?_⟩
      rw [vq]; apply pack_congr; intro s _
      simp [show ¬ (offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length) by omega]
  | succ rem ih =>
    have hilt : i.val < vals.val.length := by omega
    have hcond : i < Slice.len vals := hilt
    have hlane : (Usize.wrapping_add offset i).val = offset.val + i.val := by
      rw [usize_add_val_lt (by omega)]
    have hgrp : (Usize.wrapping_shr (Usize.wrapping_add offset i) 2#u32).val = (offset.val + i.val) / 4 := by
      rw [usize_shr2_val, hlane]
    have hslot : ((Usize.wrapping_add offset i) &&& 3#usize).val = (offset.val + i.val) % 4 := by
      rw [usize_and_3, hlane]
    have hgrp_lt : (offset.val + i.val) / 4 < 24 := by omega
    have hslot_lt : (offset.val + i.val) % 4 < 4 := by omega
    obtain ⟨qv, hqv, cqv, vqv⟩ := hvals i.val hilt
    have hr_v : Slice.index_usize vals i = Result.ok qv := slice_index_of_getElem? vals i hqv
    obtain ⟨p1, ep1, gp1_eq, gp1_ne⟩ :=
      array_update_ok (Array.repeat 4#usize Quintic.ZERO) ((Usize.wrapping_add offset i) &&& 3#usize)
        qv (by rw [hslot]; exact hslot_lt)
    obtain ⟨qold, hqold, cqold, vqold⟩ := hpack ⟨(offset.val + i.val) / 4, hgrp_lt⟩
    have hr_p : Array.index_usize packed (Usize.wrapping_shr (Usize.wrapping_add offset i) 2#u32) =
        Result.ok qold := array_index_of_getElem? packed _ (by rw [hgrp]; exact hqold)
    obtain ⟨qp, eqp, cqp, vqp⟩ := pack_base4_slice_ok p1
      (fun s => if s = (offset.val + i.val) % 4 then v i.val else 0) (by
        intro s hs
        by_cases hse : s = (offset.val + i.val) % 4
        · refine ⟨qv, ?_, cqv, ?_⟩
          · rw [hse, ← hslot]; exact gp1_eq
          · rw [ite_eq_left hse, vqv]
        · refine ⟨Quintic.ZERO, ?_, canon_quintic_zero, ?_⟩
          · rw [gp1_ne s (by rw [hslot]; exact hse)]
            change (List.replicate (4#usize).val Quintic.ZERO)[s]? = some Quintic.ZERO
            simp only [UScalar.ofNatCore_val_eq, List.getElem?_replicate, ite_eq_left hs]
          · rw [ite_eq_right hse, absF_zero])
    obtain ⟨qnew, eqnew, cqnew, vqnew⟩ := f_add qold qp cqold cqp
    obtain ⟨packed1, epack1, gpack1_eq, gpack1_ne⟩ :=
      array_update_ok packed (Usize.wrapping_shr (Usize.wrapping_add offset i) 2#u32) qnew
        (by rw [hgrp]; exact hgrp_lt)
    let f1 : ℕ → F := fun lane => f lane + if lane = offset.val + i.val then v i.val else 0
    have hpack1 : PackedOK packed1 f1 := by
      intro g
      by_cases hge : g.val = (offset.val + i.val) / 4
      · refine ⟨qnew, ?_, cqnew, ?_⟩
        · rw [hge, ← hgrp]; exact gpack1_eq
        · rw [vqnew, vqold, vqp, hge, pack_add]
          congr 1
          rw [pack_val_four]
          have hs0 : (4 * g.val = offset.val + i.val) ↔ (0 = (offset.val + i.val) % 4) := by omega
          have hs1 : (4 * g.val + 1 = offset.val + i.val) ↔ (1 = (offset.val + i.val) % 4) := by omega
          have hs2 : (4 * g.val + 2 = offset.val + i.val) ↔ (2 = (offset.val + i.val) % 4) := by omega
          have hs3 : (4 * g.val + 3 = offset.val + i.val) ↔ (3 = (offset.val + i.val) % 4) := by omega
          simp only [← hge, hs0, hs1, hs2, hs3]
      · obtain ⟨q, hq, cq, vq⟩ := hpack g
        refine ⟨q, ?_, cq, ?_⟩
        · rw [gpack1_ne g.val (by rw [hgrp]; exact hge)]; exact hq
        · rw [vq]; apply pack_congr; intro s hs
          simp [f1, show 4 * g.val + s ≠ offset.val + i.val by omega]
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨out, eout, hout⟩ := ih packed1 f1 hpack1 (Usize.wrapping_add i 1#usize) (by omega) (by omega)
    refine ⟨out, ?_, ?_⟩
    · have hbody : add_preweighted_loop.body offset vals packed i =
          Result.ok (ControlFlow.cont (packed1, Usize.wrapping_add i 1#usize)) := by
        simp only [add_preweighted_loop.body, hcond, ↓reduceIte, bind_lift, hr_v, ep1, hr_p,
          eqp, eqnew, epack1, bind_ok]
      unfold add_preweighted_loop; rw [loop]; simp only [hbody, bind_ok]; exact eout
    · intro g
      obtain ⟨q, hq, cq, vq⟩ := hout g
      refine ⟨q, hq, cq, ?_⟩
      rw [vq]; apply pack_congr; intro s _
      dsimp only [f1]; rw [hi1]
      by_cases heq : 4 * g.val + s = offset.val + i.val
      · have h1 : offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length := by omega
        have h2 : ¬ (offset.val + (i.val + 1) ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length) := by omega
        have hsub : 4 * g.val + s - offset.val = i.val := by omega
        rw [ite_eq_left heq, ite_eq_right h2, ite_eq_left h1, hsub, add_zero]
      · by_cases h1 : offset.val + (i.val + 1) ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length
        · have h2 : offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length := by omega
          rw [ite_eq_right heq, ite_eq_left h1, ite_eq_left h2, add_zero]
        · have h2 : ¬ (offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length) := by omega
          rw [ite_eq_right heq, ite_eq_right h1, ite_eq_right h2, add_zero]

theorem add_preweighted_refines (packed : Array Quintic 24#usize) (f : ℕ → F)
    (hpack : PackedOK packed f) (offset : Usize) (vals : Slice Quintic) (v : ℕ → F)
    (hlen : offset.val + vals.val.length ≤ 96)
    (hvals : ∀ j < vals.val.length, ∃ q, vals.val[j]? = some q ∧ CanonF q ∧ absF q = v j) :
    ∃ out, add_preweighted packed offset vals = Result.ok out ∧
      PackedOK out (fun lane => f lane +
        if offset.val ≤ lane ∧ lane < offset.val + vals.val.length then
          v (lane - offset.val) else 0) := by
  obtain ⟨out, eout, hout⟩ := add_preweighted_loop_refines offset vals v hlen hvals packed f hpack
    0#usize (Nat.zero_le _)
  refine ⟨out, eout, ?_⟩
  intro g
  obtain ⟨q, hq, cq, vq⟩ := hout g
  refine ⟨q, hq, cq, ?_⟩
  rw [vq]; apply pack_congr; intro s _
  simp only [UScalar.ofNatCore_val_eq, add_zero]

private theorem add_preweighted_shared_inner_refines (vals : Slice Quintic) (v : ℕ → F)
    (hvals : ∀ j < vals.val.length, ∃ q, vals.val[j]? = some q ∧ CanonF q ∧ absF q = v j)
    (i start_slot take : Usize) (hi_take : i.val + take.val ≤ vals.val.length)
    (hslot_take : start_slot.val + take.val ≤ 4)
    (p : Array Quintic 4#usize) (s : Usize) (hs : s.val ≤ take.val)
    (hpre : ∀ k < 4, ∃ q, p.val[k]? = some q ∧ CanonF q ∧
      absF q = if start_slot.val ≤ k ∧ k < start_slot.val + s.val then
        v (i.val + (k - start_slot.val)) else 0) :
    ∃ out, add_preweighted_shared_loop0_loop0 vals i start_slot take p s = Result.ok out ∧
      ∀ k < 4, ∃ q, out.val[k]? = some q ∧ CanonF q ∧
        absF q = if start_slot.val ≤ k ∧ k < start_slot.val + take.val then
          v (i.val + (k - start_slot.val)) else 0 := by
  have hS := usize_size_ge
  induction hd : take.val - s.val generalizing p s with
  | zero =>
    have hnot : ¬ (s < take) := by change ¬ (s.val < take.val); omega
    refine ⟨p, ?_, ?_⟩
    · unfold add_preweighted_shared_loop0_loop0; rw [loop]
      simp [add_preweighted_shared_loop0_loop0.body, hnot]
    · intro k hk
      have hst : s.val = take.val := by omega
      simpa [hst] using hpre k hk
  | succ rem ih =>
    have hslt : s.val < take.val := by omega
    have hcond : s < take := hslt
    have hi1 : (Usize.wrapping_add i s).val = i.val + s.val := by
      have hlen_lt : vals.val.length < UScalar.size .Usize := by
        have := UScalar.hSize (Slice.len vals); exact this
      rw [usize_add_val_lt (by omega)]
    have hslot1 : (Usize.wrapping_add start_slot s).val = start_slot.val + s.val := by
      rw [usize_add_val_lt (by omega)]
    obtain ⟨qv, hqv, cqv, vqv⟩ := hvals (i.val + s.val) (by omega)
    have hr : Slice.index_usize vals (Usize.wrapping_add i s) = Result.ok qv :=
      slice_index_of_getElem? vals _ (by rw [hi1]; exact hqv)
    obtain ⟨p1, ep1, gp1_eq, gp1_ne⟩ :=
      array_update_ok p (Usize.wrapping_add start_slot s) qv
        (by rw [hslot1]; simp only [UScalar.ofNatCore_val_eq]; omega)
    have hs1 : (Usize.wrapping_add s 1#usize).val = s.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hpre1 : ∀ k < 4, ∃ q, p1.val[k]? = some q ∧ CanonF q ∧
        absF q = if start_slot.val ≤ k ∧ k < start_slot.val + (Usize.wrapping_add s 1#usize).val then
          v (i.val + (k - start_slot.val)) else 0 := by
      intro k hk
      rw [hs1]
      by_cases hke : k = start_slot.val + s.val
      · refine ⟨qv, ?_, cqv, ?_⟩
        · rw [hke, ← hslot1]; exact gp1_eq
        · rw [ite_eq_left (by omega), vqv, show k - start_slot.val = s.val by omega]
      · rw [gp1_ne k (by rw [hslot1]; exact hke)]
        obtain ⟨q, hq, cq, vq⟩ := hpre k hk
        refine ⟨q, hq, cq, ?_⟩
        rw [vq]
        by_cases hc : start_slot.val ≤ k ∧ k < start_slot.val + s.val
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
    obtain ⟨out, eout, hout⟩ := ih p1 (Usize.wrapping_add s 1#usize) (by omega) hpre1 (by omega)
    refine ⟨out, ?_, hout⟩
    have hbody : add_preweighted_shared_loop0_loop0.body vals i start_slot take p s =
        Result.ok (ControlFlow.cont (p1, Usize.wrapping_add s 1#usize)) := by
      simp only [add_preweighted_shared_loop0_loop0.body, hcond, ↓reduceIte, bind_lift, hr, ep1, bind_ok]
    unfold add_preweighted_shared_loop0_loop0; rw [loop]; simp only [hbody, bind_ok]; exact eout

private theorem core_cmp_min_usize (a b : Usize) :
    core.cmp.min core.cmp.OrdUsize a b = Result.ok (if a.val ≤ b.val then a else b) := by
  simp only [core.cmp.min, core.cmp.OrdUsize, core.cmp.impls.OrdUsize.min, liftFun2]
  by_cases h : b < a
  · have hv : ¬ (a.val ≤ b.val) := by change b.val < a.val at h; omega
    simp [h, hv]
  · have hv : a.val ≤ b.val := by change ¬ (b.val < a.val) at h; omega
    simp [h, hv]

private theorem add_preweighted_shared_loop_refines (offset : Usize) (vals : Slice Quintic)
    (v : ℕ → F) (hlen : offset.val + vals.val.length ≤ 96)
    (hvals : ∀ j < vals.val.length, ∃ q, vals.val[j]? = some q ∧ CanonF q ∧ absF q = v j)
    (selQ : Quintic) (csel : CanonF selQ)
    (packed : Array Quintic 24#usize) (f : ℕ → F) (hpack : PackedOK packed f)
    (i : Usize) (hi : i.val ≤ vals.val.length) :
    ∃ out, add_preweighted_shared_loop0 packed offset vals selQ i = Result.ok out ∧
      PackedOK out (fun lane => f lane +
        if offset.val + i.val ≤ lane ∧ lane < offset.val + vals.val.length then
          absF selQ * v (lane - offset.val) else 0) := by
  have hS := usize_size_ge
  induction hd : vals.val.length - i.val using Nat.strong_induction_on generalizing packed f i with
  | _ rem ih =>
    by_cases hrem : rem = 0
    · have hnot : ¬ (i < Slice.len vals) := by change ¬ (i.val < vals.val.length); omega
      refine ⟨packed, ?_, ?_⟩
      · unfold add_preweighted_shared_loop0; rw [loop]
        simp [add_preweighted_shared_loop0.body, hnot]
      · intro g
        obtain ⟨q, hq, cq, vq⟩ := hpack g
        refine ⟨q, hq, cq, ?_⟩
        rw [vq]; apply pack_congr; intro s _
        simp [show ¬ (offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length) by omega]
    · have hilt : i.val < vals.val.length := by omega
      have hcond : i < Slice.len vals := hilt
      have hbase : (Usize.wrapping_add offset i).val = offset.val + i.val := by
        rw [usize_add_val_lt (by omega)]
      have hgrp : (Usize.wrapping_shr (Usize.wrapping_add offset i) 2#u32).val = (offset.val + i.val) / 4 := by
        rw [usize_shr2_val, hbase]
      have hslot : ((Usize.wrapping_add offset i) &&& 3#usize).val = (offset.val + i.val) % 4 := by
        rw [usize_and_3, hbase]
      have hi2 : (Usize.wrapping_sub 4#usize ((Usize.wrapping_add offset i) &&& 3#usize)).val =
          4 - (offset.val + i.val) % 4 := by
        rw [usize_sub_val_le (by simp only [hslot, UScalar.ofNatCore_val_eq]; omega), hslot]
        simp only [UScalar.ofNatCore_val_eq]
      have hi4 : (Usize.wrapping_sub (Slice.len vals) i).val = vals.val.length - i.val := by
        rw [usize_sub_val_le (by change i.val ≤ vals.val.length; omega)]; rfl
      let take := if (Usize.wrapping_sub 4#usize ((Usize.wrapping_add offset i) &&& 3#usize)).val ≤
          (Usize.wrapping_sub (Slice.len vals) i).val then
        Usize.wrapping_sub 4#usize ((Usize.wrapping_add offset i) &&& 3#usize)
        else Usize.wrapping_sub (Slice.len vals) i
      have htake_val : take.val = min (4 - (offset.val + i.val) % 4) (vals.val.length - i.val) := by
        dsimp only [take]
        by_cases h : (4 - (offset.val + i.val) % 4) ≤ (vals.val.length - i.val)
        · rw [ite_eq_left (by rw [hi2, hi4]; exact h), hi2, Nat.min_eq_left h]
        · rw [ite_eq_right (by rw [hi2, hi4]; exact h), hi4, Nat.min_eq_right (by omega)]
      have htake_pos : 0 < take.val := by rw [htake_val]; omega
      have hmin := core_cmp_min_usize
        (Usize.wrapping_sub 4#usize ((Usize.wrapping_add offset i) &&& 3#usize))
        (Usize.wrapping_sub (Slice.len vals) i)
      obtain ⟨p1, ep1, hp1⟩ := add_preweighted_shared_inner_refines vals v hvals i
        ((Usize.wrapping_add offset i) &&& 3#usize) take (by rw [htake_val]; omega)
        (by rw [hslot, htake_val]; omega)
        (Array.repeat 4#usize Quintic.ZERO) 0#usize (Nat.zero_le _) (by
          intro k hk
          refine ⟨Quintic.ZERO, ?_, canon_quintic_zero, ?_⟩
          · change (List.replicate (4#usize).val Quintic.ZERO)[k]? = some Quintic.ZERO
            simp only [UScalar.ofNatCore_val_eq, List.getElem?_replicate, ite_eq_left hk]
          · simp only [absF_zero, UScalar.ofNatCore_val_eq, add_zero]
            rw [ite_eq_right (by omega)])
      obtain ⟨qold, hqold, cqold, vqold⟩ := hpack ⟨(offset.val + i.val) / 4, by omega⟩
      have hr_p : Array.index_usize packed (Usize.wrapping_shr (Usize.wrapping_add offset i) 2#u32) =
          Result.ok qold := array_index_of_getElem? packed _ (by rw [hgrp]; exact hqold)
      obtain ⟨qp, eqp, cqp, vqp⟩ := pack_base4_slice_ok p1
        (fun k => if (offset.val + i.val) % 4 ≤ k ∧ k < (offset.val + i.val) % 4 + take.val then
          v (i.val + (k - (offset.val + i.val) % 4)) else 0) (by
          intro k hk; simpa only [hslot] using hp1 k hk)
      obtain ⟨qm, eqm, cqm, vqm⟩ := f_mul selQ qp csel cqp
      obtain ⟨qnew, eqnew, cqnew, vqnew⟩ := f_add qold qm cqold cqm
      obtain ⟨packed1, epack1, gpack1_eq, gpack1_ne⟩ :=
        array_update_ok packed (Usize.wrapping_shr (Usize.wrapping_add offset i) 2#u32) qnew
          (by rw [hgrp]; simp only [UScalar.ofNatCore_val_eq]; omega)
      let f1 : ℕ → F := fun lane => f lane +
        if offset.val + i.val ≤ lane ∧ lane < offset.val + i.val + take.val then
          absF selQ * v (lane - offset.val) else 0
      have hpack1 : PackedOK packed1 f1 := by
        intro g
        by_cases hge : g.val = (offset.val + i.val) / 4
        · refine ⟨qnew, ?_, cqnew, ?_⟩
          · rw [hge, ← hgrp]; exact gpack1_eq
          · rw [vqnew, vqold, vqm, vqp, hge, pack_add]
            congr 1
            rw [← hge, pack_val_four]
            have hcond_k : ∀ k < 4,
                (offset.val + i.val ≤ 4 * g.val + k ∧ 4 * g.val + k < offset.val + i.val + take.val) ↔
                ((offset.val + i.val) % 4 ≤ k ∧ k < (offset.val + i.val) % 4 + take.val) := by
              intro k hk; omega
            have hidx_k : ∀ k < 4,
                (offset.val + i.val) % 4 ≤ k →
                4 * g.val + k - offset.val = i.val + (k - (offset.val + i.val) % 4) := by
              intro k hk hle; omega
            have hterm (k : ℕ) (hk : k < 4) :
                (if offset.val + i.val ≤ 4 * g.val + k ∧ 4 * g.val + k < offset.val + i.val + take.val then
                  absF selQ * v (4 * g.val + k - offset.val) else 0) =
                absF selQ * (if (offset.val + i.val) % 4 ≤ k ∧ k < (offset.val + i.val) % 4 + take.val then
                  v (i.val + (k - (offset.val + i.val) % 4)) else 0) := by
              by_cases h : (offset.val + i.val) % 4 ≤ k ∧ k < (offset.val + i.val) % 4 + take.val
              · have h1 : offset.val + i.val ≤ 4 * g.val + k ∧ 4 * g.val + k < offset.val + i.val + take.val :=
                  (hcond_k k hk).mpr h
                rw [ite_eq_left h1, ite_eq_left h, hidx_k k hk h.1]
              · have h1 : ¬ (offset.val + i.val ≤ 4 * g.val + k ∧ 4 * g.val + k < offset.val + i.val + take.val) :=
                  fun hc => h ((hcond_k k hk).mp hc)
                rw [ite_eq_right h1, ite_eq_right h, mul_zero]
            have h0 := hterm 0 (by decide)
            have h1 := hterm 1 (by decide)
            have h2 := hterm 2 (by decide)
            have h3 := hterm 3 (by decide)
            simp only [add_zero] at h0
            rw [h0, h1, h2, h3]; ring
        · obtain ⟨q, hq, cq, vq⟩ := hpack g
          refine ⟨q, ?_, cq, ?_⟩
          · rw [gpack1_ne g.val (by rw [hgrp]; exact hge)]; exact hq
          · rw [vq]; apply pack_congr; intro s hs
            have hno : ¬ (offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + i.val + take.val) := by
              rw [htake_val]; omega
            simp [f1, hno]
      have hi_next : (Usize.wrapping_add i take).val = i.val + take.val := by
        rw [usize_add_val_lt (by rw [htake_val]; omega)]
      obtain ⟨out, eout, hout⟩ := ih (vals.val.length - (Usize.wrapping_add i take).val)
        (by rw [hi_next]; omega) packed1 f1 hpack1 (Usize.wrapping_add i take)
        (by rw [hi_next, htake_val]; omega) rfl
      refine ⟨out, ?_, ?_⟩
      · have hbody : add_preweighted_shared_loop0.body offset vals selQ packed i =
            Result.ok (ControlFlow.cont (packed1, Usize.wrapping_add i take)) := by
          simp only [add_preweighted_shared_loop0.body, hcond, ↓reduceIte, bind_lift, hmin,
            bind_ok]
          change (Aeneas.Std.bind
            (add_preweighted_shared_loop0_loop0 vals i ((offset.wrapping_add i) &&& 3#usize) take
              (Array.repeat 4#usize Quintic.ZERO) 0#usize) fun p1' =>
            Aeneas.Std.bind (Array.index_usize packed ((offset.wrapping_add i).wrapping_shr 2#u32)) fun q =>
              Aeneas.Std.bind (pack_base4 (Array.to_slice p1')) fun q1 =>
                Aeneas.Std.bind (Quintic.mul selQ q1) fun q2 =>
                  Aeneas.Std.bind (Quintic.add q q2) fun q3 =>
                    Aeneas.Std.bind (Array.update packed ((offset.wrapping_add i).wrapping_shr 2#u32) q3) fun a =>
                      Result.ok (ControlFlow.cont (a, i.wrapping_add take))) = _
          simp only [ep1, hr_p, eqp, eqm, eqnew, epack1, bind_ok]
        unfold add_preweighted_shared_loop0; rw [loop]; simp only [hbody, bind_ok]; exact eout
      · intro g
        obtain ⟨q, hq, cq, vq⟩ := hout g
        refine ⟨q, hq, cq, ?_⟩
        rw [vq]; apply pack_congr; intro s _
        dsimp only [f1]; rw [hi_next]
        have hle_end : offset.val + i.val + take.val ≤ offset.val + vals.val.length := by
          rw [htake_val]; omega
        by_cases h1 : offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + i.val + take.val
        · have h2 : ¬ (offset.val + (i.val + take.val) ≤ 4 * g.val + s ∧
              4 * g.val + s < offset.val + vals.val.length) := by omega
          have h3 : offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length := by omega
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, add_zero]
        · by_cases h2 : offset.val + (i.val + take.val) ≤ 4 * g.val + s ∧
              4 * g.val + s < offset.val + vals.val.length
          · have h3 : offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length := by omega
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, add_zero]
          · have h3 : ¬ (offset.val + i.val ≤ 4 * g.val + s ∧ 4 * g.val + s < offset.val + vals.val.length) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]

theorem add_preweighted_shared_refines (packed : Array Quintic 24#usize) (f : ℕ → F)
    (hpack : PackedOK packed f) (offset : Usize) (vals : Slice Quintic) (v : ℕ → F)
    (selQ : Quintic) (csel : CanonF selQ)
    (hlen : offset.val + vals.val.length ≤ 96)
    (hvals : ∀ j < vals.val.length, ∃ q, vals.val[j]? = some q ∧ CanonF q ∧ absF q = v j) :
    ∃ out, add_preweighted_shared packed offset vals selQ = Result.ok out ∧
      PackedOK out (fun lane => f lane +
        if offset.val ≤ lane ∧ lane < offset.val + vals.val.length then
          absF selQ * v (lane - offset.val) else 0) := by
  obtain ⟨out, eout, hout⟩ := add_preweighted_shared_loop_refines offset vals v hlen hvals selQ csel
    packed f hpack 0#usize (Nat.zero_le _)
  refine ⟨out, eout, ?_⟩
  intro g
  obtain ⟨q, hq, cq, vq⟩ := hout g
  refine ⟨q, hq, cq, ?_⟩
  rw [vq]; apply pack_congr; intro s _
  simp only [UScalar.ofNatCore_val_eq, add_zero]

/-! ### 2. `sum_high` and `bounded_append_carry` -/

private theorem sum_high_inner_refines {sel : Selectors24} {x : Fin 10 → F} (hsel : SelectorsOK sel x)
    (acc : Quintic) (cacc : CanonF acc) (e b : Usize) (hbe : b.val ≤ e.val) (he : e.val ≤ 64) :
    ∃ out, sum_high_loop0_loop0 sel acc e b = Result.ok (sel, out) ∧ CanonF out ∧
      absF out = absF acc + ∑ j : Fin 64, if b.val ≤ j.val ∧ j.val < e.val then Payment.blockSelector x j.val else 0 := by
  have hS := usize_size_ge
  induction hd : e.val - b.val generalizing acc b with
  | zero =>
    have hnot : ¬ (b < e) := by change ¬ (b.val < e.val); omega
    refine ⟨acc, ?_, cacc, ?_⟩
    · unfold sum_high_loop0_loop0; rw [loop]; simp [sum_high_loop0_loop0.body, hnot]
    · have hz : ∀ j : Fin 64, ¬ (b.val ≤ j.val ∧ j.val < e.val) := by intro j; omega
      simp [hz]
  | succ rem ih =>
    have hlt : b.val < e.val := by omega
    have hcond : b < e := hlt
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 ⟨b.val, by omega⟩
    have hr := array_index_of_getElem? sel.high b hq
    obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := f_add acc q cacc cq
    have hb1 : (Usize.wrapping_add b 1#usize).val = b.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨out, eout, cout, vout⟩ := ih acc1 cacc1 (Usize.wrapping_add b 1#usize) (by omega) (by omega)
    refine ⟨out, ?_, cout, ?_⟩
    · have hbody : sum_high_loop0_loop0.body sel e acc b =
          Result.ok (ControlFlow.cont (acc1, Usize.wrapping_add b 1#usize)) := by
        simp only [sum_high_loop0_loop0.body, hcond, ↓reduceIte, hr, eacc1, bind_ok, bind_lift]
      unfold sum_high_loop0_loop0; rw [loop]; simp only [hbody, bind_ok]; exact eout
    · rw [vout, vacc1, vq, hb1]
      have hsplit : (∑ j : Fin 64, if b.val ≤ j.val ∧ j.val < e.val then Payment.blockSelector x j.val else 0) =
          Payment.blockSelector x b.val +
          (∑ j : Fin 64, if b.val + 1 ≤ j.val ∧ j.val < e.val then Payment.blockSelector x j.val else 0) := by
        have hb64 : b.val < 64 := by omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b.val, hb64⟩ : Fin 64))]
        simp only [le_refl, hlt, and_self, ↓reduceIte]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨b.val, hb64⟩ : Fin 64))]
        simp only [show ¬ (b.val + 1 ≤ b.val ∧ b.val < e.val) by omega, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j.val ≠ b.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hc : b.val ≤ j.val ∧ j.val < e.val
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
      rw [hsplit]; ring

theorem sum_high_one_refines {sel : Selectors24} {x : Fin 10 → F} (hsel : SelectorsOK sel x)
    (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ 64) :
    ∃ out, sum_high sel (Array.to_slice (Array.make 1#usize [({ start := a, «end» := b } : core.ops.range.Range Usize)])) =
      Result.ok out ∧ CanonF out ∧
      absF out = ∑ j : Fin 64, if a.val ≤ j.val ∧ j.val < b.val then Payment.blockSelector x j.val else 0 := by
  let s := Array.to_slice (Array.make 1#usize [({ start := a, «end» := b } : core.ops.range.Range Usize)])
  obtain ⟨out, eout, cout, vout⟩ := sum_high_inner_refines hsel Quintic.ZERO canon_quintic_zero b a hab hb
  refine ⟨out, ?_, cout, by rw [vout, absF_zero, zero_add]⟩
  simp only [sum_high, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  have hnext0 : core.slice.iter.IteratorSliceIter.next ⟨s, 0⟩ =
      Result.ok (some ({ start := a, «end» := b } : core.ops.range.Range Usize), ⟨s, 1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, s, Slice.len, Array.to_slice, Array.make]
  have hnext1 : core.slice.iter.IteratorSliceIter.next ⟨s, 1⟩ = Result.ok (none, ⟨s, 1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, s, Slice.len, Array.to_slice, Array.make]
  have hb0 : sum_high_loop0.body ⟨s, 0⟩ sel Quintic.ZERO =
      Result.ok (ControlFlow.cont (⟨s, 1⟩, sel, out)) := by
    simp only [sum_high_loop0.body, hnext0, eout, bind_ok, Aeneas.Std.uncurry]
  have hb1 : sum_high_loop0.body ⟨s, 1⟩ sel out = Result.ok (ControlFlow.done out) := by
    simp only [sum_high_loop0.body, hnext1, bind_ok, Aeneas.Std.uncurry]
  have hrun : sum_high_loop0 ⟨s, 0⟩ sel Quintic.ZERO = Result.ok out := by
    unfold sum_high_loop0; rw [loop]; simp only [hb0, bind_ok]; rw [loop]; simp only [hb1, bind_ok]
  exact hrun

theorem sum_high_two_refines {sel : Selectors24} {x : Fin 10 → F} (hsel : SelectorsOK sel x)
    (a1 b1 a2 b2 : Usize) (h1 : a1.val ≤ b1.val) (hb1 : b1.val ≤ 64)
    (h2 : a2.val ≤ b2.val) (hb2 : b2.val ≤ 64) :
    ∃ out, sum_high sel (Array.to_slice (Array.make 2#usize
        [({ start := a1, «end» := b1 } : core.ops.range.Range Usize),
         ({ start := a2, «end» := b2 } : core.ops.range.Range Usize)])) =
      Result.ok out ∧ CanonF out ∧
      absF out = (∑ j : Fin 64, if a1.val ≤ j.val ∧ j.val < b1.val then Payment.blockSelector x j.val else 0) +
        (∑ j : Fin 64, if a2.val ≤ j.val ∧ j.val < b2.val then Payment.blockSelector x j.val else 0) := by
  let r1 : core.ops.range.Range Usize := { start := a1, «end» := b1 }
  let r2 : core.ops.range.Range Usize := { start := a2, «end» := b2 }
  let s := Array.to_slice (Array.make 2#usize [r1, r2])
  obtain ⟨out1, eout1, cout1, vout1⟩ := sum_high_inner_refines hsel Quintic.ZERO canon_quintic_zero b1 a1 h1 hb1
  obtain ⟨out2, eout2, cout2, vout2⟩ := sum_high_inner_refines hsel out1 cout1 b2 a2 h2 hb2
  refine ⟨out2, ?_, cout2, by rw [vout2, vout1, absF_zero, zero_add]⟩
  simp only [sum_high, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  have hnext0 : core.slice.iter.IteratorSliceIter.next ⟨s, 0⟩ = Result.ok (some r1, ⟨s, 1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, s, Slice.len, Array.to_slice, Array.make]
  have hnext1 : core.slice.iter.IteratorSliceIter.next ⟨s, 1⟩ = Result.ok (some r2, ⟨s, 2⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, s, Slice.len, Array.to_slice, Array.make]
  have hnext2 : core.slice.iter.IteratorSliceIter.next ⟨s, 2⟩ = Result.ok (none, ⟨s, 2⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next, s, Slice.len, Array.to_slice, Array.make]
  have hb0 : sum_high_loop0.body ⟨s, 0⟩ sel Quintic.ZERO =
      Result.ok (ControlFlow.cont (⟨s, 1⟩, sel, out1)) := by
    simp only [sum_high_loop0.body, hnext0, r1, eout1, bind_ok, Aeneas.Std.uncurry]
  have hb1' : sum_high_loop0.body ⟨s, 1⟩ sel out1 =
      Result.ok (ControlFlow.cont (⟨s, 2⟩, sel, out2)) := by
    simp only [sum_high_loop0.body, hnext1, r2, eout2, bind_ok, Aeneas.Std.uncurry]
  have hb2' : sum_high_loop0.body ⟨s, 2⟩ sel out2 = Result.ok (ControlFlow.done out2) := by
    simp only [sum_high_loop0.body, hnext2, bind_ok, Aeneas.Std.uncurry]
  have hrun : sum_high_loop0 ⟨s, 0⟩ sel Quintic.ZERO = Result.ok out2 := by
    unfold sum_high_loop0; rw [loop]; simp only [hb0, bind_ok]
    rw [loop]; simp only [hb1', bind_ok]; rw [loop]; simp only [hb2', bind_ok]
  exact hrun

theorem u64_and1_val (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  have hland : (x &&& 1#u64).val = x.val &&& 1 := by
    let a : BitVec UScalarTy.U64.numBits := x.bv
    let b : BitVec UScalarTy.U64.numBits := (1#u64).bv
    have h1 : (x &&& 1#u64).val = (a &&& b).toNat := rfl
    rw [h1, BitVec.toNat_and]
    rfl
  rw [hland, show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem u64_shr_val (x : U64) (s : U32) (hs : s.val < 64) :
    (U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  change (x.bv >>> (s.val % 64)).toNat = x.val / 2 ^ s.val
  rw [Nat.mod_eq_of_lt hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem find_range_spec (p : ℕ → Bool) :
    ∀ (k n : ℕ),
      ((List.range' k n).find? p).getD (k + n) =
        if h : ∃ j, k ≤ j ∧ j < k + n ∧ p j = true then
          Nat.find h
        else k + n := by
  intro k n
  induction n generalizing k with
  | zero =>
    simp only [List.range', List.find?_nil, Option.getD_none, add_zero]
    rw [dif_neg]
    rintro ⟨j, h1, h2, _⟩; omega
  | succ n ih =>
    rw [List.range'_succ, List.find?_cons]
    by_cases hp : p k = true
    · simp only [hp, Option.getD_some]
      have hex : ∃ j, k ≤ j ∧ j < k + (n + 1) ∧ p j = true := ⟨k, le_rfl, by omega, hp⟩
      rw [dif_pos hex]
      symm
      rw [Nat.find_eq_iff]
      exact ⟨⟨le_rfl, by omega, hp⟩, fun m hm hcond => by omega⟩
    · have hpf : p k = false := Bool.eq_false_iff.mpr hp
      simp only [hpf]
      have hsub := ih (k + 1)
      rw [show k + 1 + n = k + (n + 1) by omega] at hsub
      rw [hsub]
      by_cases hex1 : ∃ j, k + 1 ≤ j ∧ j < k + (n + 1) ∧ p j = true
      · have hex0 : ∃ j, k ≤ j ∧ j < k + (n + 1) ∧ p j = true := by
          obtain ⟨j, h1, h2, h3⟩ := hex1; exact ⟨j, by omega, h2, h3⟩
        rw [dif_pos hex1, dif_pos hex0]
        symm; rw [Nat.find_eq_iff]
        have hspec := Nat.find_spec hex1
        refine ⟨⟨by omega, hspec.2.1, hspec.2.2⟩, ?_⟩
        intro m hm hcond
        by_cases hmk : m = k
        · subst hmk; exact hp hcond.2.2
        · exact Nat.find_min hex1 hm ⟨by omega, hcond.2.1, hcond.2.2⟩
      · have hex0 : ¬ ∃ j, k ≤ j ∧ j < k + (n + 1) ∧ p j = true := by
          rintro ⟨j, h1, h2, h3⟩
          by_cases hjk : j = k
          · subst hjk; exact hp h3
          · exact hex1 ⟨j, by omega, h2, h3⟩
        rw [dif_neg hex1, dif_neg hex0]

private theorem bounded_append_carry_loop_refines (n : ℕ) (idx : U64) (c : Usize)
    (hc : c.val ≤ 20) (hidx : idx.val = n / 2 ^ c.val) :
    ∃ out, bounded_append_carry_loop idx c = Result.ok out ∧
      out.val = ((List.range' c.val (20 - c.val)).find? (fun j => !(n.testBit j))).getD 20 := by
  have hS := usize_size_ge
  induction hd : 20 - c.val generalizing idx c with
  | zero =>
    have hc20 : c.val = 20 := by omega
    have hnot : ¬ (c < 20#usize) := by change ¬ (c.val < 20); omega
    refine ⟨c, ?_, ?_⟩
    · unfold bounded_append_carry_loop; rw [loop]; simp [bounded_append_carry_loop.body, hnot]
    · simp [hc20, List.range']
  | succ rem ih =>
    have hclt : c.val < 20 := by omega
    have hcond : c < 20#usize := hclt
    have hbit : n.testBit c.val = ((idx &&& 1#u64).val == 1) := by
      rw [u64_and1_val, hidx, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases h : (n / 2 ^ c.val) % 2 with
      | zero => simp [Nat.and_one_is_mod, h]
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp [Nat.and_one_is_mod, h]
    by_cases h1 : (idx &&& 1#u64) = 1#u64
    · have htb : n.testBit c.val = true := by
        rw [hbit, h1]; decide
      have hshr : (U64.wrapping_shr idx 1#u32).val = n / 2 ^ (c.val + 1) := by
        rw [u64_shr_val idx 1#u32 (by decide), hidx, UScalar.ofNatCore_val_eq, pow_one,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hc1 : (Usize.wrapping_add c 1#usize).val = c.val + 1 := by
        rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
      obtain ⟨out, eout, hout⟩ := ih (U64.wrapping_shr idx 1#u32) (Usize.wrapping_add c 1#usize)
        (by omega) (by rw [hc1]; exact hshr) (by omega)
      refine ⟨out, ?_, ?_⟩
      · have hbody : bounded_append_carry_loop.body idx c =
            Result.ok (ControlFlow.cont (U64.wrapping_shr idx 1#u32, Usize.wrapping_add c 1#usize)) := by
          simp only [bounded_append_carry_loop.body, hcond, ↓reduceIte, bind_lift, h1, bind_ok]
        unfold bounded_append_carry_loop; rw [loop]; simp only [hbody, bind_ok]; exact eout
      · rw [hout, hc1, List.range'_succ, List.find?_cons, htb]
        simp
    · have hne : (idx &&& 1#u64).val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
      have htb : n.testBit c.val = false := by
        rw [u64_and1_val] at hne
        rw [hbit, u64_and1_val]
        simp [show idx.val % 2 = 0 by omega]
      refine ⟨c, ?_, ?_⟩
      · have hbody : bounded_append_carry_loop.body idx c = Result.ok (ControlFlow.done c) := by
          simp only [bounded_append_carry_loop.body, hcond, ↓reduceIte, bind_lift, h1, bind_ok]
        unfold bounded_append_carry_loop; rw [loop]; simp only [hbody, bind_ok]
      · rw [List.range'_succ, List.find?_cons, htb]
        simp

theorem bounded_append_carry_refines (idx : U64) (s : Payment.Statement)
    (hidx : idx.val = s.appendIndex) :
    ∃ out, bounded_append_carry idx = Result.ok out ∧ out.val = Payment.carry s := by
  obtain ⟨out, eout, hout⟩ := bounded_append_carry_loop_refines s.appendIndex idx 0#usize (by decide)
    (by simp [hidx])
  refine ⟨out, eout, ?_⟩
  rw [hout]; unfold Payment.carry
  simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, List.range_eq_range']

/-! ### 3. `add_schedule_lanes_24` -/

def schedLane (s : Payment.Statement) (x : Fin 10 → F) (z : Payment.State) (lane : ℕ) : F :=
  (if lane < 24 then ∑ r : Fin 1024, if r.val ≠ 1017 ∧ r.val % 16 = 0 then
    Payment.selector x r.val * Payment.initialD1 s (r.val / 16) z lane else 0 else 0) +
  (if 24 ≤ lane ∧ lane < 48 then ∑ r : Fin 1024, if r.val / 16 < 57 ∧ r.val % 16 = 12 ∧
    Payment.chunk s (r.val / 16) ≤ lane - 24 then
    Payment.selector x r.val * (z (lane - 24) - algebraMap M F (Payment.domainWord s (r.val / 16) (lane - 24))) else 0 else 0)

private theorem sum_r_mod16_eq (x : Fin 10 → F) (l0 : Fin 16) (g : Fin 64 → F) :
    (∑ r : Fin 1024, if r.val % 16 = l0.val then
      Payment.selector x r.val * g ⟨r.val / 16, by omega⟩ else 0) =
    Payment.localSelector x l0.val * ∑ b : Fin 64, Payment.blockSelector x b.val * g b := by
  let e : Fin 64 × Fin 16 ≃ Fin 1024 := finProdFinEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single l0]
  · have he : (e (b, l0)).val = 16 * b.val + l0.val := by
      simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega
    have hm : (e (b, l0)).val % 16 = l0.val := by rw [he]; omega
    have hd : (⟨(e (b, l0)).val / 16, by omega⟩ : Fin 64) = b := Fin.ext (by dsimp; rw [he]; omega)
    rw [ite_eq_left hm, hd, selector_eq_mul, he,
      show (16 * b.val + l0.val) / 16 = b.val by omega,
      show (16 * b.val + l0.val) % 16 = l0.val by omega]
    ring
  · intro l _ hne
    have he : (e (b, l)).val = 16 * b.val + l.val := by
      simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega
    rw [ite_eq_right (by rw [he]; have : l.val ≠ l0.val := fun h => hne (Fin.ext h); omega)]
  · intro h; exact absurd (Finset.mem_univ l0) h

private theorem pack_base4_range_ok (z : Array Quintic 24#usize) (zf : Payment.State)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (st e : Usize) (hse : e.val = st.val + 4) (he : e.val ≤ 24) :
    ∃ s q,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Quintic)) z { start := st, «end» := e } = Result.ok s ∧
      pack_base4 s = Result.ok q ∧ CanonF q ∧
      absF q = zf st.val + (AdjoinRoot.root V2.Sound.quintic) * zf (st.val + 1) +
        (AdjoinRoot.root V2.Sound.quintic) ^ 2 * zf (st.val + 2) +
        (AdjoinRoot.root V2.Sound.quintic) ^ 3 * zf (st.val + 3) := by
  obtain ⟨s, es, hs⟩ := array_range_ok z st e (by omega) he
  obtain ⟨q0, h0, c0, v0⟩ := hz st.val (by omega)
  obtain ⟨q1, h1, c1, v1⟩ := hz (st.val + 1) (by omega)
  obtain ⟨q2, h2, c2, v2⟩ := hz (st.val + 2) (by omega)
  obtain ⟨q3, h3, c3, v3⟩ := hz (st.val + 3) (by omega)
  have get_k (k : Usize) (hk : k.val < 4) {qk : Quintic} (hqk : z.val[st.val + k.val]? = some qk) :
      Slice.index_usize s k = Result.ok qk := by
    apply slice_index_of_getElem? s k
    rw [hs, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    exact hqk
  obtain ⟨q, eq, cq, vq⟩ := pack_base4_refines s q0 q1 q2 q3
    (get_k 0#usize (by decide) (by simpa using h0))
    (get_k 1#usize (by decide) (by simpa using h1))
    (get_k 2#usize (by decide) (by simpa using h2))
    (get_k 3#usize (by decide) (by simpa using h3)) c0 c1 c2 c3
  exact ⟨s, q, es, eq, cq, by rw [vq, v0, v1, v2, v3]⟩

set_option maxHeartbeats 800000 in
private theorem schedule_lane_low (s : Payment.Statement) (x : Fin 10 → F) (zf : Payment.State)
    (lane : ℕ) (hl : lane < 24) :
    let H : Fin 64 → F := fun b => Payment.blockSelector x b.val
    let nodesV : F := (∑ j : Fin 64, if 4 ≤ j.val ∧ j.val < 25 then H j else 0) +
      (∑ j : Fin 64, if 33 ≤ j.val ∧ j.val < 57 then H j else 0)
    let tFirstV : F := if s.transfer then H 27 else 0
    let fixedV : F := if s.transfer then H 3 else H 3 + H 27 + H 28 + H 32
    let fullInitV : F := Payment.localSelector x 0 * (H 0 + H 1 + H 25 + H 30 + tFirstV + fixedV)
    let nodeInitV : F := Payment.localSelector x 0 * nodesV
    let inLeafV : F := Payment.localSelector x 0 * H 4
    let outLeafV : F := Payment.localSelector x 0 * H 33
    let pairLeafV : F := inLeafV + outLeafV
    let rightV : F := if s.transfer then fullInitV else fullInitV + outLeafV
    let outLeafOccV : F := if s.transfer then outLeafV else 0
    let noteFirstV : F := H 1 + H 30 + tFirstV
    let domV : F := Payment.localSelector x 0 *
      (H 0 * (0x41530001 : F) + noteFirstV * (0x41530003 : F) + H 25 * (0x41530002 : F))
    let lenV : F := Payment.localSelector x 0 *
      (H 0 * 10 + noteFirstV * 22 + H 25 * 20)
    let lane22AdjV : F := inLeafV * zf 22 + outLeafOccV
    let lane23TweakV : F := nodeInitV * (0x41531005 : F) + pairLeafV
    schedLane s x zf lane =
      if lane < 10 then (fullInitV + nodeInitV) * zf lane
      else if lane < 14 then rightV * zf lane
      else if lane = 14 then rightV * zf 14 - domV
      else if lane = 15 then rightV * zf 15 - lenV
      else if lane < 20 then rightV * zf lane
      else if lane < 22 then (fullInitV + nodeInitV) * zf lane
      else if lane = 22 then (fullInitV + nodeInitV) * zf 22 - lane22AdjV
      else (fullInitV + nodeInitV) * zf 23 - lane23TweakV := by
  intro H nodesV tFirstV fixedV fullInitV nodeInitV inLeafV outLeafV pairLeafV rightV outLeafOccV
    noteFirstV domV lenV lane22AdjV lane23TweakV
  unfold schedLane
  rw [ite_eq_left hl, ite_eq_right (by omega), add_zero]
  have hr_eq : (∑ r : Fin 1024, if r.val ≠ 1017 ∧ r.val % 16 = 0 then
        Payment.selector x r.val * Payment.initialD1 s (r.val / 16) zf lane else 0) =
      (∑ r : Fin 1024, if r.val % 16 = 0 then
        Payment.selector x r.val * Payment.initialD1 s (r.val / 16) zf lane else 0) := by
    apply Finset.sum_congr rfl; intro r _
    have : (r.val ≠ 1017 ∧ r.val % 16 = 0) ↔ r.val % 16 = 0 := by omega
    simp [this]
  rw [hr_eq]
  have hmod0 := sum_r_mod16_eq x 0 (fun b => Payment.initialD1 s b.val zf lane)
  simp only [Fin.val_zero] at hmod0
  rw [hmod0]
  have hpt (k : Fin 64) : H k = ∑ b : Fin 64, if b.val = k.val then H b else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [show b.val ≠ k.val from fun h => hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hnodes : nodesV = ∑ b : Fin 64, if Payment.node b.val then H b else 0 := by
    dsimp only [nodesV]; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    unfold Payment.node
    by_cases h1 : 4 ≤ b.val ∧ b.val < 25 <;> by_cases h2 : 33 ≤ b.val ∧ b.val < 57 <;>
      simp [h1, h2] <;> omega
  have hfull : (H 0 + H 1 + H 25 + H 30 + tFirstV + fixedV) =
      ∑ b : Fin 64, if Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25 then H b else 0 := by
    dsimp only [tFirstV, fixedV]
    cases ht : s.transfer
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hpt 0, hpt 1, hpt 25, hpt 30, hpt 3, hpt 27, hpt 28, hpt 32]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      unfold Payment.fixedD1 Payment.note; simp only [ht, Bool.false_eq_true, false_and, true_and]
      by_cases hm : b.val = 0 ∨ b.val = 1 ∨ b.val = 3 ∨ b.val = 25 ∨ b.val = 27 ∨ b.val = 28 ∨
          b.val = 30 ∨ b.val = 32
      · rcases hm with h | h | h | h | h | h | h | h <;> simp [h]
      · push_neg at hm
        obtain ⟨h0, h1, h3, h25, h27, h28, h30, h32⟩ := hm
        simp [h0, h1, h3, h25, h27, h28, h30, h32]
    · simp only [↓reduceIte]
      rw [hpt 0, hpt 1, hpt 25, hpt 30, hpt 27, hpt 3]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      unfold Payment.fixedD1 Payment.note; simp only [ht, Bool.true_eq_false, false_and, true_and]
      by_cases hm : b.val = 0 ∨ b.val = 1 ∨ b.val = 3 ∨ b.val = 25 ∨ b.val = 27 ∨ b.val = 30
      · rcases hm with h | h | h | h | h | h <;> simp [h]
      · push_neg at hm
        obtain ⟨h0, h1, h3, h25, h27, h30⟩ := hm
        simp [h0, h1, h3, h25, h27, h30]
  have hnote : noteFirstV = ∑ b : Fin 64, if Payment.note s b.val then H b else 0 := by
    dsimp only [noteFirstV, tFirstV]
    cases ht : s.transfer
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hpt 1, hpt 30, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      unfold Payment.note; simp only [ht, Bool.false_eq_true, false_and, or_false]
      by_cases c1 : b.val = 1 <;> by_cases c30 : b.val = 30 <;> simp [c1, c30] <;> omega
    · simp only [↓reduceIte]
      rw [hpt 1, hpt 30, hpt 27, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      unfold Payment.note; simp only [ht, true_and]
      by_cases c1 : b.val = 1 <;> by_cases c30 : b.val = 30 <;> by_cases c27 : b.val = 27 <;>
        simp [c1, c30, c27] <;> omega
  have hdisj : ∀ b : Fin 64, ¬ (Payment.node b.val ∧
      (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25)) := by
    intro b ⟨hn, hf⟩; unfold Payment.node at hn; unfold Payment.fixedD1 Payment.note at hf; omega
  have hsub : ∀ b : Fin 64, Payment.note s b.val → b.val ≠ 0 ∧ b.val ≠ 25 := by
    intro b hn; unfold Payment.note at hn; omega
  have hn4 : Payment.node 4 := by unfold Payment.node; decide
  have hn33 : Payment.node 33 := by unfold Payment.node; decide
  dsimp only [rightV, outLeafOccV, pairLeafV, lane22AdjV, lane23TweakV, fullInitV, nodeInitV,
    inLeafV, outLeafV, domV, lenV]
  rw [hnodes, hfull, hnote, hpt 0, hpt 4, hpt 25, hpt 33]
  simp only [Fin.val_zero, show (4 : Fin 64).val = 4 from rfl,
    show (25 : Fin 64).val = 25 from rfl, show (33 : Fin 64).val = 33 from rfl]
  by_cases h10 : lane < 10
  · -- lane < 10
    rw [ite_eq_left h10]
    rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc]
    congr 1; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    unfold Payment.initialD1
    by_cases hn : Payment.node b.val
    · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
      simp only [hn, hf, show ¬ (10 ≤ lane ∧ lane < 20) by omega, show lane ≠ 22 by omega,
        show lane ≠ 23 by omega, ↓reduceIte, sub_zero, zero_add, H]
      split_ifs <;> rfl
    · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
      · simp only [hn, hf, show lane ≠ 14 by omega, show lane ≠ 15 by omega,
          ↓reduceIte, sub_zero, add_zero, H]
      · simp only [hn, hf, ↓reduceIte, mul_zero, add_zero, zero_mul]
  · rw [ite_eq_right h10]; by_cases h14 : lane < 14
    · -- 10 ≤ lane < 14
      rw [ite_eq_left h14]
      cases ht : s.transfer
      · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib, mul_assoc]
        congr 1; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        unfold Payment.initialD1
        by_cases hn : Payment.node b.val
        · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
          by_cases h33 : b.val = 33
          · rw [h33] at hf
            simp only [hn, hf, h33, hn33, show (33:ℕ) ≠ 4 by decide, show 10 ≤ lane ∧ lane < 20 by omega,
              and_self, ht, Bool.false_eq_true, ↓reduceIte, zero_add, H]
          · simp only [hn, hf, h33, show 10 ≤ lane ∧ lane < 20 by omega, and_self,
              ↓reduceIte, add_zero, mul_zero, zero_mul]; split_ifs <;> simp
        · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
          · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
            simp only [hn, hf, h33, show lane ≠ 14 by omega, show lane ≠ 15 by omega,
              ↓reduceIte, sub_zero, add_zero, H]
          · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
            simp only [hn, hf, h33, ↓reduceIte, add_zero, mul_zero, zero_mul]
      · simp only [↓reduceIte, mul_assoc]
        congr 1; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        unfold Payment.initialD1
        by_cases hn : Payment.node b.val
        · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
          simp only [hn, hf, show 10 ≤ lane ∧ lane < 20 by omega, ht, and_self, ↓reduceIte, mul_zero, zero_mul]; split_ifs <;> simp
        · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
          · simp only [hn, hf, show lane ≠ 14 by omega, show lane ≠ 15 by omega, ↓reduceIte, sub_zero, H]
          · simp only [hn, hf, ↓reduceIte, mul_zero, zero_mul]
    · rw [ite_eq_right h14]; by_cases h14eq : lane = 14
      · -- lane = 14
        rw [ite_eq_left h14eq]
        subst h14eq
        cases ht : s.transfer
        · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_sub]
          congr 1; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro b _
          unfold Payment.initialD1
          by_cases hn : Payment.node b.val
          · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
            have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
            have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
            have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
            have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
            by_cases h33 : b.val = 33
            · rw [h33] at hfix hnb hb0 hb25; simp only [hn, hfix, hnb, hb0, hb25, h33, show (33:ℕ) ≠ 4 by decide, or_self,
                show (10:ℕ) ≤ 14 ∧ 14 < 20 by decide, and_self, ht, Bool.false_eq_true,
                ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, H, hn33]
            · simp only [hn, hfix, hnb, hb0, hb25, h33, or_self,
                show (10:ℕ) ≤ 14 ∧ 14 < 20 by decide, and_self, ↓reduceIte,
                mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp)
          · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
            · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
              by_cases hb0 : b.val = 0
              · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).1 hb0
                have hb25 : b.val ≠ 25 := by omega
                simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_left hb0, ite_eq_right hnb, ite_eq_right hb25,
                  ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
              · by_cases hb25 : b.val = 25
                · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).2 hb25
                  simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_right hb0, ite_eq_left hb25, ite_eq_right hnb,
                    ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                · by_cases hnb : Payment.note s b.val
                  · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_right hb0, ite_eq_right hb25, ite_eq_left hnb,
                      ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                  · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_right hb0, ite_eq_right hb25, ite_eq_right hnb,
                      ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]
            · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
              have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
              have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
              have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
              have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
              simp only [hn, h33, hfix, hnb, hb0, hb25, or_self, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp); try (split_ifs <;> simp)
        · simp only [↓reduceIte, mul_assoc, ← mul_sub]
          congr 1; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro b _
          unfold Payment.initialD1
          by_cases hn : Payment.node b.val
          · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
            have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
            have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
            have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
            have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
            simp only [hn, hfix, hnb, hb0, hb25, or_self, ht, show (10:ℕ) ≤ 14 ∧ 14 < 20 by decide, and_self,
              ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp); try (split_ifs <;> simp)
          · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
            · by_cases hb0 : b.val = 0
              · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).1 hb0
                have hb25 : b.val ≠ 25 := by omega
                simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_left hb0, ite_eq_right hnb, ite_eq_right hb25,
                  ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
              · by_cases hb25 : b.val = 25
                · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).2 hb25
                  simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right hb0, ite_eq_left hb25, ite_eq_right hnb,
                    ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                · by_cases hnb : Payment.note s b.val
                  · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right hb0, ite_eq_right hb25, ite_eq_left hnb,
                      ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                  · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right hb0, ite_eq_right hb25, ite_eq_right hnb,
                      ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]
            · have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
              have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
              have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
              have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
              simp only [hn, hfix, hnb, hb0, hb25, or_self, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp); try (split_ifs <;> simp)
      · rw [ite_eq_right h14eq]; by_cases h15eq : lane = 15
        · -- lane = 15
          rw [ite_eq_left h15eq]
          subst h15eq
          cases ht : s.transfer
          · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_sub]
            congr 1; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro b _
            unfold Payment.initialD1
            by_cases hn : Payment.node b.val
            · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
              have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
              have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
              have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
              have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
              by_cases h33 : b.val = 33
              · rw [h33] at hfix hnb hb0 hb25; simp only [hn, hfix, hnb, hb0, hb25, h33, show (33:ℕ) ≠ 4 by decide, or_self,
                  show (10:ℕ) ≤ 15 ∧ 15 < 20 by decide, and_self, ht, Bool.false_eq_true,
                  ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, H, hn33]
              · simp only [hn, hfix, hnb, hb0, hb25, h33, or_self,
                  show (10:ℕ) ≤ 15 ∧ 15 < 20 by decide, and_self, ↓reduceIte,
                  mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp)
            · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
              · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                by_cases hb0 : b.val = 0
                · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).1 hb0
                  have hb25 : b.val ≠ 25 := by omega
                  simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_left hb0, ite_eq_right hnb, ite_eq_right hb25,
                    show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                · by_cases hb25 : b.val = 25
                  · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).2 hb25
                    simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_right hb0, ite_eq_left hb25, ite_eq_right hnb,
                      show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                  · by_cases hnb : Payment.note s b.val
                    · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_right hb0, ite_eq_right hb25, ite_eq_left hnb,
                        show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                    · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right h33, ite_eq_right hb0, ite_eq_right hb25, ite_eq_right hnb,
                        show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]
              · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
                have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
                have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
                have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
                simp only [hn, h33, hfix, hnb, hb0, hb25, or_self, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp); try (split_ifs <;> simp)
          · simp only [↓reduceIte, mul_assoc, ← mul_sub]
            congr 1; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro b _
            unfold Payment.initialD1
            by_cases hn : Payment.node b.val
            · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
              have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
              have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
              have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
              have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
              simp only [hn, hfix, hnb, hb0, hb25, or_self, ht, show (10:ℕ) ≤ 15 ∧ 15 < 20 by decide, and_self,
                ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp); try (split_ifs <;> simp)
            · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
              · by_cases hb0 : b.val = 0
                · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).1 hb0
                  have hb25 : b.val ≠ 25 := by omega
                  simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_left hb0, ite_eq_right hnb, ite_eq_right hb25,
                    show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                · by_cases hb25 : b.val = 25
                  · have hnb : ¬ Payment.note s b.val := fun h => (hsub b h).2 hb25
                    simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right hb0, ite_eq_left hb25, ite_eq_right hnb,
                      show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                  · by_cases hnb : Payment.note s b.val
                    · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right hb0, ite_eq_right hb25, ite_eq_left hnb,
                        show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]; ring
                    · simp only [ite_eq_right hn, ite_eq_left hf, ite_eq_right hb0, ite_eq_right hb25, ite_eq_right hnb,
                        show (15:ℕ) ≠ 14 by decide, ↓reduceIte, zero_mul, add_zero, zero_add, sub_zero, H]
              · have hfix : ¬ Payment.fixedD1 s b.val := fun h => hf (Or.inl h)
                have hnb : ¬ Payment.note s b.val := fun h => hf (Or.inr (Or.inl h))
                have hb0 : b.val ≠ 0 := fun h => hf (Or.inr (Or.inr (Or.inl h)))
                have hb25 : b.val ≠ 25 := fun h => hf (Or.inr (Or.inr (Or.inr h)))
                simp only [hn, hfix, hnb, hb0, hb25, or_self, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]; try (split_ifs <;> simp); try (split_ifs <;> simp)
        · rw [ite_eq_right h15eq]; by_cases h20 : lane < 20
          · -- 16 ≤ lane < 20
            rw [ite_eq_left h20]
            cases ht : s.transfer
            · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib, mul_assoc]
              congr 1; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro b _
              unfold Payment.initialD1
              by_cases hn : Payment.node b.val
              · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
                by_cases h33 : b.val = 33
                · rw [h33] at hf
                  simp only [hn, hf, h33, hn33, show (33:ℕ) ≠ 4 by decide, show 10 ≤ lane ∧ lane < 20 by omega,
                    and_self, ht, Bool.false_eq_true, ↓reduceIte, zero_add, H]
                · simp only [hn, hf, h33, show 10 ≤ lane ∧ lane < 20 by omega, and_self,
                    ↓reduceIte, add_zero, mul_zero, zero_mul]; split_ifs <;> simp
              · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
                · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                  simp only [hn, hf, h33, show lane ≠ 14 by omega, show lane ≠ 15 by omega,
                    ↓reduceIte, sub_zero, add_zero, H]
                · have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                  simp only [hn, hf, h33, ↓reduceIte, add_zero, mul_zero, zero_mul]
            · simp only [↓reduceIte, mul_assoc]
              congr 1; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro b _
              unfold Payment.initialD1
              by_cases hn : Payment.node b.val
              · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
                simp only [hn, hf, show 10 ≤ lane ∧ lane < 20 by omega, ht, and_self, ↓reduceIte, mul_zero, zero_mul]; split_ifs <;> simp
              · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
                · simp only [hn, hf, show lane ≠ 14 by omega, show lane ≠ 15 by omega, ↓reduceIte, sub_zero, H]
                · simp only [hn, hf, ↓reduceIte, mul_zero, zero_mul]
          · rw [ite_eq_right h20]; by_cases h22 : lane < 22
            · -- 20 ≤ lane < 22
              rw [ite_eq_left h22]
              rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc]
              congr 1; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro b _
              unfold Payment.initialD1
              by_cases hn : Payment.node b.val
              · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
                simp only [hn, hf, show ¬ (10 ≤ lane ∧ lane < 20) by omega, show lane ≠ 22 by omega,
                  show lane ≠ 23 by omega, ↓reduceIte, sub_zero, zero_add, H]
                split_ifs <;> rfl
              · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
                · simp only [hn, hf, show lane ≠ 14 by omega, show lane ≠ 15 by omega,
                    ↓reduceIte, sub_zero, add_zero, H]
                · simp only [hn, hf, ↓reduceIte, mul_zero, add_zero, zero_mul]
            · rw [ite_eq_right h22]; by_cases h22eq : lane = 22
              · -- lane = 22
                rw [ite_eq_left h22eq]
                subst h22eq
                cases ht : s.transfer
                · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ← mul_add, ← Finset.sum_add_distrib,
                    mul_assoc, ← mul_sub]
                  congr 1; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl; intro b _
                  unfold Payment.initialD1
                  by_cases hn : Payment.node b.val
                  · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
                    by_cases h4 : b.val = 4
                    · rw [h4] at hn hf; simp only [hn, hn4, hf, h4, show (4:ℕ) ≠ 33 by decide, show ¬ ((10:ℕ) ≤ 22 ∧ 22 < 20) by decide,
                        ↓reduceIte, zero_add, H, mul_zero, sub_self]
                    · by_cases h33 : b.val = 33
                      · rw [h33] at hn hf; simp only [hn, hn33, hf, h33, show (33:ℕ) ≠ 4 by decide, show (22:ℕ) ≠ 23 by decide,
                          show ¬ ((10:ℕ) ≤ 22 ∧ 22 < 20) by decide, ht, Bool.false_eq_true,
                          ↓reduceIte, zero_add, zero_mul, sub_zero, H]
                      · simp only [hn, hf, h4, h33, show (22:ℕ) ≠ 23 by decide,
                          show ¬ ((10:ℕ) ≤ 22 ∧ 22 < 20) by decide, ↓reduceIte, zero_add, zero_mul, sub_zero, H]
                  · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
                    · have h4 : b.val ≠ 4 := fun h => hn (h ▸ hn4)
                      simp only [hn, hf, h4, show (22:ℕ) ≠ 14 by decide, show (22:ℕ) ≠ 15 by decide,
                        ↓reduceIte, sub_zero, add_zero, zero_mul, H]
                    · have h4 : b.val ≠ 4 := fun h => hn (h ▸ hn4)
                      simp only [hn, hf, h4, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]
                · simp only [↓reduceIte, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_sub]
                  congr 1; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                  apply Finset.sum_congr rfl; intro b _
                  unfold Payment.initialD1
                  by_cases hn : Payment.node b.val
                  · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
                    by_cases h4 : b.val = 4
                    · rw [h4] at hn hf; simp only [hn, hn4, hf, h4, show (4:ℕ) ≠ 33 by decide, show ¬ ((10:ℕ) ≤ 22 ∧ 22 < 20) by decide,
                        ↓reduceIte, zero_add, add_zero, H, mul_zero, sub_self]
                    · by_cases h33 : b.val = 33
                      · rw [h33] at hn hf; simp only [hn, hn33, hf, h33, show (33:ℕ) ≠ 4 by decide, show ¬ ((10:ℕ) ≤ 22 ∧ 22 < 20) by decide,
                          ht, ↓reduceIte, zero_add, zero_mul, H]; ring
                      · simp only [hn, hf, h4, h33, show (22:ℕ) ≠ 23 by decide,
                          show ¬ ((10:ℕ) ≤ 22 ∧ 22 < 20) by decide, ↓reduceIte, zero_add, zero_mul, add_zero, sub_zero, H]
                  · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
                    · have h4 : b.val ≠ 4 := fun h => hn (h ▸ hn4)
                      have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                      simp only [hn, hf, h4, h33, show (22:ℕ) ≠ 14 by decide, show (22:ℕ) ≠ 15 by decide,
                        ↓reduceIte, sub_zero, add_zero, zero_mul, H]
                    · have h4 : b.val ≠ 4 := fun h => hn (h ▸ hn4)
                      have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                      simp only [hn, hf, h4, h33, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]
              · rw [ite_eq_right h22eq]
                -- lane = 23
                have h23 : lane = 23 := by omega
                subst h23
                rw [← mul_add, ← mul_add, mul_assoc (localSelector x 0) _ (zf 23),
                  mul_assoc (localSelector x 0) _ (1095962629 : F), ← mul_add, ← mul_sub]
                congr 1
                simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro b _
                unfold Payment.initialD1
                by_cases hn : Payment.node b.val
                · have hf : ¬ (Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25) := fun h => hdisj b ⟨hn, h⟩
                  by_cases h4 : b.val = 4
                  · rw [h4] at hn hf
                    simp only [hn, hn4, hf, h4, show (4:ℕ) ≠ 33 by decide,
                      show ¬ ((10:ℕ) ≤ 23 ∧ 23 < 20) by decide,
                      show (23:ℕ) ≠ 22 by decide, ↓reduceIte, zero_mul, zero_add, add_zero, H]
                    norm_num
                    ring
                  · by_cases h33 : b.val = 33
                    · rw [h33] at hn hf
                      simp only [hn, hn33, hf, h33, show (33:ℕ) ≠ 4 by decide,
                        show ¬ ((10:ℕ) ≤ 23 ∧ 23 < 20) by decide,
                        show (23:ℕ) ≠ 22 by decide, ↓reduceIte, zero_mul, zero_add, add_zero, H]
                      norm_num
                      ring
                    · simp only [hn, hf, h4, h33, show ¬ ((10:ℕ) ≤ 23 ∧ 23 < 20) by decide,
                        show (23:ℕ) ≠ 22 by decide, ↓reduceIte, zero_mul, zero_add, add_zero, H]
                      ring
                · by_cases hf : Payment.fixedD1 s b.val ∨ Payment.note s b.val ∨ b.val = 0 ∨ b.val = 25
                  · have h4 : b.val ≠ 4 := fun h => hn (h ▸ hn4)
                    have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                    simp only [hn, hf, h4, h33, show (23:ℕ) ≠ 14 by decide, show (23:ℕ) ≠ 15 by decide,
                      ↓reduceIte, sub_zero, add_zero, zero_mul, H]
                  · have h4 : b.val ≠ 4 := fun h => hn (h ▸ hn4)
                    have h33 : b.val ≠ 33 := fun h => hn (h ▸ hn33)
                    simp only [hn, hf, h4, h33, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]
private theorem schedule_lane_high (s : Payment.Statement) (x : Fin 10 → F) (zf : Payment.State)
    (lane : ℕ) (hl1 : 24 ≤ lane) (hl2 : lane < 48) :
    let H : Fin 64 → F := fun b => Payment.blockSelector x b.val
    let nodesV : F := (∑ j : Fin 64, if 4 ≤ j.val ∧ j.val < 25 then H j else 0) +
      (∑ j : Fin 64, if 33 ≤ j.val ∧ j.val < 57 then H j else 0)
    let fixedV : F := if s.transfer then H 3 else H 3 + H 27 + H 28 + H 32
    let recSaltBlkV : F := if s.transfer then H 32 else 0
    let b0V : F := fixedV + H 29 + recSaltBlkV
    let c6V : F := H 26
    let c8V : F := H 2 + H 31 + (if s.transfer then H 28 else 0)
    let c10V : F := H 0 + nodesV
    let c14V : F := H 1 + H 25 + H 30 + (if s.transfer then H 27 else 0)
    let b6V := b0V + c6V
    let b8V := b6V + c8V
    let b10V := b8V + c10V
    let b14V := b10V + c14V
    let s0V := Payment.localSelector x 12 * b0V
    let s1V := Payment.localSelector x 12 * b6V
    let s2V := Payment.localSelector x 12 * b8V
    let s3V := Payment.localSelector x 12 * b10V
    let s4V := Payment.localSelector x 12 * b14V
    let low12SaltDomV : F := Payment.localSelector x 12 *
      (H 29 * (0x41530007 : F) + recSaltBlkV * (0x41530008 : F))
    schedLane s x zf lane =
      (if lane - 24 < 6 then s0V
       else if lane - 24 < 8 then s1V
       else if lane - 24 < 10 then s2V
       else if lane - 24 < 14 then s3V
       else s4V) * zf (lane - 24) - (if lane = 24 then low12SaltDomV else 0) := by
  intro H nodesV fixedV recSaltBlkV b0V c6V c8V c10V c14V b6V b8V b10V b14V
    s0V s1V s2V s3V s4V low12SaltDomV
  unfold schedLane
  rw [ite_eq_right (by omega), zero_add, ite_eq_left ⟨hl1, hl2⟩]
  have hr : (∑ r : Fin 1024, if r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24 then
      Payment.selector x r.val * (zf (lane - 24) - algebraMap M F (Payment.domainWord s (r.val / 16) (lane - 24))) else 0) =
      ∑ r : Fin 1024, if r.val % 16 = 12 then
        Payment.selector x r.val * (if r.val / 16 < 57 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24 then
          zf (lane - 24) - algebraMap M F (Payment.domainWord s (r.val / 16) (lane - 24)) else 0)
      else 0 := by
    apply Finset.sum_congr rfl; intro r _
    by_cases h12 : r.val % 16 = 12 <;> by_cases hc : r.val / 16 < 57 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24 <;>
      simp [h12, hc]
  have hmod12 := sum_r_mod16_eq x 12 (fun b => if b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 then
    zf (lane - 24) - algebraMap M F (Payment.domainWord s b.val (lane - 24)) else 0)
  simp only [show (12 : Fin 16).val = 12 from rfl] at hmod12
  rw [hr, hmod12]
  have hsplit_dom : (∑ b : Fin 64, H b * (if b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 then
        zf (lane - 24) - algebraMap M F (Payment.domainWord s b.val (lane - 24)) else 0)) =
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 then H b else 0) * zf (lane - 24) -
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 then
        H b * algebraMap M F (Payment.domainWord s b.val (lane - 24)) else 0) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    by_cases hc : b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 <;> simp [hc, mul_sub]
  rw [hsplit_dom, mul_sub, ← mul_assoc]
  have hpt (k : Fin 64) : H k = ∑ b : Fin 64, if b.val = k.val then H b else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [show b.val ≠ k.val from fun h => hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hdom_eq : Payment.localSelector x 12 *
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 then
        H b * algebraMap M F (Payment.domainWord s b.val (lane - 24)) else 0) =
      if lane = 24 then low12SaltDomV else 0 := by
    by_cases h24 : lane = 24
    · subst h24
      simp only [↓reduceIte, low12SaltDomV]
      congr 1
      have hdom_false : algebraMap M F (V2Model.FG.domain false) = (0x41530007 : F) := by
        unfold V2Model.FG.domain; simp only [Bool.false_eq_true, ↓reduceIte]; norm_cast
      have hdom_true : algebraMap M F (V2Model.FG.domain true) = (0x41530008 : F) := by
        unfold V2Model.FG.domain; simp only [↓reduceIte]; norm_cast
      have hch29 : Payment.chunk s 29 = 0 := by unfold Payment.chunk Payment.fixed; simp
      have hch32_t : s.transfer = true → Payment.chunk s 32 = 0 := by
        intro h; unfold Payment.chunk Payment.fixed; simp [h]
      dsimp only [recSaltBlkV]
      cases ht : s.transfer
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, hpt 29, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        unfold Payment.domainWord
        by_cases hb29 : b.val = 29
        · simp [hb29, hch29]; left; exact hdom_false
        · simp [hb29, ht]
      · simp only [↓reduceIte, hpt 29, hpt 32, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        unfold Payment.domainWord
        by_cases hb29 : b.val = 29
        · simp [hb29, hch29]; left; exact hdom_false
        · by_cases hb32 : b.val = 32
          · simp [hb29, hb32, ht, hch32_t ht]; left; exact hdom_true
          · simp [hb29, hb32, ht]
    · simp only [ite_eq_right h24]
      have hne0 : lane - 24 ≠ 0 := by omega
      have hzero : (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 then
          H b * algebraMap M F (Payment.domainWord s b.val (lane - 24)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        split_ifs
        · unfold Payment.domainWord; simp [hne0]
        · rfl
      rw [hzero, mul_zero]
  rw [hdom_eq]
  congr 1; congr 1
  have hnodes : nodesV = ∑ b : Fin 64, if Payment.node b.val then H b else 0 := by
    dsimp only [nodesV]; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; unfold Payment.node
    by_cases h1 : 4 ≤ b.val ∧ b.val < 25 <;> by_cases h2 : 33 ≤ b.val ∧ b.val < 57 <;>
      simp [h1, h2] <;> omega
  have hb0_eq : b0V = if s.transfer then H 3 + H 29 + H 32 else H 3 + H 27 + H 28 + H 29 + H 32 := by
    dsimp only [b0V, fixedV, recSaltBlkV]
    cases s.transfer <;> simp <;> ring
  have hsum_k (k : ℕ) (hk : k ∈ ([0, 6, 8, 10, 14] : List ℕ)) :
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunk s b.val ≤ k then H b else 0) =
      (if k = 0 then b0V else if k = 6 then b6V else if k = 8 then b8V
       else if k = 10 then b10V else b14V) := by
    dsimp only [b14V, b10V, b8V, b6V, c6V, c8V, c10V, c14V]
    rw [hb0_eq, hnodes]
    cases ht : s.transfer
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hchunk_cases : ∀ b : Fin 64,
          (if b.val < 57 ∧ Payment.chunk s b.val ≤ k then H b else 0) =
          (if b.val = 3 ∨ b.val = 27 ∨ b.val = 28 ∨ b.val = 29 ∨ b.val = 32 then H b else 0) +
          (if 6 ≤ k ∧ b.val = 26 then H b else 0) +
          (if 8 ≤ k ∧ (b.val = 2 ∨ b.val = 31) then H b else 0) +
          (if 10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val) then H b else 0) +
          (if 14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30) then H b else 0) := by
        intro b
        have hch : Payment.chunk s b.val =
            if b.val = 3 ∨ b.val = 27 ∨ b.val = 28 ∨ b.val = 29 ∨ b.val = 32 then 0
            else if b.val = 26 then 6
            else if b.val = 2 ∨ b.val = 31 then 8
            else if b.val = 0 ∨ Payment.node b.val then 10
            else 14 := by
          unfold Payment.chunk Payment.fixed Payment.node
          simp only [ht, true_and]
          by_cases c1 : b.val = 3 ∨ b.val = 27 ∨ b.val = 28 ∨ b.val = 29 ∨ b.val = 32
          · rw [ite_eq_left (by omega), ite_eq_left c1]
          · rw [ite_eq_right (by omega), ite_eq_right c1]
            by_cases c2 : b.val = 26
            · rw [ite_eq_left c2, ite_eq_left c2]
            · rw [ite_eq_right c2, ite_eq_right c2]
              by_cases c3 : b.val = 2 ∨ b.val = 31
              · rw [ite_eq_left (by omega), ite_eq_left c3]
              · rw [ite_eq_right (by omega), ite_eq_right c3]
        rw [hch]
        by_cases c1 : b.val = 3 ∨ b.val = 27 ∨ b.val = 28 ∨ b.val = 29 ∨ b.val = 32
        · have hn : ¬ Payment.node b.val := by unfold Payment.node; omega
          have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
          have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31)) := by omega
          have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => by
            rcases h.2 with h0 | h0; omega; exact hn h0
          have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30)) := by omega
          simp only [c1, show b.val < 57 by omega, Nat.zero_le, and_self, h2, h3, h4, h5, ↓reduceIte, add_zero]
        · by_cases c2 : b.val = 26
          · have hn : ¬ Payment.node b.val := by unfold Payment.node; omega
            have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31)) := by omega
            have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => by
              rcases h.2 with h0 | h0; omega; exact hn h0
            have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30)) := by omega
            rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c1, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
            by_cases hk6 : 6 ≤ k <;>
              simp only [c2, show (26 : ℕ) < 57 by decide, hk6, true_and, and_true, false_and, and_false, ↓reduceIte, zero_add, add_zero]
          · by_cases c3 : b.val = 2 ∨ b.val = 31
            · have hn : ¬ Payment.node b.val := by unfold Payment.node; omega
              have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
              have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => by
                rcases h.2 with h0 | h0; omega; exact hn h0
              have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30)) := by omega
              by_cases hk8 : 8 ≤ k <;>
                simp only [c1, c2, c3, show b.val < 57 by omega, hk8, true_and, and_true, false_and, and_false, h2, h4, h5, ↓reduceIte, zero_add, add_zero]
            · by_cases c4 : b.val = 0 ∨ Payment.node b.val
              · have hb57 : b.val < 57 := by unfold Payment.node at c4; omega
                have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
                have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31)) := fun h => c3 h.2
                have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30)) := by unfold Payment.node at c4; omega
                by_cases hk10 : 10 ≤ k <;>
                  simp only [c1, c2, c3, c4, hb57, hk10, true_and, and_true, false_and, and_false, h2, h3, h5, ↓reduceIte, zero_add, add_zero]
              · have hc5 : b.val < 57 ↔ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30) := by
                  unfold Payment.node at c4; omega
                have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
                have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31)) := fun h => c3 h.2
                have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => c4 h.2
                by_cases h57 : b.val < 57
                · by_cases hk14 : 14 ≤ k <;>
                    simp only [c1, c2, c3, c4, h57, hc5.mp h57, hk14, true_and, and_true, false_and, and_false, h2, h3, h4, ↓reduceIte, zero_add, add_zero]
                · have hc5n : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30)) := fun h => h57 (hc5.mpr h.2)
                  simp only [c1, c2, c3, c4, h57, false_and, and_false, h2, h3, h4, hc5n, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl (fun b _ => hchunk_cases b)]
      simp only [Finset.sum_add_distrib]
      have hf : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 27 ∨ b.val = 28 ∨ b.val = 29 ∨ b.val = 32 then H b else 0) =
          H 3 + H 27 + H 28 + H 29 + H 32 := by
        rw [hpt 3, hpt 27, hpt 28, hpt 29, hpt 32]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases hm : b.val = 3 ∨ b.val = 27 ∨ b.val = 28 ∨ b.val = 29 ∨ b.val = 32
        · rcases hm with h | h | h | h | h <;> simp [h]
        · push Not at hm; obtain ⟨a1, a2, a3, a4, a5⟩ := hm; simp [a1, a2, a3, a4, a5]
      have h26 : (∑ b : Fin 64, if b.val = 26 then H b else 0) = H 26 := (hpt 26).symm
      have h231 : (∑ b : Fin 64, if b.val = 2 ∨ b.val = 31 then H b else 0) = H 2 + H 31 := by
        rw [hpt 2, hpt 31, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h2 : b.val = 2 <;> by_cases h31 : b.val = 31 <;> simp [h2, h31] <;> omega
      have h0n : (∑ b : Fin 64, if b.val = 0 ∨ Payment.node b.val then H b else 0) =
          H 0 + ∑ b : Fin 64, if Payment.node b.val then H b else 0 := by
        rw [hpt 0, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h0 : b.val = 0
        · simp [h0, Payment.node]
        · simp [h0]
      have h125 : (∑ b : Fin 64, if b.val = 1 ∨ b.val = 25 ∨ b.val = 30 then H b else 0) =
          H 1 + H 25 + H 30 := by
        rw [hpt 1, hpt 25, hpt 30]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases hm : b.val = 1 ∨ b.val = 25 ∨ b.val = 30
        · rcases hm with h | h | h <;> simp [h]
        · push Not at hm; obtain ⟨a1, a2, a3⟩ := hm; simp [a1, a2, a3]
      rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hk :
          k = 0 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 14) with rfl | rfl | rfl | rfl | rfl
      · simp [hf]
      · simp [hf, h26]
      · simp [hf, h26, h231]
      · simp only [show (6:ℕ) ≤ 10 by decide, show (8:ℕ) ≤ 10 by decide, show (10:ℕ) ≤ 10 by decide,
          show ¬ ((14:ℕ) ≤ 10) by decide, show (10:ℕ) ≠ 0 by decide, show (10:ℕ) ≠ 6 by decide,
          show (10:ℕ) ≠ 8 by decide, true_and, false_and, ↓reduceIte, Finset.sum_const_zero,
          add_zero, hf, h26, h231, h0n]
      · simp only [show (6:ℕ) ≤ 14 by decide, show (8:ℕ) ≤ 14 by decide, show (10:ℕ) ≤ 14 by decide,
          show (14:ℕ) ≤ 14 by decide, show (14:ℕ) ≠ 0 by decide, show (14:ℕ) ≠ 6 by decide,
          show (14:ℕ) ≠ 8 by decide, show (14:ℕ) ≠ 10 by decide, true_and, ↓reduceIte, add_zero,
          hf, h26, h231, h0n, h125]
    · simp only [↓reduceIte]
      have hchunk_cases : ∀ b : Fin 64,
          (if b.val < 57 ∧ Payment.chunk s b.val ≤ k then H b else 0) =
          (if b.val = 3 ∨ b.val = 29 ∨ b.val = 32 then H b else 0) +
          (if 6 ≤ k ∧ b.val = 26 then H b else 0) +
          (if 8 ≤ k ∧ (b.val = 2 ∨ b.val = 31 ∨ b.val = 28) then H b else 0) +
          (if 10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val) then H b else 0) +
          (if 14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27) then H b else 0) := by
        intro b
        have hch : Payment.chunk s b.val =
            if b.val = 3 ∨ b.val = 29 ∨ b.val = 32 then 0
            else if b.val = 26 then 6
            else if b.val = 2 ∨ b.val = 31 ∨ b.val = 28 then 8
            else if b.val = 0 ∨ Payment.node b.val then 10
            else 14 := by
          unfold Payment.chunk Payment.fixed Payment.node
          simp only [ht, Bool.true_eq_false, false_and, or_false]
        rw [hch]
        by_cases c1 : b.val = 3 ∨ b.val = 29 ∨ b.val = 32
        · have hn : ¬ Payment.node b.val := by unfold Payment.node; omega
          have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
          have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31 ∨ b.val = 28)) := by omega
          have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => by
            rcases h.2 with h0 | h0; omega; exact hn h0
          have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27)) := by omega
          simp only [c1, show b.val < 57 by omega, Nat.zero_le, and_self, h2, h3, h4, h5, ↓reduceIte, add_zero]
        · by_cases c2 : b.val = 26
          · have hn : ¬ Payment.node b.val := by unfold Payment.node; omega
            have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31 ∨ b.val = 28)) := by omega
            have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => by
              rcases h.2 with h0 | h0; omega; exact hn h0
            have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27)) := by omega
            rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c1, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
            by_cases hk6 : 6 ≤ k <;>
              simp only [c2, show (26 : ℕ) < 57 by decide, hk6, true_and, and_true, false_and, and_false, ↓reduceIte, zero_add, add_zero]
          · by_cases c3 : b.val = 2 ∨ b.val = 31 ∨ b.val = 28
            · have hn : ¬ Payment.node b.val := by unfold Payment.node; omega
              have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
              have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => by
                rcases h.2 with h0 | h0; omega; exact hn h0
              have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27)) := by omega
              by_cases hk8 : 8 ≤ k <;>
                simp only [c1, c2, c3, show b.val < 57 by omega, hk8, true_and, and_true, false_and, and_false, h2, h4, h5, ↓reduceIte, zero_add, add_zero]
            · by_cases c4 : b.val = 0 ∨ Payment.node b.val
              · have hb57 : b.val < 57 := by unfold Payment.node at c4; omega
                have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
                have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31 ∨ b.val = 28)) := fun h => c3 h.2
                have h5 : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27)) := by unfold Payment.node at c4; omega
                by_cases hk10 : 10 ≤ k <;>
                  simp only [c1, c2, c3, c4, hb57, hk10, true_and, and_true, false_and, and_false, h2, h3, h5, ↓reduceIte, zero_add, add_zero]
              · have hc5 : b.val < 57 ↔ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27) := by
                  unfold Payment.node at c4; omega
                have h2 : ¬ (6 ≤ k ∧ b.val = 26) := by omega
                have h3 : ¬ (8 ≤ k ∧ (b.val = 2 ∨ b.val = 31 ∨ b.val = 28)) := fun h => c3 h.2
                have h4 : ¬ (10 ≤ k ∧ (b.val = 0 ∨ Payment.node b.val)) := fun h => c4 h.2
                by_cases h57 : b.val < 57
                · by_cases hk14 : 14 ≤ k <;>
                    simp only [c1, c2, c3, c4, h57, hc5.mp h57, hk14, true_and, and_true, false_and, and_false, h2, h3, h4, ↓reduceIte, zero_add, add_zero]
                · have hc5n : ¬ (14 ≤ k ∧ (b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27)) := fun h => h57 (hc5.mpr h.2)
                  simp only [c1, c2, c3, c4, h57, false_and, and_false, h2, h3, h4, hc5n, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl (fun b _ => hchunk_cases b)]
      simp only [Finset.sum_add_distrib]
      have hf : (∑ b : Fin 64, if b.val = 3 ∨ b.val = 29 ∨ b.val = 32 then H b else 0) =
          H 3 + H 29 + H 32 := by
        rw [hpt 3, hpt 29, hpt 32]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases hm : b.val = 3 ∨ b.val = 29 ∨ b.val = 32
        · rcases hm with h | h | h <;> simp [h]
        · push Not at hm; obtain ⟨a1, a2, a3⟩ := hm; simp [a1, a2, a3]
      have h26 : (∑ b : Fin 64, if b.val = 26 then H b else 0) = H 26 := (hpt 26).symm
      have h231 : (∑ b : Fin 64, if b.val = 2 ∨ b.val = 31 ∨ b.val = 28 then H b else 0) =
          H 2 + H 31 + H 28 := by
        rw [hpt 2, hpt 31, hpt 28]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases hm : b.val = 2 ∨ b.val = 31 ∨ b.val = 28
        · rcases hm with h | h | h <;> simp [h]
        · push Not at hm; obtain ⟨a1, a2, a3⟩ := hm; simp [a1, a2, a3]
      have h0n : (∑ b : Fin 64, if b.val = 0 ∨ Payment.node b.val then H b else 0) =
          H 0 + ∑ b : Fin 64, if Payment.node b.val then H b else 0 := by
        rw [hpt 0, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases h0 : b.val = 0
        · simp [h0, Payment.node]
        · simp [h0]
      have h125 : (∑ b : Fin 64, if b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27 then H b else 0) =
          H 1 + H 25 + H 30 + H 27 := by
        rw [hpt 1, hpt 25, hpt 30, hpt 27]; simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        by_cases hm : b.val = 1 ∨ b.val = 25 ∨ b.val = 30 ∨ b.val = 27
        · rcases hm with h | h | h | h <;> simp [h]
        · push Not at hm; obtain ⟨a1, a2, a3, a4⟩ := hm; simp [a1, a2, a3, a4]
      rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hk :
          k = 0 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 14) with rfl | rfl | rfl | rfl | rfl
      · simp [hf]
      · simp [hf, h26]
      · simp [hf, h26, h231]
      · simp only [show (6:ℕ) ≤ 10 by decide, show (8:ℕ) ≤ 10 by decide, show (10:ℕ) ≤ 10 by decide,
          show ¬ ((14:ℕ) ≤ 10) by decide, show (10:ℕ) ≠ 0 by decide, show (10:ℕ) ≠ 6 by decide,
          show (10:ℕ) ≠ 8 by decide, true_and, false_and, ↓reduceIte, Finset.sum_const_zero,
          add_zero, hf, h26, h231, h0n]
      · simp only [show (6:ℕ) ≤ 14 by decide, show (8:ℕ) ≤ 14 by decide, show (10:ℕ) ≤ 14 by decide,
          show (14:ℕ) ≤ 14 by decide, show (14:ℕ) ≠ 0 by decide, show (14:ℕ) ≠ 6 by decide,
          show (14:ℕ) ≠ 8 by decide, show (14:ℕ) ≠ 10 by decide, true_and, ↓reduceIte, add_zero,
          hf, h26, h231, h0n, h125]
  have hchunk_step (b : Fin 64) : Payment.chunk s b.val ∈ ([0, 6, 8, 10, 14] : List ℕ) := by
    unfold Payment.chunk; split_ifs <;> decide
  have heq_k (k : ℕ) (hiff : ∀ b : Fin 64, Payment.chunk s b.val ≤ lane - 24 ↔ Payment.chunk s b.val ≤ k) :
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunk s b.val ≤ lane - 24 then H b else 0) =
      (∑ b : Fin 64, if b.val < 57 ∧ Payment.chunk s b.val ≤ k then H b else 0) := by
    apply Finset.sum_congr rfl; intro b _; simp [hiff b]
  split_ifs with c6 c8 c10 c14
  · rw [heq_k 0 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
      hsum_k 0 (by decide)]; rfl
  · rw [heq_k 6 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
      hsum_k 6 (by decide)]; rfl
  · rw [heq_k 8 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
      hsum_k 8 (by decide)]; rfl
  · rw [heq_k 10 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
      hsum_k 10 (by decide)]; rfl
  · rw [heq_k 14 (fun b => by have := hchunk_step b; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega),
      hsum_k 14 (by decide)]; rfl

set_option maxHeartbeats 800000 in
theorem add_schedule_lanes_24_refines (packed : Array Quintic 24#usize) (f : ℕ → F)
    (hpack : PackedOK packed f) (s : Payment.Statement) (variant : Variant24)
    (hvar : match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false)
    (z : Array Quintic 24#usize) (zf : Payment.State)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x) :
    ∃ out, add_schedule_lanes_24 packed variant z sel = Result.ok out ∧
      PackedOK out (fun lane => f lane + schedLane s x zf lane) := by
  have rh (k : Usize) (hk : k.val < 64) :
      ∃ q, Array.index_usize sel.high k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.blockSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.high k hq, cq, vq⟩
  have rl (k : Usize) (hk : k.val < 16) :
      ∃ q, Array.index_usize sel.low k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.localSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.2 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.low k hq, cq, vq⟩
  have rz (k : Usize) (hk : k.val < 24) :
      ∃ q, Array.index_usize z k = Result.ok q ∧ CanonF q ∧ absF q = zf k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hz k.val hk
    exact ⟨q, array_index_of_getElem? z k hq, cq, vq⟩
  obtain ⟨nodes, enodes, cnodes, vnodes⟩ :=
    sum_high_two_refines hsel 4#usize 25#usize 33#usize 57#usize
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h0, eh0, ch0, vh0⟩ := rh 0#usize (by decide)
  obtain ⟨h1, eh1, ch1, vh1⟩ := rh 1#usize (by decide)
  obtain ⟨fc1, efc1, cfc1, vfc1⟩ := f_add h0 h1 ch0 ch1
  obtain ⟨h25, eh25, ch25, vh25⟩ := rh 25#usize (by decide)
  obtain ⟨fc2, efc2, cfc2, vfc2⟩ := f_add fc1 h25 cfc1 ch25
  obtain ⟨h30, eh30, ch30, vh30⟩ := rh 30#usize (by decide)
  obtain ⟨fc, efc, cfc, vfc⟩ := f_add fc2 h30 cfc2 ch30
  have hvar_split : ∃ tFirst fixed recSaltBlk c8t c14t,
      (match (generalizing := false) variant with
      | .PrivateTransfer => do
          let q6 ← Array.index_usize sel.high 27#usize
          let q7 ← Array.index_usize sel.high 3#usize
          let q8 ← Array.index_usize sel.high 32#usize
          let q9 ← Array.index_usize sel.high 28#usize
          Result.ok (q6, q7, q8, q9, q6)
      | .Withdrawal => do
          let q6 ← Array.index_usize sel.high 3#usize
          let q7 ← Array.index_usize sel.high 27#usize
          let q8 ← Quintic.add q6 q7
          let q9 ← Array.index_usize sel.high 28#usize
          let q10 ← Quintic.add q8 q9
          let q11 ← Array.index_usize sel.high 32#usize
          let q12 ← Quintic.add q10 q11
          Result.ok (Quintic.ZERO, q12, Quintic.ZERO, Quintic.ZERO, Quintic.ZERO)) =
        Result.ok (tFirst, fixed, recSaltBlk, c8t, c14t) ∧
      CanonF tFirst ∧ CanonF fixed ∧ CanonF recSaltBlk ∧ CanonF c8t ∧ CanonF c14t ∧
      absF tFirst = (if s.transfer then Payment.blockSelector x 27 else 0) ∧
      absF fixed = (if s.transfer then
        Payment.blockSelector x 3
        else Payment.blockSelector x 3 + Payment.blockSelector x 27 +
          Payment.blockSelector x 28 + Payment.blockSelector x 32) ∧
      absF recSaltBlk = (if s.transfer then Payment.blockSelector x 32 else 0) ∧
      absF c8t = (if s.transfer then Payment.blockSelector x 28 else 0) ∧
      absF c14t = (if s.transfer then Payment.blockSelector x 27 else 0) := by
    cases variant
    · dsimp only at hvar
      obtain ⟨h27, eh27, ch27, vh27⟩ := rh 27#usize (by decide)
      obtain ⟨h3, eh3, ch3, vh3⟩ := rh 3#usize (by decide)
      obtain ⟨h32, eh32, ch32, vh32⟩ := rh 32#usize (by decide)
      obtain ⟨h28, eh28, ch28, vh28⟩ := rh 28#usize (by decide)
      refine ⟨h27, h3, h32, h28, h27, ?_, ch27, ch3, ch32, ch28, ch27, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [eh27, eh3, eh32, eh28, bind_ok]
      · simp [hvar, vh27]
      · simp [hvar, vh3]
      · simp [hvar, vh32]
      · simp [hvar, vh28]
      · simp [hvar, vh27]
    · dsimp only at hvar
      obtain ⟨h3, eh3, ch3, vh3⟩ := rh 3#usize (by decide)
      obtain ⟨h27, eh27, ch27, vh27⟩ := rh 27#usize (by decide)
      obtain ⟨fa, efa, cfa, vfa⟩ := f_add h3 h27 ch3 ch27
      obtain ⟨h28, eh28, ch28, vh28⟩ := rh 28#usize (by decide)
      obtain ⟨fb, efb, cfb, vfb⟩ := f_add fa h28 cfa ch28
      obtain ⟨h32, eh32, ch32, vh32⟩ := rh 32#usize (by decide)
      obtain ⟨fd, efd, cfd, vfd⟩ := f_add fb h32 cfb ch32
      refine ⟨Quintic.ZERO, fd, Quintic.ZERO, Quintic.ZERO, Quintic.ZERO, ?_,
        canon_quintic_zero, cfd, canon_quintic_zero, canon_quintic_zero, canon_quintic_zero,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [eh3, eh27, efa, eh28, efb, eh32, efd, bind_ok]
      · simp [hvar, absF_zero]
      · simp [hvar, vfd, vfb, vfa, vh3, vh27, vh28, vh32]
      · simp [hvar, absF_zero]
      · simp [hvar, absF_zero]
      · simp [hvar, absF_zero]
  obtain ⟨tFirst, fixed, recSaltBlk, c8t, c14t, evar,
    ctFirst, cfixed, crecSaltBlk, cc8t, cc14t,
    vtFirst, vfixed, vrecSaltBlk, vc8t, vc14t⟩ := hvar_split
  obtain ⟨l0, el0, cl0, vl0⟩ := rl 0#usize (by decide)
  obtain ⟨pLow0, epLow0, hpLow0_v, hpLow0_b⟩ := build_multiplier l0 cl0
  obtain ⟨q7, eq7, cq7, vq7⟩ := f_add fc tFirst cfc ctFirst
  obtain ⟨q8, eq8, cq8, vq8⟩ := f_add q7 fixed cq7 cfixed
  obtain ⟨fullInit, efullInit, cfullInit, vfullInit⟩ := prepared_mul pLow0 q8 hpLow0_b cq8
  obtain ⟨nodeInit, enodeInit, cnodeInit, vnodeInit⟩ := prepared_mul pLow0 nodes hpLow0_b cnodes
  obtain ⟨h4, eh4, ch4, vh4⟩ := rh 4#usize (by decide)
  obtain ⟨inLeaf, einLeaf, cinLeaf, vinLeaf⟩ := prepared_mul pLow0 h4 hpLow0_b ch4
  obtain ⟨h33, eh33, ch33, vh33⟩ := rh 33#usize (by decide)
  obtain ⟨outLeaf, eoutLeaf, coutLeaf, voutLeaf⟩ := prepared_mul pLow0 h33 hpLow0_b ch33
  obtain ⟨pairLeaf, epairLeaf, cpairLeaf, vpairLeaf⟩ := f_add inLeaf outLeaf cinLeaf coutLeaf
  have hright_split : ∃ pRight outLeafOcc,
      (match (generalizing := false) variant with
      | .PrivateTransfer => do
          let p ← Prepared.new fullInit
          Result.ok (p, outLeaf)
      | .Withdrawal => do
          let q11 ← Quintic.add fullInit outLeaf
          let p ← Prepared.new q11
          Result.ok (p, Quintic.ZERO)) = Result.ok (pRight, outLeafOcc) ∧
      CanonF outLeafOcc ∧
      (∀ q, CanonF q → ∃ r, Prepared.mul pRight q = Result.ok r ∧ CanonF r ∧
        absF r = (if s.transfer then absF fullInit else absF fullInit + absF outLeaf) * absF q) ∧
      absF outLeafOcc = (if s.transfer then absF outLeaf else 0) := by
    cases variant
    · dsimp only at hvar
      obtain ⟨p, ep, hp_v, hp_b⟩ := build_multiplier fullInit cfullInit
      refine ⟨p, outLeaf, by simp only [ep, bind_ok], coutLeaf, ?_, ?_⟩
      · intro q cq
        obtain ⟨r, er, cr, vr⟩ := prepared_mul p q hp_b cq
        exact ⟨r, er, cr, by simp [hvar, vr, hp_v]; ring⟩
      · simp [hvar]
    · dsimp only at hvar
      obtain ⟨q11, eq11, cq11, vq11⟩ := f_add fullInit outLeaf cfullInit coutLeaf
      obtain ⟨p, ep, hp_v, hp_b⟩ := build_multiplier q11 cq11
      refine ⟨p, Quintic.ZERO, by simp only [eq11, ep, bind_ok], canon_quintic_zero, ?_, ?_⟩
      · intro q cq
        obtain ⟨r, er, cr, vr⟩ := prepared_mul p q hp_b cq
        exact ⟨r, er, cr, by simp [hvar, vr, hp_v, vq11]; ring⟩
      · simp [hvar, absF_zero]
  obtain ⟨pRight, outLeafOcc, eright, coutLeafOcc, hpRight_mul, voutLeafOcc⟩ := hright_split
  obtain ⟨fnSum, efnSum, cfnSum, vfnSum⟩ := f_add fullInit nodeInit cfullInit cnodeInit
  obtain ⟨pFullNode, epFullNode, hpFullNode_v, hpFullNode_b⟩ := build_multiplier fnSum cfnSum
  obtain ⟨q12, eq12, cq12, vq12⟩ := f_add h1 h30 ch1 ch30
  obtain ⟨noteFirst, enoteFirst, cnoteFirst, vnoteFirst⟩ := f_add q12 tFirst cq12 ctFirst
  obtain ⟨q13, eq13, cq13, vq13⟩ := scale h0 aspis_statement.spend.DOMAIN_OWNER_KEY ch0
    (by unfold CanonM31 aspis_statement.spend.DOMAIN_OWNER_KEY p; decide)
  obtain ⟨q14, eq14, cq14, vq14⟩ := scale noteFirst aspis_statement.spend.DOMAIN_NOTE cnoteFirst
    (by unfold CanonM31 aspis_statement.spend.DOMAIN_NOTE p; decide)
  obtain ⟨q15, eq15, cq15, vq15⟩ := f_add q13 q14 cq13 cq14
  obtain ⟨q16, eq16, cq16, vq16⟩ := scale h25 aspis_statement.spend.DOMAIN_NULLIFIER ch25
    (by unfold CanonM31 aspis_statement.spend.DOMAIN_NULLIFIER p; decide)
  obtain ⟨domQ, edomQ, cdomQ, vdomQ⟩ := f_add q15 q16 cq15 cq16
  obtain ⟨q17, eq17, cq17, vq17⟩ := scale h0 10#u32 ch0 (by unfold CanonM31 p; decide)
  obtain ⟨q18, eq18, cq18, vq18⟩ := scale noteFirst 22#u32 cnoteFirst (by unfold CanonM31 p; decide)
  obtain ⟨q19, eq19, cq19, vq19⟩ := f_add q17 q18 cq17 cq18
  obtain ⟨q20, eq20, cq20, vq20⟩ := scale h25 20#u32 ch25 (by unfold CanonM31 p; decide)
  obtain ⟨lenQ, elenQ, clenQ, vlenQ⟩ := f_add q19 q20 cq19 cq20
  obtain ⟨low0Dom, elow0Dom, clow0Dom, vlow0Dom⟩ := prepared_mul pLow0 domQ hpLow0_b cdomQ
  obtain ⟨low0Len, elow0Len, clow0Len, vlow0Len⟩ := prepared_mul pLow0 lenQ hpLow0_b clenQ
  obtain ⟨z22, ez22, cz22, vz22⟩ := rz 22#usize (by decide)
  obtain ⟨q22, eq22, cq22, vq22⟩ := f_mul inLeaf z22 cinLeaf cz22
  obtain ⟨lane22Adj, elane22Adj, clane22Adj, vlane22Adj⟩ := f_add q22 outLeafOcc cq22 coutLeafOcc
  obtain ⟨q23, eq23, cq23, vq23⟩ := scale nodeInit
    aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK cnodeInit
    (by unfold CanonM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK p; decide)
  obtain ⟨lane23Tweak, elane23Tweak, clane23Tweak, vlane23Tweak⟩ := f_add q23 pairLeaf cq23 cpairLeaf
  -- Groups 0..5
  obtain ⟨p0old, hp0old, cp0old, vp0old⟩ := hpack 0
  obtain ⟨s1, q25, es1, eq25, cq25, vq25⟩ := pack_base4_range_ok z zf hz 0#usize 4#usize (by decide) (by decide)
  obtain ⟨q26, eq26, cq26, vq26⟩ := prepared_mul pFullNode q25 hpFullNode_b cq25
  obtain ⟨q27, eq27, cq27, vq27⟩ := f_add p0old q26 cp0old cq26
  obtain ⟨pk1, epk1, gpk1_eq, gpk1_ne⟩ := array_update_ok packed 0#usize q27 (by decide)
  obtain ⟨p1old, hp1old, cp1old, vp1old⟩ := hpack 1
  obtain ⟨s2, q29, es2, eq29, cq29, vq29⟩ := pack_base4_range_ok z zf hz 4#usize 8#usize (by decide) (by decide)
  obtain ⟨q30, eq30, cq30, vq30⟩ := prepared_mul pFullNode q29 hpFullNode_b cq29
  obtain ⟨q31, eq31, cq31, vq31⟩ := f_add p1old q30 cp1old cq30
  obtain ⟨pk2, epk2, gpk2_eq, gpk2_ne⟩ := array_update_ok pk1 1#usize q31 (by decide)
  obtain ⟨p2old, hp2old, cp2old, vp2old⟩ := hpack 2
  obtain ⟨z8, ez8, cz8, vz8⟩ := rz 8#usize (by decide)
  obtain ⟨z9, ez9, cz9, vz9⟩ := rz 9#usize (by decide)
  obtain ⟨q35, eq35, cq35, vq35⟩ := pack_four_val z8 z9 Quintic.ZERO Quintic.ZERO cz8 cz9 canon_quintic_zero canon_quintic_zero
  obtain ⟨q36, eq36, cq36, vq36⟩ := prepared_mul pFullNode q35 hpFullNode_b cq35
  obtain ⟨q37, eq37, cq37, vq37⟩ := f_add p2old q36 cp2old cq36
  obtain ⟨z10, ez10, cz10, vz10⟩ := rz 10#usize (by decide)
  obtain ⟨z11, ez11, cz11, vz11⟩ := rz 11#usize (by decide)
  obtain ⟨q40, eq40, cq40, vq40⟩ := pack_four_val Quintic.ZERO Quintic.ZERO z10 z11 canon_quintic_zero canon_quintic_zero cz10 cz11
  obtain ⟨q41, eq41, cq41, vq41⟩ := hpRight_mul q40 cq40
  obtain ⟨q42, eq42, cq42, vq42⟩ := f_add q37 q41 cq37 cq41
  obtain ⟨pk3, epk3, gpk3_eq, gpk3_ne⟩ := array_update_ok pk2 2#usize q42 (by decide)
  obtain ⟨p3old, hp3old, cp3old, vp3old⟩ := hpack 3
  obtain ⟨s5, q44, es5, eq44, cq44, vq44⟩ := pack_base4_range_ok z zf hz 12#usize 16#usize (by decide) (by decide)
  obtain ⟨q45, eq45, cq45, vq45⟩ := hpRight_mul q44 cq44
  obtain ⟨q46, eq46, cq46, vq46⟩ := f_add p3old q45 cp3old cq45
  obtain ⟨q47, eq47, cq47, vq47⟩ := pack_four_val Quintic.ZERO Quintic.ZERO low0Dom low0Len canon_quintic_zero canon_quintic_zero clow0Dom clow0Len
  obtain ⟨q48, eq48, cq48, vq48⟩ := f_sub q46 q47 cq46 cq47
  obtain ⟨pk4, epk4, gpk4_eq, gpk4_ne⟩ := array_update_ok pk3 3#usize q48 (by decide)
  obtain ⟨p4old, hp4old, cp4old, vp4old⟩ := hpack 4
  obtain ⟨s7, q50, es7, eq50, cq50, vq50⟩ := pack_base4_range_ok z zf hz 16#usize 20#usize (by decide) (by decide)
  obtain ⟨q51, eq51, cq51, vq51⟩ := hpRight_mul q50 cq50
  obtain ⟨q52, eq52, cq52, vq52⟩ := f_add p4old q51 cp4old cq51
  obtain ⟨pk5, epk5, gpk5_eq, gpk5_ne⟩ := array_update_ok pk4 4#usize q52 (by decide)
  obtain ⟨p5old, hp5old, cp5old, vp5old⟩ := hpack 5
  obtain ⟨s8, q54, es8, eq54, cq54, vq54⟩ := pack_base4_range_ok z zf hz 20#usize 24#usize (by decide) (by decide)
  obtain ⟨q55, eq55, cq55, vq55⟩ := prepared_mul pFullNode q54 hpFullNode_b cq54
  obtain ⟨q56, eq56, cq56, vq56⟩ := f_add p5old q55 cp5old cq55
  obtain ⟨q57, eq57, cq57, vq57⟩ := pack_four_val Quintic.ZERO Quintic.ZERO lane22Adj lane23Tweak canon_quintic_zero canon_quintic_zero clane22Adj clane23Tweak
  obtain ⟨q58, eq58, cq58, vq58⟩ := f_sub q56 q57 cq56 cq57
  obtain ⟨pk6, epk6, gpk6_eq, gpk6_ne⟩ := array_update_ok pk5 5#usize q58 (by decide)
  -- Chunk selectors & Groups 6..11
  obtain ⟨h26, eh26, ch26, vh26⟩ := rh 26#usize (by decide)
  obtain ⟨h2, eh2, ch2, vh2⟩ := rh 2#usize (by decide)
  obtain ⟨h31, eh31, ch31, vh31⟩ := rh 31#usize (by decide)
  obtain ⟨q61, eq61, cq61, vq61⟩ := f_add h2 h31 ch2 ch31
  obtain ⟨c8, ec8, cc8, vc8⟩ := f_add q61 c8t cq61 cc8t
  obtain ⟨c10, ec10, cc10, vc10⟩ := f_add h0 nodes ch0 cnodes
  obtain ⟨q62, eq62, cq62, vq62⟩ := f_add h1 h25 ch1 ch25
  obtain ⟨q63, eq63, cq63, vq63⟩ := f_add q62 h30 cq62 ch30
  obtain ⟨c14, ec14, cc14, vc14⟩ := f_add q63 c14t cq63 cc14t
  obtain ⟨h29, eh29, ch29, vh29⟩ := rh 29#usize (by decide)
  obtain ⟨q65, eq65, cq65, vq65⟩ := f_add fixed h29 cfixed ch29
  obtain ⟨b0, eb0, cb0, vb0⟩ := f_add q65 recSaltBlk cq65 crecSaltBlk
  obtain ⟨b6, eb6, cb6, vb6⟩ := f_add b0 h26 cb0 ch26
  obtain ⟨b8, eb8, cb8, vb8⟩ := f_add b6 c8 cb6 cc8
  obtain ⟨b10, eb10, cb10, vb10⟩ := f_add b8 c10 cb8 cc10
  obtain ⟨b14, eb14, cb14, vb14⟩ := f_add b10 c14 cb10 cc14
  obtain ⟨l12, el12, cl12, vl12⟩ := rl 12#usize (by decide)
  obtain ⟨pl12, epl12, hpl12_v, hpl12_b⟩ := build_multiplier l12 cl12
  obtain ⟨s0, es0, cs0, vs0⟩ := prepared_mul pl12 b0 hpl12_b cb0
  obtain ⟨s11, es11, cs11, vs11⟩ := prepared_mul pl12 b6 hpl12_b cb6
  obtain ⟨s21, es21, cs21, vs21⟩ := prepared_mul pl12 b8 hpl12_b cb8
  obtain ⟨s31, es31, cs31, vs31⟩ := prepared_mul pl12 b10 hpl12_b cb10
  obtain ⟨q67, eq67, cq67, vq67⟩ := prepared_mul pl12 b14 hpl12_b cb14
  obtain ⟨s41, es41, hs41_v, hs41_b⟩ := build_multiplier q67 cq67
  obtain ⟨q68, eq68, cq68, vq68⟩ := scale h29 aspis_statement.poseidon24.DOMAIN_CHANGE_SALT ch29
    (by unfold CanonM31 aspis_statement.poseidon24.DOMAIN_CHANGE_SALT p; decide)
  obtain ⟨q69, eq69, cq69, vq69⟩ := scale recSaltBlk aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT crecSaltBlk
    (by unfold CanonM31 aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT p; decide)
  obtain ⟨saltDom, esaltDom, csaltDom, vsaltDom⟩ := f_add q68 q69 cq68 cq69
  obtain ⟨low12SaltDom, elow12SaltDom, clow12SaltDom, vlow12SaltDom⟩ := prepared_mul pl12 saltDom hpl12_b csaltDom
  obtain ⟨p6old, hp6old, cp6old, vp6old⟩ := hpack 6
  have eq71_s1 : pack_base4 s1 = Result.ok q25 := eq25
  obtain ⟨q72, eq72, cq72, vq72⟩ := f_mul s0 q25 cs0 cq25
  obtain ⟨q73, eq73, cq73, vq73⟩ := f_add p6old q72 cp6old cq72
  obtain ⟨q74, eq74, cq74, vq74⟩ := pack_four_val low12SaltDom Quintic.ZERO Quintic.ZERO Quintic.ZERO
    clow12SaltDom canon_quintic_zero canon_quintic_zero canon_quintic_zero
  obtain ⟨q75, eq75, cq75, vq75⟩ := f_sub q73 q74 cq73 cq74
  obtain ⟨pk7, epk7, gpk7_eq, gpk7_ne⟩ := array_update_ok pk6 6#usize q75 (by decide)
  obtain ⟨p7old, hp7old, cp7old, vp7old⟩ := hpack 7
  obtain ⟨z4, ez4, cz4, vz4⟩ := rz 4#usize (by decide)
  obtain ⟨z5, ez5, cz5, vz5⟩ := rz 5#usize (by decide)
  obtain ⟨q79, eq79, cq79, vq79⟩ := pack_four_val z4 z5 Quintic.ZERO Quintic.ZERO cz4 cz5 canon_quintic_zero canon_quintic_zero
  obtain ⟨q80, eq80, cq80, vq80⟩ := f_mul s0 q79 cs0 cq79
  obtain ⟨q81, eq81, cq81, vq81⟩ := f_add p7old q80 cp7old cq80
  obtain ⟨z6, ez6, cz6, vz6⟩ := rz 6#usize (by decide)
  obtain ⟨z7, ez7, cz7, vz7⟩ := rz 7#usize (by decide)
  obtain ⟨q84, eq84, cq84, vq84⟩ := pack_four_val Quintic.ZERO Quintic.ZERO z6 z7 canon_quintic_zero canon_quintic_zero cz6 cz7
  obtain ⟨q85, eq85, cq85, vq85⟩ := f_mul s11 q84 cs11 cq84
  obtain ⟨q86, eq86, cq86, vq86⟩ := f_add q81 q85 cq81 cq85
  obtain ⟨pk8, epk8, gpk8_eq, gpk8_ne⟩ := array_update_ok pk7 7#usize q86 (by decide)
  obtain ⟨p8old, hp8old, cp8old, vp8old⟩ := hpack 8
  obtain ⟨q89, eq89, cq89, vq89⟩ := f_mul s21 q35 cs21 cq35
  obtain ⟨q90, eq90, cq90, vq90⟩ := f_add p8old q89 cp8old cq89
  obtain ⟨q92, eq92, cq92, vq92⟩ := f_mul s31 q40 cs31 cq40
  obtain ⟨q93, eq93, cq93, vq93⟩ := f_add q90 q92 cq90 cq92
  obtain ⟨pk9, epk9, gpk9_eq, gpk9_ne⟩ := array_update_ok pk8 8#usize q93 (by decide)
  obtain ⟨p9old, hp9old, cp9old, vp9old⟩ := hpack 9
  obtain ⟨z12, ez12, cz12, vz12⟩ := rz 12#usize (by decide)
  obtain ⟨z13, ez13, cz13, vz13⟩ := rz 13#usize (by decide)
  obtain ⟨q97, eq97, cq97, vq97⟩ := pack_four_val z12 z13 Quintic.ZERO Quintic.ZERO cz12 cz13 canon_quintic_zero canon_quintic_zero
  obtain ⟨q98, eq98, cq98, vq98⟩ := f_mul s31 q97 cs31 cq97
  obtain ⟨q99, eq99, cq99, vq99⟩ := f_add p9old q98 cp9old cq98
  obtain ⟨z14, ez14, cz14, vz14⟩ := rz 14#usize (by decide)
  obtain ⟨z15, ez15, cz15, vz15⟩ := rz 15#usize (by decide)
  obtain ⟨q102, eq102, cq102, vq102⟩ := pack_four_val Quintic.ZERO Quintic.ZERO z14 z15 canon_quintic_zero canon_quintic_zero cz14 cz15
  obtain ⟨q103, eq103, cq103, vq103⟩ := prepared_mul s41 q102 hs41_b cq102
  obtain ⟨q104, eq104, cq104, vq104⟩ := f_add q99 q103 cq99 cq103
  obtain ⟨pk10, epk10, gpk10_eq, gpk10_ne⟩ := array_update_ok pk9 9#usize q104 (by decide)
  obtain ⟨p10old, hp10old, cp10old, vp10old⟩ := hpack 10
  obtain ⟨q107, eq107, cq107, vq107⟩ := prepared_mul s41 q50 hs41_b cq50
  obtain ⟨q108, eq108, cq108, vq108⟩ := f_add p10old q107 cp10old cq107
  obtain ⟨pk11, epk11, gpk11_eq, gpk11_ne⟩ := array_update_ok pk10 10#usize q108 (by decide)
  obtain ⟨p11old, hp11old, cp11old, vp11old⟩ := hpack 11
  obtain ⟨q111, eq111, cq111, vq111⟩ := prepared_mul s41 q54 hs41_b cq54
  obtain ⟨q112, eq112, cq112, vq112⟩ := f_add p11old q111 cp11old cq111
  obtain ⟨pk12, epk12, gpk12_eq, gpk12_ne⟩ := array_update_ok pk11 11#usize q112 (by decide)
  -- Index reads along the chain pk0..pk11
  have hr0 : Array.index_usize packed 0#usize = Result.ok p0old := array_index_of_getElem? packed 0#usize hp0old
  have hr1 : Array.index_usize pk1 1#usize = Result.ok p1old := array_index_of_getElem? pk1 1#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk1_ne 1 (by decide)]; exact hp1old)
  have hr2 : Array.index_usize pk2 2#usize = Result.ok p2old := array_index_of_getElem? pk2 2#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk2_ne 2 (by decide), gpk1_ne 2 (by decide)]; exact hp2old)
  have hr3 : Array.index_usize pk3 3#usize = Result.ok p3old := array_index_of_getElem? pk3 3#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk3_ne 3 (by decide), gpk2_ne 3 (by decide), gpk1_ne 3 (by decide)]; exact hp3old)
  have hr4 : Array.index_usize pk4 4#usize = Result.ok p4old := array_index_of_getElem? pk4 4#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk4_ne 4 (by decide), gpk3_ne 4 (by decide), gpk2_ne 4 (by decide), gpk1_ne 4 (by decide)]; exact hp4old)
  have hr5 : Array.index_usize pk5 5#usize = Result.ok p5old := array_index_of_getElem? pk5 5#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk5_ne 5 (by decide), gpk4_ne 5 (by decide), gpk3_ne 5 (by decide), gpk2_ne 5 (by decide), gpk1_ne 5 (by decide)]; exact hp5old)
  have hr6 : Array.index_usize pk6 6#usize = Result.ok p6old := array_index_of_getElem? pk6 6#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk6_ne 6 (by decide), gpk5_ne 6 (by decide), gpk4_ne 6 (by decide), gpk3_ne 6 (by decide), gpk2_ne 6 (by decide), gpk1_ne 6 (by decide)]; exact hp6old)
  have hr7 : Array.index_usize pk7 7#usize = Result.ok p7old := array_index_of_getElem? pk7 7#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk7_ne 7 (by decide), gpk6_ne 7 (by decide), gpk5_ne 7 (by decide), gpk4_ne 7 (by decide), gpk3_ne 7 (by decide), gpk2_ne 7 (by decide), gpk1_ne 7 (by decide)]; exact hp7old)
  have hr8 : Array.index_usize pk8 8#usize = Result.ok p8old := array_index_of_getElem? pk8 8#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk8_ne 8 (by decide), gpk7_ne 8 (by decide), gpk6_ne 8 (by decide), gpk5_ne 8 (by decide), gpk4_ne 8 (by decide), gpk3_ne 8 (by decide), gpk2_ne 8 (by decide), gpk1_ne 8 (by decide)]; exact hp8old)
  have hr9 : Array.index_usize pk9 9#usize = Result.ok p9old := array_index_of_getElem? pk9 9#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk9_ne 9 (by decide), gpk8_ne 9 (by decide), gpk7_ne 9 (by decide), gpk6_ne 9 (by decide), gpk5_ne 9 (by decide), gpk4_ne 9 (by decide), gpk3_ne 9 (by decide), gpk2_ne 9 (by decide), gpk1_ne 9 (by decide)]; exact hp9old)
  have hr10 : Array.index_usize pk10 10#usize = Result.ok p10old := array_index_of_getElem? pk10 10#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk10_ne 10 (by decide), gpk9_ne 10 (by decide), gpk8_ne 10 (by decide), gpk7_ne 10 (by decide), gpk6_ne 10 (by decide), gpk5_ne 10 (by decide), gpk4_ne 10 (by decide), gpk3_ne 10 (by decide), gpk2_ne 10 (by decide), gpk1_ne 10 (by decide)]; exact hp10old)
  have hr11 : Array.index_usize pk11 11#usize = Result.ok p11old := array_index_of_getElem? pk11 11#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gpk11_ne 11 (by decide), gpk10_ne 11 (by decide), gpk9_ne 11 (by decide), gpk8_ne 11 (by decide), gpk7_ne 11 (by decide), gpk6_ne 11 (by decide), gpk5_ne 11 (by decide), gpk4_ne 11 (by decide), gpk3_ne 11 (by decide), gpk2_ne 11 (by decide), gpk1_ne 11 (by decide)]; exact hp11old)
  refine ⟨pk12, ?_, ?_⟩
  · unfold add_schedule_lanes_24
    cases hvv : variant <;> simp only [hvv] at evar eright <;>
    · simp only [bind_lift, enodes, eh0, eh1, efc1, eh25, efc2, eh30, efc, evar, bind_ok,
        Aeneas.Std.uncurry]
      simp only [bind_lift, el0, epLow0, eq7, eq8, efullInit, enodeInit, eh4, einLeaf, eh33,
        eoutLeaf, epairLeaf, eright, efnSum, epFullNode, eq12, enoteFirst, eq13, eq14, eq15,
        eq16, edomQ, eq17, eq18, eq19, eq20, elenQ, elow0Dom, elow0Len, ez22, eq22, elane22Adj,
        eq23, elane23Tweak, hr0, es1, eq25, eq26, eq27, epk1, hr1, es2, eq29, eq30, eq31, epk2,
        hr2, ez8, ez9, eq35, eq36, eq37, ez10, ez11, eq40, eq41, eq42, epk3, hr3, es5, eq44,
        eq45, eq46, eq47, eq48, epk4, hr4, es7, eq50, eq51, eq52, epk5, hr5, es8, eq54, eq55,
        eq56, eq57, eq58, epk6, bind_ok, Aeneas.Std.uncurry]
      simp only [bind_lift, eh26, eh2, eh31, eq61, ec8, ec10, eq62, eq63, ec14, eh29, eq65, eb0,
        eb6, eb8, eb10, eb14, el12, epl12, es0, es11, es21, es31, eq67, es41, eq68, eq69,
        esaltDom, elow12SaltDom, hr6, eq71_s1, eq72, eq73, eq74, eq75, epk7, hr7, ez4, ez5, eq79,
        eq80, eq81, ez6, ez7, eq84, eq85, eq86, epk8, hr8, eq89, eq90, eq92, eq93, epk9, hr9,
        ez12, ez13, eq97, eq98, eq99, ez14, ez15, eq102, eq103, eq104, epk10, hr10, eq107,
        eq108, epk11, hr11, eq111, eq112, epk12, bind_ok]
  · have hconst_owner : algebraMap M F (absM31 aspis_statement.spend.DOMAIN_OWNER_KEY) = (0x41530001 : F) := by
      unfold aspis_statement.spend.DOMAIN_OWNER_KEY absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_note : algebraMap M F (absM31 aspis_statement.spend.DOMAIN_NOTE) = (0x41530003 : F) := by
      unfold aspis_statement.spend.DOMAIN_NOTE absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_null : algebraMap M F (absM31 aspis_statement.spend.DOMAIN_NULLIFIER) = (0x41530002 : F) := by
      unfold aspis_statement.spend.DOMAIN_NULLIFIER absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_tweak : algebraMap M F (absM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK) = (0x41531005 : F) := by
      unfold aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_chg : algebraMap M F (absM31 aspis_statement.poseidon24.DOMAIN_CHANGE_SALT) = (0x41530007 : F) := by
      unfold aspis_statement.poseidon24.DOMAIN_CHANGE_SALT absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_rec : algebraMap M F (absM31 aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT) = (0x41530008 : F) := by
      unfold aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_10 : algebraMap M F (absM31 10#u32) = (10 : F) := by
      unfold absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_20 : algebraMap M F (absM31 20#u32) = (20 : F) := by
      unfold absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    have hconst_22 : algebraMap M F (absM31 22#u32) = (22 : F) := by
      unfold absM31; simp only [UScalar.ofNatCore_val_eq, map_natCast]; norm_num
    let H : Fin 64 → F := fun b => Payment.blockSelector x b.val
    let nodesV : F := (∑ j : Fin 64, if 4 ≤ j.val ∧ j.val < 25 then H j else 0) +
      (∑ j : Fin 64, if 33 ≤ j.val ∧ j.val < 57 then H j else 0)
    let tFirstV : F := if s.transfer then H 27 else 0
    let fixedV : F := if s.transfer then H 3 else H 3 + H 27 + H 28 + H 32
    let recSaltBlkV : F := if s.transfer then H 32 else 0
    let b0V : F := fixedV + H 29 + recSaltBlkV
    let fullInitV : F := Payment.localSelector x 0 * (H 0 + H 1 + H 25 + H 30 + tFirstV + fixedV)
    let nodeInitV : F := Payment.localSelector x 0 * nodesV
    let inLeafV : F := Payment.localSelector x 0 * H 4
    let outLeafV : F := Payment.localSelector x 0 * H 33
    let pairLeafV : F := inLeafV + outLeafV
    let rightV : F := if s.transfer then fullInitV else fullInitV + outLeafV
    let outLeafOccV : F := if s.transfer then outLeafV else 0
    let noteFirstV : F := H 1 + H 30 + tFirstV
    let domV : F := Payment.localSelector x 0 *
      (H 0 * (0x41530001 : F) + noteFirstV * (0x41530003 : F) + H 25 * (0x41530002 : F))
    let lenV : F := Payment.localSelector x 0 *
      (H 0 * 10 + noteFirstV * 22 + H 25 * 20)
    let lane22AdjV : F := inLeafV * zf 22 + outLeafOccV
    let lane23TweakV : F := nodeInitV * (0x41531005 : F) + pairLeafV
    let c6V : F := H 26
    let c8V : F := H 2 + H 31 + (if s.transfer then H 28 else 0)
    let c10V : F := H 0 + nodesV
    let c14V : F := H 1 + H 25 + H 30 + (if s.transfer then H 27 else 0)
    let b6V := b0V + c6V
    let b8V := b6V + c8V
    let b10V := b8V + c10V
    let b14V := b10V + c14V
    let s0V := Payment.localSelector x 12 * b0V
    let s1V := Payment.localSelector x 12 * b6V
    let s2V := Payment.localSelector x 12 * b8V
    let s3V := Payment.localSelector x 12 * b10V
    let s4V := Payment.localSelector x 12 * b14V
    let low12SaltDomV : F := Payment.localSelector x 12 *
      (H 29 * (0x41530007 : F) + recSaltBlkV * (0x41530008 : F))
    have hNodesE : absF nodes = nodesV := by simpa [nodesV, H, UScalar.ofNatCore_val_eq] using vnodes
    have hFullE : absF fullInit = fullInitV := by
      rw [vfullInit, hpLow0_v, vl0, vq8, vq7, vfc, vfc2, vfc1, vh0, vh1, vh25, vh30, vtFirst, vfixed]
      simp only [fullInitV, tFirstV, fixedV, H, UScalar.ofNatCore_val_eq, Fin.val_ofNat, Fin.val_zero, Nat.reduceMod]; norm_num; split_ifs <;> ring
    have hNodeE : absF nodeInit = nodeInitV := by
      rw [vnodeInit, hpLow0_v, vl0, hNodesE]; simp only [nodeInitV, UScalar.ofNatCore_val_eq, Fin.val_ofNat, Fin.val_zero, Nat.reduceMod]; norm_num; ring
    have hInLeafE : absF inLeaf = inLeafV := by
      rw [vinLeaf, hpLow0_v, vl0, vh4]; simp only [inLeafV, H, UScalar.ofNatCore_val_eq, Fin.val_ofNat, Fin.val_zero, Nat.reduceMod]; norm_num; ring
    have hOutLeafE : absF outLeaf = outLeafV := by
      rw [voutLeaf, hpLow0_v, vl0, vh33]; simp only [outLeafV, H, UScalar.ofNatCore_val_eq, Fin.val_ofNat, Fin.val_zero, Nat.reduceMod]; norm_num; ring
    have hPairLeafE : absF pairLeaf = pairLeafV := by
      rw [vpairLeaf, hInLeafE, hOutLeafE]
    have hOutLeafOccE : absF outLeafOcc = outLeafOccV := by
      rw [voutLeafOcc, hOutLeafE]
    have hDomE : absF low0Dom = domV := by
      rw [vlow0Dom, hpLow0_v, vl0, vdomQ, vq15, vq13, vq14, vq16, vnoteFirst, vq12, vh0, vh1, vh30,
        vh25, vtFirst, hconst_owner, hconst_note, hconst_null]
      simp only [domV, noteFirstV, tFirstV, H, UScalar.ofNatCore_val_eq, Fin.val_ofNat, Fin.val_zero, Nat.reduceMod]; norm_num; split_ifs <;> ring
    have hLenE : absF low0Len = lenV := by
      rw [vlow0Len, hpLow0_v, vl0, vlenQ, vq19, vq17, vq18, vq20, vnoteFirst, vq12, vh0, vh1, vh30,
        vh25, vtFirst, hconst_10, hconst_22, hconst_20]
      simp only [lenV, noteFirstV, tFirstV, H, UScalar.ofNatCore_val_eq, Fin.val_ofNat, Fin.val_zero, Nat.reduceMod]; norm_num; split_ifs <;> ring
    have hLane22E : absF lane22Adj = lane22AdjV := by
      rw [vlane22Adj, vq22, hInLeafE, vz22, hOutLeafOccE]; simp only [lane22AdjV, UScalar.ofNatCore_val_eq]
    have hLane23E : absF lane23Tweak = lane23TweakV := by
      rw [vlane23Tweak, vq23, hNodeE, hconst_tweak, hPairLeafE]
    have hSaltDomE : absF low12SaltDom = low12SaltDomV := by
      rw [vlow12SaltDom, hpl12_v, vl12, vsaltDom, vq68, vq69, vh29, vrecSaltBlk,
        hconst_chg, hconst_rec]
      simp only [low12SaltDomV, recSaltBlkV, H, UScalar.ofNatCore_val_eq, Fin.val_ofNat, Fin.val_zero, Nat.reduceMod]; norm_num; split_ifs <;> ring
    have hS0E : absF s0 = s0V := by
      rw [vs0, hpl12_v, vl12, vb0, vq65, vfixed, vh29, vrecSaltBlk]
      simp only [s0V, b0V, fixedV, recSaltBlkV, H, UScalar.ofNatCore_val_eq]; norm_num; split_ifs <;> ring
    have hS1E : absF s11 = s1V := by
      rw [vs11, hpl12_v, vl12, vb6, vb0, vq65, vfixed, vh29, vrecSaltBlk, vh26]
      simp only [s1V, b6V, b0V, fixedV, recSaltBlkV, c6V, H, UScalar.ofNatCore_val_eq]; norm_num; split_ifs <;> ring
    have hS2E : absF s21 = s2V := by
      rw [vs21, hpl12_v, vl12, vb8, vb6, vb0, vq65, vfixed, vh29, vrecSaltBlk, vh26, vc8, vq61, vh2, vh31, vc8t]
      simp only [s2V, b8V, b6V, b0V, fixedV, recSaltBlkV, c6V, c8V, H, UScalar.ofNatCore_val_eq]; norm_num; split_ifs <;> ring
    have hS3E : absF s31 = s3V := by
      rw [vs31, hpl12_v, vl12, vb10, vb8, vb6, vb0, vq65, vfixed, vh29, vrecSaltBlk, vh26, vc8, vq61, vh2, vh31, vc8t, vc10,
        vh0, hNodesE]
      simp only [s3V, b10V, b8V, b6V, b0V, fixedV, recSaltBlkV, c6V, c8V, c10V, H, UScalar.ofNatCore_val_eq]; norm_num; split_ifs <;> ring
    have hS4E : absF q67 = s4V := by
      rw [vq67, hpl12_v, vl12, vb14, vb10, vb8, vb6, vb0, vq65, vfixed, vh29, vrecSaltBlk, vh26, vc8, vq61, vh2, vh31, vc8t,
        vc10, vh0, hNodesE, vc14, vq63, vq62, vh1, vh25, vh30, vc14t]
      simp only [s4V, b14V, b10V, b8V, b6V, b0V, fixedV, recSaltBlkV, c6V, c8V, c10V, c14V, H, UScalar.ofNatCore_val_eq]; norm_num; split_ifs <;> ring
    have hRightMul : ∀ (q : Quintic) (r : Quintic),
        absF r = (if s.transfer then absF fullInit else absF fullInit + absF outLeaf) * absF q →
        absF r = rightV * absF q := by
      intro q r hr; rw [hr, hFullE, hOutLeafE]
    simp only [UScalar.ofNatCore_val_eq] at vq25 vq29 vq44 vq50 vq54 vz4 vz5 vz6 vz7 vz8 vz9 vz10 vz11 vz12 vz13 vz14 vz15
    simp only [UScalar.ofNatCore_val_eq] at gpk1_ne gpk2_ne gpk3_ne gpk4_ne gpk5_ne gpk6_ne gpk7_ne gpk8_ne gpk9_ne gpk10_ne gpk11_ne gpk12_ne
    have hlow (lane : ℕ) (hl : lane < 24) : schedLane s x zf lane =
        if lane < 10 then (fullInitV + nodeInitV) * zf lane
        else if lane < 14 then rightV * zf lane
        else if lane = 14 then rightV * zf 14 - domV
        else if lane = 15 then rightV * zf 15 - lenV
        else if lane < 20 then rightV * zf lane
        else if lane < 22 then (fullInitV + nodeInitV) * zf lane
        else if lane = 22 then (fullInitV + nodeInitV) * zf 22 - lane22AdjV
        else (fullInitV + nodeInitV) * zf 23 - lane23TweakV :=
      schedule_lane_low s x zf lane hl
    have hhigh (lane : ℕ) (hl1 : 24 ≤ lane) (hl2 : lane < 48) : schedLane s x zf lane =
        (if lane - 24 < 6 then s0V
         else if lane - 24 < 8 then s1V
         else if lane - 24 < 10 then s2V
         else if lane - 24 < 14 then s3V
         else s4V) * zf (lane - 24) - (if lane = 24 then low12SaltDomV else 0) :=
      schedule_lane_high s x zf lane hl1 hl2
    have hpack_g (k : Fin 24) (v : F) (h : Payment.pack (schedLane s x zf) k.val = v) :
        Payment.pack f k.val + v = Payment.pack (fun lane => f lane + schedLane s x zf lane) k.val := by
      rw [pack_add, h]
    intro g
    by_cases hlt12 : g.val < 12
    · interval_cases hg : g.val
      · -- g = 0
        refine ⟨q27, ?_, cq27, ?_⟩
        · rw [gpk12_ne 0 (by decide), gpk11_ne 0 (by decide), gpk10_ne 0 (by decide),
            gpk9_ne 0 (by decide), gpk8_ne 0 (by decide), gpk7_ne 0 (by decide),
            gpk6_ne 0 (by decide), gpk5_ne 0 (by decide), gpk4_ne 0 (by decide),
            gpk3_ne 0 (by decide), gpk2_ne 0 (by decide)]; exact gpk1_eq
        · rw [vq27, vp0old, vq26, hpFullNode_v, vfnSum, hFullE, hNodeE, vq25]
          refine hpack_g 0 _ ?_; rw [pack_val_four]
          simp only [show (0 : Fin 24).val = 0 from rfl, Nat.mul_zero, zero_add,
            hlow 0 (by decide), hlow 1 (by decide), hlow 2 (by decide), hlow 3 (by decide),
            UScalar.ofNatCore_val_eq]; norm_num; ring
      · -- g = 1
        refine ⟨q31, ?_, cq31, ?_⟩
        · rw [gpk12_ne 1 (by decide), gpk11_ne 1 (by decide), gpk10_ne 1 (by decide),
            gpk9_ne 1 (by decide), gpk8_ne 1 (by decide), gpk7_ne 1 (by decide),
            gpk6_ne 1 (by decide), gpk5_ne 1 (by decide), gpk4_ne 1 (by decide),
            gpk3_ne 1 (by decide)]; exact gpk2_eq
        · rw [vq31, vp1old, vq30, hpFullNode_v, vfnSum, hFullE, hNodeE, vq29]
          refine hpack_g 1 _ ?_; rw [pack_val_four]
          simp only [show (1 : Fin 24).val = 1 from rfl, Nat.mul_one,
            hlow 4 (by decide), hlow 5 (by decide), hlow 6 (by decide), hlow 7 (by decide),
            UScalar.ofNatCore_val_eq]; norm_num; ring
      · -- g = 2
        refine ⟨q42, ?_, cq42, ?_⟩
        · rw [gpk12_ne 2 (by decide), gpk11_ne 2 (by decide), gpk10_ne 2 (by decide),
            gpk9_ne 2 (by decide), gpk8_ne 2 (by decide), gpk7_ne 2 (by decide),
            gpk6_ne 2 (by decide), gpk5_ne 2 (by decide), gpk4_ne 2 (by decide)]; exact gpk3_eq
        · rw [vq42, vq37, vp2old, vq36, hpFullNode_v, vfnSum, hRightMul _ _ vq41, hFullE, hNodeE,
            vq35, vq40, vz8, vz9, vz10, vz11, absF_zero, add_assoc]
          refine hpack_g 2 _ ?_; rw [pack_val_four]
          simp only [show (2 : Fin 24).val = 2 from rfl, show 4 * 2 = 8 by decide,
            show 8 + 1 = 9 by decide, show 8 + 2 = 10 by decide, show 8 + 3 = 11 by decide,
            hlow 8 (by decide), hlow 9 (by decide), hlow 10 (by decide), hlow 11 (by decide),
            show (8:ℕ) < 10 by decide, show (9:ℕ) < 10 by decide, show ¬ (10 < 10) by decide,
            show ¬ (11 < 10) by decide, show (10:ℕ) < 14 by decide, show (11:ℕ) < 14 by decide,
            ↓reduceIte]; ring
      · -- g = 3
        refine ⟨q48, ?_, cq48, ?_⟩
        · rw [gpk12_ne 3 (by decide), gpk11_ne 3 (by decide), gpk10_ne 3 (by decide),
            gpk9_ne 3 (by decide), gpk8_ne 3 (by decide), gpk7_ne 3 (by decide),
            gpk6_ne 3 (by decide), gpk5_ne 3 (by decide)]; exact gpk4_eq
        · rw [vq48, vq46, vp3old, hRightMul _ _ vq45, vq44, vq47, hDomE, hLenE,
            absF_zero, add_sub_assoc]
          refine hpack_g 3 _ ?_; rw [pack_val_four]
          simp only [show (3 : Fin 24).val = 3 from rfl, show 4 * 3 = 12 by decide,
            show 12 + 1 = 13 by decide, show 12 + 2 = 14 by decide, show 12 + 3 = 15 by decide,
            hlow 12 (by decide), hlow 13 (by decide), hlow 14 (by decide), hlow 15 (by decide),
            UScalar.ofNatCore_val_eq, show ¬ (12 < 10) by decide, show ¬ (13 < 10) by decide,
            show ¬ (14 < 10) by decide, show ¬ (15 < 10) by decide, show (12:ℕ) < 14 by decide,
            show (13:ℕ) < 14 by decide, show ¬ (14 < 14) by decide, show ¬ (15 < 14) by decide,
            show (15:ℕ) ≠ 14 by decide, ↓reduceIte]; ring
      · -- g = 4
        refine ⟨q52, ?_, cq52, ?_⟩
        · rw [gpk12_ne 4 (by decide), gpk11_ne 4 (by decide), gpk10_ne 4 (by decide),
            gpk9_ne 4 (by decide), gpk8_ne 4 (by decide), gpk7_ne 4 (by decide),
            gpk6_ne 4 (by decide)]; exact gpk5_eq
        · rw [vq52, vp4old, hRightMul _ _ vq51, vq50]
          refine hpack_g 4 _ ?_; rw [pack_val_four]
          simp only [show (4 : Fin 24).val = 4 from rfl, show 4 * 4 = 16 by decide,
            show 16 + 1 = 17 by decide, show 16 + 2 = 18 by decide, show 16 + 3 = 19 by decide,
            hlow 16 (by decide), hlow 17 (by decide), hlow 18 (by decide), hlow 19 (by decide),
            UScalar.ofNatCore_val_eq, show ¬ (16 < 10) by decide, show ¬ (17 < 10) by decide,
            show ¬ (18 < 10) by decide, show ¬ (19 < 10) by decide, show ¬ (16 < 14) by decide,
            show ¬ (17 < 14) by decide, show ¬ (18 < 14) by decide, show ¬ (19 < 14) by decide,
            show (16:ℕ) ≠ 14 by decide, show (17:ℕ) ≠ 14 by decide, show (18:ℕ) ≠ 14 by decide,
            show (19:ℕ) ≠ 14 by decide, show (16:ℕ) ≠ 15 by decide, show (17:ℕ) ≠ 15 by decide,
            show (18:ℕ) ≠ 15 by decide, show (19:ℕ) ≠ 15 by decide,
            show (16:ℕ) < 20 by decide, show (17:ℕ) < 20 by decide, show (18:ℕ) < 20 by decide,
            show (19:ℕ) < 20 by decide, ↓reduceIte]; ring
      · -- g = 5
        refine ⟨q58, ?_, cq58, ?_⟩
        · rw [gpk12_ne 5 (by decide), gpk11_ne 5 (by decide), gpk10_ne 5 (by decide),
            gpk9_ne 5 (by decide), gpk8_ne 5 (by decide), gpk7_ne 5 (by decide)]; exact gpk6_eq
        · rw [vq58, vq56, vp5old, vq55, hpFullNode_v, vfnSum, hFullE, hNodeE, vq54, vq57,
            hLane22E, hLane23E, absF_zero, add_sub_assoc]
          refine hpack_g 5 _ ?_; rw [pack_val_four]
          simp only [show (5 : Fin 24).val = 5 from rfl, show 4 * 5 = 20 by decide,
            show 20 + 1 = 21 by decide, show 20 + 2 = 22 by decide, show 20 + 3 = 23 by decide,
            hlow 20 (by decide), hlow 21 (by decide), hlow 22 (by decide), hlow 23 (by decide),
            UScalar.ofNatCore_val_eq, show ¬ (20 < 10) by decide, show ¬ (21 < 10) by decide,
            show ¬ (22 < 10) by decide, show ¬ (23 < 10) by decide, show ¬ (20 < 14) by decide,
            show ¬ (21 < 14) by decide, show ¬ (22 < 14) by decide, show ¬ (23 < 14) by decide,
            show (20:ℕ) ≠ 14 by decide, show (21:ℕ) ≠ 14 by decide, show (22:ℕ) ≠ 14 by decide,
            show (23:ℕ) ≠ 14 by decide, show (20:ℕ) ≠ 15 by decide, show (21:ℕ) ≠ 15 by decide,
            show (22:ℕ) ≠ 15 by decide, show (23:ℕ) ≠ 15 by decide,
            show ¬ (20 < 20) by decide, show ¬ (21 < 20) by decide, show ¬ (22 < 20) by decide,
            show ¬ (23 < 20) by decide, show (20:ℕ) < 22 by decide, show (21:ℕ) < 22 by decide,
            show ¬ (22 < 22) by decide, show ¬ (23 < 22) by decide,
            show (23:ℕ) ≠ 22 by decide, ↓reduceIte]; ring
      · -- g = 6
        refine ⟨q75, ?_, cq75, ?_⟩
        · rw [gpk12_ne 6 (by decide), gpk11_ne 6 (by decide), gpk10_ne 6 (by decide),
            gpk9_ne 6 (by decide), gpk8_ne 6 (by decide)]; exact gpk7_eq
        · rw [vq75, vq73, vp6old, vq72, hS0E, vq25, vq74, hSaltDomE, absF_zero, add_sub_assoc]
          refine hpack_g 6 _ ?_; rw [pack_val_four]
          simp only [show (6 : Fin 24).val = 6 from rfl, show 4 * 6 = 24 by decide,
            show 24 + 1 = 25 by decide, show 24 + 2 = 26 by decide, show 24 + 3 = 27 by decide,
            hhigh 24 (by decide) (by decide), hhigh 25 (by decide) (by decide),
            hhigh 26 (by decide) (by decide), hhigh 27 (by decide) (by decide),
            UScalar.ofNatCore_val_eq]; norm_num; ring
      · -- g = 7
        refine ⟨q86, ?_, cq86, ?_⟩
        · rw [gpk12_ne 7 (by decide), gpk11_ne 7 (by decide), gpk10_ne 7 (by decide),
            gpk9_ne 7 (by decide)]; exact gpk8_eq
        · rw [vq86, vq81, vp7old, vq80, vq85, hS0E, hS1E, vq79, vq84, vz4, vz5, vz6, vz7,
            absF_zero, add_assoc]
          refine hpack_g 7 _ ?_; rw [pack_val_four]
          simp only [show (7 : Fin 24).val = 7 from rfl, show 4 * 7 = 28 by decide,
            show 28 + 1 = 29 by decide, show 28 + 2 = 30 by decide, show 28 + 3 = 31 by decide,
            hhigh 28 (by decide) (by decide), hhigh 29 (by decide) (by decide),
            hhigh 30 (by decide) (by decide), hhigh 31 (by decide) (by decide)]; norm_num; ring
      · -- g = 8
        refine ⟨q93, ?_, cq93, ?_⟩
        · rw [gpk12_ne 8 (by decide), gpk11_ne 8 (by decide), gpk10_ne 8 (by decide)]; exact gpk9_eq
        · rw [vq93, vq90, vp8old, vq89, vq92, hS2E, hS3E, vq35, vq40, vz8, vz9, vz10, vz11,
            absF_zero, add_assoc]
          refine hpack_g 8 _ ?_; rw [pack_val_four]
          simp only [show (8 : Fin 24).val = 8 from rfl, show 4 * 8 = 32 by decide,
            show 32 + 1 = 33 by decide, show 32 + 2 = 34 by decide, show 32 + 3 = 35 by decide,
            hhigh 32 (by decide) (by decide), hhigh 33 (by decide) (by decide),
            hhigh 34 (by decide) (by decide), hhigh 35 (by decide) (by decide)]; norm_num; ring
      · -- g = 9
        refine ⟨q104, ?_, cq104, ?_⟩
        · rw [gpk12_ne 9 (by decide), gpk11_ne 9 (by decide)]; exact gpk10_eq
        · rw [vq104, vq99, vp9old, vq98, vq103, hs41_v, hS4E, hS3E, vq97, vq102, vz12, vz13, vz14,
            vz15, absF_zero, add_assoc]
          refine hpack_g 9 _ ?_; rw [pack_val_four]
          simp only [show (9 : Fin 24).val = 9 from rfl, show 4 * 9 = 36 by decide,
            show 36 + 1 = 37 by decide, show 36 + 2 = 38 by decide, show 36 + 3 = 39 by decide,
            hhigh 36 (by decide) (by decide), hhigh 37 (by decide) (by decide),
            hhigh 38 (by decide) (by decide), hhigh 39 (by decide) (by decide)]; norm_num; ring
      · -- g = 10
        refine ⟨q108, ?_, cq108, ?_⟩
        · rw [gpk12_ne 10 (by decide)]; exact gpk11_eq
        · rw [vq108, vp10old, vq107, hs41_v, hS4E, vq50]
          refine hpack_g 10 _ ?_; rw [pack_val_four]
          simp only [show (10 : Fin 24).val = 10 from rfl, show 4 * 10 = 40 by decide,
            show 40 + 1 = 41 by decide, show 40 + 2 = 42 by decide, show 40 + 3 = 43 by decide,
            hhigh 40 (by decide) (by decide), hhigh 41 (by decide) (by decide),
            hhigh 42 (by decide) (by decide), hhigh 43 (by decide) (by decide),
            UScalar.ofNatCore_val_eq]; norm_num; ring
      · -- g = 11
        refine ⟨q112, gpk12_eq, cq112, ?_⟩
        · rw [vq112, vp11old, vq111, hs41_v, hS4E, vq54]
          refine hpack_g 11 _ ?_; rw [pack_val_four]
          simp only [show (11 : Fin 24).val = 11 from rfl, show 4 * 11 = 44 by decide,
            show 44 + 1 = 45 by decide, show 44 + 2 = 46 by decide, show 44 + 3 = 47 by decide,
            hhigh 44 (by decide) (by decide), hhigh 45 (by decide) (by decide),
            hhigh 46 (by decide) (by decide), hhigh 47 (by decide) (by decide),
            UScalar.ofNatCore_val_eq]; norm_num; ring
    · obtain ⟨q, hq, cq, vq⟩ := hpack g
      refine ⟨q, ?_, cq, ?_⟩
      · rw [gpk12_ne g.val (by omega), gpk11_ne g.val (by omega), gpk10_ne g.val (by omega),
          gpk9_ne g.val (by omega), gpk8_ne g.val (by omega), gpk7_ne g.val (by omega),
          gpk6_ne g.val (by omega), gpk5_ne g.val (by omega), gpk4_ne g.val (by omega),
          gpk3_ne g.val (by omega), gpk2_ne g.val (by omega), gpk1_ne g.val (by omega)]
        exact hq
      · rw [vq]; apply pack_congr; intro s' _
        simp [schedLane, show ¬ (4 * g.val + s' < 24) by omega, show ¬ (4 * g.val + s' < 48) by omega]

/-! ### 4. `add_path_lanes_24` -/

def pathLane (x : Fin 10 → F) (zf yf : Payment.State) (lane : ℕ) : F :=
  if 24 ≤ lane ∧ lane < 48 then
    ∑ r : Fin 1024, if 57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1 then
      Payment.selector x r.val * Payment.path zf yf (lane - 24) else 0
  else 0

private theorem path_sel_sum (x : Fin 10 → F) :
    (∑ r : Fin 1024, if 57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1 then Payment.selector x r.val else 0) =
    (∑ j : Fin 64, if 57 ≤ j.val ∧ j.val < 63 then Payment.blockSelector x j.val else 0) *
      (Payment.localSelector x 1 + Payment.localSelector x 5 +
       Payment.localSelector x 9 + Payment.localSelector x 13) := by
  let e : Fin 64 × Fin 16 ≃ Fin 1024 := finProdFinEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have h16 : ∀ l : Fin 16, (16 * b.val + l.val) / 16 = b.val ∧ (16 * b.val + l.val) % 16 = l.val ∧
      ((16 * b.val + l.val) % 4 = 1 ↔ l.val = 1 ∨ l.val = 5 ∨ l.val = 9 ∨ l.val = 13) := by
    intro l; refine ⟨by omega, by omega, by omega⟩
  have he : ∀ l : Fin 16, (e (b, l)).val = 16 * b.val + l.val := by
    intro l; simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; omega
  by_cases hb : 57 ≤ b.val ∧ b.val < 63
  · rw [ite_eq_left hb]
    have hlow : (∑ l : Fin 16, if 57 ≤ (e (b, l)).val / 16 ∧ (e (b, l)).val / 16 < 63 ∧
          (e (b, l)).val % 4 = 1 then Payment.selector x (e (b, l)).val else 0) =
        Payment.blockSelector x b.val *
          ∑ l : Fin 16, if l.val = 1 ∨ l.val = 5 ∨ l.val = 9 ∨ l.val = 13 then
            Payment.localSelector x l.val else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
      have hm4 : (e (b, l)).val % 4 = 1 ↔ l.val = 1 ∨ l.val = 5 ∨ l.val = 9 ∨ l.val = 13 := by
        rw [he l]; exact (h16 l).2.2
      have hdiv : (e (b, l)).val / 16 = b.val := by rw [he l]; exact (h16 l).1
      have hmod : (e (b, l)).val % 16 = l.val := by rw [he l]; exact (h16 l).2.1
      by_cases hl : l.val = 1 ∨ l.val = 5 ∨ l.val = 9 ∨ l.val = 13
      · rw [ite_eq_left ⟨by omega, by omega, hm4.mpr hl⟩, ite_eq_left hl, selector_eq_mul, hdiv, hmod]
      · rw [ite_eq_right (fun h => hl (hm4.mp h.2.2)), ite_eq_right hl, mul_zero]
    rw [hlow]; congr 1
    simp [Fin.sum_univ_succ]; ring
  · rw [ite_eq_right hb, zero_mul]
    apply Finset.sum_eq_zero; intro l _
    rw [he l, (h16 l).1, ite_eq_right (by omega)]

theorem add_path_lanes_24_refines (packed : Array Quintic 24#usize) (f : ℕ → F)
    (hpack : PackedOK packed f) (openings : Poseidon24QuadOpeningsF) (zf yf : Payment.State)
    (hz : ∀ k < 24, ∃ q, openings.z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (hy : ∀ k < 24, ∃ q, openings.succ_z.val[k]? = some q ∧ CanonF q ∧ absF q = yf k)
    (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x) :
    ∃ out, add_path_lanes_24 packed openings sel = Result.ok out ∧
      PackedOK out (fun lane => f lane + pathLane x zf yf lane) := by
  have hS := usize_size_ge
  obtain ⟨qh, eqh, cqh, vqh⟩ := sum_high_one_refines hsel 57#usize 63#usize (by decide) (by decide)
  have rl (k : Usize) (hk : k.val < 16) :
      ∃ q, Array.index_usize sel.low k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.localSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.2 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.low k hq, cq, vq⟩
  obtain ⟨l1, el1, cl1, vl1⟩ := rl 1#usize (by decide)
  obtain ⟨l5, el5, cl5, vl5⟩ := rl 5#usize (by decide)
  obtain ⟨q3, eq3, cq3, vq3⟩ := f_add l1 l5 cl1 cl5
  obtain ⟨l9, el9, cl9, vl9⟩ := rl 9#usize (by decide)
  obtain ⟨q5, eq5, cq5, vq5⟩ := f_add q3 l9 cq3 cl9
  obtain ⟨l13, el13, cl13, vl13⟩ := rl 13#usize (by decide)
  obtain ⟨q7, eq7, cq7, vq7⟩ := f_add q5 l13 cq5 cl13
  obtain ⟨pathSel, epathSel, cpathSel, vpathSel⟩ := f_mul qh q7 cqh cq7
  obtain ⟨bit, hbit, cbit, vbit⟩ := hz 0 (by decide)
  have hr_bit : Array.index_usize openings.z 0#usize = Result.ok bit :=
    array_index_of_getElem? openings.z 0#usize hbit
  obtain ⟨rightQ, erightQ, crightQ, vrightQ⟩ := f_mul pathSel bit cpathSel cbit
  obtain ⟨leftQ, eleftQ, cleftQ, vleftQ⟩ := f_sub pathSel rightQ cpathSel crightQ
  obtain ⟨q8, eq8, cq8, vq8⟩ := f_sub bit Quintic.ONE cbit canon_quintic_one
  obtain ⟨q9, eq9, cq9, vq9⟩ := f_mul rightQ q8 crightQ cq8
  let s9 : Slice Quintic := Array.to_slice (Array.make 1#usize [q9])
  have hs9_len : s9.val.length = 1 := rfl
  obtain ⟨pk1, epk1, hpk1⟩ := add_preweighted_refines packed f hpack 24#usize
    s9 (fun _ => absF q9) (by rw [hs9_len]; decide)
    (by intro j hj; rw [hs9_len] at hj; have hj0 : j = 0 := by omega
        subst hj0; exact ⟨q9, rfl, cq9, rfl⟩)
  -- from_fn closures l (10 elements: succ_z[j] - z[j+1]) and r (10 elements: succ_z[10+j] - z[j+1])
  have hl_arr : ∃ l : Array Quintic 10#usize,
      core.array.from_fn 10#usize
        add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic openings = Result.ok l ∧
      ∀ j < 10, ∃ q, l.val[j]? = some q ∧ CanonF q ∧ absF q = yf j - zf (1 + j) := by
    let post : ℕ → Quintic × Poseidon24QuadOpeningsF → Prop := fun j p =>
      p.2 = openings ∧ CanonF p.1 ∧ absF p.1 = yf j - zf (1 + j)
    have hspec := core.array.from_fn.spec_stateless 10#usize
      add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic openings (post := post)
      (by
        intro j hj
        have hj10 : j.val < 10 := hj
        obtain ⟨qy, hqy, cqy, vqy⟩ := hy j.val (by omega)
        obtain ⟨qz, hqz, cqz, vqz⟩ := hz (1 + j.val) (by omega)
        have h1j : (Usize.wrapping_add 1#usize j).val = 1 + j.val := by
          rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
        obtain ⟨qd, eqd, cqd, vqd⟩ := f_sub qy qz cqy cqz
        change Aeneas.Std.WP.spec
          (add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings j)
          (post j.val)
        have hcall : add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings j =
            Result.ok (qd, openings) := by
          simp only [add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
            array_index_of_getElem? openings.succ_z j hqy,
            array_index_of_getElem? openings.z (Usize.wrapping_add 1#usize j) (by rw [h1j]; exact hqz),
            eqd, bind_lift, bind_ok]
        rw [hcall, Aeneas.Std.WP.spec_ok]
        exact ⟨rfl, cqd, by rw [vqd, vqy, vqz]⟩)
      (fun _ _ hp => hp.1)
    rcases outcome (core.array.from_fn 10#usize
      add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic openings)
      with hdiv | ⟨e, hfail⟩ | ⟨l, hok⟩
    · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
    · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
    · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
      refine ⟨l, hok, fun j hj => ?_⟩
      have hlt : j < l.val.length := by rw [l.property]; exact hj
      exact ⟨l.val[j], List.getElem?_eq_getElem hlt, (hspec j hlt).2⟩
  have hr_arr : ∃ r : Array Quintic 10#usize,
      core.array.from_fn 10#usize
        add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic openings = Result.ok r ∧
      ∀ j < 10, ∃ q, r.val[j]? = some q ∧ CanonF q ∧ absF q = yf (10 + j) - zf (1 + j) := by
    let post : ℕ → Quintic × Poseidon24QuadOpeningsF → Prop := fun j p =>
      p.2 = openings ∧ CanonF p.1 ∧ absF p.1 = yf (10 + j) - zf (1 + j)
    have hspec := core.array.from_fn.spec_stateless 10#usize
      add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic openings (post := post)
      (by
        intro j hj
        have hj10 : j.val < 10 := hj
        obtain ⟨qy, hqy, cqy, vqy⟩ := hy (10 + j.val) (by omega)
        obtain ⟨qz, hqz, cqz, vqz⟩ := hz (1 + j.val) (by omega)
        have h10j : (Usize.wrapping_add 10#usize j).val = 10 + j.val := by
          rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
        have h1j : (Usize.wrapping_add 1#usize j).val = 1 + j.val := by
          rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
        obtain ⟨qd, eqd, cqd, vqd⟩ := f_sub qy qz cqy cqz
        change Aeneas.Std.WP.spec
          (add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings j)
          (post j.val)
        have hcall : add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings j =
            Result.ok (qd, openings) := by
          simp only [add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
            array_index_of_getElem? openings.succ_z (Usize.wrapping_add 10#usize j) (by rw [h10j]; exact hqy),
            array_index_of_getElem? openings.z (Usize.wrapping_add 1#usize j) (by rw [h1j]; exact hqz),
            eqd, bind_lift, bind_ok]
        rw [hcall, Aeneas.Std.WP.spec_ok]
        exact ⟨rfl, cqd, by rw [vqd, vqy, vqz]⟩)
      (fun _ _ hp => hp.1)
    rcases outcome (core.array.from_fn 10#usize
      add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic openings)
      with hdiv | ⟨e, hfail⟩ | ⟨r, hok⟩
    · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
    · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
    · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
      refine ⟨r, hok, fun j hj => ?_⟩
      have hlt : j < r.val.length := by rw [r.property]; exact hj
      exact ⟨r.val[j], List.getElem?_eq_getElem hlt, (hspec j hlt).2⟩
  obtain ⟨lArr, elArr, hlArr⟩ := hl_arr
  obtain ⟨rArr, erArr, hrArr⟩ := hr_arr
  have hl_len : (Array.to_slice lArr).val.length = 10 := by simpa [Array.to_slice] using lArr.property
  have hr_len : (Array.to_slice rArr).val.length = 10 := by simpa [Array.to_slice] using rArr.property
  obtain ⟨pk2, epk2, hpk2⟩ := add_preweighted_shared_refines pk1 _ hpk1 25#usize (Array.to_slice lArr)
    (fun j => yf j - zf (1 + j)) leftQ cleftQ
    (by rw [hl_len]; decide) (by intro j hj; rw [hl_len] at hj; simpa [Array.to_slice] using hlArr j hj)
  obtain ⟨pk3, epk3, hpk3⟩ := add_preweighted_shared_refines pk2 _ hpk2 35#usize (Array.to_slice rArr)
    (fun j => yf (10 + j) - zf (1 + j)) rightQ crightQ
    (by rw [hr_len]; decide) (by intro j hj; rw [hr_len] at hj; simpa [Array.to_slice] using hrArr j hj)
  refine ⟨pk3, ?_, ?_⟩
  · simp only [add_path_lanes_24, bind_lift, eqh, el1, el5, eq3, el9, eq5, el13, eq7, epathSel,
      hr_bit, erightQ, eleftQ, eq8, eq9, epk1, elArr, erArr, epk2, epk3, s9, bind_ok]
  · intro g
    obtain ⟨q, hq, cq, vq⟩ := hpk3 g
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; apply pack_congr; intro s' _
    have hps : absF pathSel =
        ∑ r : Fin 1024, if 57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1 then Payment.selector x r.val else 0 := by
      rw [path_sel_sum, vpathSel, vqh, vq7, vq5, vq3, vl1, vl5, vl9, vl13]
      simp only [UScalar.ofNatCore_val_eq]
    have hpath_eq : ∀ lane, pathLane x zf yf lane =
        if 24 ≤ lane ∧ lane < 48 then absF pathSel * Payment.path zf yf (lane - 24) else 0 := by
      intro lane; unfold pathLane
      by_cases h : 24 ≤ lane ∧ lane < 48
      · rw [ite_eq_left h, ite_eq_left h, hps, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp
      · rw [ite_eq_right h, ite_eq_right h]
    rw [hpath_eq, hs9_len, hl_len, hr_len]
    simp only [UScalar.ofNatCore_val_eq, Nat.reduceAdd, vq9, vleftQ, vrightQ, vq8,
      absF_one, vbit]
    unfold Payment.path
    by_cases h24 : 4 * g.val + s' = 24
    · rw [h24]; norm_num; ring
    · by_cases h25 : 25 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 35
      · have hc1 : 24 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 48 := by omega
        have hc2 : ¬ (4 * g.val + s' - 24 = 0) := by omega
        have hc3 : 4 * g.val + s' - 24 ≤ 10 := by omega
        have hc4 : ¬ (24 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 25) := by omega
        have hc5 : ¬ (35 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 45) := by omega
        have hi1 : 4 * g.val + s' - 25 = 4 * g.val + s' - 24 - 1 := by omega
        have hi2 : 1 + (4 * g.val + s' - 24 - 1) = 4 * g.val + s' - 24 := by omega
        rw [ite_eq_right hc4, ite_eq_left h25, ite_eq_right hc5, ite_eq_left hc1,
          ite_eq_right hc2, ite_eq_left hc3, hi1, hi2]; ring
      · by_cases h35 : 35 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 45
        · have hc1 : 24 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 48 := by omega
          have hc2 : ¬ (4 * g.val + s' - 24 = 0) := by omega
          have hc3 : ¬ (4 * g.val + s' - 24 ≤ 10) := by omega
          have hc4 : 4 * g.val + s' - 24 ≤ 20 := by omega
          have hc5 : ¬ (24 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 25) := by omega
          have hi1 : 10 + (4 * g.val + s' - 35) = 4 * g.val + s' - 24 - 1 := by omega
          have hi2 : 1 + (4 * g.val + s' - 35) = 4 * g.val + s' - 24 - 10 := by omega
          rw [ite_eq_right hc5, ite_eq_right h25, ite_eq_left h35, ite_eq_left hc1,
            ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4, hi1, hi2]; ring
        · have hc5 : ¬ (24 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 25) := by omega
          rw [ite_eq_right hc5, ite_eq_right h25, ite_eq_right h35]
          by_cases h48 : 24 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 48
          · rw [ite_eq_left h48, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            ring
          · rw [ite_eq_right h48]; ring

/-! ### 5. `reconstruct_10_24` and `add_value_lanes_24` -/

def valueLane (s : Payment.Statement) (x : Fin 10 → F) (zf yf xf : Payment.State) (lane : ℕ) : F :=
  if 48 ≤ lane ∧ lane < 84 then
    (Payment.selector x 1008 + Payment.selector x 1010 + Payment.selector x 1012) *
      Payment.amount zf yf xf (lane - 48) +
    Payment.selector x 1014 * Payment.conservation s zf yf (lane - 48)
  else 0

private theorem reconstruct_10_loop_refines (v : Array Quintic 24#usize) (vf : Payment.State)
    (hv : ∀ k < 10, ∃ q, v.val[k]? = some q ∧ CanonF q ∧ absF q = vf k)
    (acc : Quintic) (cacc : CanonF acc) (i : Usize) (hi : i.val ≤ 10) :
    ∃ out, reconstruct_10_24_loop v acc i = Result.ok out ∧ CanonF out ∧
      absF out = (2 : F) ^ i.val * absF acc + ∑ j : Fin 10, if j.val < i.val then (2 : F) ^ j.val * vf j.val else 0 := by
  induction hn : i.val generalizing acc i with
  | zero =>
    have hz : i = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨acc, ?_, cacc, ?_⟩
    · unfold reconstruct_10_24_loop; rw [loop]; simp [reconstruct_10_24_loop.body, hz]
    · simp [hn]
  | succ k ih =>
    have hgt : i > 0#usize := by change (0#usize).val < i.val; simp only [UScalar.ofNatCore_val_eq]; omega
    have hi1 : (Usize.wrapping_sub i 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_add acc acc cacc cacc
    obtain ⟨vk, hvk, cvk, vvk⟩ := hv k (by omega)
    have hr := array_index_of_getElem? v (Usize.wrapping_sub i 1#usize) (by rw [hi1]; exact hvk)
    obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := f_add q2 vk cq2 cvk
    obtain ⟨out, eout, cout, vout⟩ := ih acc1 cacc1 (Usize.wrapping_sub i 1#usize) (by omega) hi1
    refine ⟨out, ?_, cout, ?_⟩
    · have hbody : reconstruct_10_24_loop.body v acc i =
          Result.ok (ControlFlow.cont (acc1, Usize.wrapping_sub i 1#usize)) := by
        simp only [reconstruct_10_24_loop.body, hgt, ↓reduceIte, bind_lift, eq2, hr, eacc1, bind_ok]
      unfold reconstruct_10_24_loop; rw [loop]; simp only [hbody, bind_ok]; exact eout
    · rw [vout, vacc1, vq2, vvk]
      have hsplit : (∑ j : Fin 10, if j.val < k + 1 then (2 : F) ^ j.val * vf j.val else 0) =
          (2 : F) ^ k * vf k + ∑ j : Fin 10, if j.val < k then (2 : F) ^ j.val * vf j.val else 0 := by
        have hk10 : k < 10 := by omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk10⟩ : Fin 10))]
        simp only [show k < k + 1 by omega, ↓reduceIte]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk10⟩ : Fin 10))]
        simp only [lt_irrefl, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hc : j.val < k
        · rw [ite_eq_left (by omega), ite_eq_left hc]
        · rw [ite_eq_right (by omega), ite_eq_right hc]
      rw [hsplit, pow_succ]; ring

theorem reconstruct_10_24_refines (v : Array Quintic 24#usize) (vf : Payment.State)
    (hv : ∀ k < 10, ∃ q, v.val[k]? = some q ∧ CanonF q ∧ absF q = vf k) :
    ∃ out, reconstruct_10_24 v = Result.ok out ∧ CanonF out ∧
      absF out = ∑ j : Fin 10, (2 : F) ^ j.val * vf j.val := by
  obtain ⟨v9, hv9, cv9, vv9⟩ := hv 9 (by decide)
  obtain ⟨out, eout, cout, vout⟩ := reconstruct_10_loop_refines v vf hv v9 cv9 9#usize (by decide)
  refine ⟨out, ?_, cout, ?_⟩
  · simp only [reconstruct_10_24, array_index_of_getElem? v 9#usize hv9, eout, bind_ok]
  · rw [vout, vv9]
    simp only [UScalar.ofNatCore_val_eq]
    have hsum : (∑ j : Fin 10, if j.val < 9 then (2 : F) ^ j.val * vf j.val else 0) =
        ∑ j ∈ Finset.univ.erase (⟨9, by decide⟩ : Fin 10), (2 : F) ^ j.val * vf j.val := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨9, by decide⟩ : Fin 10))]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      have hne : j.val ≠ 9 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rw [ite_eq_left (by omega)]
    rw [hsum]
    exact Finset.add_sum_erase _ _ (Finset.mem_univ (⟨9, by decide⟩ : Fin 10))

private theorem u32_shl_one_val (k : U32) (hk : k.val < 30) :
    (U32.wrapping_shl 1#u32 k).val = 2 ^ k.val ∧ CanonM31 (U32.wrapping_shl 1#u32 k) := by
  have hk32 : k.val < 32 := by omega
  have hv : (U32.wrapping_shl 1#u32 k).val = 2 ^ k.val := by
    change ((1#u32).bv <<< (k.val % 32)).toNat = 2 ^ k.val
    rw [Nat.mod_eq_of_lt hk32, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 : (1#u32).bv.toNat = 1 := rfl
    rw [h1, one_mul, Nat.mod_eq_of_lt]
    change 2 ^ k.val < 4294967296
    have : 2 ^ k.val ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨hv, ?_⟩
  unfold CanonM31 p; rw [hv]
  have : 2 ^ k.val ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem add_value_loop0_refines (openings : Poseidon24QuadOpeningsF) (zf yf xf : Payment.State)
    (hz : ∀ k < 10, ∃ q, openings.z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (hy : ∀ k < 10, ∃ q, openings.succ_z.val[k]? = some q ∧ CanonF q ∧ absF q = yf k)
    (hx : ∀ k < 10, ∃ q, openings.xor12_z.val[k]? = some q ∧ CanonF q ∧ absF q = xf k)
    (range : Array Quintic 33#usize) (i : Usize) (hi : i.val ≤ 10)
    (hpre : ∀ k < i.val,
      (∃ q, range.val[k]? = some q ∧ CanonF q ∧ absF q = (zf k) ^ 2 - zf k) ∧
      (∃ q, range.val[10 + k]? = some q ∧ CanonF q ∧ absF q = (yf k) ^ 2 - yf k) ∧
      (∃ q, range.val[20 + k]? = some q ∧ CanonF q ∧ absF q = (xf k) ^ 2 - xf k)) :
    ∃ out, add_value_lanes_24_loop0 openings range i = Result.ok (openings, out) ∧
      ∀ k < 10,
        (∃ q, out.val[k]? = some q ∧ CanonF q ∧ absF q = (zf k) ^ 2 - zf k) ∧
        (∃ q, out.val[10 + k]? = some q ∧ CanonF q ∧ absF q = (yf k) ^ 2 - yf k) ∧
        (∃ q, out.val[20 + k]? = some q ∧ CanonF q ∧ absF q = (xf k) ^ 2 - xf k) := by
  have hS := usize_size_ge
  induction hd : 10 - i.val generalizing range i with
  | zero =>
    have hnot : ¬ (i < 10#usize) := by change ¬ (i.val < 10); omega
    refine ⟨range, ?_, fun k hk => hpre k (by omega)⟩
    unfold add_value_lanes_24_loop0; rw [loop]; simp [add_value_lanes_24_loop0.body, hnot]
  | succ rem ih =>
    have hilt : i.val < 10 := by omega
    have hcond : i < 10#usize := hilt
    obtain ⟨qz, hqz, cqz, vqz⟩ := hz i.val hilt
    obtain ⟨qy, hqy, cqy, vqy⟩ := hy i.val hilt
    obtain ⟨qx, hqx, cqx, vqx⟩ := hx i.val hilt
    obtain ⟨qz2, eqz2, cqz2, vqz2⟩ := f_square qz cqz
    obtain ⟨dz, edz, cdz, vdz⟩ := f_sub qz2 qz cqz2 cqz
    obtain ⟨r1, er1, gr1_eq, gr1_ne⟩ := array_update_ok range i dz (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨qy2, eqy2, cqy2, vqy2⟩ := f_square qy cqy
    obtain ⟨dy, edy, cdy, vdy⟩ := f_sub qy2 qy cqy2 cqy
    have hi10 : (Usize.wrapping_add 10#usize i).val = 10 + i.val := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨r2, er2, gr2_eq, gr2_ne⟩ := array_update_ok r1 (Usize.wrapping_add 10#usize i) dy
      (by rw [hi10]; simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨qx2, eqx2, cqx2, vqx2⟩ := f_square qx cqx
    obtain ⟨dx, edx, cdx, vdx⟩ := f_sub qx2 qx cqx2 cqx
    have hi20 : (Usize.wrapping_add 20#usize i).val = 20 + i.val := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨r3, er3, gr3_eq, gr3_ne⟩ := array_update_ok r2 (Usize.wrapping_add 20#usize i) dx
      (by rw [hi20]; simp only [UScalar.ofNatCore_val_eq]; omega)
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hpre1 : ∀ k < (Usize.wrapping_add i 1#usize).val,
        (∃ q, r3.val[k]? = some q ∧ CanonF q ∧ absF q = (zf k) ^ 2 - zf k) ∧
        (∃ q, r3.val[10 + k]? = some q ∧ CanonF q ∧ absF q = (yf k) ^ 2 - yf k) ∧
        (∃ q, r3.val[20 + k]? = some q ∧ CanonF q ∧ absF q = (xf k) ^ 2 - xf k) := by
      intro k hk; rw [hi1] at hk
      by_cases hke : k = i.val
      · subst hke
        refine ⟨⟨dz, ?_, cdz, by rw [vdz, vqz2, vqz]⟩,
          ⟨dy, ?_, cdy, by rw [vdy, vqy2, vqy]⟩,
          ⟨dx, ?_, cdx, by rw [vdx, vqx2, vqx]⟩⟩
        · rw [gr3_ne i.val (by rw [hi20]; omega), gr2_ne i.val (by rw [hi10]; omega)]; exact gr1_eq
        · rw [gr3_ne (10 + i.val) (by rw [hi20]; omega), ← hi10]; exact gr2_eq
        · rw [← hi20]; exact gr3_eq
      · obtain ⟨h0, h1, h2⟩ := hpre k (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [gr3_ne k (by rw [hi20]; omega), gr2_ne k (by rw [hi10]; omega), gr1_ne k hke]; exact h0
        · rw [gr3_ne (10 + k) (by rw [hi20]; omega), gr2_ne (10 + k) (by rw [hi10]; omega),
            gr1_ne (10 + k) (by omega)]; exact h1
        · rw [gr3_ne (20 + k) (by rw [hi20]; omega), gr2_ne (20 + k) (by rw [hi10]; omega),
            gr1_ne (20 + k) (by omega)]; exact h2
    obtain ⟨out, eout, hout⟩ := ih r3 (Usize.wrapping_add i 1#usize) (by omega) hpre1 (by omega)
    refine ⟨out, ?_, hout⟩
    have hbody : add_value_lanes_24_loop0.body openings range i =
        Result.ok (ControlFlow.cont (r3, Usize.wrapping_add i 1#usize)) := by
      simp only [add_value_lanes_24_loop0.body, hcond, ↓reduceIte,
        array_index_of_getElem? openings.z i hqz, eqz2, edz, er1,
        array_index_of_getElem? openings.succ_z i hqy, eqy2, edy, er2,
        array_index_of_getElem? openings.xor12_z i hqx, eqx2, edx, er3,
        bind_lift, bind_ok]
    unfold add_value_lanes_24_loop0; rw [loop]; simp only [hbody, bind_ok]; exact eout

private theorem add_value_loop1_refines (z succ_z : Array Quintic 24#usize) (zf yf : Payment.State)
    (hz : ∀ k < 19, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (hy : ∀ k < 16, ∃ q, succ_z.val[k]? = some q ∧ CanonF q ∧ absF q = yf k)
    (range : Array Quintic 33#usize)
    (hrange : (∀ k < 10, ∃ q, range.val[k]? = some q ∧ CanonF q ∧ absF q = (zf k) ^ 2 - zf k) ∧
      (∀ k < 10, ∃ q, range.val[10 + k]? = some q ∧ CanonF q ∧ absF q = (yf k) ^ 2 - yf k))
    (part : Array Quintic 31#usize) (prec : Quintic) (cprec : CanonF prec) (bit : Usize) (hbit : bit.val ≤ 30)
    (hpre_p : ∀ j < bit.val, ∃ q, part.val[j]? = some q ∧ CanonF q ∧
      absF q = (let f := fun k => if k < 16 then zf (3 + k) else yf (k - 14); (f j) ^ 2 - f j)) :
    let vf := fun k => if k < 16 then zf (3 + k) else yf (k - 14)
    ∃ part' prec', add_value_lanes_24_loop1 z succ_z range part prec bit = Result.ok (part', prec') ∧
      CanonF prec' ∧
      absF prec' = absF prec + ∑ j : Fin 30, (if bit.val ≤ j.val then (2 : F) ^ j.val * vf j.val else 0) ∧
      ∀ j < 30, ∃ q, part'.val[j]? = some q ∧ CanonF q ∧ absF q = (vf j) ^ 2 - vf j := by
  have hS := usize_size_ge
  intro vf
  induction hd : 30 - bit.val generalizing part prec bit with
  | zero =>
    have hnot : ¬ (bit < 30#usize) := by change ¬ (bit.val < 30); omega
    refine ⟨part, prec, ?_, cprec, ?_, fun j hj => hpre_p j (by omega)⟩
    · unfold add_value_lanes_24_loop1; rw [loop]; simp [add_value_lanes_24_loop1.body, hnot]
    · have hz : ∀ j : Fin 30, ¬ (bit.val ≤ j.val) := by intro j; omega
      simp [hz]
  | succ rem ih =>
    have hblt : bit.val < 30 := by omega
    have hcond : bit < 30#usize := hblt
    have hbranch : ∃ val sq_sub,
        (if bit < 7#usize then do
            let i ← lift (Usize.wrapping_add 3#usize bit)
            let q ← Array.index_usize z i
            let i1 ← lift (Usize.wrapping_add 3#usize bit)
            let q1 ← Array.index_usize range i1
            Result.ok (q, q1)
          else if bit < 16#usize then do
            let i ← lift (Usize.wrapping_add 3#usize bit)
            let v ← Array.index_usize z i
            let q ← Quintic.square v
            let q1 ← Quintic.sub q v
            Result.ok (v, q1)
          else if bit < 24#usize then do
            let k ← lift (Usize.wrapping_sub bit 16#usize)
            let i ← lift (Usize.wrapping_add 2#usize k)
            let q ← Array.index_usize succ_z i
            let i1 ← lift (Usize.wrapping_add 12#usize k)
            let q1 ← Array.index_usize range i1
            Result.ok (q, q1)
          else do
            let i ← lift (Usize.wrapping_sub bit 16#usize)
            let i1 ← lift (Usize.wrapping_add 2#usize i)
            let v ← Array.index_usize succ_z i1
            let q ← Quintic.square v
            let q1 ← Quintic.sub q v
            Result.ok (v, q1)) = Result.ok (val, sq_sub) ∧
        CanonF val ∧ absF val = vf bit.val ∧
        CanonF sq_sub ∧ absF sq_sub = (vf bit.val) ^ 2 - vf bit.val := by
      by_cases h7 : bit.val < 7
      · have h3b : (Usize.wrapping_add 3#usize bit).val = 3 + bit.val := by
          rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
        obtain ⟨qv, hqv, cqv, vqv⟩ := hz (3 + bit.val) (by omega)
        obtain ⟨qs, hqs, cqs, vqs⟩ := hrange.1 (3 + bit.val) (by omega)
        refine ⟨qv, qs, ?_, cqv, ?_, cqs, ?_⟩
        · simp only [show bit < 7#usize from h7, ↓reduceIte, bind_lift,
            array_index_of_getElem? z _ (by rw [h3b]; exact hqv),
            array_index_of_getElem? range _ (by rw [h3b]; exact hqs), bind_ok]
        · simp [vf, show bit.val < 16 by omega, vqv]
        · simp [vf, show bit.val < 16 by omega, vqs]
      · by_cases h16 : bit.val < 16
        · have h3b : (Usize.wrapping_add 3#usize bit).val = 3 + bit.val := by
            rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
          obtain ⟨qv, hqv, cqv, vqv⟩ := hz (3 + bit.val) (by omega)
          obtain ⟨q2, eq2, cq2, vq2⟩ := f_square qv cqv
          obtain ⟨qs, eqs, cqs, vqs⟩ := f_sub q2 qv cq2 cqv
          refine ⟨qv, qs, ?_, cqv, ?_, cqs, ?_⟩
          · simp only [show ¬ (bit < 7#usize) by change ¬ (bit.val < 7); omega,
              show bit < 16#usize from h16, ↓reduceIte, bind_lift,
              array_index_of_getElem? z _ (by rw [h3b]; exact hqv), eq2, eqs, bind_ok]
          · simp [vf, h16, vqv]
          · simp [vf, h16, vqs, vq2, vqv]
        · by_cases h24 : bit.val < 24
          · have hk : (Usize.wrapping_sub bit 16#usize).val = bit.val - 16 := by
              rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
              simp only [UScalar.ofNatCore_val_eq]
            have h2k : (Usize.wrapping_add 2#usize (Usize.wrapping_sub bit 16#usize)).val = bit.val - 14 := by
              rw [usize_add_val_lt (by simp only [hk, UScalar.ofNatCore_val_eq]; omega), hk]
              simp only [UScalar.ofNatCore_val_eq]; omega
            have h12k : (Usize.wrapping_add 12#usize (Usize.wrapping_sub bit 16#usize)).val = 10 + (bit.val - 14) := by
              rw [usize_add_val_lt (by simp only [hk, UScalar.ofNatCore_val_eq]; omega), hk]
              simp only [UScalar.ofNatCore_val_eq]; omega
            obtain ⟨qv, hqv, cqv, vqv⟩ := hy (bit.val - 14) (by omega)
            obtain ⟨qs, hqs, cqs, vqs⟩ := hrange.2 (bit.val - 14) (by omega)
            refine ⟨qv, qs, ?_, cqv, ?_, cqs, ?_⟩
            · simp only [show ¬ (bit < 7#usize) by change ¬ (bit.val < 7); omega,
                show ¬ (bit < 16#usize) by change ¬ (bit.val < 16); omega,
                show bit < 24#usize from h24, ↓reduceIte, bind_lift,
                array_index_of_getElem? succ_z _ (by rw [h2k]; exact hqv),
                array_index_of_getElem? range _ (by rw [h12k]; exact hqs), bind_ok]
            · simp [vf, h16, vqv]
            · simp [vf, h16, vqs]
          · have hk : (Usize.wrapping_sub bit 16#usize).val = bit.val - 16 := by
              rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
              simp only [UScalar.ofNatCore_val_eq]
            have h2k : (Usize.wrapping_add 2#usize (Usize.wrapping_sub bit 16#usize)).val = bit.val - 14 := by
              rw [usize_add_val_lt (by simp only [hk, UScalar.ofNatCore_val_eq]; omega), hk]
              simp only [UScalar.ofNatCore_val_eq]; omega
            obtain ⟨qv, hqv, cqv, vqv⟩ := hy (bit.val - 14) (by omega)
            obtain ⟨q2, eq2, cq2, vq2⟩ := f_square qv cqv
            obtain ⟨qs, eqs, cqs, vqs⟩ := f_sub q2 qv cq2 cqv
            refine ⟨qv, qs, ?_, cqv, ?_, cqs, ?_⟩
            · simp only [show ¬ (bit < 7#usize) by change ¬ (bit.val < 7); omega,
                show ¬ (bit < 16#usize) by change ¬ (bit.val < 16); omega,
                show ¬ (bit < 24#usize) by change ¬ (bit.val < 24); omega, ↓reduceIte, bind_lift,
                array_index_of_getElem? succ_z _ (by rw [h2k]; exact hqv), eq2, eqs, bind_ok]
            · simp [vf, h16, vqv]
            · simp [vf, h16, vqs, vq2, vqv]
    obtain ⟨val, sq_sub, ebr, cval, vval, csq, vsq⟩ := hbranch
    obtain ⟨part1, epart1, gp1_eq, gp1_ne⟩ := array_update_ok part bit sq_sub
      (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hbit32 : (UScalar.cast .U32 bit).val = bit.val := by
      exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 bit (by change bit.val < 4294967296; omega)
    obtain ⟨hshl_v, hshl_c⟩ := u32_shl_one_val (UScalar.cast .U32 bit) (by rw [hbit32]; exact hblt)
    obtain ⟨qsc, eqsc, cqsc, vqsc⟩ := scale val (U32.wrapping_shl 1#u32 (UScalar.cast .U32 bit)) cval hshl_c
    obtain ⟨prec1, eprec1, cprec1, vprec1⟩ := f_add prec qsc cprec cqsc
    have hbit1 : (Usize.wrapping_add bit 1#usize).val = bit.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hpre_p1 : ∀ j < (Usize.wrapping_add bit 1#usize).val,
        ∃ q, part1.val[j]? = some q ∧ CanonF q ∧ absF q = (vf j) ^ 2 - vf j := by
      intro j hj; rw [hbit1] at hj
      by_cases hje : j = bit.val
      · subst hje; exact ⟨sq_sub, gp1_eq, csq, vsq⟩
      · rw [gp1_ne j hje]; exact hpre_p j (by omega)
    obtain ⟨part', prec', erun', cprec', vprec', hpart'⟩ :=
      ih part1 prec1 cprec1 (Usize.wrapping_add bit 1#usize) (by omega) hpre_p1 (by omega)
    refine ⟨part', prec', ?_, cprec', ?_, hpart'⟩
    · have hbody : add_value_lanes_24_loop1.body z succ_z range part prec bit =
          Result.ok (ControlFlow.cont (part1, prec1, Usize.wrapping_add bit 1#usize)) := by
        simp only [bind_lift] at ebr
        simp only [add_value_lanes_24_loop1.body, hcond, ↓reduceIte, bind_lift, ebr, epart1,
          eqsc, eprec1, bind_ok, Aeneas.Std.uncurry]
      unfold add_value_lanes_24_loop1; rw [loop]; simp only [hbody, bind_ok]; exact erun'
    · rw [vprec', vprec1, vqsc, vval, hbit1]
      have hpow : algebraMap M F (absM31 (U32.wrapping_shl 1#u32 (UScalar.cast .U32 bit))) = (2 : F) ^ bit.val := by
        unfold absM31; rw [hshl_v, hbit32, map_natCast]; simp
      rw [hpow]
      have hsplit : (∑ j : Fin 30, if bit.val ≤ j.val then (2 : F) ^ j.val * vf j.val else 0) =
          (2 : F) ^ bit.val * vf bit.val +
          ∑ j : Fin 30, if bit.val + 1 ≤ j.val then (2 : F) ^ j.val * vf j.val else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨bit.val, hblt⟩ : Fin 30))]
        simp only [le_refl, ↓reduceIte]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨bit.val, hblt⟩ : Fin 30))]
        simp only [show ¬ (bit.val + 1 ≤ bit.val) by omega, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : j.val ≠ bit.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hc : bit.val ≤ j.val
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
      rw [hsplit]; ring

theorem add_value_lanes_24_refines (fee : U32) (s : Payment.Statement)
    (hfee_c : CanonM31 fee) (hfee_v : absM31 fee = s.fee)
    (packed : Array Quintic 24#usize) (f : ℕ → F) (hpack : PackedOK packed f)
    (openings : Poseidon24QuadOpeningsF) (zf yf xf : Payment.State)
    (hz : ∀ k < 24, ∃ q, openings.z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (hy : ∀ k < 24, ∃ q, openings.succ_z.val[k]? = some q ∧ CanonF q ∧ absF q = yf k)
    (hx : ∀ k < 24, ∃ q, openings.xor12_z.val[k]? = some q ∧ CanonF q ∧ absF q = xf k)
    (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x) :
    ∃ out, add_value_lanes_24 fee packed openings sel = Result.ok out ∧
      PackedOK out (fun lane => f lane + valueLane s x zf yf xf lane) := by
  have rh63 : ∃ q, Array.index_usize sel.high VALUE_AUX_BLOCK = Result.ok q ∧ CanonF q ∧
      absF q = Payment.blockSelector x 63 := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 63
    exact ⟨q, array_index_of_getElem? sel.high VALUE_AUX_BLOCK (by unfold VALUE_AUX_BLOCK; exact hq), cq, vq⟩
  have rl (k : Usize) (hk : k.val < 16) :
      ∃ q, Array.index_usize sel.low k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.localSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.2 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.low k hq, cq, vq⟩
  obtain ⟨h63, eh63, ch63, vh63⟩ := rh63
  obtain ⟨l0, el0, cl0, vl0⟩ := rl 0#usize (by decide)
  obtain ⟨l2, el2, cl2, vl2⟩ := rl 2#usize (by decide)
  obtain ⟨q3, eq3, cq3, vq3⟩ := f_add l0 l2 cl0 cl2
  obtain ⟨l4, el4, cl4, vl4⟩ := rl 4#usize (by decide)
  obtain ⟨q5, eq5, cq5, vq5⟩ := f_add q3 l4 cq3 cl4
  obtain ⟨rangeSel, erangeSel, crangeSel, vrangeSel⟩ := f_mul h63 q5 ch63 cq5
  obtain ⟨range1, erange1, hrange1⟩ := add_value_loop0_refines openings zf yf xf
    (fun k hk => hz k (by omega)) (fun k hk => hy k (by omega)) (fun k hk => hx k (by omega))
    (Array.repeat 33#usize Quintic.ZERO) 0#usize (by decide)
    (fun k hk => by simp only [UScalar.ofNatCore_val_eq] at hk; omega)
  obtain ⟨rec0, erec0, crec0, vrec0⟩ := reconstruct_10_24_refines openings.z zf (fun k hk => hz k (by omega))
  obtain ⟨rec1, erec1, crec1, vrec1⟩ := reconstruct_10_24_refines openings.succ_z yf (fun k hk => hy k (by omega))
  obtain ⟨sh10v, sh10c⟩ := u32_shl_one_val 10#u32 (by decide)
  obtain ⟨q8, eq8, cq8, vq8⟩ := scale rec1 (U32.wrapping_shl 1#u32 10#u32) crec1 sh10c
  obtain ⟨q9, eq9, cq9, vq9⟩ := f_add rec0 q8 crec0 cq8
  obtain ⟨rec2, erec2, crec2, vrec2⟩ := reconstruct_10_24_refines openings.xor12_z xf (fun k hk => hx k (by omega))
  obtain ⟨sh20v, sh20c⟩ := u32_shl_one_val 20#u32 (by decide)
  obtain ⟨q11, eq11, cq11, vq11⟩ := scale rec2 (U32.wrapping_shl 1#u32 20#u32) crec2 sh20c
  obtain ⟨rec, erec, crec, vrec⟩ := f_add q9 q11 cq9 cq11
  obtain ⟨z10, hz10, cz10, vz10⟩ := hz 10 (by decide)
  obtain ⟨q13, eq13, cq13, vq13⟩ := f_sub z10 rec cz10 crec
  obtain ⟨range2, erange2, gr2_eq, gr2_ne⟩ := array_update_ok range1 30#usize q13 (by decide)
  obtain ⟨y10, hy10, cy10, vy10⟩ := hy 10 (by decide)
  obtain ⟨range3, erange3, gr3_eq, gr3_ne⟩ := array_update_ok range2 31#usize y10 (by decide)
  obtain ⟨x10, hx10, cx10, vx10⟩ := hx 10 (by decide)
  obtain ⟨range4, erange4, gr4_eq, gr4_ne⟩ := array_update_ok range3 32#usize x10 (by decide)
  have hrec_eq : absF rec =
      Payment.binaryValue (fun j => if j < 10 then zf j else if j < 20 then yf (j - 10) else xf (j - 20)) := by
    rw [vrec, vq9, vrec0, vq8, vrec1, vq11, vrec2]
    have hp10 : algebraMap M F (absM31 (U32.wrapping_shl 1#u32 10#u32)) = (2 : F) ^ 10 := by
      unfold absM31; rw [sh10v, map_natCast]; simp only [UScalar.ofNatCore_val_eq]; norm_num
    have hp20 : algebraMap M F (absM31 (U32.wrapping_shl 1#u32 20#u32)) = (2 : F) ^ 20 := by
      unfold absM31; rw [sh20v, map_natCast]; simp only [UScalar.ofNatCore_val_eq]; norm_num
    rw [hp10, hp20]
    unfold Payment.binaryValue
    have hsplit30 : (∑ j : Fin 30, (2 : F) ^ j.val * (if j.val < 10 then zf j.val else if j.val < 20 then yf (j.val - 10) else xf (j.val - 20))) =
        (∑ j : Fin 10, (2 : F) ^ j.val * zf j.val) +
        (∑ j : Fin 10, (2 : F) ^ (10 + j.val) * yf j.val) +
        (∑ j : Fin 10, (2 : F) ^ (20 + j.val) * xf j.val) := by
      rw [Fin.sum_univ_add (a := 10) (b := 20), Fin.sum_univ_add (a := 10) (b := 10), ← add_assoc]
      simp only [Fin.coe_castAdd, Fin.coe_natAdd]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
      · apply Finset.sum_congr rfl; intro j _
        simp [show ¬ (10 + j.val < 10) by omega, show 10 + j.val < 20 by omega]
      · apply Finset.sum_congr rfl; intro j _
        rw [show 10 + (10 + j.val) = 20 + j.val by omega,
          ite_eq_right (by omega), ite_eq_right (by omega), show 20 + j.val - 20 = j.val by omega]
    rw [hsplit30, Finset.sum_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
    · apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
  simp only [UScalar.ofNatCore_val_eq] at gr2_ne gr3_ne gr4_ne
  have hrange4_vals : ∀ j < 33, ∃ q, range4.val[j]? = some q ∧ CanonF q ∧
      absF q = Payment.amount zf yf xf j := by
    intro j hj
    unfold Payment.amount
    by_cases h30 : j = 30
    · subst h30
      refine ⟨q13, ?_, cq13, ?_⟩
      · rw [gr4_ne 30 (by decide), gr3_ne 30 (by decide)]; exact gr2_eq
      · simp [vq13, vz10, hrec_eq]
    · by_cases h31 : j = 31
      · subst h31
        refine ⟨y10, ?_, cy10, ?_⟩
        · rw [gr4_ne 31 (by decide)]; exact gr3_eq
        · simp [vy10]
      · by_cases h32 : j = 32
        · subst h32; exact ⟨x10, gr4_eq, cx10, by simp [vx10]⟩
        · have hj30 : j < 30 := by omega
          have hpres : range4.val[j]? = range1.val[j]? := by
            rw [gr4_ne j (by omega), gr3_ne j (by omega), gr2_ne j (by omega)]
          rw [hpres]
          by_cases h10 : j < 10
          · obtain ⟨q, hq, cq, vq⟩ := (hrange1 j h10).1
            exact ⟨q, hq, cq, by simp [h30, h31, h32, Payment.bits, hj30, h10, vq]⟩
          · by_cases h20 : j < 20
            · obtain ⟨q, hq, cq, vq⟩ := (hrange1 (j - 10) (by omega)).2.1
              exact ⟨q, by rw [show 10 + (j - 10) = j by omega] at hq; exact hq, cq,
                by simp [h30, h31, h32, Payment.bits, hj30, h10, h20, vq]⟩
            · obtain ⟨q, hq, cq, vq⟩ := (hrange1 (j - 20) (by omega)).2.2
              exact ⟨q, by rw [show 20 + (j - 20) = j by omega] at hq; exact hq, cq,
                by simp [h30, h31, h32, Payment.bits, hj30, h10, h20, vq]⟩
  have hr4_len : (Array.to_slice range4).val.length = 33 := by simpa [Array.to_slice] using range4.property
  obtain ⟨pk1, epk1, hpk1⟩ := add_preweighted_shared_refines packed f hpack 48#usize
    (Array.to_slice range4) (Payment.amount zf yf xf) rangeSel crangeSel
    (by rw [hr4_len]; decide)
    (by intro j hj; rw [hr4_len] at hj; simpa [Array.to_slice] using hrange4_vals j hj)
  -- Conservation part
  have hrow1014 : (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 6#usize).val = 1014 := by
    have hS := usize_size_ge
    unfold VALUE_AUX_BLOCK
    rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
      usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]
    decide
  obtain ⟨consSel, econsSel, cconsSel, vconsSel⟩ :=
    selectors_row_refines hsel (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 6#usize)
      (by rw [hrow1014]; decide)
  rw [hrow1014] at vconsSel
  obtain ⟨part1, prec, eloop1, cprec, vprec, hpart1⟩ := add_value_loop1_refines openings.z openings.succ_z zf yf
    (fun k hk => hz k (by omega)) (fun k hk => hy k (by omega)) range4
    ⟨fun k hk => by
        obtain ⟨q, hq, cq, vq⟩ := (hrange1 k hk).1
        exact ⟨q, by rw [gr4_ne k (by omega), gr3_ne k (by omega), gr2_ne k (by omega)]; exact hq, cq, vq⟩,
      fun k hk => by
        obtain ⟨q, hq, cq, vq⟩ := (hrange1 k hk).2.1
        exact ⟨q, by rw [gr4_ne (10 + k) (by omega), gr3_ne (10 + k) (by omega), gr2_ne (10 + k) (by omega)]; exact hq, cq, vq⟩⟩
    (Array.repeat 31#usize Quintic.ZERO) Quintic.ZERO canon_quintic_zero 0#usize (by decide)
    (fun j hj => by simp only [UScalar.ofNatCore_val_eq] at hj; omega)
  obtain ⟨z2, hz2, cz2, vz2⟩ := hz 2 (by decide)
  obtain ⟨q17, eq17, cq17, vq17⟩ := f_sub z2 prec cz2 cprec
  obtain ⟨part2, epart2, gp2_eq, gp2_ne⟩ := array_update_ok part1 30#usize q17 (by decide)
  simp only [UScalar.ofNatCore_val_eq] at gp2_ne
  have hpart2_vals : ∀ j < 31, ∃ q, part2.val[j]? = some q ∧ CanonF q ∧
      absF q = Payment.conservation s zf yf j := by
    intro j hj
    unfold Payment.conservation
    by_cases h30 : j = 30
    · subst h30
      refine ⟨q17, gp2_eq, cq17, ?_⟩
      simp only [↓reduceIte, vq17, vz2, vprec, absF_zero, zero_add, UScalar.ofNatCore_val_eq,
        Nat.zero_le, Payment.binaryValue]
    · rw [gp2_ne j h30]
      obtain ⟨q, hq, cq, vq⟩ := hpart1 j (by omega)
      refine ⟨q, hq, cq, ?_⟩
      simp [h30, show j ≠ 33 by omega, show j ≠ 34 by omega, Payment.bits, show j < 30 by omega, vq]
  have hp2_len : (Array.to_slice part2).val.length = 31 := by simpa [Array.to_slice] using part2.property
  obtain ⟨pk2, epk2, hpk2⟩ := add_preweighted_shared_refines pk1 _ hpk1 48#usize
    (Array.to_slice part2) (Payment.conservation s zf yf) consSel cconsSel
    (by rw [hp2_len]; decide)
    (by intro j hj; rw [hp2_len] at hj; simpa [Array.to_slice] using hpart2_vals j hj)
  obtain ⟨z0, hz0, cz0, vz0⟩ := hz 0 (by decide)
  obtain ⟨z1, hz1, cz1, vz1⟩ := hz 1 (by decide)
  obtain ⟨q20, eq20, cq20, vq20⟩ := f_sub z0 z1 cz0 cz1
  obtain ⟨q21, eq21, cq21, vq21⟩ := f_sub q20 z2 cq20 cz2
  obtain ⟨q22, eq22, cq22, vq22⟩ := f_mul consSel q21 cconsSel cq21
  obtain ⟨y0, hy0, cy0, vy0⟩ := hy 0 (by decide)
  obtain ⟨y1, hy1, cy1, vy1⟩ := hy 1 (by decide)
  obtain ⟨q25, eq25, cq25, vq25⟩ := f_sub y0 y1 cy0 cy1
  obtain ⟨q26, eq26, cq26, vq26⟩ := lift_m31_refines fee hfee_c
  obtain ⟨q27, eq27, cq27, vq27⟩ := f_sub q25 q26 cq25 cq26
  obtain ⟨q28, eq28, cq28, vq28⟩ := f_mul consSel q27 cconsSel cq27
  let s22 : Slice Quintic := Array.to_slice (Array.make 2#usize [q22, q28])
  have hs22_len : s22.val.length = 2 := rfl
  obtain ⟨pk3, epk3, hpk3⟩ := add_preweighted_refines pk2 _ hpk2 81#usize
    s22 (fun j => if j = 0 then absF q22 else absF q28)
    (by rw [hs22_len]; decide) (by
      intro j hj; rw [hs22_len] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ⟨q22, rfl, cq22, by simp⟩
      · exact ⟨q28, rfl, cq28, by simp⟩)
  refine ⟨pk3, ?_, ?_⟩
  · simp only [add_value_lanes_24, eh63, el0, el2, eq3, el4, eq5, erangeSel, erange1, erec0,
      erec1, bind_lift, eq8, eq9, erec2, eq11, erec,
      array_index_of_getElem? openings.z 10#usize hz10, eq13, erange2,
      array_index_of_getElem? openings.succ_z 10#usize hy10, erange3,
      array_index_of_getElem? openings.xor12_z 10#usize hx10, erange4, epk1, econsSel, eloop1,
      array_index_of_getElem? openings.z 2#usize hz2, eq17, epart2, epk2,
      array_index_of_getElem? openings.z 0#usize hz0,
      array_index_of_getElem? openings.z 1#usize hz1, eq20, eq21, eq22,
      array_index_of_getElem? openings.succ_z 0#usize hy0,
      array_index_of_getElem? openings.succ_z 1#usize hy1, eq25, eq26, eq27, eq28, epk3,
      s22, bind_ok, Aeneas.Std.uncurry]
  · have hrange_eq : absF rangeSel = Payment.selector x 1008 + Payment.selector x 1010 + Payment.selector x 1012 := by
      rw [vrangeSel, vh63, vq5, vq3, vl0, vl2, vl4, selector_eq_mul x 1008, selector_eq_mul x 1010,
        selector_eq_mul x 1012]
      simp only [UScalar.ofNatCore_val_eq]; norm_num; ring
    intro g
    obtain ⟨q, hq, cq, vq⟩ := hpk3 g
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; apply pack_congr; intro s' _
    rw [hr4_len, hp2_len, hs22_len]
    simp only [UScalar.ofNatCore_val_eq, Nat.reduceAdd, hrange_eq, vconsSel, vq22, vq21,
      vq20, vz0, vz1, vz2, vq28, vq27, vq25, vq26, vy0, vy1, hfee_v]
    unfold valueLane
    by_cases h48 : 48 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 84
    · rw [ite_eq_left h48]
      by_cases h79 : 4 * g.val + s' < 79
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
      · by_cases h81 : 4 * g.val + s' < 81
        · have hcz : Payment.conservation s zf yf (4 * g.val + s' - 48) = 0 := by
            unfold Payment.conservation Payment.bits
            have : 4 * g.val + s' - 48 = 31 ∨ 4 * g.val + s' - 48 = 32 := by omega
            rcases this with h | h <;> simp [h]
          rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hcz]; ring
        · by_cases h83 : 4 * g.val + s' < 83
          · have haz : Payment.amount zf yf xf (4 * g.val + s' - 48) = 0 := by
              unfold Payment.amount Payment.bits
              have : 4 * g.val + s' - 48 = 33 ∨ 4 * g.val + s' - 48 = 34 := by omega
              rcases this with h | h <;> simp [h]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), haz]
            rcases (show 4 * g.val + s' = 81 ∨ 4 * g.val + s' = 82 by omega) with h | h
            · rw [h]; simp only [Payment.conservation]; norm_num
            · rw [h]; simp only [Payment.conservation]; norm_num
          · have h83e : 4 * g.val + s' = 83 := by omega
            have haz : Payment.amount zf yf xf 35 = 0 := by unfold Payment.amount Payment.bits; simp
            have hcz : Payment.conservation s zf yf 35 = 0 := by unfold Payment.conservation Payment.bits; simp
            rw [h83e]; norm_num [haz, hcz]
    · rw [ite_eq_right h48, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

/-! ### 6. `add_occupancy_lanes_24` (V2-PIN-5 Option B3: row `1017` only) -/

def occLane (_s : Payment.Statement) (x : Fin 10 → F) (zf : Payment.State) (lane : ℕ) : F :=
  if lane < 24 then
    Payment.selector x 1017 * Payment.occupancyB3 zf lane
  else 0

theorem add_occupancy_lanes_24_refines (packed : Array Quintic 24#usize) (f : ℕ → F)
    (hpack : PackedOK packed f) (s : Payment.Statement) (variant : Variant24)
    (_hvar : match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false)
    (z : Array Quintic 24#usize) (zf : Payment.State)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x) :
    ∃ out, add_occupancy_lanes_24 packed variant z sel = Result.ok out ∧
      PackedOK out (fun lane => f lane + occLane s x zf lane) := by
  have hS := usize_size_ge
  have h1017 : (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 9#usize).val = 1017 := by
    unfold VALUE_AUX_BLOCK
    rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
      usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
  obtain ⟨inp, einp, cinp, vinp⟩ :=
    selectors_row_refines hsel (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 9#usize)
      (by rw [h1017]; decide)
  rw [h1017] at vinp
  obtain ⟨occ, hocc, cocc, vocc⟩ := hz 0 (by decide)
  obtain ⟨q, eq, cq, vq⟩ := f_sub occ Quintic.ONE cocc canon_quintic_one
  obtain ⟨q1, eq1, cq1, vq1⟩ := f_mul occ q cocc cq
  obtain ⟨z1, hz1, cz1, vz1⟩ := hz 1 (by decide)
  obtain ⟨q3, eq3, cq3, vq3⟩ := f_sub Quintic.ONE occ canon_quintic_one cocc
  obtain ⟨q4, eq4, cq4, vq4⟩ := f_mul z1 q3 cz1 cq3
  let s0 : Slice Quintic := Array.to_slice (Array.make 2#usize [q1, q4])
  have hs0_len : s0.val.length = 2 := rfl
  obtain ⟨pk1, epk1, hpk1⟩ := add_preweighted_shared_refines packed f hpack 0#usize
    s0 (fun j => if j = 0 then absF q1 else absF q4) inp cinp
    (by rw [hs0_len]; decide) (by
      intro j hj; rw [hs0_len] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ⟨q1, rfl, cq1, by simp⟩
      · exact ⟨q4, rfl, cq4, by simp⟩)
  refine ⟨pk1, ?_, ?_⟩
  · unfold add_occupancy_lanes_24
    simp only [bind_lift, einp, array_index_of_getElem? z 0#usize hocc, eq, eq1,
      array_index_of_getElem? z 1#usize hz1, eq3, eq4, epk1, s0, bind_ok]
  · intro g
    obtain ⟨q', hq', cq', vq'⟩ := hpk1 g
    refine ⟨q', hq', cq', ?_⟩
    rw [vq']; apply pack_congr; intro s' _
    rw [hs0_len]
    simp only [UScalar.ofNatCore_val_eq, Nat.reduceAdd, zero_add, vq1, vq, vq4, vq3,
      absF_one, vocc, vz1, vinp]
    unfold occLane Payment.occupancyB3
    by_cases h0 : 4 * g.val + s' = 0
    · rw [h0]; norm_num
    · by_cases h1 : 4 * g.val + s' = 1
      · rw [h1]; norm_num
      · have hno : ¬ (4 * g.val + s' < 2) := by omega
        simp only [hno, and_false, ↓reduceIte, h0, h1]
        by_cases h24 : 4 * g.val + s' < 24
        · simp only [h24, ↓reduceIte]; ring
        · simp only [h24, ↓reduceIte]

/-! ### 7. `add_public_digest_lanes_24` -/

def digestLane (s : Payment.Statement) (x : Fin 10 → F) (zf : Payment.State) (lane : ℕ) : F :=
  if h : 84 ≤ lane ∧ lane < 94 then
    ∑ r : Fin 1024, Payment.selector x r.val * Payment.digests s r.val zf ⟨lane - 84, by omega⟩
  else 0

private theorem empty_roots_match (level : Fin 20) :
    ∃ a, aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[level.val]? = some a ∧
      ∀ k : Fin 10, ∃ m, a.val[k.val]? = some m ∧ CanonM31 m ∧
        algebraMap M F (absM31 m) = (((emptyRoots[level.val]?.getD [])[k.val]?.getD 0 : ℕ) : F) := by
  have hchk : ∀ lvl : Fin 20, ∀ k : Fin 10,
      let row := (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]?.getD
        (Array.repeat 10#usize 0#u32))
      let m := row.val[k.val]?.getD 0#u32
      m.val < p ∧ m.val = (emptyRoots[lvl.val]?.getD [])[k.val]?.getD 0 := by
    unfold aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 p emptyRoots
    decide
  have hlt21 : level.val < aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length := by
    rw [aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property]; simp only [UScalar.ofNatCore_val_eq]; omega
  refine ⟨aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[level.val], List.getElem?_eq_getElem hlt21, ?_⟩
  intro k
  have hlt10 : k.val < (aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[level.val]).val.length := by
    rw [(aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[level.val]).property]
    simp only [UScalar.ofNatCore_val_eq]; exact k.isLt
  refine ⟨(aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[level.val]).val[k.val],
    List.getElem?_eq_getElem hlt10, ?_, ?_⟩
  · have h := (hchk level k).1
    simp only [List.getElem?_eq_getElem hlt21, Option.getD_some, List.getElem?_eq_getElem hlt10] at h
    exact h
  · have h := (hchk level k).2
    simp only [List.getElem?_eq_getElem hlt21, Option.getD_some, List.getElem?_eq_getElem hlt10] at h
    unfold absM31; rw [h, map_natCast]

def Dots10OK (dots : Array ScalarDot 10#usize) (n : ℕ) (v : Fin 10 → F) : Prop :=
  ∀ k : Fin 10, ∃ sd, dots.val[k.val]? = some sd ∧ ScalarDotVal sd n (v k)

private theorem push_digest_loop_refines (hQ : Quintic) (chQ : CanonF hQ)
    (d : Array aspis_core.field.M31 10#usize) (df : Fin 10 → F)
    (hd : ∀ k : Fin 10, ∃ m, d.val[k.val]? = some m ∧ CanonM31 m ∧ algebraMap M F (absM31 m) = df k)
    (n : ℕ) (hn : n + 1 < UScalar.size .Usize)
    (dots : Array ScalarDot 10#usize) (v : Fin 10 → F) (i : Usize) (hi : i.val ≤ 10)
    (hpre : ∀ k : Fin 10, ∃ sd, dots.val[k.val]? = some sd ∧
      if k.val < i.val then ScalarDotVal sd (n + 1) (v k + absF hQ * df k)
      else ScalarDotVal sd n (v k)) :
    ∃ out, add_public_digest_lanes_24.push_digest_loop dots hQ d i = Result.ok out ∧
      Dots10OK out (n + 1) (fun k => v k + absF hQ * df k) := by
  have hS := usize_size_ge
  induction hrem : 10 - i.val generalizing dots i with
  | zero =>
    have hnot : ¬ (i < 10#usize) := by change ¬ (i.val < 10); omega
    refine ⟨dots, ?_, fun k => ?_⟩
    · unfold add_public_digest_lanes_24.push_digest_loop; rw [loop]
      simp [add_public_digest_lanes_24.push_digest_loop.body, hnot]
    · obtain ⟨sd, hsd, hval⟩ := hpre k
      exact ⟨sd, hsd, by simpa [show k.val < i.val by omega] using hval⟩
  | succ rem ih =>
    have hilt : i.val < 10 := by omega
    have hcond : i < 10#usize := hilt
    obtain ⟨sd, back, him, hsd_eq, hback⟩ := array_index_mut_ok dots i hilt
    obtain ⟨sd0, hsd0, hsd0_val⟩ := hpre ⟨i.val, hilt⟩
    have hsd_same : sd = sd0 := Option.some.inj (hsd_eq.symm.trans hsd0)
    subst hsd_same
    simp only [lt_irrefl, ↓reduceIte] at hsd0_val
    obtain ⟨m, hm, cm, vm⟩ := hd ⟨i.val, hilt⟩
    obtain ⟨sd1, esd1, hsd1_val⟩ := scalar_dot_push hsd0_val hn chQ cm
    rw [vm] at hsd1_val
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hpre1 : ∀ k : Fin 10, ∃ sd', (back sd1).val[k.val]? = some sd' ∧
        if k.val < (Usize.wrapping_add i 1#usize).val then ScalarDotVal sd' (n + 1) (v k + absF hQ * df k)
        else ScalarDotVal sd' n (v k) := by
      intro k; rw [hi1]
      by_cases hke : k.val = i.val
      · have hke' : k = ⟨i.val, hilt⟩ := Fin.ext hke
        subst hke'
        exact ⟨sd1, (hback sd1).1, by simp [hsd1_val]⟩
      · rw [(hback sd1).2 k.val hke]
        obtain ⟨sd', hsd', hval'⟩ := hpre k
        refine ⟨sd', hsd', ?_⟩
        by_cases hlt : k.val < i.val
        · simpa [hlt, show k.val < i.val + 1 by omega] using hval'
        · simpa [hlt, show ¬ (k.val < i.val + 1) by omega] using hval'
    obtain ⟨out, eout, hout⟩ := ih (back sd1) (Usize.wrapping_add i 1#usize) (by omega) hpre1 (by omega)
    refine ⟨out, ?_, hout⟩
    have hbody : add_public_digest_lanes_24.push_digest_loop.body hQ d dots i =
        Result.ok (ControlFlow.cont (back sd1, Usize.wrapping_add i 1#usize)) := by
      simp only [add_public_digest_lanes_24.push_digest_loop.body, hcond, ↓reduceIte, him,
        array_index_of_getElem? d i hm, esd1, bind_lift, bind_ok, Aeneas.Std.uncurry]
    unfold add_public_digest_lanes_24.push_digest_loop; rw [loop]; simp only [hbody, bind_ok]; exact eout

private theorem push_digest_refines {dots : Array ScalarDot 10#usize} {n : ℕ} {v : Fin 10 → F}
    (hdots : Dots10OK dots n v) (hn : n + 1 < UScalar.size .Usize)
    {hQ : Quintic} (chQ : CanonF hQ)
    {d : Array aspis_core.field.M31 10#usize} {df : Fin 10 → F}
    (hd : ∀ k : Fin 10, ∃ m, d.val[k.val]? = some m ∧ CanonM31 m ∧ algebraMap M F (absM31 m) = df k) :
    ∃ out, add_public_digest_lanes_24.push_digest dots hQ d = Result.ok out ∧
      Dots10OK out (n + 1) (fun k => v k + absF hQ * df k) :=
  push_digest_loop_refines hQ chQ d df hd n hn dots v 0#usize (by decide) (fun k => by
    obtain ⟨sd, hsd, hval⟩ := hdots k
    exact ⟨sd, hsd, by simp [hval]⟩)

private theorem finish_bucket_refines (packed : Array Quintic 24#usize) (f : ℕ → F) (hpack : PackedOK packed f)
    (lowQ hSum : Quintic) (clow : CanonF lowQ) (chSum : CanonF hSum)
    (dots : Array ScalarDot 10#usize) (n : ℕ) (dv : Fin 10 → F) (hdots : Dots10OK dots n dv)
    (z : Array Quintic 24#usize) (zf : Payment.State)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (st : Usize) (hst : st.val + 10 ≤ 24) :
    ∃ out, add_public_digest_lanes_24.finish_bucket packed lowQ hSum dots z st = Result.ok out ∧
      PackedOK out (fun lane => f lane +
        if h : 84 ≤ lane ∧ lane < 94 then
          absF lowQ * (absF hSum * zf (st.val + (lane - 84)) - dv ⟨lane - 84, by omega⟩)
        else 0) := by
  have hS := usize_size_ge
  obtain ⟨pLow, epLow, hpLow_v, hpLow_b⟩ := build_multiplier lowQ clow
  have hst4 : (Usize.wrapping_add st 4#usize).val = st.val + 4 := by
    rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
  have hst8 : (Usize.wrapping_add st 8#usize).val = st.val + 8 := by
    rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
  have hst9 : (Usize.wrapping_add st 9#usize).val = st.val + 9 := by
    rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
  obtain ⟨s0, z0, es0, ez0, cz0, vz0⟩ := pack_base4_range_ok z zf hz st (Usize.wrapping_add st 4#usize)
    hst4 (by omega)
  obtain ⟨s1, z1, es1, ez1, cz1, vz1⟩ := pack_base4_range_ok z zf hz (Usize.wrapping_add st 4#usize)
    (Usize.wrapping_add st 8#usize) (by omega) (by omega)
  obtain ⟨q8, hq8, cq8, vq8⟩ := hz (st.val + 8) (by omega)
  obtain ⟨q9, hq9, cq9, vq9⟩ := hz (st.val + 9) (by omega)
  obtain ⟨z2, ez2, cz2, vz2⟩ := pack_four_val q8 q9 Quintic.ZERO Quintic.ZERO cq8 cq9 canon_quintic_zero canon_quintic_zero
  have rdot (k : Usize) (hk : k.val < 10) : ∃ sd q, Array.index_usize dots k = Result.ok sd ∧
      ScalarDot.finish sd = Result.ok q ∧ CanonF q ∧ absF q = dv ⟨k.val, hk⟩ := by
    obtain ⟨sd, hsd, hval⟩ := hdots ⟨k.val, hk⟩
    obtain ⟨q, eq, cq, vq⟩ := scalar_dot_finish hval
    exact ⟨sd, q, array_index_of_getElem? dots k hsd, eq, cq, vq⟩
  obtain ⟨sd0, d0, isd0, ed0, cd0, vd0⟩ := rdot 0#usize (by decide)
  obtain ⟨sd1, d1, isd1, ed1, cd1, vd1⟩ := rdot 1#usize (by decide)
  obtain ⟨sd2, d2, isd2, ed2, cd2, vd2⟩ := rdot 2#usize (by decide)
  obtain ⟨sd3, d3, isd3, ed3, cd3, vd3⟩ := rdot 3#usize (by decide)
  obtain ⟨sd4, d4, isd4, ed4, cd4, vd4⟩ := rdot 4#usize (by decide)
  obtain ⟨sd5, d5, isd5, ed5, cd5, vd5⟩ := rdot 5#usize (by decide)
  obtain ⟨sd6, d6, isd6, ed6, cd6, vd6⟩ := rdot 6#usize (by decide)
  obtain ⟨sd7, d7, isd7, ed7, cd7, vd7⟩ := rdot 7#usize (by decide)
  obtain ⟨sd8, d8, isd8, ed8, cd8, vd8⟩ := rdot 8#usize (by decide)
  obtain ⟨sd9, d9, isd9, ed9, cd9, vd9⟩ := rdot 9#usize (by decide)
  obtain ⟨e0, ee0, ce0, ve0⟩ := pack_four_val d0 d1 d2 d3 cd0 cd1 cd2 cd3
  obtain ⟨e1, ee1, ce1, ve1⟩ := pack_four_val d4 d5 d6 d7 cd4 cd5 cd6 cd7
  obtain ⟨e2, ee2, ce2, ve2⟩ := pack_four_val d8 d9 Quintic.ZERO Quintic.ZERO cd8 cd9 canon_quintic_zero canon_quintic_zero
  obtain ⟨p21, hp21, cp21, vp21⟩ := hpack 21
  obtain ⟨q13, eq13, cq13, vq13⟩ := f_mul hSum z0 chSum cz0
  obtain ⟨q14, eq14, cq14, vq14⟩ := f_sub q13 e0 cq13 ce0
  obtain ⟨q15, eq15, cq15, vq15⟩ := prepared_mul pLow q14 hpLow_b cq14
  obtain ⟨q16, eq16, cq16, vq16⟩ := f_add p21 q15 cp21 cq15
  obtain ⟨pk1, epk1, gp1_eq, gp1_ne⟩ := array_update_ok packed 21#usize q16 (by decide)
  obtain ⟨p22, hp22, cp22, vp22⟩ := hpack 22
  obtain ⟨q18, eq18, cq18, vq18⟩ := f_mul hSum z1 chSum cz1
  obtain ⟨q19, eq19, cq19, vq19⟩ := f_sub q18 e1 cq18 ce1
  obtain ⟨q20, eq20, cq20, vq20⟩ := prepared_mul pLow q19 hpLow_b cq19
  obtain ⟨q21, eq21, cq21, vq21⟩ := f_add p22 q20 cp22 cq20
  obtain ⟨pk2, epk2, gp2_eq, gp2_ne⟩ := array_update_ok pk1 22#usize q21 (by decide)
  obtain ⟨p23, hp23, cp23, vp23⟩ := hpack 23
  obtain ⟨q23, eq23, cq23, vq23⟩ := f_mul hSum z2 chSum cz2
  obtain ⟨q24, eq24, cq24, vq24⟩ := f_sub q23 e2 cq23 ce2
  obtain ⟨q25, eq25, cq25, vq25⟩ := prepared_mul pLow q24 hpLow_b cq24
  obtain ⟨q26, eq26, cq26, vq26⟩ := f_add p23 q25 cp23 cq25
  obtain ⟨pk3, epk3, gp3_eq, gp3_ne⟩ := array_update_ok pk2 23#usize q26 (by decide)
  have hr21 : Array.index_usize packed 21#usize = Result.ok p21 := array_index_of_getElem? packed 21#usize hp21
  have hr22 : Array.index_usize pk1 22#usize = Result.ok p22 := array_index_of_getElem? pk1 22#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gp1_ne 22 (by decide)]; exact hp22)
  have hr23 : Array.index_usize pk2 23#usize = Result.ok p23 := array_index_of_getElem? pk2 23#usize (by
    simp only [UScalar.ofNatCore_val_eq]; rw [gp2_ne 23 (by decide), gp1_ne 23 (by decide)]; exact hp23)
  refine ⟨pk3, ?_, ?_⟩
  · simp only [add_public_digest_lanes_24.finish_bucket, epLow, bind_lift, es0, ez0, es1, ez1,
      array_index_of_getElem? z (Usize.wrapping_add st 8#usize) (by rw [hst8]; exact hq8),
      array_index_of_getElem? z (Usize.wrapping_add st 9#usize) (by rw [hst9]; exact hq9),
      ez2, isd0, ed0, isd1, ed1, isd2, ed2, isd3, ed3, ee0, isd4, ed4, isd5, ed5, isd6, ed6,
      isd7, ed7, ee1, isd8, ed8, isd9, ed9, ee2, hr21, eq13, eq14, eq15, eq16, epk1,
      hr22, eq18, eq19, eq20, eq21, epk2, hr23, eq23, eq24, eq25, eq26, epk3, bind_ok]
  · intro g
    by_cases h21 : g.val = 21
    · refine ⟨q16, ?_, cq16, ?_⟩
      · rw [h21, gp3_ne 21 (by decide), gp2_ne 21 (by decide)]; exact gp1_eq
      · rw [vq16, vp21, vq15, hpLow_v, vq14, vq13, vz0, ve0, vd0, vd1, vd2, vd3, h21, pack_add]
        simp only [show (21 : Fin 24).val = 21 from rfl]
        congr 1; rw [pack_val_four]
        simp only [show (84:ℕ) ≤ 4*21 ∧ 4*21 < 94 by decide, show (84:ℕ) ≤ 4*21+1 ∧ 4*21+1 < 94 by decide,
          show (84:ℕ) ≤ 4*21+2 ∧ 4*21+2 < 94 by decide, show (84:ℕ) ≤ 4*21+3 ∧ 4*21+3 < 94 by decide,
          and_self, ↓reduceDIte, show 4*21 - 84 = 0 by decide, show 4*21+1 - 84 = 1 by decide,
          show 4*21+2 - 84 = 2 by decide, show 4*21+3 - 84 = 3 by decide, add_zero,
          UScalar.ofNatCore_val_eq]
        ring
    · by_cases h22 : g.val = 22
      · refine ⟨q21, ?_, cq21, ?_⟩
        · rw [h22, gp3_ne 22 (by decide)]; exact gp2_eq
        · rw [vq21, vp22, vq20, hpLow_v, vq19, vq18, vz1, hst4, ve1, vd4, vd5, vd6, vd7, h22, pack_add]
          simp only [show (22 : Fin 24).val = 22 from rfl]
          congr 1; rw [pack_val_four]
          simp only [show (84:ℕ) ≤ 4*22 ∧ 4*22 < 94 by decide, show (84:ℕ) ≤ 4*22+1 ∧ 4*22+1 < 94 by decide,
            show (84:ℕ) ≤ 4*22+2 ∧ 4*22+2 < 94 by decide, show (84:ℕ) ≤ 4*22+3 ∧ 4*22+3 < 94 by decide,
            and_self, ↓reduceDIte, show 4*22 - 84 = 4 by decide, show 4*22+1 - 84 = 5 by decide,
            show 4*22+2 - 84 = 6 by decide, show 4*22+3 - 84 = 7 by decide,
            show st.val + 4 + 1 = st.val + 5 by omega, show st.val + 4 + 2 = st.val + 6 by omega,
            show st.val + 4 + 3 = st.val + 7 by omega, UScalar.ofNatCore_val_eq]
          ring
      · by_cases h23 : g.val = 23
        · refine ⟨q26, h23 ▸ gp3_eq, cq26, ?_⟩
          rw [vq26, vp23, vq25, hpLow_v, vq24, vq23, vz2, ve2, vq8, vq9, vd8, vd9, absF_zero, h23, pack_add]
          simp only [show (23 : Fin 24).val = 23 from rfl]
          congr 1; rw [pack_val_four]
          simp only [show (84:ℕ) ≤ 4*23 ∧ 4*23 < 94 by decide, show (84:ℕ) ≤ 4*23+1 ∧ 4*23+1 < 94 by decide,
            show ¬ ((84:ℕ) ≤ 4*23+2 ∧ 4*23+2 < 94) by decide, show ¬ ((84:ℕ) ≤ 4*23+3 ∧ 4*23+3 < 94) by decide,
            and_self, ↓reduceDIte, show 4*23 - 84 = 8 by decide, show 4*23+1 - 84 = 9 by decide,
            UScalar.ofNatCore_val_eq]
          ring
        · obtain ⟨q, hq, cq, vq⟩ := hpack g
          refine ⟨q, ?_, cq, ?_⟩
          · rw [gp3_ne g.val h23, gp2_ne g.val h22, gp1_ne g.val h21]; exact hq
          · rw [vq]; apply pack_congr; intro s' hs'
            simp [show ¬ (84 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 94) by omega]

private theorem digest_init_dots_ok {C : Type}
    (inst : core.ops.function.FnMut C Usize ScalarDot) (c : C)
    (hcall : ∀ j : Usize, inst.call_mut c j = do let sd ← ScalarDot.new; Result.ok (sd, c)) :
    ∃ dots : Array ScalarDot 10#usize,
      core.array.from_fn 10#usize inst c = Result.ok dots ∧ Dots10OK dots 0 (fun _ => 0) := by
  let post : ℕ → ScalarDot × C → Prop := fun _ p => p.2 = c ∧ ScalarDotVal p.1 0 0
  have hspec := core.array.from_fn.spec_stateless 10#usize inst c (post := post)
    (by
      intro j _
      obtain ⟨sd, esd, hsd⟩ := scalar_dot_init
      change Aeneas.Std.WP.spec (inst.call_mut c j) (post j.val)
      rw [hcall j, esd, bind_ok, Aeneas.Std.WP.spec_ok]
      exact ⟨rfl, hsd⟩)
    (fun _ _ hp => hp.1)
  rcases outcome (core.array.from_fn 10#usize inst c) with hdiv | ⟨e, hfail⟩ | ⟨dots, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    refine ⟨dots, hok, fun k => ?_⟩
    have hlt : k.val < dots.val.length := by rw [dots.property]; exact k.isLt
    exact ⟨dots.val[k.val], List.getElem?_eq_getElem hlt, (hspec k.val hlt).2⟩

private theorem add_public_digest_loop_refines {sel : Selectors24} {x : Fin 10 → F} (hsel : SelectorsOK sel x)
    (s : Payment.Statement) (idx : U64) (hidx : idx.val = s.appendIndex)
    (front : Array (Array aspis_core.field.M31 10#usize) 20#usize)
    (hfront : ∀ j : Fin 20, ∃ a, front.val[j.val]? = some a ∧ DigestM31Match a (s.frontier j.val))
    (bSum cSum : Quintic) (cbSum : CanonF bSum) (ccSum : CanonF cSum)
    (bDots cDots : Array ScalarDot 10#usize) (nb nc : ℕ) (bv cv : Fin 10 → F)
    (hbDots : Dots10OK bDots nb bv) (hcDots : Dots10OK cDots nc cv)
    (lvl : Usize) (hlvl : lvl.val ≤ 20) (hnb : nb + (20 - lvl.val) < UScalar.size .Usize)
    (hnc : nc + (20 - lvl.val) < UScalar.size .Usize) :
    ∃ bSum' cSum' bDots' cDots' nb' nc',
      add_public_digest_lanes_24_loop sel.high idx front bSum cSum bDots cDots lvl =
        Result.ok (bSum', cSum', bDots', cDots') ∧
      CanonF bSum' ∧ CanonF cSum' ∧
      absF bSum' = absF bSum + (∑ j : Fin 20, if lvl.val ≤ j.val ∧ !(s.appendIndex.testBit j.val) then
        Payment.blockSelector x (34 + j.val) else 0) ∧
      absF cSum' = absF cSum + (∑ j : Fin 20, if lvl.val ≤ j.val ∧ s.appendIndex.testBit j.val then
        Payment.blockSelector x (34 + j.val) else 0) ∧
      Dots10OK bDots' nb' (fun k => bv k + ∑ j : Fin 20, if lvl.val ≤ j.val ∧ !(s.appendIndex.testBit j.val) then
        Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0) ∧
      Dots10OK cDots' nc' (fun k => cv k + ∑ j : Fin 20, if lvl.val ≤ j.val ∧ s.appendIndex.testBit j.val then
        Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k) else 0) := by
  have hS := usize_size_ge
  induction hd : 20 - lvl.val generalizing bSum cSum bDots cDots nb nc bv cv lvl with
  | zero =>
    have hnot : ¬ (lvl < 20#usize) := by change ¬ (lvl.val < 20); omega
    refine ⟨bSum, cSum, bDots, cDots, nb, nc, ?_, cbSum, ccSum, ?_, ?_, ?_, ?_⟩
    · unfold add_public_digest_lanes_24_loop; rw [loop]
      simp [add_public_digest_lanes_24_loop.body, hnot]
    · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega)), add_zero]
    · rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega)), add_zero]
    · convert hbDots using 1; funext k
      rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega)), add_zero]
    · convert hcDots using 1; funext k
      rw [Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega)), add_zero]
  | succ rem ih =>
    have hlt : lvl.val < 20 := by omega
    have hcond : lvl < 20#usize := hlt
    have h34 : (Usize.wrapping_add 34#usize lvl).val = 34 + lvl.val := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨hQ, hhQ, chQ, vhQ⟩ := hsel.1 ⟨34 + lvl.val, by omega⟩
    have hr_h : Array.index_usize sel.high (Usize.wrapping_add 34#usize lvl) = Result.ok hQ :=
      array_index_of_getElem? sel.high _ (by rw [h34]; exact hhQ)
    have hlvl32 : (UScalar.cast .U32 lvl).val = lvl.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U32 lvl (by change lvl.val < 4294967296; omega)
    have hbit_val : ((U64.wrapping_shr idx (UScalar.cast .U32 lvl)) &&& 1#u64).val =
        if s.appendIndex.testBit lvl.val then 1 else 0 := by
      rw [u64_and1_val, u64_shr_val idx (UScalar.cast .U32 lvl) (by rw [hlvl32]; omega),
        hlvl32, hidx, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases h : (s.appendIndex / 2 ^ lvl.val) % 2 with
      | zero => simp [Nat.and_one_is_mod, h]
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp [Nat.and_one_is_mod, h]
    have hlvl1 : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hsplit (P : Fin 20 → Bool) (g : Fin 20 → F) :
        (∑ j : Fin 20, if lvl.val ≤ j.val ∧ P j = true then g j else 0) =
        (if P ⟨lvl.val, hlt⟩ = true then g ⟨lvl.val, hlt⟩ else 0) +
        ∑ j : Fin 20, if lvl.val + 1 ≤ j.val ∧ P j = true then g j else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨lvl.val, hlt⟩ : Fin 20))]
      simp only [le_refl, true_and]
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨lvl.val, hlt⟩ : Fin 20))]
      simp only [show ¬ (lvl.val + 1 ≤ lvl.val ∧ P ⟨lvl.val, hlt⟩ = true) by omega, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      have hne : j.val ≠ lvl.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases hc : lvl.val ≤ j.val ∧ P j = true
      · rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨by omega, h.2⟩)]
    by_cases htb : s.appendIndex.testBit lvl.val = false
    · have h0 : ((U64.wrapping_shr idx (UScalar.cast .U32 lvl)) &&& 1#u64) = 0#u64 :=
        UScalar.eq_of_val_eq (by rw [hbit_val, htb]; rfl)
      obtain ⟨bSum1, ebSum1, cbSum1, vbSum1⟩ := f_add bSum hQ cbSum chQ
      obtain ⟨erow, herow, herow_m⟩ := empty_roots_match ⟨lvl.val, hlt⟩
      obtain ⟨bDots1, ebDots1, hbDots1⟩ := push_digest_refines hbDots (by omega) chQ herow_m
      obtain ⟨bSum', cSum', bDots', cDots', nb', nc', erun', cb', cc', vb', vc', hbd', hcd'⟩ :=
        ih bSum1 cSum cbSum1 ccSum bDots1 cDots (nb + 1) nc _ cv hbDots1 hcDots
          (Usize.wrapping_add lvl 1#usize) (by rw [hlvl1]; omega) (by rw [hlvl1]; omega)
          (by rw [hlvl1]; omega) (by rw [hlvl1]; omega)
      refine ⟨bSum', cSum', bDots', cDots', nb', nc', ?_, cb', cc', ?_, ?_, ?_, ?_⟩
      · have hbody : add_public_digest_lanes_24_loop.body sel.high idx front bSum cSum bDots cDots lvl =
            Result.ok (ControlFlow.cont (bSum1, cSum, bDots1, cDots, Usize.wrapping_add lvl 1#usize)) := by
          simp only [add_public_digest_lanes_24_loop.body, hcond, ↓reduceIte, bind_lift, hr_h,
            h0, ebSum1, array_index_of_getElem? aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl herow,
            ebDots1, bind_ok]; rfl
        unfold add_public_digest_lanes_24_loop; rw [loop]; simp only [hbody, bind_ok]; exact erun'
      · rw [vb', vbSum1, vhQ, hlvl1, hsplit (fun j => !s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val))]
        simp [htb]; ring
      · rw [vc', hlvl1, hsplit (fun j => s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val))]
        simp [htb]
      · convert hbd' using 1; funext k
        rw [vhQ, hlvl1, hsplit (fun j => !s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F))]
        simp [htb]; ring
      · convert hcd' using 1; funext k
        rw [hlvl1, hsplit (fun j => s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k))]
        simp [htb]
    · have htb' : s.appendIndex.testBit lvl.val = true := Bool.eq_true_of_not_eq_false htb
      have hne0 : ((U64.wrapping_shr idx (UScalar.cast .U32 lvl)) &&& 1#u64) ≠ 0#u64 := by
        intro heq; have := congrArg UScalar.val heq; rw [hbit_val, htb'] at this; simp at this
      obtain ⟨cSum1, ecSum1, ccSum1, vcSum1⟩ := f_add cSum hQ ccSum chQ
      obtain ⟨frow, hfrow, hfrow_m⟩ := hfront ⟨lvl.val, hlt⟩
      obtain ⟨cDots1, ecDots1, hcDots1⟩ := push_digest_refines hcDots (by omega) chQ (fun k => by
        obtain ⟨m, hm, cm, vm⟩ := hfrow_m k
        exact ⟨m, hm, cm, by rw [vm]⟩)
      obtain ⟨bSum', cSum', bDots', cDots', nb', nc', erun', cb', cc', vb', vc', hbd', hcd'⟩ :=
        ih bSum cSum1 cbSum ccSum1 bDots cDots1 nb (nc + 1) bv _ hbDots hcDots1
          (Usize.wrapping_add lvl 1#usize) (by rw [hlvl1]; omega) (by rw [hlvl1]; omega)
          (by rw [hlvl1]; omega) (by rw [hlvl1]; omega)
      refine ⟨bSum', cSum', bDots', cDots', nb', nc', ?_, cb', cc', ?_, ?_, ?_, ?_⟩
      · have hbody : add_public_digest_lanes_24_loop.body sel.high idx front bSum cSum bDots cDots lvl =
            Result.ok (ControlFlow.cont (bSum, cSum1, bDots, cDots1, Usize.wrapping_add lvl 1#usize)) := by
          simp only [add_public_digest_lanes_24_loop.body, hcond, ↓reduceIte, bind_lift, hr_h,
            hne0, ecSum1, array_index_of_getElem? front lvl hfrow, ecDots1, bind_ok]; rfl
        unfold add_public_digest_lanes_24_loop; rw [loop]; simp only [hbody, bind_ok]; exact erun'
      · rw [vb', hlvl1, hsplit (fun j => !s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val))]
        simp [htb']
      · rw [vc', vcSum1, vhQ, hlvl1, hsplit (fun j => s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val))]
        simp [htb']; ring
      · convert hbd' using 1; funext k
        rw [hlvl1, hsplit (fun j => !s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F))]
        simp [htb']
      · convert hcd' using 1; funext k
        rw [vhQ, hlvl1, hsplit (fun j => s.appendIndex.testBit j.val)
          (fun j => Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k))]
        simp [htb']; ring

theorem add_public_digest_lanes_24_refines (packed : Array Quintic 24#usize) (f : ℕ → F)
    (hpack : PackedOK packed f) (stmt : PairForestTerminalStatement24) (s : Payment.Statement)
    (hstmt : StatementMatch stmt s)
    (z : Array Quintic 24#usize) (zf : Payment.State)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x) :
    ∃ out, add_public_digest_lanes_24 packed stmt z sel = Result.ok out ∧
      PackedOK out (fun lane => f lane + digestLane s x zf lane) := by
  have hS := usize_size_ge
  have rh (k : Usize) (hk : k.val < 64) :
      ∃ q, Array.index_usize sel.high k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.blockSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.high k hq, cq, vq⟩
  have rl (k : Usize) (hk : k.val < 16) :
      ∃ q, Array.index_usize sel.low k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.localSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.2 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.low k hq, cq, vq⟩
  obtain ⟨h56, eh56, ch56, vh56⟩ := rh 56#usize (by decide)
  obtain ⟨h26, eh26, ch26, vh26⟩ := rh 26#usize (by decide)
  obtain ⟨q2, eq2, cq2, vq2⟩ := f_add h56 h26 ch56 ch26
  obtain ⟨h31, eh31, ch31, vh31⟩ := rh 31#usize (by decide)
  obtain ⟨q4, eq4, cq4, vq4⟩ := f_add q2 h31 cq2 ch31
  obtain ⟨h53, eh53, ch53, vh53⟩ := rh 53#usize (by decide)
  obtain ⟨aSum, eaSum, caSum, vaSum⟩ := f_add q4 h53 cq4 ch53
  obtain ⟨aDots0, eaDots0, haDots0⟩ := digest_init_dots_ok
    add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
    (fun _ => rfl)
  -- Accessor lemmas for anchor_root and nullifier from hstmt
  have hacc : (∃ a, PaymentPublic24.anchor_root stmt.payment = Result.ok a ∧ DigestM31Match a s.anchor) ∧
      (∃ a, PaymentPublic24.nullifier stmt.payment = Result.ok a ∧ DigestM31Match a s.nullifier) := by
    have hv := hstmt.payment_variant
    cases hp : stmt.payment <;> rw [hp] at hv
    · exact ⟨⟨_, rfl, hv.2.2.2.2.2.1⟩, ⟨_, rfl, hv.2.2.2.2.2.2.1⟩⟩
    · exact ⟨⟨_, rfl, hv.2.2.2.2.2.2.2.1⟩, ⟨_, rfl, hv.2.2.2.2.2.2.2.2.1⟩⟩
  obtain ⟨⟨anc, eanc, hanc⟩, ⟨nul, enul, hnul⟩⟩ := hacc
  obtain ⟨aDots1, eaDots1, haDots1⟩ := push_digest_refines haDots0 (by omega) ch56 (fun k => by
    obtain ⟨m, hm, cm, vm⟩ := hanc k; exact ⟨m, hm, cm, by rw [vm]⟩)
  obtain ⟨aDots2, eaDots2, haDots2⟩ := push_digest_refines haDots1 (by omega) ch26 (fun k => by
    obtain ⟨m, hm, cm, vm⟩ := hnul k; exact ⟨m, hm, cm, by rw [vm]⟩)
  have hbranch : ∃ aSum1 aDots3 na,
      (match stmt.payment with
      | .PrivateTransfer p => do
          let q6 ← Array.index_usize sel.high 28#usize
          let a_sum2 ← Quintic.add aSum q6
          let a_dots4 ← add_public_digest_lanes_24.push_digest aDots2 q6 p.recipient_commitment
          let a_dots5 ← add_public_digest_lanes_24.push_digest a_dots4 h31 p.change_commitment
          Result.ok (a_sum2, a_dots5)
      | .Withdrawal p => do
          let a_dots4 ← add_public_digest_lanes_24.push_digest aDots2 h31 p.change_commitment
          Result.ok (aSum, a_dots4)) = Result.ok (aSum1, aDots3) ∧
      na ≤ 4 ∧ CanonF aSum1 ∧
      absF aSum1 = absF aSum + (if s.transfer = true then Payment.blockSelector x 28 else 0) ∧
      Dots10OK aDots3 na (fun k =>
        Payment.blockSelector x 56 * algebraMap M F (s.anchor k) +
        Payment.blockSelector x 26 * algebraMap M F (s.nullifier k) +
        (if s.transfer = true then Payment.blockSelector x 28 * algebraMap M F (s.recipient k) else 0) +
        Payment.blockSelector x 31 * algebraMap M F (s.change k)) := by
    have hv := hstmt.payment_variant
    cases hp : stmt.payment <;> rw [hp] at hv
    · obtain ⟨ht, _, _, _, _, _, _, hrec, hchg⟩ := hv
      obtain ⟨h28, eh28, ch28, vh28⟩ := rh 28#usize (by decide)
      obtain ⟨aSum2, eaSum2, caSum2, vaSum2⟩ := f_add aSum h28 caSum ch28
      obtain ⟨aDots4, eaDots4, haDots4⟩ := push_digest_refines haDots2 (by omega) ch28 (fun k => by
        obtain ⟨m, hm, cm, vm⟩ := hrec k; exact ⟨m, hm, cm, by rw [vm]⟩)
      obtain ⟨aDots5, eaDots5, haDots5⟩ := push_digest_refines haDots4 (by omega) ch31 (fun k => by
        obtain ⟨m, hm, cm, vm⟩ := hchg k; exact ⟨m, hm, cm, by rw [vm]⟩)
      refine ⟨aSum2, aDots5, 4, ?_, le_rfl, caSum2, ?_, ?_⟩
      · simp only [eh28, eaSum2, eaDots4, eaDots5, bind_ok]
      · simp [ht, vaSum2, vh28]
      · convert haDots5 using 1; funext k
        simp only [ht, ↓reduceIte, vh56, vh26, vh28, vh31, UScalar.ofNatCore_val_eq, zero_add]
    · obtain ⟨ht, _, _, _, _, _, _, _, _, hchg⟩ := hv
      obtain ⟨aDots4, eaDots4, haDots4⟩ := push_digest_refines haDots2 (by omega) ch31 (fun k => by
        obtain ⟨m, hm, cm, vm⟩ := hchg k; exact ⟨m, hm, cm, by rw [vm]⟩)
      refine ⟨aSum, aDots4, 3, ?_, by decide, caSum, ?_, ?_⟩
      · simp only [eaDots4, bind_ok]
      · simp [ht]
      · convert haDots4 using 1; funext k
        simp only [ht, Bool.false_eq_true, ↓reduceIte, vh56, vh26, vh31, UScalar.ofNatCore_val_eq,
          zero_add, add_zero]
  obtain ⟨aSum1, aDots3, na, ebr, hna, caSum1, vaSum1, haDots3⟩ := hbranch
  obtain ⟨aDots4, eaDots4, haDots4⟩ := push_digest_refines haDots3 (by omega) ch53 (fun k => by
    obtain ⟨m, hm, cm, vm⟩ := hstmt.next_root k; exact ⟨m, hm, cm, by rw [vm]⟩)
  obtain ⟨carryU, ecarryU, vcarryU⟩ := bounded_append_carry_refines
    stmt.transition.live_snapshot.next_pair_index s hstmt.append_index
  have hcarry_br : ∃ aSum2 aDots5 na2,
      (if carryU < 20#usize then do
          let i ← lift (Usize.wrapping_add 33#usize carryU)
          let h ← Array.index_usize sel.high i
          let a_sum3 ← Quintic.add aSum1 h
          let a2 ← Array.index_usize stmt.transition.candidate_afterstate.next_frontier carryU
          let a_dots6 ← add_public_digest_lanes_24.push_digest aDots4 h a2
          Result.ok (a_sum3, a_dots6)
        else Result.ok (aSum1, aDots4)) = Result.ok (aSum2, aDots5) ∧
      CanonF aSum2 ∧
      absF aSum2 = absF aSum1 + (if Payment.carry s < 20 then Payment.blockSelector x (33 + Payment.carry s) else 0) ∧
      Dots10OK aDots5 na2 (fun k =>
        Payment.blockSelector x 56 * algebraMap M F (s.anchor k) +
        Payment.blockSelector x 26 * algebraMap M F (s.nullifier k) +
        (if s.transfer = true then Payment.blockSelector x 28 * algebraMap M F (s.recipient k) else 0) +
        Payment.blockSelector x 31 * algebraMap M F (s.change k) +
        Payment.blockSelector x 53 * algebraMap M F (s.nextRoot k) +
        (if Payment.carry s < 20 then Payment.blockSelector x (33 + Payment.carry s) * algebraMap M F (s.after (Payment.carry s) k) else 0)) := by
    by_cases hc : Payment.carry s < 20
    · have hcond : carryU < 20#usize := by change carryU.val < 20; omega
      have h33c : (Usize.wrapping_add 33#usize carryU).val = 33 + Payment.carry s := by
        rw [usize_add_val_lt (by simp only [vcarryU, UScalar.ofNatCore_val_eq]; omega), vcarryU]; rfl
      obtain ⟨hC, hhC, chC, vhC⟩ := hsel.1 ⟨33 + Payment.carry s, by omega⟩
      obtain ⟨aSum3, eaSum3, caSum3, vaSum3⟩ := f_add aSum1 hC caSum1 chC
      obtain ⟨af, haf, haf_m⟩ := hstmt.after ⟨Payment.carry s, hc⟩
      obtain ⟨aDots6, eaDots6, haDots6⟩ := push_digest_refines haDots4 (by omega) chC (fun k => by
        obtain ⟨m, hm, cm, vm⟩ := haf_m k; exact ⟨m, hm, cm, by rw [vm]⟩)
      refine ⟨aSum3, aDots6, na + 2, ?_, caSum3, ?_, ?_⟩
      · simp only [hcond, ↓reduceIte, bind_lift,
          array_index_of_getElem? sel.high _ (by rw [h33c]; exact hhC), eaSum3,
          array_index_of_getElem? stmt.transition.candidate_afterstate.next_frontier carryU (by rw [vcarryU]; exact haf),
          eaDots6, bind_ok]
      · simp [hc, vaSum3, vhC]
      · convert haDots6 using 1; funext k; simp [hc, vh53, vhC]
    · have hcond : ¬ (carryU < 20#usize) := by change ¬ (carryU.val < 20); omega
      refine ⟨aSum1, aDots4, na + 1, ?_, caSum1, ?_, ?_⟩
      · simp [hcond]
      · simp [hc]
      · convert haDots4 using 1; funext k; simp [hc, vh53]
  obtain ⟨aSum2, aDots5, na2, ecarry_br, caSum2, vaSum2, haDots5⟩ := hcarry_br
  obtain ⟨l11, el11, cl11, vl11⟩ := rl 11#usize (by decide)
  obtain ⟨pk1, epk1, hpk1⟩ := finish_bucket_refines packed f hpack l11 aSum2 cl11 caSum2 aDots5 na2 _ haDots5
    z zf hz 0#usize (by decide)
  obtain ⟨bDots0, ebDots0, hbDots0⟩ := digest_init_dots_ok
    add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot () (fun _ => rfl)
  obtain ⟨cDots0, ecDots0, hcDots0⟩ := digest_init_dots_ok
    add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot () (fun _ => rfl)
  obtain ⟨bSum, cSum, bDots1, cDots1, nb1, nc1, eloop, cbSum, ccSum, vbSum, vcSum, hbDots1, hcDots1⟩ :=
    add_public_digest_loop_refines hsel s stmt.transition.live_snapshot.next_pair_index hstmt.append_index
      stmt.transition.live_snapshot.frontier hstmt.frontier Quintic.ZERO Quintic.ZERO
      canon_quintic_zero canon_quintic_zero bDots0 cDots0 0 0 (fun _ => 0) (fun _ => 0)
      hbDots0 hcDots0 0#usize (by decide) (by omega) (by omega)
  obtain ⟨l0, el0, cl0, vl0⟩ := rl 0#usize (by decide)
  obtain ⟨pk2, epk2, hpk2⟩ := finish_bucket_refines pk1 _ hpk1 l0 bSum cl0 cbSum bDots1 nb1 _ hbDots1
    z zf hz 10#usize (by decide)
  obtain ⟨l12, el12, cl12, vl12⟩ := rl 12#usize (by decide)
  obtain ⟨pk3, epk3, hpk3⟩ := finish_bucket_refines pk2 _ hpk2 l12 cSum cl12 ccSum cDots1 nc1 _ hcDots1
    z zf hz 0#usize (by decide)
  refine ⟨pk3, ?_, ?_⟩
  · unfold add_public_digest_lanes_24
    cases hp : stmt.payment <;> simp only [hp] at eanc enul ebr <;>
      simp only [eh56, eh26, eq2, eh31, eq4, eh53, eaSum, eaDots0,
        eanc, eaDots1, enul, eaDots2, ebr, eaDots4, ecarryU, ecarry_br, el11, epk1, ebDots0, ecDots0,
        eloop, el0, epk2, el12, epk3, bind_ok, Aeneas.Std.uncurry]
  · intro g
    obtain ⟨q, hq, cq, vq⟩ := hpk3 g
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; apply pack_congr; intro s' _
    unfold digestLane
    by_cases h84 : 84 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 94
    · simp only [h84, and_self, ↓reduceDIte]
      let k : Fin 10 := ⟨4 * g.val + s' - 84, by omega⟩
      have hk_val : k.val = 4 * g.val + s' - 84 := rfl
      -- Split ∑ r : Fin 1024 into l = 11, l = 0, l = 12 buckets
      have hdig_split : (∑ r : Fin 1024, Payment.selector x r.val * Payment.digests s r.val zf k) =
          (∑ r : Fin 1024, if r.val % 16 = 11 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) +
          (∑ r : Fin 1024, if r.val % 16 = 0 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) +
          (∑ r : Fin 1024, if r.val % 16 = 12 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        by_cases h11 : r.val % 16 = 11
        · simp [h11]
        · by_cases h0' : r.val % 16 = 0
          · simp [h11, h0']
          · by_cases h12' : r.val % 16 = 12
            · simp [h11, h0', h12']
            · simp only [h11, h0', h12', ↓reduceIte, add_zero]
              unfold Payment.digests; simp [h11, h0', h12']
      have hpt (b0 : ℕ) (hb0 : b0 < 64) (v0 : F) :
          (∑ b : Fin 64, if b.val = b0 then Payment.blockSelector x b.val * v0 else 0) =
          Payment.blockSelector x b0 * v0 := by
        rw [Finset.sum_eq_single (⟨b0, hb0⟩ : Fin 64)]
        · simp
        · intro b _ hb; simp [show b.val ≠ b0 from fun h => hb (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h11_eq : (∑ r : Fin 1024, if r.val % 16 = 11 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) =
          Payment.localSelector x 11 * (absF aSum2 * zf k.val - (
            Payment.blockSelector x 56 * algebraMap M F (s.anchor k) +
            Payment.blockSelector x 26 * algebraMap M F (s.nullifier k) +
            (if s.transfer = true then Payment.blockSelector x 28 * algebraMap M F (s.recipient k) else 0) +
            Payment.blockSelector x 31 * algebraMap M F (s.change k) +
            Payment.blockSelector x 53 * algebraMap M F (s.nextRoot k) +
            (if Payment.carry s < 20 then Payment.blockSelector x (33 + Payment.carry s) * algebraMap M F (s.after (Payment.carry s) k) else 0))) := by
        have hstep : (∑ r : Fin 1024, if r.val % 16 = 11 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) =
            Payment.localSelector x 11 * ∑ b : Fin 64, Payment.blockSelector x b.val *
              ((if b.val = 56 then zf k.val - algebraMap M F (s.anchor k) else 0) +
               (if b.val = 26 then zf k.val - algebraMap M F (s.nullifier k) else 0) +
               (if b.val = 28 ∧ s.transfer = true then zf k.val - algebraMap M F (s.recipient k) else 0) +
               (if b.val = 31 then zf k.val - algebraMap M F (s.change k) else 0) +
               (if b.val = 53 then zf k.val - algebraMap M F (s.nextRoot k) else 0) +
               (if Payment.carry s < 20 ∧ b.val = 33 + Payment.carry s then zf k.val - algebraMap M F (s.after (Payment.carry s) k) else 0)) := by
          have hm11 := sum_r_mod16_eq x ⟨11, by decide⟩ (fun b =>
            (if b.val = 56 then zf k.val - algebraMap M F (s.anchor k) else 0) +
            (if b.val = 26 then zf k.val - algebraMap M F (s.nullifier k) else 0) +
            (if b.val = 28 ∧ s.transfer = true then zf k.val - algebraMap M F (s.recipient k) else 0) +
            (if b.val = 31 then zf k.val - algebraMap M F (s.change k) else 0) +
            (if b.val = 53 then zf k.val - algebraMap M F (s.nextRoot k) else 0) +
            (if Payment.carry s < 20 ∧ b.val = 33 + Payment.carry s then zf k.val - algebraMap M F (s.after (Payment.carry s) k) else 0))
          dsimp only at hm11; rw [← hm11]
          apply Finset.sum_congr rfl; intro r _
          by_cases h11 : r.val % 16 = 11
          · simp only [h11, ↓reduceIte, Payment.digests]
          · simp [h11]
        rw [hstep, vaSum2, vaSum1, vaSum, vq4, vq2, vh56, vh26, vh31, vh53]
        simp only [UScalar.ofNatCore_val_eq]
        congr 1
        simp only [mul_add, Finset.sum_add_distrib]
        have hs1 : (∑ b : Fin 64, Payment.blockSelector x b.val * if b.val = 56 then zf k.val - algebraMap M F (s.anchor k) else 0) =
            Payment.blockSelector x 56 * (zf k.val - algebraMap M F (s.anchor k)) := by
          rw [← hpt 56 (by decide)]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
        have hs2 : (∑ b : Fin 64, Payment.blockSelector x b.val * if b.val = 26 then zf k.val - algebraMap M F (s.nullifier k) else 0) =
            Payment.blockSelector x 26 * (zf k.val - algebraMap M F (s.nullifier k)) := by
          rw [← hpt 26 (by decide)]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
        have hs3 : (∑ b : Fin 64, Payment.blockSelector x b.val * if b.val = 28 ∧ s.transfer = true then zf k.val - algebraMap M F (s.recipient k) else 0) =
            if s.transfer = true then Payment.blockSelector x 28 * (zf k.val - algebraMap M F (s.recipient k)) else 0 := by
          by_cases ht : s.transfer = true
          · simp only [ht, and_true, ↓reduceIte]; rw [← hpt 28 (by decide)]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
          · simp [ht]
        have hs4 : (∑ b : Fin 64, Payment.blockSelector x b.val * if b.val = 31 then zf k.val - algebraMap M F (s.change k) else 0) =
            Payment.blockSelector x 31 * (zf k.val - algebraMap M F (s.change k)) := by
          rw [← hpt 31 (by decide)]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
        have hs5 : (∑ b : Fin 64, Payment.blockSelector x b.val * if b.val = 53 then zf k.val - algebraMap M F (s.nextRoot k) else 0) =
            Payment.blockSelector x 53 * (zf k.val - algebraMap M F (s.nextRoot k)) := by
          rw [← hpt 53 (by decide)]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
        have hs6 : (∑ b : Fin 64, Payment.blockSelector x b.val * if Payment.carry s < 20 ∧ b.val = 33 + Payment.carry s then zf k.val - algebraMap M F (s.after (Payment.carry s) k) else 0) =
            if Payment.carry s < 20 then Payment.blockSelector x (33 + Payment.carry s) * (zf k.val - algebraMap M F (s.after (Payment.carry s) k)) else 0 := by
          by_cases hc : Payment.carry s < 20
          · simp only [hc, true_and, ↓reduceIte]
            rw [← hpt (33 + Payment.carry s) (by omega)]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
          · simp [hc]
        rw [hs1, hs2, hs3, hs4, hs5, hs6]
        split_ifs <;> ring
      have hshift34 : ∀ (g : ℕ → F),
          (∑ b : Fin 64, if 34 ≤ b.val ∧ b.val < 54 then g (b.val - 34) else 0) =
          ∑ j : Fin 20, g j.val := by
        intro g
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_nbij (fun j : Fin 20 => (⟨34 + j.val, by omega⟩ : Fin 64))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun j1 _ j2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun b hb => by
            have hb' := (Finset.mem_filter.mp hb).2
            exact ⟨⟨b.val - 34, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun j _ => by simp)
      have h0_eq : (∑ r : Fin 1024, if r.val % 16 = 0 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) =
          Payment.localSelector x 0 * (absF bSum * zf (10 + k.val) -
            ∑ j : Fin 20, if !(s.appendIndex.testBit j.val) then
              Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0) := by
        have hstep : (∑ r : Fin 1024, if r.val % 16 = 0 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) =
            Payment.localSelector x 0 * ∑ b : Fin 64, Payment.blockSelector x b.val *
              (if 34 ≤ b.val ∧ b.val < 54 ∧ !(s.appendIndex.testBit (b.val - 34)) then
                zf (10 + k.val) - (((emptyRoots[b.val - 34]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0) := by
          have hm0 := sum_r_mod16_eq x ⟨0, by decide⟩ (fun b =>
            if 34 ≤ b.val ∧ b.val < 54 ∧ !(s.appendIndex.testBit (b.val - 34)) then
              zf (10 + k.val) - (((emptyRoots[b.val - 34]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0)
          dsimp only at hm0; rw [← hm0]
          apply Finset.sum_congr rfl; intro r _
          by_cases h0' : r.val % 16 = 0
          · simp only [h0', ↓reduceIte, Payment.digests, show (0:ℕ) ≠ 11 by decide]
            by_cases hb : 34 ≤ r.val / 16 ∧ r.val / 16 < 54
            · cases ht : s.appendIndex.testBit (r.val / 16 - 34) <;> simp [hb, ht]
            · have hnb : ¬ (34 ≤ r.val / 16 ∧ r.val / 16 < 54 ∧ ((!s.appendIndex.testBit (r.val / 16 - 34)) = true)) := fun h => hb ⟨h.1, h.2.1⟩
              simp only [hb, hnb, ↓reduceIte, mul_zero]
          · simp [h0']
        rw [hstep, vbSum, absF_zero, zero_add]
        congr 1
        have hrew : (∑ b : Fin 64, Payment.blockSelector x b.val *
            (if 34 ≤ b.val ∧ b.val < 54 ∧ !(s.appendIndex.testBit (b.val - 34)) then
              zf (10 + k.val) - (((emptyRoots[b.val - 34]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0)) =
            ∑ b : Fin 64, if 34 ≤ b.val ∧ b.val < 54 then
              (if !(s.appendIndex.testBit (b.val - 34)) then
                Payment.blockSelector x (34 + (b.val - 34)) *
                  (zf (10 + k.val) - (((emptyRoots[b.val - 34]?.getD [])[k.val]?.getD 0 : ℕ) : F)) else 0) else 0 := by
          apply Finset.sum_congr rfl; intro b _
          by_cases hb : 34 ≤ b.val ∧ b.val < 54
          · have h34 : 34 + (b.val - 34) = b.val := by omega
            cases ht : s.appendIndex.testBit (b.val - 34) <;> simp [hb, ht, h34]
          · have hnb : ¬ (34 ≤ b.val ∧ b.val < 54 ∧ ((!s.appendIndex.testBit (b.val - 34)) = true)) := fun h => hb ⟨h.1, h.2.1⟩
            simp only [hb, hnb, ↓reduceIte, mul_zero]
        rw [hrew, hshift34 (fun m => if !(s.appendIndex.testBit m) then
          Payment.blockSelector x (34 + m) * (zf (10 + k.val) - (((emptyRoots[m]?.getD [])[k.val]?.getD 0 : ℕ) : F)) else 0)]
        simp only [UScalar.ofNatCore_val_eq, Nat.zero_le, true_and, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        cases ht : s.appendIndex.testBit j.val <;> simp [ht]; ring
      have h12_eq : (∑ r : Fin 1024, if r.val % 16 = 12 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) =
          Payment.localSelector x 12 * (absF cSum * zf k.val -
            ∑ j : Fin 20, if s.appendIndex.testBit j.val then
              Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k) else 0) := by
        have hstep : (∑ r : Fin 1024, if r.val % 16 = 12 then Payment.selector x r.val * Payment.digests s r.val zf k else 0) =
            Payment.localSelector x 12 * ∑ b : Fin 64, Payment.blockSelector x b.val *
              (if 34 ≤ b.val ∧ b.val < 54 ∧ s.appendIndex.testBit (b.val - 34) then
                zf k.val - algebraMap M F (s.frontier (b.val - 34) k) else 0) := by
          have hm12 := sum_r_mod16_eq x ⟨12, by decide⟩ (fun b =>
            if 34 ≤ b.val ∧ b.val < 54 ∧ s.appendIndex.testBit (b.val - 34) then
              zf k.val - algebraMap M F (s.frontier (b.val - 34) k) else 0)
          dsimp only at hm12; rw [← hm12]
          apply Finset.sum_congr rfl; intro r _
          by_cases h12' : r.val % 16 = 12
          · simp only [h12', ↓reduceIte, Payment.digests, show (12:ℕ) ≠ 11 by decide, show (12:ℕ) ≠ 0 by decide]
            by_cases hb : 34 ≤ r.val / 16 ∧ r.val / 16 < 54
            · cases ht : s.appendIndex.testBit (r.val / 16 - 34) <;> simp [hb, ht]
            · have hnb : ¬ (34 ≤ r.val / 16 ∧ r.val / 16 < 54 ∧ s.appendIndex.testBit (r.val / 16 - 34) = true) := fun h => hb ⟨h.1, h.2.1⟩
              simp [hb, hnb]
          · simp [h12']
        rw [hstep, vcSum, absF_zero, zero_add]
        congr 1
        have hrew : (∑ b : Fin 64, Payment.blockSelector x b.val *
            (if 34 ≤ b.val ∧ b.val < 54 ∧ s.appendIndex.testBit (b.val - 34) then
              zf k.val - algebraMap M F (s.frontier (b.val - 34) k) else 0)) =
            ∑ b : Fin 64, if 34 ≤ b.val ∧ b.val < 54 then
              (if s.appendIndex.testBit (b.val - 34) then
                Payment.blockSelector x (34 + (b.val - 34)) *
                  (zf k.val - algebraMap M F (s.frontier (b.val - 34) k)) else 0) else 0 := by
          apply Finset.sum_congr rfl; intro b _
          by_cases hb : 34 ≤ b.val ∧ b.val < 54
          · have h34 : 34 + (b.val - 34) = b.val := by omega
            cases ht : s.appendIndex.testBit (b.val - 34) <;> simp [hb, ht, h34]
          · have hnb : ¬ (34 ≤ b.val ∧ b.val < 54 ∧ s.appendIndex.testBit (b.val - 34) = true) := fun h => hb ⟨h.1, h.2.1⟩
            simp [hb, hnb]
        rw [hrew, hshift34 (fun m => if s.appendIndex.testBit m then
          Payment.blockSelector x (34 + m) * (zf k.val - algebraMap M F (s.frontier m k)) else 0)]
        simp only [UScalar.ofNatCore_val_eq, Nat.zero_le, true_and, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        cases ht : s.appendIndex.testBit j.val <;> simp [ht]; ring
      have hk_eq : (⟨4 * g.val + s' - 84, by omega⟩ : Fin 10) = k := rfl
      simp only [h84, ↓reduceDIte, hk_eq]
      rw [hdig_split, h11_eq, h0_eq, h12_eq]
      simp only [vl11, vl0, vl12, UScalar.ofNatCore_val_eq, Nat.zero_add, hk_val]
      have hbd0 : ∀ j : Fin 20,
          (if !(s.appendIndex.testBit j.val) then
            Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0) =
          (if 0 ≤ j.val ∧ !(s.appendIndex.testBit j.val) then
            Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0) := by
        intro j; simp
      have hcd0 : ∀ j : Fin 20,
          (if s.appendIndex.testBit j.val then
            Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k) else 0) =
          (if 0 ≤ j.val ∧ s.appendIndex.testBit j.val then
            Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k) else 0) := by
        intro j; simp
      have hb_sum : (∑ j : Fin 20, if 0 ≤ j.val ∧ !(s.appendIndex.testBit j.val) then
            Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0) =
          ∑ j : Fin 20, if !(s.appendIndex.testBit j.val) then
            Payment.blockSelector x (34 + j.val) * (((emptyRoots[j.val]?.getD [])[k.val]?.getD 0 : ℕ) : F) else 0 :=
        Finset.sum_congr rfl (fun j _ => (hbd0 j).symm)
      have hc_sum : (∑ j : Fin 20, if 0 ≤ j.val ∧ s.appendIndex.testBit j.val then
            Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k) else 0) =
          ∑ j : Fin 20, if s.appendIndex.testBit j.val then
            Payment.blockSelector x (34 + j.val) * algebraMap M F (s.frontier j.val k) else 0 :=
        Finset.sum_congr rfl (fun j _ => (hcd0 j).symm)
      rw [hb_sum, hc_sum]
      ring
    · simp only [h84, ↓reduceDIte, add_zero]

/-! ## Section 8: `scalarLane` and `semantic_packed_24` -/

def scalarLane (s : Payment.Statement) (x : Fin 10 → F) (zf : Payment.State) (lane : ℕ) : F :=
  if 94 ≤ lane ∧ lane < 96 then
    ∑ r : Fin 1024, Payment.selector x r.val * Payment.scalar s r.val zf lane
  else 0

private theorem payment_lane_decomp (s : Payment.Statement) (x : Fin 10 → F)
    (zf yf xf : Payment.State) (lane : ℕ) (hl : lane < 96) :
    schedLane s x zf lane + pathLane x zf yf lane + valueLane s x zf yf xf lane +
      occLane s x zf lane + digestLane s x zf lane + scalarLane s x zf lane =
    ∑ r : Fin 1024, Payment.selector x r.val * Payment.Pin3.payment s r.val zf yf xf lane := by
  have hpt (r0 : ℕ) (hr0 : r0 < 1024) (v0 : F) :
      Payment.selector x r0 * v0 =
      ∑ r : Fin 1024, if r.val = r0 then Payment.selector x r.val * v0 else 0 := by
    rw [Finset.sum_eq_single (⟨r0, hr0⟩ : Fin 1024)]
    · simp
    · intro r _ hr; simp [show r.val ≠ r0 from fun h => hr (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold schedLane pathLane valueLane occLane digestLane scalarLane
  by_cases h24 : lane < 24
  · simp only [h24, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
      show ¬ (48 ≤ lane ∧ lane < 84) by omega, show ¬ (84 ≤ lane ∧ lane < 94) by omega,
      show ¬ (94 ≤ lane ∧ lane < 96) by omega, ↓reduceDIte, add_zero]
    rw [hpt 1017 (by decide), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    unfold Payment.Pin3.payment Payment.paymentD1
    simp only [h24, ↓reduceIte]
    by_cases h1017 : r.val = 1017
    · simp [h1017]
    · by_cases h0 : r.val % 16 = 0 <;> simp [h1017, h0]
  · have hpin3_ge24 : ∀ r : Fin 1024,
        Payment.Pin3.payment s r.val zf yf xf lane = Payment.paymentD1 s r.val zf yf xf lane :=
      fun _ => rfl
    simp_rw [hpin3_ge24]
    by_cases h48 : lane < 48
    · have h24' : 24 ≤ lane ∧ lane < 48 := ⟨by omega, h48⟩
      simp only [h24, h24', true_and, ↓reduceIte, show ¬ (48 ≤ lane ∧ lane < 84) by omega,
        show ¬ (84 ≤ lane ∧ lane < 94) by omega, show ¬ (94 ≤ lane ∧ lane < 96) by omega,
        ↓reduceDIte, add_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      unfold Payment.paymentD1
      simp only [h24, h48, ↓reduceIte]
      by_cases hc : r.val / 16 < 57 ∧ r.val % 16 = 12 ∧ Payment.chunk s (r.val / 16) ≤ lane - 24
      · have hnp : ¬ (57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1) := by omega
        simp [hc, hnp]
      · by_cases hp : 57 ≤ r.val / 16 ∧ r.val / 16 < 63 ∧ r.val % 4 = 1 <;> simp [hc, hp]
    · by_cases h84 : lane < 84
      · have h48' : 48 ≤ lane ∧ lane < 84 := ⟨by omega, h84⟩
        simp only [h24, h48', true_and, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
          show ¬ (84 ≤ lane ∧ lane < 94) by omega, show ¬ (94 ≤ lane ∧ lane < 96) by omega,
          ↓reduceDIte, add_zero, zero_add, add_mul]
        rw [hpt 1008 (by decide), hpt 1010 (by decide), hpt 1012 (by decide), hpt 1014 (by decide),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        unfold Payment.paymentD1
        simp only [h24, h48, h84, ↓reduceIte]
        by_cases h1008 : r.val = 1008
        · simp [h1008]
        · by_cases h1010 : r.val = 1010
          · simp [h1010]
          · by_cases h1012 : r.val = 1012
            · simp [h1012]
            · by_cases h1014 : r.val = 1014 <;> simp [h1008, h1010, h1012, h1014]
      · by_cases h94 : lane < 94
        · have h84' : 84 ≤ lane ∧ lane < 94 := ⟨by omega, h94⟩
          simp only [h24, h84', true_and, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
            show ¬ (48 ≤ lane ∧ lane < 84) by omega, show ¬ (94 ≤ lane ∧ lane < 96) by omega,
            add_zero, zero_add]
          apply Finset.sum_congr rfl; intro r _
          unfold Payment.paymentD1
          simp only [h24, h48, h84, h94, ↓reduceIte, ↓reduceDIte]
        · have h94' : 94 ≤ lane ∧ lane < 96 := ⟨by omega, hl⟩
          simp only [h24, h94', true_and, ↓reduceIte, show ¬ (24 ≤ lane ∧ lane < 48) by omega,
            show ¬ (48 ≤ lane ∧ lane < 84) by omega, show ¬ (84 ≤ lane ∧ lane < 94) by omega,
            ↓reduceDIte, add_zero, zero_add]
          apply Finset.sum_congr rfl; intro r _
          unfold Payment.paymentD1
          simp only [h24, h48, h84, h94, ↓reduceIte, ↓reduceDIte]

theorem semantic_packed_24_refines
    (stmt : PairForestTerminalStatement24) (s : Payment.Statement) (hstmt : StatementMatch stmt s)
    (openings : Poseidon24QuadOpeningsF) (zf yf xf : Payment.State)
    (hz : ∀ k < 24, ∃ q, openings.z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (hy : ∀ k < 24, ∃ q, openings.succ_z.val[k]? = some q ∧ CanonF q ∧ absF q = yf k)
    (hx : ∀ k < 24, ∃ q, openings.xor12_z.val[k]? = some q ∧ CanonF q ∧ absF q = xf k)
    (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x) :
    ∃ out, semantic_packed_24 stmt openings sel = Result.ok out ∧
      ∀ g : Fin 24, ∃ q, out.val[g.val]? = some q ∧ CanonF q ∧
        absF q = ∑ r : Fin 1024, Payment.selector x r.val *
          Payment.pack (Payment.Pin3.payment s r.val zf yf xf) g.val := by
  -- Extract variant, fee, asset_id uniformly across both variants.
  have hvar_ex : ∃ (variant : Variant24) (fee : U32) (asset : aspis_core.field.M31),
      (match stmt.payment with
      | .PrivateTransfer _ => Result.ok (stmt.payment, Variant24.PrivateTransfer)
      | .Withdrawal _ => Result.ok (stmt.payment, Variant24.Withdrawal)) = Result.ok (stmt.payment, variant) ∧
      (match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false) ∧
      PaymentPublic24.fee_amount stmt.payment = Result.ok fee ∧
      CanonM31 fee ∧ absM31 fee = s.fee ∧
      PaymentPublic24.asset_id stmt.payment = Result.ok asset ∧
      CanonM31 asset ∧ absM31 asset = s.asset := by
    have hv := hstmt.payment_variant
    cases hp : stmt.payment with
    | PrivateTransfer p =>
      rw [hp] at hv
      obtain ⟨ht, ca, va, cf, vf, _⟩ := hv
      exact ⟨.PrivateTransfer, p.fee_amount, p.asset_id, rfl, ht, rfl, cf, vf, rfl, ca, va⟩
    | Withdrawal w =>
      rw [hp] at hv
      obtain ⟨ht, ca, va, cf, vf, _⟩ := hv
      exact ⟨.Withdrawal, w.fee_amount, w.asset_id, rfl, ht, rfl, cf, vf, rfl, ca, va⟩
  obtain ⟨variant, fee, asset, ematch, hvar, efee, cfee, vfee, easset, casset, vasset⟩ := hvar_ex
  have hstmt' : StatementMatch { stmt with payment := stmt.payment } s := hstmt
  obtain ⟨pk1, epk1, hpk1⟩ := add_schedule_lanes_24_refines _ _ packed_zero s variant hvar
    openings.z zf hz sel x hsel
  obtain ⟨pk2, epk2, hpk2⟩ := add_path_lanes_24_refines pk1 _ hpk1 openings zf yf hz hy sel x hsel
  obtain ⟨pk3, epk3, hpk3⟩ := add_value_lanes_24_refines fee s cfee vfee pk2 _ hpk2 openings zf yf xf hz hy hx sel x hsel
  obtain ⟨pk4, epk4, hpk4⟩ := add_occupancy_lanes_24_refines pk3 _ hpk3 s variant hvar openings.z zf hz sel x hsel
  obtain ⟨pk5, epk5, hpk5⟩ := add_public_digest_lanes_24_refines pk4 _ hpk4
    { stmt with payment := stmt.payment } s hstmt' openings.z zf hz sel x hsel
  have hS := usize_size_ge
  -- Final scalar lanes 94, 95
  obtain ⟨z7, hz7, cz7, vz7⟩ := hz 7 (by decide)
  have ez7 : Array.index_usize openings.z 7#usize = Result.ok z7 := array_index_of_getElem? openings.z 7#usize hz7
  obtain ⟨q1, eq1, cq1, vq1⟩ := lift_m31_refines asset casset
  obtain ⟨adiff, eadiff, cadiff, vadiff⟩ := f_sub z7 q1 cz7 cq1
  have hi2 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize 16#usize) 12#usize).val = 44 := by
    rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
      usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
  obtain ⟨q2, eq2, cq2, vq2⟩ := selectors_row_refines hsel
    (Usize.wrapping_add (Usize.wrapping_mul 2#usize 16#usize) 12#usize) (by rw [hi2]; decide)
  obtain ⟨inAsset, einAsset, cinAsset, vinAsset⟩ := f_mul q2 adiff cq2 cadiff
  have hi4 : (Usize.wrapping_add (Usize.wrapping_mul 31#usize 16#usize) 12#usize).val = 508 := by
    rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
      usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
  obtain ⟨q3, eq3, cq3, vq3⟩ := selectors_row_refines hsel
    (Usize.wrapping_add (Usize.wrapping_mul 31#usize 16#usize) 12#usize) (by rw [hi4]; decide)
  obtain ⟨outSc, eoutSc, coutSc, voutSc⟩ := f_mul q3 adiff cq3 cadiff
  have hout1 : ∃ outSc1,
      (match stmt.payment with
      | .PrivateTransfer _ => do
          let i5 ← lift (Usize.wrapping_mul 28#usize 16#usize)
          let i6 ← lift (Usize.wrapping_add i5 12#usize)
          let q4 ← Selectors24.row sel i6
          let q5 ← Quintic.mul q4 adiff
          Quintic.add outSc q5
      | .Withdrawal p => do
          let i5 ← lift (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK)
          let i6 ← lift (Usize.wrapping_add i5 2#usize)
          let q4 ← Selectors24.row sel i6
          let q5 ← Array.index_usize openings.z 10#usize
          let q6 ← lift_m31 p.amount
          let q7 ← Quintic.sub q5 q6
          let q8 ← Quintic.mul q4 q7
          Quintic.add outSc q8) = Result.ok outSc1 ∧
      CanonF outSc1 ∧
      absF outSc1 = Payment.selector x 508 * (zf 7 - algebraMap M F s.asset) +
        (if s.transfer = true then Payment.selector x 460 * (zf 7 - algebraMap M F s.asset)
         else Payment.selector x 1010 * (zf 10 - algebraMap M F s.amount)) := by
    have hv := hstmt.payment_variant
    cases hp : stmt.payment with
    | PrivateTransfer p =>
      rw [hp] at hv; obtain ⟨ht, _⟩ := hv
      have hi6 : (Usize.wrapping_add (Usize.wrapping_mul 28#usize 16#usize) 12#usize).val = 460 := by
        rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
          usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
      obtain ⟨q4, eq4, cq4, vq4⟩ := selectors_row_refines hsel
        (Usize.wrapping_add (Usize.wrapping_mul 28#usize 16#usize) 12#usize) (by rw [hi6]; decide)
      obtain ⟨q5, eq5, cq5, vq5⟩ := f_mul q4 adiff cq4 cadiff
      obtain ⟨q6, eq6, cq6, vq6⟩ := f_add outSc q5 coutSc cq5
      refine ⟨q6, ?_, cq6, ?_⟩
      · simp only [bind_lift, eq4, eq5, eq6, bind_ok]
      · rw [vq6, voutSc, vq3, hi4, vq5, vq4, hi6, vadiff, vz7, vq1, vasset, ht]; simp
    | Withdrawal p =>
      rw [hp] at hv; obtain ⟨ht, _, _, _, _, camt, vamt, _⟩ := hv
      have hi6 : (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 2#usize).val = 1010 := by
        unfold VALUE_AUX_BLOCK
        rw [usize_add_val_lt (by rw [usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; simp only [UScalar.ofNatCore_val_eq]; omega),
          usize_mul_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; decide
      obtain ⟨q4, eq4, cq4, vq4⟩ := selectors_row_refines hsel
        (Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK) 2#usize) (by rw [hi6]; decide)
      obtain ⟨z10, hz10, cz10, vz10⟩ := hz 10 (by decide)
      have ez10 : Array.index_usize openings.z 10#usize = Result.ok z10 := array_index_of_getElem? openings.z 10#usize hz10
      obtain ⟨q6, eq6, cq6, vq6⟩ := lift_m31_refines p.amount camt
      obtain ⟨q7, eq7, cq7, vq7⟩ := f_sub z10 q6 cz10 cq6
      obtain ⟨q8, eq8, cq8, vq8⟩ := f_mul q4 q7 cq4 cq7
      obtain ⟨q9, eq9, cq9, vq9⟩ := f_add outSc q8 coutSc cq8
      refine ⟨q9, ?_, cq9, ?_⟩
      · simp only [bind_lift, eq4, ez10, eq6, eq7, eq8, eq9, bind_ok]
      · rw [vq9, voutSc, vq3, hi4, vadiff, vz7, vq1, vasset, vq8, vq4, hi6, vq7, vz10, vq6, vamt, ht]; simp
  obtain ⟨outSc1, eout1, cout1, vout1⟩ := hout1
  let sArr : Slice Quintic := Array.to_slice (Array.make 2#usize [inAsset, outSc1])
  have hsArr_len : sArr.val.length = 2 := rfl
  have hsArr_v : ∀ i < 2, ∃ q, sArr.val[i]? = some q ∧ CanonF q ∧
      absF q = scalarLane s x zf (94 + i) := by
    intro i hi
    have hpt (r0 : ℕ) (hr0 : r0 < 1024) (v0 : F) :
        (∑ r : Fin 1024, if r.val = r0 then Payment.selector x r.val * v0 else 0) =
        Payment.selector x r0 * v0 := by
      rw [Finset.sum_eq_single (⟨r0, hr0⟩ : Fin 1024)]
      · simp
      · intro r _ hr; simp [show r.val ≠ r0 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    interval_cases i
    · refine ⟨inAsset, rfl, cinAsset, ?_⟩
      rw [vinAsset, vq2, hi2, vadiff, vz7, vq1, vasset]
      unfold scalarLane
      simp only [show 94 ≤ 94 + 0 ∧ 94 + 0 < 96 by decide, ↓reduceIte, Payment.scalar]
      rw [← hpt 44 (by decide)]; apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp
    · refine ⟨outSc1, rfl, cout1, ?_⟩
      rw [vout1]
      unfold scalarLane
      simp only [show 94 ≤ 94 + 1 ∧ 94 + 1 < 96 by decide, ↓reduceIte, Payment.scalar,
        show (95 : ℕ) ≠ 94 by decide]
      cases ht : s.transfer
      · simp only [ht, Bool.false_eq_true, false_and, or_false, true_and, ↓reduceIte]
        have hsum : (∑ r : Fin 1024, Payment.selector x r.val *
            (if r.val = 508 then zf 7 - algebraMap M F s.asset
             else if r.val = 1010 then zf 10 - algebraMap M F s.amount else 0)) =
            (∑ r : Fin 1024, if r.val = 508 then Payment.selector x r.val * (zf 7 - algebraMap M F s.asset) else 0) +
            (∑ r : Fin 1024, if r.val = 1010 then Payment.selector x r.val * (zf 10 - algebraMap M F s.amount) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
          by_cases h508 : r.val = 508 <;> by_cases h1010 : r.val = 1010 <;> simp [h508, h1010] <;> omega
        rw [hsum, hpt 508 (by decide), hpt 1010 (by decide)]
      · simp only [ht, true_and, Bool.true_eq_false, false_and, ↓reduceIte]
        have hsum : (∑ r : Fin 1024, Payment.selector x r.val *
            (if r.val = 508 ∨ r.val = 460 then zf 7 - algebraMap M F s.asset else 0)) =
            (∑ r : Fin 1024, if r.val = 508 then Payment.selector x r.val * (zf 7 - algebraMap M F s.asset) else 0) +
            (∑ r : Fin 1024, if r.val = 460 then Payment.selector x r.val * (zf 7 - algebraMap M F s.asset) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _
          by_cases h508 : r.val = 508 <;> by_cases h460 : r.val = 460 <;> simp [h508, h460] <;> omega
        rw [hsum, hpt 508 (by decide), hpt 460 (by decide)]
  obtain ⟨pk6, epk6, hpk6⟩ := add_preweighted_refines pk5 _ hpk5 94#usize sArr
    (fun i => scalarLane s x zf (94 + i)) (by simp [hsArr_len]) hsArr_v
  refine ⟨pk6, ?_, ?_⟩
  · unfold semantic_packed_24
    cases stmt with
    | mk pay tr =>
      dsimp only at ematch eout1 efee easset epk5 ⊢
      cases hp : pay <;> simp only [hp] at ematch eout1 efee easset epk5 <;>
      · simp only [bind_lift] at eout1
        simp only [bind_lift, ematch, epk1, epk2, efee, epk3, epk4, epk5, ez7,
          easset, eq1, eadiff, eq2, einAsset, eq3, eoutSc, eout1, epk6, sArr, bind_ok,
          Aeneas.Std.uncurry]
  · intro g
    obtain ⟨q, hq, cq, vq⟩ := hpk6 g
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]
    have hpack_lane : Payment.pack (fun lane =>
        ((((0 + schedLane s x zf lane) + pathLane x zf yf lane) + valueLane s x zf yf xf lane) +
          occLane s x zf lane) + digestLane s x zf lane +
          if 94 ≤ lane ∧ lane < 94 + sArr.val.length then scalarLane s x zf (94 + (lane - 94)) else 0) g.val =
        Payment.pack (fun lane => ∑ r : Fin 1024, Payment.selector x r.val * Payment.Pin3.payment s r.val zf yf xf lane) g.val := by
      apply pack_congr; intro s' hs'
      have hlt96 : 4 * g.val + s' < 96 := by omega
      have hsc : (if 94 ≤ 4 * g.val + s' ∧ 4 * g.val + s' < 94 + sArr.val.length then
          scalarLane s x zf (94 + (4 * g.val + s' - 94)) else 0) = scalarLane s x zf (4 * g.val + s') := by
        rw [hsArr_len]
        by_cases h94 : 94 ≤ 4 * g.val + s'
        · have hsub : 94 + (4 * g.val + s' - 94) = 4 * g.val + s' := by omega
          simp [h94, show 4 * g.val + s' < 94 + 2 by omega, hsub]
        · unfold scalarLane; simp [h94]
      rw [zero_add, hsc]
      exact payment_lane_decomp s x zf yf xf (4 * g.val + s') hlt96
    simp only [UScalar.ofNatCore_val_eq]
    rw [hpack_lane, pack_sum]
    apply Finset.sum_congr rfl; intro r _
    exact pack_smul (Payment.selector x r.val) (Payment.Pin3.payment s r.val zf yf xf) g.val

#print axioms add_preweighted_refines
#print axioms add_preweighted_shared_refines
#print axioms bounded_append_carry_refines
#print axioms add_schedule_lanes_24_refines
#print axioms add_path_lanes_24_refines
#print axioms add_value_lanes_24_refines
#print axioms add_occupancy_lanes_24_refines
#print axioms add_public_digest_lanes_24_refines
#print axioms semantic_packed_24_refines
end
end V2.Refine.OnlineProof
