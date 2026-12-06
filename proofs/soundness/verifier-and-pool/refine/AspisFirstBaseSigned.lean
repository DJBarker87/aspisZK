import AspisFirstSignedResidue
import AspisFirstBaseFold
import AspisCM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_base_fold_call (x : U64) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure_1.Insts.CoreOpsFunctionFnTupleU64U64.call () x =
      Result.ok (firstBaseFoldValue x) := by
  simp only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query.closure_1.Insts.CoreOpsFunctionFnTupleU64U64.call,
    firstBaseFoldValue,bind_lift]

/-- The four pure u64 expressions, in the emitted tight-kernel order. -/
def firstBaseSigned (a b c d : U64) : Array U64 4#usize :=
  let p := aspis_r1_cost_probe.verifier.candidate.one_tx.P64
  let u := U64.wrapping_add a b
  let w := U64.wrapping_add c d
  let ap := U64.wrapping_add a p
  let x := U64.wrapping_sub ap b
  let dp := U64.wrapping_add d p
  let y := U64.wrapping_sub dp c
  let pp := U64.wrapping_mul 2#u64 p
  let z0 := U64.wrapping_add u w
  let z1 := U64.wrapping_add x y
  let uw := U64.wrapping_add u pp
  let z2 := U64.wrapping_sub uw w
  let xp := U64.wrapping_add x pp
  let z3 := U64.wrapping_sub xp y
  Array.make 4#usize [firstBaseFoldValue z0,firstBaseFoldValue z1,firstBaseFoldValue z2,firstBaseFoldValue z3]

/-- S1 signed-expression sites: every add/multiply/subtract is shown
nonwrapping before a residue equality is used. The single fold is symbolic. -/
theorem first_base_signed_refines (a b c d : U64)
    (ha : a.val < P) (hb : b.val < P) (hc : c.val < P) (hd : d.val < P) :
    ∀ k : Fin 4,
      ((firstBaseSigned a b c d).val[k.val]'(by simp)).val =
        mersenneFold (firstSignedNat a.val b.val c.val d.val k) ∧
      ((firstBaseSigned a b c d).val[k.val]'(by simp)).val ≤ 2147483650 ∧
      (((firstBaseSigned a b c d).val[k.val]'(by simp)).val : M31Exact) =
        firstSigned (a.val : M31Exact) (b.val : M31Exact) (c.val : M31Exact) (d.val : M31Exact) k := by
  let p := aspis_r1_cost_probe.verifier.candidate.one_tx.P64
  have vp : p.val = 2147483647 := by unfold p aspis_r1_cost_probe.verifier.candidate.one_tx.P64; rfl
  simp only [P] at ha hb hc hd
  let u := U64.wrapping_add a b
  have nowrap_u : a.val+b.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq]
    omega
  have v_u : u.val = (a.val+b.val) := by
    simpa only [vp,UScalar.ofNatCore_val_eq] using u64_add_no_wrap a b nowrap_u
  let w := U64.wrapping_add c d
  have nowrap_w : c.val+d.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u]
    omega
  have v_w : w.val = (c.val+d.val) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u] using u64_add_no_wrap c d nowrap_w
  let ap := U64.wrapping_add a p
  have nowrap_ap : a.val+p.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w]
    omega
  have v_ap : ap.val = (a.val+2147483647) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w] using u64_add_no_wrap a p nowrap_ap
  let x := U64.wrapping_sub ap b
  have nowrap_x : b.val ≤ ap.val := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap]
    omega
  have v_x : x.val = ((a.val+2147483647)-b.val) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap] using u64_sub_no_wrap ap b nowrap_x
  let dp := U64.wrapping_add d p
  have nowrap_dp : d.val+p.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x]
    omega
  have v_dp : dp.val = (d.val+2147483647) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x] using u64_add_no_wrap d p nowrap_dp
  let y := U64.wrapping_sub dp c
  have nowrap_y : c.val ≤ dp.val := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp]
    omega
  have v_y : y.val = ((d.val+2147483647)-c.val) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp] using u64_sub_no_wrap dp c nowrap_y
  let pp := U64.wrapping_mul 2#u64 p
  have nowrap_pp : (2#u64).val*p.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y]
    omega
  have v_pp : pp.val = (2*2147483647) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y] using u64_mul_no_wrap 2#u64 p nowrap_pp
  let z0 := U64.wrapping_add u w
  have nowrap_z0 : u.val+w.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp]
    omega
  have v_z0 : z0.val = ((a.val+b.val)+(c.val+d.val)) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp] using u64_add_no_wrap u w nowrap_z0
  let z1 := U64.wrapping_add x y
  have nowrap_z1 : x.val+y.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0]
    omega
  have v_z1 : z1.val = (((a.val+2147483647)-b.val)+((d.val+2147483647)-c.val)) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0] using u64_add_no_wrap x y nowrap_z1
  let uw := U64.wrapping_add u pp
  have nowrap_uw : u.val+pp.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1]
    omega
  have v_uw : uw.val = ((a.val+b.val)+(2*2147483647)) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1] using u64_add_no_wrap u pp nowrap_uw
  let z2 := U64.wrapping_sub uw w
  have nowrap_z2 : w.val ≤ uw.val := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1,v_uw]
    omega
  have v_z2 : z2.val = (((a.val+b.val)+(2*2147483647))-(c.val+d.val)) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1,v_uw] using u64_sub_no_wrap uw w nowrap_z2
  let xp := U64.wrapping_add x pp
  have nowrap_xp : x.val+pp.val < 18446744073709551616 := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1,v_uw,v_z2]
    omega
  have v_xp : xp.val = (((a.val+2147483647)-b.val)+(2*2147483647)) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1,v_uw,v_z2] using u64_add_no_wrap x pp nowrap_xp
  let z3 := U64.wrapping_sub xp y
  have nowrap_z3 : y.val ≤ xp.val := by
    try simp only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1,v_uw,v_z2,v_xp]
    omega
  have v_z3 : z3.val = ((((a.val+2147483647)-b.val)+(2*2147483647))-((d.val+2147483647)-c.val)) := by
    simpa only [vp,UScalar.ofNatCore_val_eq,v_u,v_w,v_ap,v_x,v_dp,v_y,v_pp,v_z0,v_z1,v_uw,v_z2,v_xp] using u64_sub_no_wrap xp y nowrap_z3
  intro k
  rcases k with ⟨k,hk⟩
  interval_cases k
  · change (firstBaseFoldValue z0).val = _ ∧ (firstBaseFoldValue z0).val ≤ _ ∧ ((firstBaseFoldValue z0).val : M31Exact) = _
    have he : z0.val = firstSignedNat a.val b.val c.val d.val ⟨0,by decide⟩ := by
      simpa only [firstSignedNat] using v_z0
    obtain ⟨hv,hbound,hres⟩ := first_base_fold_value z0
    refine ⟨by rw [hv,he],?_,?_⟩
    · rw [hv,he]
      exact first_signed_fold_bound a.val b.val c.val d.val ha hb hc hd _
    · rw [hres,he]
      exact first_signed_residue a.val b.val c.val d.val ha hb hc hd _
  · change (firstBaseFoldValue z1).val = _ ∧ (firstBaseFoldValue z1).val ≤ _ ∧ ((firstBaseFoldValue z1).val : M31Exact) = _
    have he : z1.val = firstSignedNat a.val b.val c.val d.val ⟨1,by decide⟩ := by
      simpa only [firstSignedNat] using v_z1
    obtain ⟨hv,hbound,hres⟩ := first_base_fold_value z1
    refine ⟨by rw [hv,he],?_,?_⟩
    · rw [hv,he]
      exact first_signed_fold_bound a.val b.val c.val d.val ha hb hc hd _
    · rw [hres,he]
      exact first_signed_residue a.val b.val c.val d.val ha hb hc hd _
  · change (firstBaseFoldValue z2).val = _ ∧ (firstBaseFoldValue z2).val ≤ _ ∧ ((firstBaseFoldValue z2).val : M31Exact) = _
    have he : z2.val = firstSignedNat a.val b.val c.val d.val ⟨2,by decide⟩ := by
      simpa only [firstSignedNat] using v_z2
    obtain ⟨hv,hbound,hres⟩ := first_base_fold_value z2
    refine ⟨by rw [hv,he],?_,?_⟩
    · rw [hv,he]
      exact first_signed_fold_bound a.val b.val c.val d.val ha hb hc hd _
    · rw [hres,he]
      exact first_signed_residue a.val b.val c.val d.val ha hb hc hd _
  · change (firstBaseFoldValue z3).val = _ ∧ (firstBaseFoldValue z3).val ≤ _ ∧ ((firstBaseFoldValue z3).val : M31Exact) = _
    have he : z3.val = firstSignedNat a.val b.val c.val d.val ⟨3,by decide⟩ := by
      simpa only [firstSignedNat] using v_z3
    obtain ⟨hv,hbound,hres⟩ := first_base_fold_value z3
    refine ⟨by rw [hv,he],?_,?_⟩
    · rw [hv,he]
      exact first_signed_fold_bound a.val b.val c.val d.val ha hb hc hd _
    · rw [hres,he]
      exact first_signed_residue a.val b.val c.val d.val ha hb hc hd _

#print axioms first_base_fold_call
#print axioms first_base_signed_refines
end AspisRefine
