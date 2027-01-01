import nkrefine.VerifierBlocksNK
import nkrefine.SelectorsActiveNK
import nkrefine.FoldpinStatement
import CopyPairRefine
import TerminalRefine

/-!
# V2-PIN-8 Copy-Argument (139 Links) and Terminal AIR Refinement (`VerifierCopyNK`)

Proves forward arithmetic refinement for the two changed copy/terminal entry points of
`AspisV2Pin8` (`a99cc563`):
1. `evaluate_pair_with_selectors_24_nk_refines`: refines
   `AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24`
   (139 copy links, 278 tag entries, max span 55, 215 active rows via `SelectorsActiveNK`)
   to `NKCopy.activeAtNK` and `NKCopy.helperAtNK`.
2. `terminal_f5w24_nk_refines`: refines
   `AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24` to `TerminalSpecNK`
   (`NKCopy.atPointNK`, `NKCopy.activeAtNK`).
-/

namespace V2.NKRefine.VerifierCopy

open Aeneas Aeneas.Std V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify AspisV2.aspis_r1_cost_probe.f5w24_format
open AspisV2.aspis_statement.pool_v1.f5w24_copy AspisV2.aspis_statement.pool_v1.f5w24_types
open AspisV2.aspis_statement.pool_v1.f5w24_terminal AspisV2.aspis_statement.pool_v1.f5w24_poseidon
open V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Refine V2.Refine.OnlineProof V2.NKRefine.VerifierLeaf V2.NKRefine.VerifierBlocks V2.NKRefine.SelectorsActive
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

private theorem from_usize_u8_val (x : U8) :
    (core.convert.num.FromUsizeU8.from x).val = x.val := by
  have hS := usize_size_ge; rw [UScalar.size_def] at hS
  have hx := x.hBounds
  change (UScalar.cast .Usize x).val = x.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  change x.val < 2 ^ UScalarTy.Usize.numBits; change x.val < 256 at hx; omega

private theorem from_usize_u16_val (x : U16) :
    (core.convert.num.FromUsizeU16.from x).val = x.val := by
  have hS := usize_size_ge; rw [UScalar.size_def] at hS
  have hx := x.hBounds
  change (UScalar.cast .Usize x).val = x.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  change x.val < 2 ^ UScalarTy.Usize.numBits; change x.val < 65536 at hx; omega

private theorem from_u32_u8_val (x : U8) :
    (core.convert.num.FromU32U8.from x).val = x.val := by
  have hx := x.hBounds
  change (UScalar.cast .U32 x).val = x.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  change x.val < 4294967296; change x.val < 256 at hx; omega

private theorem u16_shr4_val (x : U16) : (U16.wrapping_shr x 4#u32).val = x.val / 16 := by
  change (x.bv >>> (4 % 16)).toNat = x.val / 16
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem vec_index_of_getElem? {α : Type*} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x := by
  simp only [alloc.vec.Vec.index, Slice.index_usize]
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = Result.ok x
  rw [h]

private theorem vec_index_mut_of_getElem? {α : Type*} (v : alloc.vec.Vec α) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) :
    ∃ back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back) ∧
      (∀ y, (back y).val.length = v.val.length) ∧
      (∀ y, (back y).val[i.val]? = some y) ∧
      (∀ y j, j ≠ i.val → (back y).val[j]? = v.val[j]?) := by
  have hlt : i.val < v.val.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  refine ⟨v.set i, ?_, ?_, ?_, ?_⟩
  · simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
      alloc.vec.Vec.index_usize, h]
  · intro y; simp [alloc.vec.Vec.set]
  · intro y; simp [alloc.vec.Vec.set, hlt]
  · intro y j hj; simp [alloc.vec.Vec.set, List.getElem?_set_ne (Ne.symm hj)]

private theorem from_elem_ok {T : Type} (cloneInst : core.clone.Clone T) (x : T) (n : Usize)
    (hcl : cloneInst.clone x = Result.ok x) :
    ∃ v, alloc.vec.from_elem cloneInst x n = Result.ok v ∧
      v.val = List.replicate n.val x ∧ v.val.length = n.val := by
  have hspec := alloc.vec.from_elem_spec cloneInst x n hcl
  rcases outcome (alloc.vec.from_elem cloneInst x n) with hdiv | ⟨e, hfail⟩ | ⟨v, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    exact ⟨v, hok, hspec.1, by rw [hspec.1, List.length_replicate]⟩

private theorem clone_array5_u64_ok (a : Array U64 5#usize) :
    (core.clone.CloneArray 5#usize core.clone.CloneU64).clone a = Result.ok a := by
  have hspec := core.array.CloneArray.clone_spec core.clone.CloneU64 a
    (fun x => by simp [core.clone.CloneU64, core.clone.impls.CloneU64.clone])
  rcases outcome (core.array.CloneArray.clone core.clone.CloneU64 a) with hdiv | ⟨e, hfail⟩ | ⟨a', hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec; exact hspec ▸ hok

private theorem red_u64_refines (x : U64) :
    ∃ z, red_u64 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : M) := by
  let f1 := fold64 x
  have hf1_b : f1.val ≤ 10737418238 := by
    rw [show f1 = fold64 x from rfl, fold_val]
    exact mersenneFold_u64_bound _ (by have := U64.le_max x; omega)
  have hf1_m : (f1.val : M) = (x.val : M) := by
    rw [show f1 = fold64 x from rfl, fold_val, mersenneFold_residue]
  obtain ⟨z, ez, cz, vz⟩ := red1_refines f1 (by omega)
  refine ⟨z, ?_, cz, vz.trans hf1_m⟩
  unfold red_u64
  rw [fold_eq x, bind_ok]
  exact ez

private theorem link_weight_24_refines (wk wl : U8) (idx : U64) (variant : Variant24)
    (s : Payment.Statement) (hidx : idx.val = s.appendIndex)
    (hvar : match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false)
    (hwk : wk.val < 5) (hwl : wl.val < 64) :
    link_weight_24 wk wl idx variant = Result.ok (
      match wk.val with
      | 0 => true
      | 1 => s.transfer
      | 2 => !s.transfer
      | 3 => !(s.appendIndex.testBit wl.val)
      | _ => s.appendIndex.testBit wl.val) := by
  have hbit : ((U64.wrapping_shr idx (core.convert.num.FromU32U8.from wl)) &&& 1#u64).val =
      if s.appendIndex.testBit wl.val then 1 else 0 := by
    have hw32 : (core.convert.num.FromU32U8.from wl).val = wl.val := from_u32_u8_val wl
    have hshr : (U64.wrapping_shr idx (core.convert.num.FromU32U8.from wl)).val =
        s.appendIndex / 2 ^ wl.val := by
      change (idx.bv >>> ((core.convert.num.FromU32U8.from wl).val % 64)).toNat = _
      rw [BitVec.toNat_ushiftRight, hw32, Nat.mod_eq_of_lt hwl, UScalar.bv_toNat, hidx,
        Nat.shiftRight_eq_div_pow]
    let u : U64 := U64.wrapping_shr idx (core.convert.num.FromU32U8.from wl)
    let one64 : U64 := 1#u64
    have hand : (u &&& one64).val = u.val &&& one64.val := by
      change (u.bv &&& one64.bv).toNat = u.bv.toNat &&& one64.bv.toNat
      exact BitVec.toNat_and u.bv one64.bv
    change (u &&& one64).val = _
    rw [hand, show u.val = s.appendIndex / 2 ^ wl.val from hshr,
      show one64.val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
    cases h : (s.appendIndex / 2 ^ wl.val) % 2 with
    | zero => simp [h]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp [h]
  have hwk_v : wk.val = 0 ∨ wk.val = 1 ∨ wk.val = 2 ∨ wk.val = 3 ∨ wk.val = 4 := by omega
  rcases hwk_v with h | h | h | h | h
  · have he : wk = 0#u8 := UScalar.eq_of_val_eq h; subst he; rfl
  · have he : wk = 1#u8 := UScalar.eq_of_val_eq h; subst he
    cases variant <;> (unfold link_weight_24; simp only [hvar]; rfl)
  · have he : wk = 2#u8 := UScalar.eq_of_val_eq h; subst he
    cases variant <;> (unfold link_weight_24; simp only [hvar]; rfl)
  · have he : wk = 3#u8 := UScalar.eq_of_val_eq h; subst he
    unfold link_weight_24
    change (do
      let i ← lift (core.convert.num.FromU32U8.from wl)
      let i1 ← lift (U64.wrapping_shr idx i)
      let i2 ← lift (i1 &&& 1#u64)
      Result.ok (decide (i2 = 0#u64))) = Result.ok (!s.appendIndex.testBit wl.val)
    simp only [bind_lift]
    congr 1
    cases ht : s.appendIndex.testBit wl.val
    · simp only [Bool.not_false, decide_eq_true_eq]
      exact UScalar.eq_of_val_eq (by rw [hbit, ht]; rfl)
    · simp only [Bool.not_true, decide_eq_false_iff_not]
      intro heq; have := congrArg UScalar.val heq; rw [hbit, ht] at this; simp at this
  · have he : wk = 4#u8 := UScalar.eq_of_val_eq h; subst he
    unfold link_weight_24
    change (do
      let i ← lift (core.convert.num.FromU32U8.from wl)
      let i1 ← lift (U64.wrapping_shr idx i)
      let i2 ← lift (i1 &&& 1#u64)
      Result.ok (decide (i2 = 1#u64))) = Result.ok (s.appendIndex.testBit wl.val)
    simp only [bind_lift]
    congr 1
    cases ht : s.appendIndex.testBit wl.val
    · simp only [decide_eq_false_iff_not]
      intro heq; have := congrArg UScalar.val heq; rw [hbit, ht] at this; simp at this
    · simp only [decide_eq_true_eq]
      exact UScalar.eq_of_val_eq (by rw [hbit, ht]; rfl)

private theorem copy_residual_24_refines
    (pv0 pv1 pw0 pw1 cv0 cv1 cw0 cw1 helper chi : Quintic)
    (cpv0 : CanonF pv0) (cpv1 : CanonF pv1) (cpw0 : CanonF pw0) (cpw1 : CanonF pw1)
    (ccv0 : CanonF cv0) (ccv1 : CanonF cv1) (ccw0 : CanonF cw0) (ccw1 : CanonF cw1)
    (ch : CanonF helper) (cchi : CanonF chi) :
    let d0 := absF chi - absF pv0
    let d1 := absF chi - absF pv1
    let d2 := absF chi - absF cv0
    let d3 := absF chi - absF cv1
    let pd := d0 * d1
    let cd := d2 * d3
    let pn := absF pw0 * d1 + absF pw1 * d0
    let cn := absF cw0 * d3 + absF cw1 * d2
    ∃ res, copy_residual_24
      (Array.make 2#usize [pv0, pv1]) (Array.make 2#usize [pw0, pw1])
      (Array.make 2#usize [cv0, cv1]) (Array.make 2#usize [cw0, cw1]) helper chi = Result.ok res ∧
      CanonF res ∧ absF res = pd * cd * (pd * (absF helper * cd + cn) - cd * pn) := by
  obtain ⟨d0, ed0, cd0, vd0⟩ := f_sub chi pv0 cchi cpv0
  obtain ⟨d1, ed1, cd1, vd1⟩ := f_sub chi pv1 cchi cpv1
  obtain ⟨d2, ed2, cd2, vd2⟩ := f_sub chi cv0 cchi ccv0
  obtain ⟨d3, ed3, cd3, vd3⟩ := f_sub chi cv1 cchi ccv1
  obtain ⟨pd, epd, cpd, vpd⟩ := f_mul d0 d1 cd0 cd1
  obtain ⟨cd, ecd, ccd, vcd⟩ := f_mul d2 d3 cd2 cd3
  obtain ⟨q5, eq5, cq5, vq5⟩ := f_mul pw0 d1 cpw0 cd1
  obtain ⟨q7, eq7, cq7, vq7⟩ := f_mul pw1 d0 cpw1 cd0
  obtain ⟨pn, epn, cpn, vpn⟩ := f_add q5 q7 cq5 cq7
  obtain ⟨q9, eq9, cq9, vq9⟩ := f_mul cw0 d3 ccw0 cd3
  obtain ⟨q11, eq11, cq11, vq11⟩ := f_mul cw1 d2 ccw1 cd2
  obtain ⟨cn, ecn, ccn, vcn⟩ := f_add q9 q11 cq9 cq11
  obtain ⟨q12, eq12, cq12, vq12⟩ := f_mul helper cd ch ccd
  obtain ⟨q13, eq13, cq13, vq13⟩ := f_add q12 cn cq12 ccn
  obtain ⟨q14, eq14, cq14, vq14⟩ := f_mul pd q13 cpd cq13
  obtain ⟨q15, eq15, cq15, vq15⟩ := f_mul cd pn ccd cpn
  obtain ⟨unm, eunm, cunm, vunm⟩ := f_sub q14 q15 cq14 cq15
  obtain ⟨q16, eq16, cq16, vq16⟩ := f_mul pd cd cpd ccd
  obtain ⟨res, eres, cres, vres⟩ := f_mul q16 unm cq16 cunm
  have i_pv0 : Array.index_usize (Array.make 2#usize [pv0, pv1]) 0#usize = Result.ok pv0 := rfl
  have i_pv1 : Array.index_usize (Array.make 2#usize [pv0, pv1]) 1#usize = Result.ok pv1 := rfl
  have i_pw0 : Array.index_usize (Array.make 2#usize [pw0, pw1]) 0#usize = Result.ok pw0 := rfl
  have i_pw1 : Array.index_usize (Array.make 2#usize [pw0, pw1]) 1#usize = Result.ok pw1 := rfl
  have i_cv0 : Array.index_usize (Array.make 2#usize [cv0, cv1]) 0#usize = Result.ok cv0 := rfl
  have i_cv1 : Array.index_usize (Array.make 2#usize [cv0, cv1]) 1#usize = Result.ok cv1 := rfl
  have i_cw0 : Array.index_usize (Array.make 2#usize [cw0, cw1]) 0#usize = Result.ok cw0 := rfl
  have i_cw1 : Array.index_usize (Array.make 2#usize [cw0, cw1]) 1#usize = Result.ok cw1 := rfl
  refine ⟨res, ?_, cres, ?_⟩
  · simp only [copy_residual_24, i_pv0, i_pv1, i_pw0, i_pw1, i_cv0, i_cv1, i_cw0, i_cw1,
      ed0, ed1, ed2, ed3, epd, ecd, eq5, eq7, epn, eq9, eq11, ecn, eq12, eq13, eq14, eq15,
      eunm, eq16, eres, bind_ok]
  · simp only [vres, vq16, vunm, vq14, vq15, vq13, vq12, vcn, vq9, vq11, vpn, vq5, vq7,
      vpd, vcd, vd0, vd1, vd2, vd3]


private theorem pattern_eval_eq (a : Payment.Opening) (zf : ℕ → F)
    (hz : ∀ (k : ℕ) (hk : k < 24), zf k = a 0 (baseCol ⟨k, by omega⟩))
    (i : LinkNK) (e : Endpoint) (p : ℕ) (hp : patSpec p = (e.start, e.width))
    (hb : e.start + e.width ≤ 24) (lam : F) :
    (Payment.patternNK (fun c _ => a 0 (baseCol c)) i e).eval lam =
      Payment.tagNK i + patEval zf lam p := by
  unfold Payment.patternNK patEval
  have heval_sum : ∀ (t : Finset ℕ) (f : ℕ → Polynomial F),
      (∑ k ∈ t, f k).eval lam = ∑ k ∈ t, (f k).eval lam := fun t f =>
    by simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom lam) f t
  rw [hp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, heval_sum]
  congr 1; congr 1
  apply Finset.sum_congr rfl; intro k hk
  have hlt : e.start + k < 24 := by have := Finset.mem_range.mp hk; omega
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  unfold Payment.cell
  rw [hz (e.start + k) hlt]
  simp only [Nat.mod_eq_of_lt (by omega : e.start + k < 27)]


/-! ## Section 3: Static copy-table correspondence with `Payment.edgesNK` -/

private def glOff (g : ℕ) : ℕ := (GL_OFFSETS.val[g]?.getD 0#usize).val
private def glLoc (c : ℕ) : ℕ := (GL_LOCALS.val[c]?.getD 0#u8).val
private def gplOff (g : ℕ) : ℕ := (GPL_OFFSETS.val[g]?.getD 0#usize).val
private def gplLoc (pc : ℕ) : ℕ := (GPL_LOCALS.val[pc]?.getD 0#u8).val
private def gplPat (pc : ℕ) : ℕ := (GPL_PATS.val[pc]?.getD 0#u8).val
private def tagOff (c : ℕ) : ℕ := (AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c]?.getD 0#u16).val
private def tagBlk (t : ℕ) : ℕ := (AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.val[t]?.getD 0#u8).val
private def tagVal (t : ℕ) : ℕ := (AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS.val[t]?.getD 0#u32).val

private def checkLink (i : ℕ) : Bool :=
  match AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[i]?, Payment.edgesNK[i]? with
  | some lk, some ed =>
    lk.tag.val == 1140850688 + i &&
    lk.wk.val == ed.kind && lk.wk.val < 5 &&
    lk.wl.val == ed.level && lk.wl.val < 64 &&
    lk.p_row.val == ed.src.r && lk.p_row.val < 1024 &&
    lk.p_slot.val == ed.src.slot && lk.p_slot.val < 2 &&
    lk.p_pat.val < 12 && patSpec lk.p_pat.val == (ed.src.start, ed.src.width) &&
    ed.src.start + ed.src.width ≤ 24 &&
    lk.p_gl.val < 15 &&
    glOff lk.p_slot.val ≤ lk.p_gl.val && lk.p_gl.val < glOff (lk.p_slot.val + 1) &&
    glLoc lk.p_gl.val == lk.p_row.val % 16 &&
    lk.p_gpl.val < 25 &&
    gplOff lk.p_slot.val ≤ lk.p_gpl.val && lk.p_gpl.val < gplOff (lk.p_slot.val + 1) &&
    gplLoc lk.p_gpl.val == lk.p_row.val % 16 &&
    gplPat lk.p_gpl.val == lk.p_pat.val &&
    lk.c_row.val == ed.dst.r && lk.c_row.val < 1024 &&
    lk.c_slot.val == ed.dst.slot && lk.c_slot.val < 2 &&
    lk.c_pat.val < 12 && patSpec lk.c_pat.val == (ed.dst.start, ed.dst.width) &&
    ed.dst.start + ed.dst.width ≤ 24 &&
    15 ≤ lk.c_gl.val && lk.c_gl.val < 29 &&
    glOff (2 + lk.c_slot.val) ≤ lk.c_gl.val && lk.c_gl.val < glOff (2 + lk.c_slot.val + 1) &&
    glLoc lk.c_gl.val == lk.c_row.val % 16 &&
    25 ≤ lk.c_gpl.val && lk.c_gpl.val < 45 &&
    gplOff (2 + lk.c_slot.val) ≤ lk.c_gpl.val && lk.c_gpl.val < gplOff (2 + lk.c_slot.val + 1) &&
    gplLoc lk.c_gpl.val == lk.c_row.val % 16 &&
    gplPat lk.c_gpl.val == lk.c_pat.val
  | _, _ => false

private def checkTagGroup (c : ℕ) : Bool :=
  let t0 := tagOff c
  let t1 := tagOff (c + 1)
  t0 ≤ t1 && t1 ≤ 278 && t1 - t0 ≤ 55 &&
  let got := (List.range (t1 - t0)).map (fun d => (tagBlk (t0 + d), tagVal (t0 + d)))
  let exp :=
    if c < 15 then
      (List.range 139).filterMap (fun i =>
        match AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[i]? with
        | some lk => if lk.p_gl.val == c then some (lk.p_row.val / 16, lk.tag.val) else none
        | none => none)
    else
      (List.range 139).filterMap (fun i =>
        match AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[i]? with
        | some lk => if lk.c_gl.val == c then some (lk.c_row.val / 16, lk.tag.val) else none
        | none => none)
  got == exp

private theorem tables_basic_ok :
    N_GL = 29#usize ∧ N_SCRATCH = 74#usize ∧ AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    COPY_PATTERNS_24_COUNT = 12#usize ∧
    glOff 0 = 0 ∧ glOff 1 = 9 ∧ glOff 2 = 15 ∧ glOff 3 = 25 ∧ glOff 4 = 29 ∧
    gplOff 0 = 0 ∧ gplOff 1 = 17 ∧ gplOff 2 = 25 ∧ gplOff 3 = 40 ∧ gplOff 4 = 45 ∧
    (List.range 29).all (fun c => glLoc c < 16) = true ∧
    (List.range 45).all (fun pc => gplLoc pc < 16 && gplPat pc < 12) = true ∧
    (List.range 278).all (fun t => tagBlk t < 64 && 1140850688 ≤ tagVal t && tagVal t < 1140850827) = true := by
  unfold N_GL N_SCRATCH AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT COPY_PATTERNS_24_COUNT
    glOff gplOff glLoc gplLoc gplPat tagBlk tagVal
    GL_OFFSETS GPL_OFFSETS GL_LOCALS GPL_LOCALS GPL_PATS AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS
  decide

private theorem links_all_ok : (List.range 139).all checkLink = true := by
  unfold checkLink glOff glLoc gplOff gplLoc gplPat patSpec
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24 Payment.edgesNK GL_OFFSETS GL_LOCALS GPL_OFFSETS GPL_LOCALS GPL_PATS
  decide

private theorem tags_all_ok : (List.range 29).all checkTagGroup = true := by
  unfold checkTagGroup tagOff tagBlk tagVal
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24
  decide

private def linkAt (i : Fin 139) : CopyLink24 :=
  AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[i.val]'(by rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact i.isLt)

private theorem link_ok (i : Fin 139) : checkLink i.val = true := by
  have h := List.all_eq_true.mp links_all_ok i.val (List.mem_range.mpr i.isLt)
  exact h

private structure LinkProps (i : Fin 139) : Prop where
  tag : (linkAt i).tag.val = 1140850688 + i.val
  wk : (linkAt i).wk.val = (Payment.edgeNK i).kind
  wk_lt : (linkAt i).wk.val < 5
  wl : (linkAt i).wl.val = (Payment.edgeNK i).level
  wl_lt : (linkAt i).wl.val < 64
  p_row : (linkAt i).p_row.val = (Payment.edgeNK i).src.r
  p_row_lt : (linkAt i).p_row.val < 1024
  p_slot : (linkAt i).p_slot.val = (Payment.edgeNK i).src.slot
  p_slot_lt : (linkAt i).p_slot.val < 2
  p_pat_lt : (linkAt i).p_pat.val < 12
  p_pat_spec : patSpec (linkAt i).p_pat.val = ((Payment.edgeNK i).src.start, (Payment.edgeNK i).src.width)
  p_end_le : (Payment.edgeNK i).src.start + (Payment.edgeNK i).src.width ≤ 24
  p_gl_lt : (linkAt i).p_gl.val < 15
  p_gl_lo : glOff (linkAt i).p_slot.val ≤ (linkAt i).p_gl.val
  p_gl_hi : (linkAt i).p_gl.val < glOff ((linkAt i).p_slot.val + 1)
  p_gl_loc : glLoc (linkAt i).p_gl.val = (linkAt i).p_row.val % 16
  p_gpl_lt : (linkAt i).p_gpl.val < 25
  p_gpl_lo : gplOff (linkAt i).p_slot.val ≤ (linkAt i).p_gpl.val
  p_gpl_hi : (linkAt i).p_gpl.val < gplOff ((linkAt i).p_slot.val + 1)
  p_gpl_loc : gplLoc (linkAt i).p_gpl.val = (linkAt i).p_row.val % 16
  p_gpl_pat : gplPat (linkAt i).p_gpl.val = (linkAt i).p_pat.val
  c_row : (linkAt i).c_row.val = (Payment.edgeNK i).dst.r
  c_row_lt : (linkAt i).c_row.val < 1024
  c_slot : (linkAt i).c_slot.val = (Payment.edgeNK i).dst.slot
  c_slot_lt : (linkAt i).c_slot.val < 2
  c_pat_lt : (linkAt i).c_pat.val < 12
  c_pat_spec : patSpec (linkAt i).c_pat.val = ((Payment.edgeNK i).dst.start, (Payment.edgeNK i).dst.width)
  c_end_le : (Payment.edgeNK i).dst.start + (Payment.edgeNK i).dst.width ≤ 24
  c_gl_ge : 15 ≤ (linkAt i).c_gl.val
  c_gl_lt : (linkAt i).c_gl.val < 29
  c_gl_lo : glOff (2 + (linkAt i).c_slot.val) ≤ (linkAt i).c_gl.val
  c_gl_hi : (linkAt i).c_gl.val < glOff (2 + (linkAt i).c_slot.val + 1)
  c_gl_loc : glLoc (linkAt i).c_gl.val = (linkAt i).c_row.val % 16
  c_gpl_ge : 25 ≤ (linkAt i).c_gpl.val
  c_gpl_lt : (linkAt i).c_gpl.val < 45
  c_gpl_lo : gplOff (2 + (linkAt i).c_slot.val) ≤ (linkAt i).c_gpl.val
  c_gpl_hi : (linkAt i).c_gpl.val < gplOff (2 + (linkAt i).c_slot.val + 1)
  c_gpl_loc : gplLoc (linkAt i).c_gpl.val = (linkAt i).c_row.val % 16
  c_gpl_pat : gplPat (linkAt i).c_gpl.val = (linkAt i).c_pat.val

private theorem link_props (i : Fin 139) : LinkProps i := by
  have hc := link_ok i
  have hl1 : i.val < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.length := by rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact i.isLt
  have hl2 : i.val < Payment.edgesNK.length := by rw [Payment.countNK]; exact i.isLt
  unfold checkLink at hc
  rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩,h24⟩,h25⟩,h26⟩,h27⟩,h28⟩,h29⟩,h30⟩,h31⟩,h32⟩,h33⟩,h34⟩,h35⟩,h36⟩,h37⟩,h38⟩,h39⟩
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39⟩

/-! ## Section 4: `scratch_raw` accumulation (Loop 0) and reduction (Loop 1) -/

private def evalU64x5 (a : Array U64 5#usize) : F :=
  eval5 ((limb a 0).val : M) ((limb a 1).val : M) ((limb a 2).val : M)
    ((limb a 3).val : M) ((limb a 4).val : M)

private def RawSumOK (a : Array U64 5#usize) (bound : ℕ) (v : F) : Prop :=
  (∀ k < 5, (limb a k).val ≤ bound) ∧ evalU64x5 a = v

private theorem raw_sum_zero : RawSumOK (Array.repeat 5#usize 0#u64) 0 0 := by
  refine ⟨fun k hk => by interval_cases k <;> decide, ?_⟩
  change eval5 (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) = 0; simp [eval5]

private theorem add_quintic_to_raw (dst : Array U64 5#usize) (q : Quintic)
    {b : ℕ} {v : F} (hdst : RawSumOK dst b v) (cq : CanonF q)
    (hroom : b + 2147483647 < 18446744073709551616) :
    ∃ dst5,
      (∀ {β : Type} (cont : Array U64 5#usize → Result β),
        (do
          let i5 ← Array.index_usize q 0#usize
          let i7 ← Array.index_usize dst 0#usize; let d1 ← Array.update dst 0#usize (U64.wrapping_add i7 (UScalar.cast .U64 i5))
          let i9 ← Array.index_usize q 1#usize
          let i11 ← Array.index_usize d1 1#usize; let d2 ← Array.update d1 1#usize (U64.wrapping_add i11 (UScalar.cast .U64 i9))
          let i13 ← Array.index_usize q 2#usize
          let i15 ← Array.index_usize d2 2#usize; let d3 ← Array.update d2 2#usize (U64.wrapping_add i15 (UScalar.cast .U64 i13))
          let i17 ← Array.index_usize q 3#usize
          let i19 ← Array.index_usize d3 3#usize; let d4 ← Array.update d3 3#usize (U64.wrapping_add i19 (UScalar.cast .U64 i17))
          let i21 ← Array.index_usize q 4#usize
          let i23 ← Array.index_usize d4 4#usize; let d5 ← Array.update d4 4#usize (U64.wrapping_add i23 (UScalar.cast .U64 i21))
          cont d5) = cont dst5) ∧
      RawSumOK dst5 (b + 2147483647) (v + absF q) := by
  have q_lt (k : ℕ) (hk : k < 5) : (limb q k).val < p := by
    interval_cases k; exact cq.1; exact cq.2.1; exact cq.2.2.1; exact cq.2.2.2.1; exact cq.2.2.2.2
  have add_k (k : ℕ) (hk : k < 5) :
      (U64.wrapping_add (limb dst k) (UScalar.cast .U64 (limb q k))).val =
        (limb dst k).val + (limb q k).val := by
    have hq := q_lt k hk
    have hd := hdst.1 k hk
    rw [u64_add_no_wrap (h := by rw [u32_to_u64_val]; change (limb q k).val < 2147483647 at hq; omega),
      u32_to_u64_val]
  let w0 := U64.wrapping_add (limb dst 0) (UScalar.cast .U64 (limb q 0))
  let w1 := U64.wrapping_add (limb dst 1) (UScalar.cast .U64 (limb q 1))
  let w2 := U64.wrapping_add (limb dst 2) (UScalar.cast .U64 (limb q 2))
  let w3 := U64.wrapping_add (limb dst 3) (UScalar.cast .U64 (limb q 3))
  let w4 := U64.wrapping_add (limb dst 4) (UScalar.cast .U64 (limb q 4))
  have rd (a : Array U64 5#usize) (k : Usize) (hk : k.val < 5) :
      Array.index_usize a k = Result.ok (limb a k.val) := by
    have hlt : k.val < a.val.length := by rw [a.property]; exact hk
    exact array_index_of_getElem? a k (by simp [limb, List.getElem?_eq_getElem hlt])
  have rq (k : Usize) (hk : k.val < 5) :
      Array.index_usize q k = Result.ok (limb q k.val) := by
    have hlt : k.val < q.val.length := by rw [q.property]; exact hk
    exact array_index_of_getElem? q k (by simp [limb, List.getElem?_eq_getElem hlt])
  obtain ⟨d1, ed1, g1_eq, g1_ne⟩ := array_update_ok dst 0#usize w0 (by decide)
  have hd1_l (k : ℕ) (hk : k ≠ 0) : limb d1 k = limb dst k := by
    unfold limb; rw [g1_ne k (by simpa using hk)]
  obtain ⟨d2, ed2, g2_eq, g2_ne⟩ := array_update_ok d1 1#usize w1 (by decide)
  have hd2_l (k : ℕ) (hk : k ≠ 1) : limb d2 k = limb d1 k := by
    unfold limb; rw [g2_ne k (by simpa using hk)]
  obtain ⟨d3, ed3, g3_eq, g3_ne⟩ := array_update_ok d2 2#usize w2 (by decide)
  have hd3_l (k : ℕ) (hk : k ≠ 2) : limb d3 k = limb d2 k := by
    unfold limb; rw [g3_ne k (by simpa using hk)]
  obtain ⟨d4, ed4, g4_eq, g4_ne⟩ := array_update_ok d3 3#usize w3 (by decide)
  have hd4_l (k : ℕ) (hk : k ≠ 3) : limb d4 k = limb d3 k := by
    unfold limb; rw [g4_ne k (by simpa using hk)]
  obtain ⟨d5, ed5, g5_eq, g5_ne⟩ := array_update_ok d4 4#usize w4 (by decide)
  simp only [UScalar.ofNatCore_val_eq] at g1_eq g2_eq g3_eq g4_eq g5_eq
  have hd5_l : limb d5 0 = w0 ∧ limb d5 1 = w1 ∧ limb d5 2 = w2 ∧ limb d5 3 = w3 ∧ limb d5 4 = w4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold limb; rw [g5_ne 0 (by decide), g4_ne 0 (by decide), g3_ne 0 (by decide), g2_ne 0 (by decide), g1_eq]; rfl
    · unfold limb; rw [g5_ne 1 (by decide), g4_ne 1 (by decide), g3_ne 1 (by decide), g2_eq]; rfl
    · unfold limb; rw [g5_ne 2 (by decide), g4_ne 2 (by decide), g3_eq]; rfl
    · unfold limb; rw [g5_ne 3 (by decide), g4_eq]; rfl
    · unfold limb; rw [g5_eq]; rfl
  refine ⟨d5, ?_, ?_, ?_⟩
  · intro β cont
    simp only [rq 0#usize (by decide), rd dst 0#usize (by decide), UScalar.ofNatCore_val_eq, bind_ok]
    rw [ed1, bind_ok]
    simp only [rq 1#usize (by decide), rd d1 1#usize (by decide), UScalar.ofNatCore_val_eq,
      hd1_l 1 (by decide), bind_ok]
    rw [ed2, bind_ok]
    simp only [rq 2#usize (by decide), rd d2 2#usize (by decide), UScalar.ofNatCore_val_eq,
      hd2_l 2 (by decide), hd1_l 2 (by decide), bind_ok]
    rw [ed3, bind_ok]
    simp only [rq 3#usize (by decide), rd d3 3#usize (by decide), UScalar.ofNatCore_val_eq,
      hd3_l 3 (by decide), hd2_l 3 (by decide), hd1_l 3 (by decide), bind_ok]
    rw [ed4, bind_ok]
    simp only [rq 4#usize (by decide), rd d4 4#usize (by decide), UScalar.ofNatCore_val_eq,
      hd4_l 4 (by decide), hd3_l 4 (by decide), hd2_l 4 (by decide), hd1_l 4 (by decide), bind_ok]
    rw [ed5, bind_ok]
  · intro k hk
    have hq := q_lt k hk
    have hd := hdst.1 k hk
    have ha := add_k k hk
    change (limb q k).val < 2147483647 at hq
    interval_cases k
    · rw [hd5_l.1]; change w0.val ≤ _; rw [show w0.val = (limb dst 0).val + (limb q 0).val from ha]; omega
    · rw [hd5_l.2.1]; change w1.val ≤ _; rw [show w1.val = (limb dst 1).val + (limb q 1).val from ha]; omega
    · rw [hd5_l.2.2.1]; change w2.val ≤ _; rw [show w2.val = (limb dst 2).val + (limb q 2).val from ha]; omega
    · rw [hd5_l.2.2.2.1]; change w3.val ≤ _; rw [show w3.val = (limb dst 3).val + (limb q 3).val from ha]; omega
    · rw [hd5_l.2.2.2.2]; change w4.val ≤ _; rw [show w4.val = (limb dst 4).val + (limb q 4).val from ha]; omega
  · unfold evalU64x5
    have he (k : ℕ) (hk : k < 5) : ((limb d5 k).val : M) = ((limb dst k).val : M) + absM31 (limb q k) := by
      have ha := add_k k hk
      interval_cases k
      · rw [hd5_l.1, show w0.val = (limb dst 0).val + (limb q 0).val from ha, Nat.cast_add]; rfl
      · rw [hd5_l.2.1, show w1.val = (limb dst 1).val + (limb q 1).val from ha, Nat.cast_add]; rfl
      · rw [hd5_l.2.2.1, show w2.val = (limb dst 2).val + (limb q 2).val from ha, Nat.cast_add]; rfl
      · rw [hd5_l.2.2.2.1, show w3.val = (limb dst 3).val + (limb q 3).val from ha, Nat.cast_add]; rfl
      · rw [hd5_l.2.2.2.2, show w4.val = (limb dst 4).val + (limb q 4).val from ha, Nat.cast_add]; rfl
    rw [he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide), he 4 (by decide),
      eval5_add]
    exact congrArg (· + absF q) hdst.2

private def scratchVal (s : Payment.Statement) (x : Fin 10 → F) (idx : ℕ) (k : ℕ) : F :=
  if k < 15 then
    ∑ i : Fin 139, if i.val < idx ∧ Payment.enabledNK s i = true ∧ (linkAt i).p_gl.val = k then
      Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0
  else if k < 29 then
    ∑ i : Fin 139, if i.val < idx ∧ Payment.enabledNK s i = true ∧ (linkAt i).c_gl.val = k then
      Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0
  else if k < 54 then
    ∑ i : Fin 139, if i.val < idx ∧ 29 + (linkAt i).p_gpl.val = k then
      Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0
  else
    ∑ i : Fin 139, if i.val < idx ∧ 29 + (linkAt i).c_gpl.val = k then
      Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0

private def ScratchRawOK (v : alloc.vec.Vec (Array U64 5#usize)) (s : Payment.Statement)
    (x : Fin 10 → F) (idx : ℕ) : Prop :=
  v.val.length = 74 ∧
  ∀ k < 74, ∃ a, v.val[k]? = some a ∧ RawSumOK a (idx * 2147483647) (scratchVal s x idx k)

private theorem loop0_refines (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x)
    (append_index : U64) (variant : Variant24) (s : Payment.Statement)
    (hidx : append_index.val = s.appendIndex)
    (hvar : match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false)
    (sr : alloc.vec.Vec (Array U64 5#usize)) (idx : Usize) (hi : idx.val ≤ 139)
    (hsr : ScratchRawOK sr s x idx.val) :
    ∃ sr', AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0 sel append_index variant sr idx = Result.ok (sel, sr') ∧
      ScratchRawOK sr' s x 139 := by
  have hS := usize_size_ge
  obtain ⟨hNgl, hNscr, hCnt, _⟩ := tables_basic_ok
  induction hd : 139 - idx.val generalizing sr idx with
  | zero =>
    have h169 : idx.val = 139 := by omega
    have hstop : ¬ (idx < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT) := by
      rw [hCnt]; change ¬ (idx.val < 139); omega
    refine ⟨sr, ?_, by rw [h169] at hsr; exact hsr⟩
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0; rw [loop]
    simp [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0.body, hstop]
  | succ rem ih =>
    have hilt : idx.val < 139 := by omega
    have hcond : idx < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT := by rw [hCnt]; exact hilt
    let fi : Fin 139 := ⟨idx.val, hilt⟩
    let lk := linkAt fi
    have hlk_get : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[idx.val]? = some lk := by
      have hl : idx.val < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.length := by rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact hilt
      exact List.getElem?_eq_getElem hl
    have hlk_read : Array.index_usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24 idx = Result.ok lk :=
      array_index_of_getElem? AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24 idx hlk_get
    have hp := link_props fi
    have hp_row_lt : lk.p_row.val < 1024 := hp.p_row_lt
    have hc_row_lt : lk.c_row.val < 1024 := hp.c_row_lt
    have hp_gl_lt : lk.p_gl.val < 15 := hp.p_gl_lt
    have hc_gl_ge : 15 ≤ lk.c_gl.val := hp.c_gl_ge
    have hc_gl_lt : lk.c_gl.val < 29 := hp.c_gl_lt
    have hp_gpl_lt : lk.p_gpl.val < 25 := hp.p_gpl_lt
    have hc_gpl_ge : 25 ≤ lk.c_gpl.val := hp.c_gpl_ge
    have hc_gpl_lt : lk.c_gpl.val < 45 := hp.c_gpl_lt
    have hact_eq : link_weight_24 lk.wk lk.wl append_index variant = Result.ok (Payment.enabledNK s fi) := by
      rw [link_weight_24_refines lk.wk lk.wl append_index variant s hidx hvar hp.wk_lt hp.wl_lt]
      congr 1; unfold Payment.enabledNK; dsimp only [lk]; rw [← hp.wk, ← hp.wl]
      rfl
    have hp_blk_v : (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.p_row 4#u32)).val = lk.p_row.val / 16 := by
      rw [from_usize_u16_val, u16_shr4_val]
    have hc_blk_v : (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.c_row 4#u32)).val = lk.c_row.val / 16 := by
      rw [from_usize_u16_val, u16_shr4_val]
    obtain ⟨qP, hqP, cqP, vqP⟩ := hsel.1 ⟨lk.p_row.val / 16, by omega⟩
    obtain ⟨qC, hqC, cqC, vqC⟩ := hsel.1 ⟨lk.c_row.val / 16, by omega⟩
    have er_qP : Array.index_usize sel.high (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.p_row 4#u32)) = Result.ok qP :=
      array_index_of_getElem? sel.high _ (by rw [hp_blk_v]; exact hqP)
    have er_qC : Array.index_usize sel.high (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.c_row 4#u32)) = Result.ok qC :=
      array_index_of_getElem? sel.high _ (by rw [hc_blk_v]; exact hqC)
    -- Conditional update of p_gl (< 15) and c_gl (15..29)
    have hpgl_v : (core.convert.num.FromUsizeU8.from lk.p_gl).val = lk.p_gl.val := from_usize_u8_val lk.p_gl
    have hcgl_v : (core.convert.num.FromUsizeU8.from lk.c_gl).val = lk.c_gl.val := from_usize_u8_val lk.c_gl
    have hgl_ne : lk.p_gl.val ≠ lk.c_gl.val := by omega
    have hcond_step : ∃ sr1,
        (if Payment.enabledNK s fi then do
            let i4 ← lift (core.convert.num.FromUsizeU8.from lk.p_gl)
            let (dst, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize)) sr i4
            let i5 ← Array.index_usize qP 0#usize; let i6 ← lift (UScalar.cast .U64 i5)
            let i7 ← Array.index_usize dst 0#usize; let i8 ← lift (U64.wrapping_add i7 i6); let dst1 ← Array.update dst 0#usize i8
            let i9 ← Array.index_usize qP 1#usize; let i10 ← lift (UScalar.cast .U64 i9)
            let i11 ← Array.index_usize dst1 1#usize; let i12 ← lift (U64.wrapping_add i11 i10); let dst2 ← Array.update dst1 1#usize i12
            let i13 ← Array.index_usize qP 2#usize; let i14 ← lift (UScalar.cast .U64 i13)
            let i15 ← Array.index_usize dst2 2#usize; let i16 ← lift (U64.wrapping_add i15 i14); let dst3 ← Array.update dst2 2#usize i16
            let i17 ← Array.index_usize qP 3#usize; let i18 ← lift (UScalar.cast .U64 i17)
            let i19 ← Array.index_usize dst3 3#usize; let i20 ← lift (U64.wrapping_add i19 i18); let dst4 ← Array.update dst3 3#usize i20
            let i21 ← Array.index_usize qP 4#usize; let i22 ← lift (UScalar.cast .U64 i21)
            let i23 ← Array.index_usize dst4 4#usize; let i24 ← lift (U64.wrapping_add i23 i22); let dst5 ← Array.update dst4 4#usize i24
            let sr2 := back dst5
            let i25 ← lift (core.convert.num.FromUsizeU8.from lk.c_gl)
            let (dst6, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize)) sr2 i25
            let i26 ← Array.index_usize qC 0#usize; let i27 ← lift (UScalar.cast .U64 i26)
            let i28 ← Array.index_usize dst6 0#usize; let i29 ← lift (U64.wrapping_add i28 i27); let dst7 ← Array.update dst6 0#usize i29
            let i30 ← Array.index_usize qC 1#usize; let i31 ← lift (UScalar.cast .U64 i30)
            let i32 ← Array.index_usize dst7 1#usize; let i33 ← lift (U64.wrapping_add i32 i31); let dst8 ← Array.update dst7 1#usize i33
            let i34 ← Array.index_usize qC 2#usize; let i35 ← lift (UScalar.cast .U64 i34)
            let i36 ← Array.index_usize dst8 2#usize; let i37 ← lift (U64.wrapping_add i36 i35); let dst9 ← Array.update dst8 2#usize i37
            let i38 ← Array.index_usize qC 3#usize; let i39 ← lift (UScalar.cast .U64 i38)
            let i40 ← Array.index_usize dst9 3#usize; let i41 ← lift (U64.wrapping_add i40 i39); let dst10 ← Array.update dst9 3#usize i41
            let i42 ← Array.index_usize qC 4#usize; let i43 ← lift (UScalar.cast .U64 i42)
            let i44 ← Array.index_usize dst10 4#usize; let i45 ← lift (U64.wrapping_add i44 i43); let a ← Array.update dst10 4#usize i45
            Result.ok (back1 a)
          else Result.ok sr) = Result.ok sr1 ∧
        sr1.val.length = 74 ∧
        (∀ k < 74, ∃ a, sr1.val[k]? = some a ∧
          if k < 29 then RawSumOK a ((idx.val + 1) * 2147483647) (scratchVal s x (idx.val + 1) k)
          else RawSumOK a (idx.val * 2147483647) (scratchVal s x idx.val k)) := by
      have hsplit_gl (k : ℕ) (hk : k < 29) :
          scratchVal s x (idx.val + 1) k = scratchVal s x idx.val k +
            if Payment.enabledNK s fi = true then
              (if k < 15 ∧ lk.p_gl.val = k then Payment.blockSelector x (lk.p_row.val / 16)
               else if 15 ≤ k ∧ lk.c_gl.val = k then Payment.blockSelector x (lk.c_row.val / 16) else 0)
            else 0 := by
        unfold scratchVal
        by_cases hk15 : k < 15
        · simp only [hk15, ↓reduceIte, show ¬ (15 ≤ k) by omega, false_and]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ Payment.enabledNK s i = true ∧ (linkAt i).p_gl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0) =
              ∑ i : Fin 139, if i.val < idx.val ∧ Payment.enabledNK s i = true ∧ (linkAt i).p_gl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0 := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
            simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
            apply Finset.sum_congr rfl; intro i hi'
            have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
            by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
          rw [hrest]; congr 1
          cases he : Payment.enabledNK s fi <;> by_cases hkl : lk.p_gl.val = k <;> simp [fi, lk, he, hkl]
        · simp only [hk15, hk, ↓reduceIte, false_and, show 15 ≤ k by omega, true_and]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ Payment.enabledNK s i = true ∧ (linkAt i).c_gl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0) =
              ∑ i : Fin 139, if i.val < idx.val ∧ Payment.enabledNK s i = true ∧ (linkAt i).c_gl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0 := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
            simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
            apply Finset.sum_congr rfl; intro i hi'
            have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
            by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
          rw [hrest]; congr 1
          cases he : Payment.enabledNK s fi <;> by_cases hkl : lk.c_gl.val = k <;> simp [fi, lk, he, hkl]
      cases he : Payment.enabledNK s fi
      · refine ⟨sr, by simp [he], hsr.1, fun k hk => ?_⟩
        obtain ⟨a, ha, hra⟩ := hsr.2 k hk
        refine ⟨a, ha, ?_⟩
        by_cases hk29 : k < 29
        · simp only [hk29, ↓reduceIte, hsplit_gl k hk29, he, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact ⟨fun j hj => le_trans (hra.1 j hj) (Nat.mul_le_mul_right _ (by omega)), hra.2⟩
        · simp only [hk29, ↓reduceIte]; exact hra
      · obtain ⟨dP, hdP, hrP⟩ := hsr.2 lk.p_gl.val (by omega)
        obtain ⟨backP, ebackP, lenP, eqP, neP⟩ := vec_index_mut_of_getElem? sr (core.convert.num.FromUsizeU8.from lk.p_gl) (by rw [hpgl_v]; exact hdP)
        obtain ⟨dP', edP', hrP'⟩ := add_quintic_to_raw dP qP hrP cqP (by omega)
        let sr2 := backP dP'
        obtain ⟨dC, hdC, hrC⟩ := hsr.2 lk.c_gl.val (by omega)
        have hdC2 : sr2.val[lk.c_gl.val]? = some dC := by
          rw [show sr2 = backP dP' from rfl, neP dP' lk.c_gl.val (by omega)]; exact hdC
        obtain ⟨backC, ebackC, lenC, eqC, neC⟩ := vec_index_mut_of_getElem? sr2 (core.convert.num.FromUsizeU8.from lk.c_gl) (by rw [hcgl_v]; exact hdC2)
        obtain ⟨dC', edC', hrC'⟩ := add_quintic_to_raw dC qC hrC cqC (by omega)
        refine ⟨backC dC', ?_, by rw [lenC, lenP, hsr.1], fun k hk => ?_⟩
        · simp only [he, ↓reduceIte, bind_lift, ebackP, bind_ok, Aeneas.Std.uncurry]
          rw [edP']
          simp only [show backP dP' = sr2 from rfl, ebackC, bind_ok, Aeneas.Std.uncurry]
          rw [edC']
        · by_cases hk29 : k < 29
          · simp only [hk29, ↓reduceIte]
            by_cases hkc : k = lk.c_gl.val
            · subst hkc
              refine ⟨dC', by rw [← hcgl_v]; exact eqC dC', ?_⟩
              rw [hsplit_gl lk.c_gl.val hk29, he]; simp only [show ¬ (lk.c_gl.val < 15) by omega, show 15 ≤ lk.c_gl.val by omega, ↓reduceIte, true_and, false_and]
              rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
              simpa only [vqC] using hrC'
            · rw [neC dC' k (by omega)]
              by_cases hkp : k = lk.p_gl.val
              · subst hkp
                refine ⟨dP', by rw [← hpgl_v]; exact eqP dP', ?_⟩
                rw [hsplit_gl lk.p_gl.val hk29, he]; simp only [show lk.p_gl.val < 15 by omega, ↓reduceIte, true_and]
                rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
                simpa only [vqP] using hrP'
              · rw [neP dP' k (by omega)]
                obtain ⟨a, ha, hra⟩ := hsr.2 k hk
                refine ⟨a, ha, ?_⟩
                rw [hsplit_gl k hk29, he]
                simp only [show lk.p_gl.val ≠ k from Ne.symm hkp, show lk.c_gl.val ≠ k from Ne.symm hkc,
                  and_false, ↓reduceIte, add_zero]
                exact ⟨fun j hj => le_trans (hra.1 j hj) (Nat.mul_le_mul_right _ (by omega)), hra.2⟩
          · simp only [hk29, ↓reduceIte]
            rw [neC dC' k (by omega), neP dP' k (by omega)]
            exact hsr.2 k hk
    obtain ⟨sr1, esr1, hsr1_len, hsr1_v⟩ := hcond_step
    -- Unconditional update of 30 + p_gpl (30..52) and 30 + c_gpl (53..72)
    have hpgpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)).val = 29 + lk.p_gpl.val := by
      rw [hNgl, usize_add_val_lt (by rw [from_usize_u8_val]; simp only [UScalar.ofNatCore_val_eq]; omega),
        from_usize_u8_val]; rfl
    have hcgpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)).val = 29 + lk.c_gpl.val := by
      rw [hNgl, usize_add_val_lt (by rw [from_usize_u8_val]; simp only [UScalar.ofNatCore_val_eq]; omega),
        from_usize_u8_val]; rfl
    obtain ⟨dP, hdP, hrP⟩ := hsr1_v (29 + lk.p_gpl.val) (by omega)
    simp only [show ¬ (29 + lk.p_gpl.val < 29) by omega, ↓reduceIte] at hrP
    obtain ⟨backP, ebackP, lenP, eqP, neP⟩ := vec_index_mut_of_getElem? sr1
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)) (by rw [hpgpl_v]; exact hdP)
    obtain ⟨dP', edP', hrP'⟩ := add_quintic_to_raw dP qP hrP cqP (by omega)
    let sr2 := backP dP'
    obtain ⟨dC, hdC, hrC⟩ := hsr1_v (29 + lk.c_gpl.val) (by omega)
    simp only [show ¬ (29 + lk.c_gpl.val < 29) by omega, ↓reduceIte] at hrC
    have hdC2 : sr2.val[29 + lk.c_gpl.val]? = some dC := by
      rw [show sr2 = backP dP' from rfl, neP dP' (29 + lk.c_gpl.val) (by omega)]; exact hdC
    obtain ⟨backC, ebackC, lenC, eqC, neC⟩ := vec_index_mut_of_getElem? sr2
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)) (by rw [hcgpl_v]; exact hdC2)
    obtain ⟨dC', edC', hrC'⟩ := add_quintic_to_raw dC qC hrC cqC (by omega)
    let sr_next := backC dC'
    have hidx1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hsplit_gpl (k : ℕ) (hk1 : 29 ≤ k) (hk2 : k < 74) :
        scratchVal s x (idx.val + 1) k = scratchVal s x idx.val k +
          (if k < 54 ∧ 29 + lk.p_gpl.val = k then Payment.blockSelector x (lk.p_row.val / 16)
           else if 54 ≤ k ∧ 29 + lk.c_gpl.val = k then Payment.blockSelector x (lk.c_row.val / 16) else 0) := by
      unfold scratchVal
      have h15 : ¬ (k < 15) := by omega
      have h29 : ¬ (k < 29) := by omega
      by_cases hk54 : k < 54
      · simp only [h15, h29, hk54, ↓reduceIte, show ¬ (54 ≤ k) by omega, false_and, true_and]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
        have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ 29 + (linkAt i).p_gpl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0) =
            ∑ i : Fin 139, if i.val < idx.val ∧ 29 + (linkAt i).p_gpl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
          apply Finset.sum_congr rfl; intro i hi'
          have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
          by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
        rw [hrest]; congr 1
        by_cases hkl : 29 + lk.p_gpl.val = k <;> simp [fi, lk, hkl]
      · simp only [h15, h29, hk54, ↓reduceIte, show 54 ≤ k by omega, true_and, false_and]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
        have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ 29 + (linkAt i).c_gpl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0) =
            ∑ i : Fin 139, if i.val < idx.val ∧ 29 + (linkAt i).c_gpl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
          apply Finset.sum_congr rfl; intro i hi'
          have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
          by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
        rw [hrest]; congr 1
        by_cases hkl : 29 + lk.c_gpl.val = k <;> simp [fi, lk, hkl]
    have hsr_next : ScratchRawOK sr_next s x (Usize.wrapping_add idx 1#usize).val := by
      rw [hidx1]
      refine ⟨by rw [show sr_next = backC dC' from rfl, lenC, lenP, hsr1_len], fun k hk => ?_⟩
      by_cases hk29 : k < 29
      · rw [show sr_next = backC dC' from rfl, neC dC' k (by omega), neP dP' k (by omega)]
        obtain ⟨a, ha, hra⟩ := hsr1_v k hk
        simp only [hk29, ↓reduceIte] at hra
        exact ⟨a, ha, hra⟩
      · by_cases hkc : k = 29 + lk.c_gpl.val
        · subst hkc
          refine ⟨dC', by rw [show sr_next = backC dC' from rfl, ← hcgpl_v]; exact eqC dC', ?_⟩
          rw [hsplit_gpl (29 + lk.c_gpl.val) (by omega) hk]
          simp only [show ¬ (29 + lk.c_gpl.val < 54) by omega, show 54 ≤ 29 + lk.c_gpl.val by omega, ↓reduceIte, true_and, false_and]
          rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
          simpa only [vqC] using hrC'
        · rw [show sr_next = backC dC' from rfl, neC dC' k (by omega)]
          by_cases hkp : k = 29 + lk.p_gpl.val
          · subst hkp
            refine ⟨dP', by rw [← hpgpl_v]; exact eqP dP', ?_⟩
            rw [hsplit_gpl (29 + lk.p_gpl.val) (by omega) hk]
            simp only [show 29 + lk.p_gpl.val < 54 by omega, ↓reduceIte, true_and]
            rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
            simpa only [vqP] using hrP'
          · rw [neP dP' k (by omega)]
            obtain ⟨a, ha, hra⟩ := hsr1_v k hk
            simp only [hk29, ↓reduceIte] at hra
            refine ⟨a, ha, ?_⟩
            rw [hsplit_gpl k (by omega) hk]
            simp only [show 29 + lk.p_gpl.val ≠ k from Ne.symm hkp, show 29 + lk.c_gpl.val ≠ k from Ne.symm hkc,
              and_false, ↓reduceIte, add_zero]
            exact ⟨fun j hj => le_trans (hra.1 j hj) (by omega), hra.2⟩
    obtain ⟨sr', esr', hsr'⟩ := ih sr_next (Usize.wrapping_add idx 1#usize) (by omega) hsr_next (by omega)
    refine ⟨sr', ?_, hsr'⟩
    have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0.body sel append_index variant sr idx =
        Result.ok (ControlFlow.cont (sr_next, Usize.wrapping_add idx 1#usize)) := by
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0.body
      simp only [eq_aspis_statement_pool_v1_f5w24_copy_link_weight_24,
        eq_aspis_statement_pool_v1_f5w24_copy_N_GL]
      simp only [hcond, ↓reduceIte, hlk_read, hact_eq, bind_lift, er_qP, er_qC, bind_ok]
      simp only [bind_lift] at esr1
      simp only [esr1, bind_ok, ebackP, Aeneas.Std.uncurry]
      rw [edP']
      simp only [show backP dP' = sr2 from rfl, ebackC, bind_ok, Aeneas.Std.uncurry]
      rw [edC']
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0; rw [loop]; simp only [hbody, bind_ok]; exact esr'

private def ScratchOK (v : alloc.vec.Vec Quintic) (s : Payment.Statement) (x : Fin 10 → F) (n : ℕ) : Prop :=
  v.val.length = 74 ∧
  ∀ k < n, ∃ q, v.val[k]? = some q ∧ CanonF q ∧ absF q = scratchVal s x 139 k

private theorem loop1_refines (sr : alloc.vec.Vec (Array U64 5#usize)) (s : Payment.Statement)
    (x : Fin 10 → F) (hsr : ScratchRawOK sr s x 139)
    (sc : alloc.vec.Vec Quintic) (k : Usize) (hk : k.val ≤ 74) (hsc : ScratchOK sc s x k.val) :
    ∃ sc', AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 sr sc k = Result.ok sc' ∧
      ScratchOK sc' s x 74 := by
  have hS := usize_size_ge
  obtain ⟨_, hNscr, _⟩ := tables_basic_ok
  induction hd : 74 - k.val generalizing sc k with
  | zero =>
    have h74 : k.val = 74 := by omega
    have hstop : ¬ (k < N_SCRATCH) := by rw [hNscr]; change ¬ (k.val < 74); omega
    refine ⟨sc, ?_, by rw [h74] at hsc; exact hsc⟩
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1; rw [loop]
    simp [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body,
      eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH, hstop]
  | succ rem ih =>
    have hklt : k.val < 74 := by omega
    have hcond : k < N_SCRATCH := by rw [hNscr]; exact hklt
    obtain ⟨r, hr, hrr⟩ := hsr.2 k.val hklt
    have er_r := vec_index_of_getElem? sr k hr
    have hbd (j : ℕ) (hj : j < 5) : (limb r j).val ≤ 4611686009837453316 :=
      le_trans (hrr.1 j hj) (by decide)
    obtain ⟨i1, ei1, ci1, vi1⟩ := red1_refines (limb r 0) (hbd 0 (by decide))
    obtain ⟨i3, ei3, ci3, vi3⟩ := red1_refines (limb r 1) (hbd 1 (by decide))
    obtain ⟨i5, ei5, ci5, vi5⟩ := red1_refines (limb r 2) (hbd 2 (by decide))
    obtain ⟨i7, ei7, ci7, vi7⟩ := red1_refines (limb r 3) (hbd 3 (by decide))
    obtain ⟨i9, ei9, ci9, vi9⟩ := red1_refines (limb r 4) (hbd 4 (by decide))
    have ei1_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 0) = Result.ok i1 := by
      rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 0 (by decide)) (by decide))]; exact ei1
    have ei3_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 1) = Result.ok i3 := by
      rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 1 (by decide)) (by decide))]; exact ei3
    have ei5_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 2) = Result.ok i5 := by
      rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 2 (by decide)) (by decide))]; exact ei5
    have ei7_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 3) = Result.ok i7 := by
      rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 3 (by decide)) (by decide))]; exact ei7
    have ei9_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 4) = Result.ok i9 := by
      rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 4 (by decide)) (by decide))]; exact ei9
    have hsc_lt : k.val < sc.val.length := by rw [hsc.1]; exact hklt
    obtain ⟨back, eback, hlen, heq, hne⟩ := vec_index_mut_of_getElem? sc k (List.getElem?_eq_getElem hsc_lt)
    let q : Quintic := Array.make 5#usize [i1, i3, i5, i7, i9]
    have cq : CanonF q := ⟨ci1, ci3, ci5, ci7, ci9⟩
    have vq : absF q = scratchVal s x 139 k.val := by
      change eval5 (absM31 i1) (absM31 i3) (absM31 i5) (absM31 i7) (absM31 i9) = _
      rw [vi1, vi3, vi5, vi7, vi9]; exact hrr.2
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hsc1 : ScratchOK (back q) s x (Usize.wrapping_add k 1#usize).val := by
      rw [hk1]
      refine ⟨by rw [hlen, hsc.1], fun j hj => ?_⟩
      by_cases hje : j = k.val
      · subst hje; exact ⟨q, heq q, cq, vq⟩
      · rw [hne q j hje]; exact hsc.2 j (by omega)
    obtain ⟨sc', esc', hsc'⟩ := ih (back q) (Usize.wrapping_add k 1#usize) (by omega) hsc1 (by omega)
    refine ⟨sc', ?_, hsc'⟩
    have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body sr sc k =
        Result.ok (ControlFlow.cont (back q, Usize.wrapping_add k 1#usize)) := by
      have rd (j : Usize) (hj : j.val < 5) : Array.index_usize r j = Result.ok (limb r j.val) := by
        have hlt : j.val < r.val.length := by rw [r.property]; exact hj
        exact array_index_of_getElem? r j (by simp [limb, List.getElem?_eq_getElem hlt])
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body
      simp only [eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH, hcond, ↓reduceIte, er_r,
        rd 0#usize (by decide), rd 1#usize (by decide),
        rd 2#usize (by decide), rd 3#usize (by decide), rd 4#usize (by decide),
        UScalar.ofNatCore_val_eq, ei1_9, ei3_9, ei5_9, ei7_9, ei9_9, eback, bind_lift, bind_ok,
        Aeneas.Std.uncurry, q]
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1; rw [loop]; simp only [hbody, bind_ok]; exact esc'

/-! ## Section 5: Loop 2 (per-group weights, tags, and pattern sums) -/

private theorem tag_inner_loop_refines (high : Array Quintic 64#usize) (x : Fin 10 → F)
    (hhigh : ∀ b : Fin 64, ∃ q, high.val[b.val]? = some q ∧ CanonF q ∧ absF q = Payment.blockSelector x b.val)
    (t0 t1 : Usize) (ht0 : t0.val ≤ t1.val) (ht1 : t1.val ≤ 278) (hspan : t1.val - t0.val ≤ 55)
    (sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 : U64) (cnt : ℕ) (t : Usize)
    (ht_lo : t0.val ≤ t.val) (ht_hi : t.val ≤ t1.val) (hcnt : cnt = t.val - t0.val)
    (hsh_b : ∀ k < 5, (limb (five sh0 sh1 sh2 sh3 sh4) k).val ≤ cnt * 2147483647)
    (hsd_b : ∀ k < 5, (limb (five sd0 sd1 sd2 sd3 sd4) k).val ≤ cnt * (2147483647 * 139))
    (vh : F) (vd : F)
    (hsh_v : evalU64x5 (five sh0 sh1 sh2 sh3 sh4) = vh)
    (hsd_v : evalU64x5 (five sd0 sd1 sd2 sd3 sd4) = vd) :
    ∃ sh0' sh1' sh2' sh3' sh4' sd0' sd1' sd2' sd3' sd4',
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0 high t1 sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 t =
        Result.ok (sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4') ∧
      (∀ k < 5, (limb (five sh0' sh1' sh2' sh3' sh4') k).val ≤ 55 * 2147483647) ∧
      (∀ k < 5, (limb (five sd0' sd1' sd2' sd3' sd4') k).val ≤ 55 * (2147483647 * 139)) ∧
      evalU64x5 (five sh0' sh1' sh2' sh3' sh4') =
        vh + ∑ j ∈ Finset.Ico t.val t1.val, Payment.blockSelector x (tagBlk j) ∧
      evalU64x5 (five sd0' sd1' sd2' sd3' sd4') =
        vd + ∑ j ∈ Finset.Ico t.val t1.val, Payment.blockSelector x (tagBlk j) * ((tagVal j - 1140850688 : ℕ) : F) := by
  have hS := usize_size_ge
  have htb_all := tables_basic_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  induction hd : t1.val - t.val generalizing sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 cnt t vh vd with
  | zero =>
    have heq : t.val = t1.val := by omega
    have hstop : ¬ (t < t1) := by change ¬ (t.val < t1.val); omega
    refine ⟨sh0, sh1, sh2, sh3, sh4, sd0, sd1, sd2, sd3, sd4, ?_,
      fun k hk => le_trans (hsh_b k hk) (Nat.mul_le_mul_right _ (by omega)),
      fun k hk => le_trans (hsd_b k hk) (Nat.mul_le_mul_right _ (by omega)),
      by rw [heq, Finset.Ico_self, Finset.sum_empty, add_zero]; exact hsh_v,
      by rw [heq, Finset.Ico_self, Finset.sum_empty, add_zero]; exact hsd_v⟩
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]
    simp [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0.body, hstop]
  | succ rem ih =>
    have htlt : t.val < t1.val := by omega
    have ht278 : t.val < 278 := by omega
    have hcond : t < t1 := htlt
    have htb_t := List.all_eq_true.mp htb_all t.val (List.mem_range.mpr ht278)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htb_t
    obtain ⟨⟨hblk64, htv_lo⟩, htv_hi⟩ := htb_t
    have htb_len : t.val < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.val.length := by rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.property]; exact ht278
    have htv_len : t.val < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS.val.length := by rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS.property]; exact ht278
    let blkU := AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.val[t.val]
    let tvU := AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS.val[t.val]
    have hblkU_v : blkU.val = tagBlk t.val := by
      unfold tagBlk; rw [List.getElem?_eq_getElem htb_len]; rfl
    have htvU_v : tvU.val = tagVal t.val := by
      unfold tagVal; rw [List.getElem?_eq_getElem htv_len]; rfl
    have er_blk : Array.index_usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS t = Result.ok blkU :=
      array_index_of_getElem? AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS t (List.getElem?_eq_getElem htb_len)
    have er_tv : Array.index_usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS t = Result.ok tvU :=
      array_index_of_getElem? AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS t (List.getElem?_eq_getElem htv_len)
    have hblk_us : (core.convert.num.FromUsizeU8.from blkU).val = tagBlk t.val := by
      rw [from_usize_u8_val, hblkU_v]
    obtain ⟨q, hq, cq, vq⟩ := hhigh ⟨tagBlk t.val, hblk64⟩
    have er_q : Array.index_usize high (core.convert.num.FromUsizeU8.from blkU) = Result.ok q :=
      array_index_of_getElem? high _ (by rw [hblk_us]; exact hq)
    let diffU := U32.wrapping_sub tvU 1140850688#u32
    have hdiff_v : diffU.val = tagVal t.val - 1140850688 := by
      rw [show diffU = _ from rfl, U32.wrapping_sub_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq, htvU_v]
      change (tagVal t.val + (4294967296 - 1140850688)) % 4294967296 = _
      rw [show tagVal t.val + (4294967296 - 1140850688) = tagVal t.val - 1140850688 + 4294967296 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let d64 : U64 := UScalar.cast .U64 diffU
    have hd64_v : d64.val = tagVal t.val - 1140850688 := by rw [show d64 = _ from rfl, u32_to_u64_val, hdiff_v]
    have q_lt (k : ℕ) (hk : k < 5) : (limb q k).val < p := by
      interval_cases k; exact cq.1; exact cq.2.1; exact cq.2.2.1; exact cq.2.2.2.1; exact cq.2.2.2.2
    let h0 := UScalar.cast .U64 (limb q 0); let h1 := UScalar.cast .U64 (limb q 1)
    let h2 := UScalar.cast .U64 (limb q 2); let h3 := UScalar.cast .U64 (limb q 3)
    let h4 := UScalar.cast .U64 (limb q 4)
    let sh0' := U64.wrapping_add sh0 h0; let sd0' := U64.wrapping_add sd0 (U64.wrapping_mul h0 d64)
    let sh1' := U64.wrapping_add sh1 h1; let sd1' := U64.wrapping_add sd1 (U64.wrapping_mul h1 d64)
    let sh2' := U64.wrapping_add sh2 h2; let sd2' := U64.wrapping_add sd2 (U64.wrapping_mul h2 d64)
    let sh3' := U64.wrapping_add sh3 h3; let sd3' := U64.wrapping_add sd3 (U64.wrapping_mul h3 d64)
    let sh4' := U64.wrapping_add sh4 h4; let sd4' := U64.wrapping_add sd4 (U64.wrapping_mul h4 d64)
    have hcnt52 : cnt < 55 := by omega
    have hadd_u32 (a : U64) (b : U32) (h : a.val + b.val < 18446744073709551616) :
        (U64.wrapping_add a (UScalar.cast .U64 b)).val = a.val + b.val := by
      rw [u64_add_no_wrap (h := by rw [u32_to_u64_val]; exact h), u32_to_u64_val]
    have hadd_mul_u32 (a : U64) (b : U32) (hm1 : b.val * d64.val < 18446744073709551616)
        (hm2 : a.val + b.val * d64.val < 18446744073709551616) :
        (U64.wrapping_add a (U64.wrapping_mul (UScalar.cast .U64 b) d64)).val = a.val + b.val * d64.val := by
      have hm : (U64.wrapping_mul (UScalar.cast .U64 b) d64).val = b.val * d64.val := by
        rw [u64_mul_no_wrap (h := by rw [u32_to_u64_val]; exact hm1), u32_to_u64_val]
      rw [u64_add_no_wrap (h := by rw [hm]; exact hm2), hm]
    have hsh_step (k : ℕ) (hk : k < 5) :
        (limb (five sh0' sh1' sh2' sh3' sh4') k).val =
          (limb (five sh0 sh1 sh2 sh3 sh4) k).val + (limb q k).val ∧
        (limb (five sh0' sh1' sh2' sh3' sh4') k).val ≤ (cnt + 1) * 2147483647 := by
      have hql := q_lt k hk; change (limb q k).val < 2147483647 at hql
      have hb := hsh_b k hk
      interval_cases k <;>
        (simp only [five, limb, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, sh0', sh1', sh2', sh3', sh4', h0, h1, h2, h3, h4] at hb hql ⊢;
         rw [hadd_u32 _ _ (by omega)]; exact ⟨rfl, by omega⟩)
    have hsd_step (k : ℕ) (hk : k < 5) :
        (limb (five sd0' sd1' sd2' sd3' sd4') k).val =
          (limb (five sd0 sd1 sd2 sd3 sd4) k).val + (limb q k).val * (tagVal t.val - 1140850688) ∧
        (limb (five sd0' sd1' sd2' sd3' sd4') k).val ≤ (cnt + 1) * (2147483647 * 139) := by
      have hql := q_lt k hk; change (limb q k).val < 2147483647 at hql
      have hb := hsd_b k hk
      have hmul : (limb q k).val * (tagVal t.val - 1140850688) ≤ 2147483647 * 139 :=
        Nat.mul_le_mul (by omega) (by omega)
      interval_cases k <;>
        (simp only [five, limb, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, sd0', sd1', sd2', sd3', sd4', h0, h1, h2, h3, h4] at hb hql hmul ⊢;
         rw [hadd_mul_u32 _ _ (by rw [hd64_v]; omega) (by rw [hd64_v]; omega), hd64_v];
         exact ⟨rfl, by omega⟩)
    have ht_next : (Usize.wrapping_add t 1#usize).val = t.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hsh_ev : evalU64x5 (five sh0' sh1' sh2' sh3' sh4') = vh + Payment.blockSelector x (tagBlk t.val) := by
      unfold evalU64x5 at hsh_v ⊢
      rw [(hsh_step 0 (by decide)).1, (hsh_step 1 (by decide)).1, (hsh_step 2 (by decide)).1,
        (hsh_step 3 (by decide)).1, (hsh_step 4 (by decide)).1]
      simp only [Nat.cast_add]; rw [eval5_add, hsh_v, ← vq]; rfl
    have hsd_ev : evalU64x5 (five sd0' sd1' sd2' sd3' sd4') =
        vd + Payment.blockSelector x (tagBlk t.val) * ((tagVal t.val - 1140850688 : ℕ) : F) := by
      have hscale (a0 a1 a2 a3 a4 c : M) :
          eval5 (a0 * c) (a1 * c) (a2 * c) (a3 * c) (a4 * c) =
            eval5 a0 a1 a2 a3 a4 * algebraMap M F c := by
        unfold eval5; simp only [map_mul]; ring
      unfold evalU64x5 at hsd_v ⊢
      rw [(hsd_step 0 (by decide)).1, (hsd_step 1 (by decide)).1, (hsd_step 2 (by decide)).1,
        (hsd_step 3 (by decide)).1, (hsd_step 4 (by decide)).1]
      simp only [Nat.cast_add, Nat.cast_mul]; rw [eval5_add, hsd_v, hscale, map_natCast, ← vq]; rfl
    obtain ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, erun, hba, hbb, hva, hvb⟩ :=
      ih sh0' sh1' sh2' sh3' sh4' sd0' sd1' sd2' sd3' sd4' (cnt + 1) (Usize.wrapping_add t 1#usize)
        (by omega) (by omega) (by omega)
        (fun k hk => (hsh_step k hk).2) (fun k hk => (hsd_step k hk).2)
        (vh + Payment.blockSelector x (tagBlk t.val))
        (vd + Payment.blockSelector x (tagBlk t.val) * ((tagVal t.val - 1140850688 : ℕ) : F))
        hsh_ev hsd_ev (by omega)
    refine ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, ?_, hba, hbb, ?_, ?_⟩
    · have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0.body high t1 sh0 sh1 sh2 sh3 sh4
          sd0 sd1 sd2 sd3 sd4 t =
          Result.ok (ControlFlow.cont (sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4',
            Usize.wrapping_add t 1#usize)) := by
        have rq (j : Usize) (hj : j.val < 5) : Array.index_usize q j = Result.ok (limb q j.val) := by
          have hlt : j.val < q.val.length := by rw [q.property]; exact hj
          exact array_index_of_getElem? q j (by simp [limb, List.getElem?_eq_getElem hlt])
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0.body
        simp only [hcond, ↓reduceIte, er_blk, bind_lift, er_q, er_tv,
          rq 0#usize (by decide), rq 1#usize (by decide), rq 2#usize (by decide),
          rq 3#usize (by decide), rq 4#usize (by decide), UScalar.ofNatCore_val_eq,
          bind_ok, sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4', h0, h1, h2, h3, h4, d64, diffU]
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]
      simp only [hbody, bind_ok]; exact erun
    · rw [hva, ht_next, Finset.sum_eq_sum_Ico_succ_bot htlt]; ring
    · rw [hvb, ht_next, Finset.sum_eq_sum_Ico_succ_bot htlt]; ring

private theorem natCast_m_eq_of_mod_eq {a b : ℕ} (h : a % 2147483647 = b % 2147483647) :
    (a : M) = (b : M) := by
  change (a : ZMod V2.Sound.p) = (b : ZMod V2.Sound.p)
  rw [ZMod.natCast_eq_natCast_iff']; exact h

private abbrev DD9 := AspisV2Pin8.aspis_core.field.quintic.DenseDot

private def DenseVal9 (s : DD9) (n : ℕ) (v : F) : Prop :=
  DenseVal ⟨s.sums⟩ n v

private theorem eF5_evalWide5 (a : Array U64 5#usize) :
    V2.NKRefine.CrateFieldBridge.eF5 (SolmathFields.Correct.evalWide5 a) =
      eval5 ((limb a 0).val : M) ((limb a 1).val : M) ((limb a 2).val : M) ((limb a 3).val : M) ((limb a 4).val : M) :=
  V2.NKRefine.CrateFieldBridge.eF5_eval5 _ _ _ _ _

private theorem raw_product_pin9 (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_raw x y = Result.ok z ∧
      Raw z (absF x * absF y) := by
  obtain ⟨z, ez, b, c, d, e, f, hb, hc, hd, he, hf, hval⟩ :=
    SolmathFields.Correct.quintic_mul_raw_correct x y hx hy
  have ez9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_raw x y = Result.ok z := by
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_raw
    rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_Quintic_mul_raw, ez]
  refine ⟨z, ez9, b, c, d, e, f, hb, hc, hd, he, hf, ?_⟩
  have h1 := congrArg V2.NKRefine.CrateFieldBridge.eF5 hval
  rw [V2.NKRefine.CrateFieldBridge.eF5_eval5, map_mul,
    V2.NKRefine.CrateFieldBridge.eF5_absF5, V2.NKRefine.CrateFieldBridge.eF5_absF5] at h1
  exact h1

private theorem dense_init_pin9 :
    ∃ d : DD9, AspisV2Pin8.aspis_core.field.quintic.DenseDot.new = Result.ok d ∧ DenseVal9 d 0 0 := by
  obtain ⟨d, hd, hinv⟩ := SolmathFields.Correct.dense_dot_new_correct
  have hd9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot.new = Result.ok d := by
    unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.new
    rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_DenseDot_new, hd]
    simp only [Bind.bind, bind_ok]
  refine ⟨d, hd9, hinv.1, ?_⟩
  have h1 := congrArg V2.NKRefine.CrateFieldBridge.eF5 hinv.2
  rw [eF5_evalWide5, map_zero] at h1
  exact h1

private theorem dense_step_pin9 {s : DD9} {n : ℕ} {v : F} (hs : DenseVal9 s n v)
    (room : (n + 1) * Refine.cap < 18446744073709551616)
    {x y : Quintic} (cx : CanonF x) (cy : CanonF y) :
    ∃ t : DD9, AspisV2Pin8.aspis_core.field.quintic.DenseDot.push s x y = Result.ok t ∧
      DenseVal9 t (n + 1) (v + absF x * absF y) := by
  have hinv : SolmathFields.Correct.DenseDotInv s n (V2.NKRefine.CrateFieldBridge.eF5.symm v) := by
    refine ⟨hs.1, ?_⟩
    apply V2.NKRefine.CrateFieldBridge.eF5.injective
    rw [eF5_evalWide5, RingEquiv.apply_symm_apply]
    exact hs.2
  obtain ⟨t, ht, hinv'⟩ := SolmathFields.Correct.dense_dot_push_correct hinv room cx cy
  have ht9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot.push s x y = Result.ok t := by
    unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.push
    rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_DenseDot_push, ht]
    simp only [Bind.bind, bind_ok]
  refine ⟨t, ht9, hinv'.1, ?_⟩
  have h1 := congrArg V2.NKRefine.CrateFieldBridge.eF5 hinv'.2
  rw [eF5_evalWide5, map_add, RingEquiv.apply_symm_apply, map_mul,
    V2.NKRefine.CrateFieldBridge.eF5_absF5, V2.NKRefine.CrateFieldBridge.eF5_absF5] at h1
  exact h1

private theorem dense_done_pin9 {s : DD9} {n : ℕ} {v : F} (hs : DenseVal9 s n v) :
    ∃ z, AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish s = Result.ok z ∧
      CanonF z ∧ absF z = v := by
  obtain ⟨z, hz, cz, vz⟩ := SolmathFields.Correct.dense_dot_finish_correct s
  have hz9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish s = Result.ok z := by
    unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish
    rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_DenseDot_finish, hz]
    simp only [Bind.bind, bind_ok]
  refine ⟨z, hz9, cz, ?_⟩
  have h1 := congrArg V2.NKRefine.CrateFieldBridge.eF5 vz
  rw [V2.NKRefine.CrateFieldBridge.eF5_absF5, eF5_evalWide5] at h1
  exact h1.trans hs.2

private theorem tag_combine_refines (sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 : U64)
    (vh vd : F)
    (hsh_b : ∀ k < 5, (limb (five sh0 sh1 sh2 sh3 sh4) k).val ≤ 55 * 2147483647)
    (hsd_b : ∀ k < 5, (limb (five sd0 sd1 sd2 sd3 sd4) k).val ≤ 55 * (2147483647 * 139))
    (hsh_v : evalU64x5 (five sh0 sh1 sh2 sh3 sh4) = vh)
    (hsd_v : evalU64x5 (five sd0 sd1 sd2 sd3 sd4) = vd) :
    ∃ q,
      (∀ {β : Type} (cont : Quintic → Result β),
        (do
          let i5 ← AspisV2Pin8.solmath_fields.quintic.fold_m31 sh0
          let i8 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i5 evaluate_pair_with_selectors_24.TAG_BASE) sd0)
          let i9 ← AspisV2Pin8.solmath_fields.quintic.fold_m31 sh1
          let i12 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i9 evaluate_pair_with_selectors_24.TAG_BASE) sd1)
          let i13 ← AspisV2Pin8.solmath_fields.quintic.fold_m31 sh2
          let i16 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i13 evaluate_pair_with_selectors_24.TAG_BASE) sd2)
          let i17 ← AspisV2Pin8.solmath_fields.quintic.fold_m31 sh3
          let i20 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i17 evaluate_pair_with_selectors_24.TAG_BASE) sd3)
          let i21 ← AspisV2Pin8.solmath_fields.quintic.fold_m31 sh4
          let i24 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i21 evaluate_pair_with_selectors_24.TAG_BASE) sd4)
          cont (Array.make 5#usize [i8, i12, i16, i20, i24])) = cont q) ∧
      CanonF q ∧ absF q = vh * (1140850688 : F) + vd := by
  have one (sh sd : U64) (hb_sh : sh.val ≤ 55 * 2147483647) (hb_sd : sd.val ≤ 55 * (2147483647 * 139)) :
      ∃ z, (∀ {β : Type} (cont : U32 → Result β),
        (do
          let i5 ← AspisV2Pin8.solmath_fields.quintic.fold_m31 sh
          let i8 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i5 evaluate_pair_with_selectors_24.TAG_BASE) sd)
          cont i8) = cont z) ∧ CanonM31 z ∧
        absM31 z = (sh.val : M) * (1140850688 : M) + (sd.val : M) := by
    obtain ⟨f, ef, hfv, hflt⟩ := V2.NKRefine.Pin9VerifierArith.fold_m31_foldpin_ok sh
    have hf_b : f.val ≤ 10737418238 := by omega
    have hf_m : (f.val : M) = (sh.val : M) :=
      natCast_m_eq_of_mod_eq (by rw [hfv, Nat.mod_mod])
    have hbase : evaluate_pair_with_selectors_24.TAG_BASE.val = 1140850688 := by
      unfold evaluate_pair_with_selectors_24.TAG_BASE; decide
    let m := U64.wrapping_mul f evaluate_pair_with_selectors_24.TAG_BASE
    have hm_v : m.val = f.val * 1140850688 := by
      rw [show m = _ from rfl, u64_mul_no_wrap (h := by rw [hbase]; omega), hbase]
    let w := U64.wrapping_add m sd
    have hw_v : w.val = f.val * 1140850688 + sd.val := by
      rw [show w = _ from rfl, u64_add_no_wrap (h := by rw [hm_v]; omega), hm_v]
    obtain ⟨z, ez, cz, vz⟩ := red_u64_refines w
    refine ⟨z, ?_, cz, ?_⟩
    · intro β cont
      rw [ef, bind_ok]
      change (do let i8 ← red_u64 w; cont i8) = cont z
      rw [ez, bind_ok]
    · rw [vz, hw_v, Nat.cast_add, Nat.cast_mul, hf_m, Nat.cast_ofNat]
  obtain ⟨z0, ez0, cz0, vz0⟩ := one sh0 sd0 (hsh_b 0 (by decide)) (hsd_b 0 (by decide))
  obtain ⟨z1, ez1, cz1, vz1⟩ := one sh1 sd1 (hsh_b 1 (by decide)) (hsd_b 1 (by decide))
  obtain ⟨z2, ez2, cz2, vz2⟩ := one sh2 sd2 (hsh_b 2 (by decide)) (hsd_b 2 (by decide))
  obtain ⟨z3, ez3, cz3, vz3⟩ := one sh3 sd3 (hsh_b 3 (by decide)) (hsd_b 3 (by decide))
  obtain ⟨z4, ez4, cz4, vz4⟩ := one sh4 sd4 (hsh_b 4 (by decide)) (hsd_b 4 (by decide))
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], ?_, ?_, ?_⟩
  · intro β cont
    rw [ez0, ez1, ez2, ez3, ez4]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simpa [limb]
  · change eval5 (absM31 z0) (absM31 z1) (absM31 z2) (absM31 z3) (absM31 z4) = _
    rw [vz0, vz1, vz2, vz3, vz4, eval5_add]
    have hmul : eval5 ((sh0.val : M) * 1140850688) ((sh1.val : M) * 1140850688)
        ((sh2.val : M) * 1140850688) ((sh3.val : M) * 1140850688) ((sh4.val : M) * 1140850688) =
        vh * (1140850688 : F) := by
      rw [← hsh_v]; unfold evalU64x5 eval5
      simp only [five, limb, Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, map_mul, map_ofNat]; ring
    rw [hmul]; exact congrArg (vh * 1140850688 + ·) hsd_v

private theorem loop2_loop0_refines (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x)
    (sc : alloc.vec.Vec Quintic) (s : Payment.Statement) (hsc : ScratchOK sc s x 74)
    (c c_end : Usize) (hc : c.val ≤ c_end.val) (hc_end : c_end.val ≤ 29)
    (wt_dot tag_dot : DD9) (nw nt : ℕ) (vw vt : F)
    (hwt : DenseVal9 wt_dot nw vw) (htag : DenseVal9 tag_dot nt vt)
    (hroom_w : nw + (c_end.val - c.val) ≤ 29) (hroom_t : nt + (c_end.val - c.val) ≤ 29) :
    ∃ wt' tag',
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0 sel sc wt_dot tag_dot c c_end =
        Result.ok (sel, wt', tag') ∧
      DenseVal9 wt' (nw + (c_end.val - c.val))
        (vw + ∑ j ∈ Finset.Ico c.val c_end.val, Payment.localSelector x (glLoc j) * scratchVal s x 139 j) ∧
      DenseVal9 tag' (nt + (c_end.val - c.val))
        (vt + ∑ j ∈ Finset.Ico c.val c_end.val, Payment.localSelector x (glLoc j) *
          ∑ t ∈ Finset.Ico (tagOff j) (tagOff (j + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) := by
  have hS := usize_size_ge
  have hgll_all := tables_basic_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  induction hd : c_end.val - c.val generalizing c wt_dot tag_dot nw nt vw vt with
  | zero =>
    have heq : c.val = c_end.val := by omega
    have hstop : ¬ (c < c_end) := by change ¬ (c.val < c_end.val); omega
    refine ⟨wt_dot, tag_dot, ?_,
      by simp only [heq, add_zero, Finset.Ico_self, Finset.sum_empty]; exact hwt,
      by simp only [heq, add_zero, Finset.Ico_self, Finset.sum_empty]; exact htag⟩
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]
    simp [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0.body, hstop]
  | succ rem ih =>
    have hclt : c.val < c_end.val := by omega
    have hc29 : c.val < 29 := by omega
    have hcond : c < c_end := hclt
    have hgll_len : c.val < GL_LOCALS.val.length := by rw [GL_LOCALS.property]; exact hc29
    let locU := GL_LOCALS.val[c.val]
    have hlocU_v : locU.val = glLoc c.val := by unfold glLoc; rw [List.getElem?_eq_getElem hgll_len]; rfl
    have hloc16 : glLoc c.val < 16 := of_decide_eq_true (List.all_eq_true.mp hgll_all c.val (List.mem_range.mpr hc29))
    have er_loc : Array.index_usize GL_LOCALS c = Result.ok locU :=
      array_index_of_getElem? GL_LOCALS c (List.getElem?_eq_getElem hgll_len)
    have hloc_us : (core.convert.num.FromUsizeU8.from locU).val = glLoc c.val := by
      rw [from_usize_u8_val, hlocU_v]
    obtain ⟨lowQ, hlowQ, clowQ, vlowQ⟩ := hsel.2 ⟨glLoc c.val, hloc16⟩
    have er_low : Array.index_usize sel.low (core.convert.num.FromUsizeU8.from locU) = Result.ok lowQ :=
      array_index_of_getElem? sel.low _ (by rw [hloc_us]; exact hlowQ)
    obtain ⟨scQ, hscQ, cscQ, vscQ⟩ := hsc.2 c.val (by omega)
    have er_sc := vec_index_of_getElem? sc c hscQ
    obtain ⟨wt1, ewt1, hwt1⟩ := dense_step_pin9 hwt (by change (nw + 1) * 137438953408 < 18446744073709551616; omega) clowQ cscQ
    -- AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS reads
    have hto0_len : c.val < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val.length := by
      rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    have hto1_len : c.val + 1 < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val.length := by
      rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    have hc1 : (Usize.wrapping_add c 1#usize).val = c.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    let to0U := AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val]
    let to1U := AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val + 1]
    have hto0_v : to0U.val = tagOff c.val := by unfold tagOff; rw [List.getElem?_eq_getElem hto0_len]; rfl
    have hto1_v : to1U.val = tagOff (c.val + 1) := by unfold tagOff; rw [List.getElem?_eq_getElem hto1_len]; rfl
    have er_to0 : Array.index_usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS c = Result.ok to0U :=
      array_index_of_getElem? AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS c (List.getElem?_eq_getElem hto0_len)
    have er_to1 : Array.index_usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS (Usize.wrapping_add c 1#usize) = Result.ok to1U :=
      array_index_of_getElem? AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS _ (by rw [hc1]; exact List.getElem?_eq_getElem hto1_len)
    let t0 := core.convert.num.FromUsizeU16.from to0U
    let t1 := core.convert.num.FromUsizeU16.from to1U
    have ht0_v : t0.val = tagOff c.val := by rw [show t0 = _ from rfl, from_usize_u16_val, hto0_v]
    have ht1_v : t1.val = tagOff (c.val + 1) := by rw [show t1 = _ from rfl, from_usize_u16_val, hto1_v]
    have htg := List.all_eq_true.mp tags_all_ok c.val (List.mem_range.mpr hc29)
    unfold checkTagGroup at htg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htg
    obtain ⟨⟨⟨ht_le, ht_278⟩, ht_52⟩, _⟩ := htg
    obtain ⟨sh0, sh1, sh2, sh3, sh4, sd0, sd1, sd2, sd3, sd4, einner, hsh_b, hsd_b, hsh_v, hsd_v⟩ :=
      tag_inner_loop_refines sel.high x hsel.1 t0 t1 (by omega) (by omega) (by omega)
        0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0 t0
        le_rfl (by omega) (by omega)
        (fun k hk => by interval_cases k <;> decide) (fun k hk => by interval_cases k <;> decide)
        0 0
        (by change eval5 (0:ℕ) (0:ℕ) (0:ℕ) (0:ℕ) (0:ℕ) = 0; simp [eval5])
        (by change eval5 (0:ℕ) (0:ℕ) (0:ℕ) (0:ℕ) (0:ℕ) = 0; simp [eval5])
    rw [zero_add, ht0_v, ht1_v] at hsh_v hsd_v
    obtain ⟨tq, etq, ctq, vtq⟩ := tag_combine_refines sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 _ _
      hsh_b hsd_b hsh_v hsd_v
    have vtq' : absF tq = ∑ t ∈ Finset.Ico (tagOff c.val) (tagOff (c.val + 1)),
        Payment.blockSelector x (tagBlk t) * (tagVal t : F) := by
      rw [vtq, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t ht
      have ht278 : t < 278 := by have := (Finset.mem_Ico.mp ht).2; omega
      have htv_lo : 1140850688 ≤ tagVal t := by
        have h := List.all_eq_true.mp tables_basic_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t (List.mem_range.mpr ht278)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
      rw [← mul_add, ← Nat.cast_ofNat (n := 1140850688), ← Nat.cast_add, Nat.add_sub_of_le htv_lo]
    obtain ⟨tag1, etag1, htag1⟩ := dense_step_pin9 htag (by change (nt + 1) * 137438953408 < 18446744073709551616; omega) clowQ ctq
    obtain ⟨wt', tag', erun, hwt', htag'⟩ := ih (Usize.wrapping_add c 1#usize) (by omega)
      wt1 tag1 (nw + 1) (nt + 1) _ _ hwt1 htag1 (by omega) (by omega) (by omega)
    refine ⟨wt', tag', ?_, ?_, ?_⟩
    · have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0.body sel sc c_end wt_dot tag_dot c =
          Result.ok (ControlFlow.cont (wt1, tag1, Usize.wrapping_add c 1#usize)) := by
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0.body
        simp only [eq_aspis_statement_pool_v1_f5w24_copy_GL_LOCALS,
          eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_TAG_BASE,
          V2.NKRefine.Pin9VerifierArith.eq_pin9_red_u64]
        simp only [hcond, ↓reduceIte, er_loc, bind_lift, er_low, er_sc, ewt1, er_to0, er_to1,
          show core.convert.num.FromUsizeU16.from to0U = t0 from rfl,
          show core.convert.num.FromUsizeU16.from to1U = t1 from rfl,
          einner, bind_ok, Aeneas.Std.uncurry]
        rw [etq (fun q => do let tag_dot1 ← AspisV2Pin8.aspis_core.field.quintic.DenseDot.push tag_dot lowQ q; Result.ok (ControlFlow.cont (wt1, tag_dot1, Usize.wrapping_add c 1#usize)))]
        simp only [etag1, bind_ok]
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]; simp only [hbody, bind_ok]; exact erun
    · rw [hc1, vlowQ, vscQ] at hwt'
      convert hwt' using 1
      · omega
      · rw [Finset.sum_eq_sum_Ico_succ_bot hclt]; ring
    · rw [hc1, vlowQ, vtq'] at htag'
      convert htag' using 1
      · omega
      · rw [Finset.sum_eq_sum_Ico_succ_bot hclt]; ring

private def PatSelOK (pat_sel : Array (Array U64 5#usize) 12#usize) (mask : U16)
    (cnt : ℕ) (vals : ℕ → F) : Prop :=
  ∀ p < 12, ∃ a, pat_sel.val[p]? = some a ∧
    RawSumOK a (cnt * Refine.cap) (vals p) ∧
    (mask.val.testBit p = false → vals p = 0)

private theorem u16_shl_one_val (k : U32) (hk : k.val < 16) :
    (U16.wrapping_shl 1#u16 k).val = 2 ^ k.val := by
  change ((1#u16).bv <<< (k.val % 16)).toNat = 2 ^ k.val
  have h12 : 2 ^ k.val < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hk
  rw [Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft, UScalar.bv_toNat, UScalar.ofNatCore_val_eq,
    Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by change 2 ^ k.val < 65536; omega)]

private theorem loop2_loop1_refines (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x)
    (sc : alloc.vec.Vec Quintic) (s : Payment.Statement) (hsc : ScratchOK sc s x 74)
    (pc0 pc pc_end : Usize) (hpc_lo : pc0.val ≤ pc.val) (hpc_hi : pc.val ≤ pc_end.val)
    (hpc_end : pc_end.val ≤ 45) (hspan : pc_end.val - pc0.val ≤ 17)
    (pat_sel : Array (Array U64 5#usize) 12#usize) (mask : U16) (vals : ℕ → F)
    (hpat : PatSelOK pat_sel mask (pc.val - pc0.val) vals) :
    ∃ pat_sel' mask',
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 sel sc pat_sel mask pc pc_end =
        Result.ok (sel, pat_sel', mask') ∧
      PatSelOK pat_sel' mask' (pc_end.val - pc0.val) (fun p =>
        vals p + ∑ j ∈ Finset.Ico pc.val pc_end.val,
          if gplPat j = p then scratchVal s x 139 (29 + j) * Payment.localSelector x (gplLoc j) else 0) := by
  have hS := usize_size_ge
  have hNgl := tables_basic_ok.1
  have hgpl_all := tables_basic_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  induction hd : pc_end.val - pc.val generalizing pc pat_sel mask vals with
  | zero =>
    have heq : pc.val = pc_end.val := by omega
    have hstop : ¬ (pc < pc_end) := by change ¬ (pc.val < pc_end.val); omega
    refine ⟨pat_sel, mask, ?_, ?_⟩
    · unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]
      simp [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body, hstop]
    · simpa only [heq, Finset.Ico_self, Finset.sum_empty, add_zero] using hpat
  | succ rem ih =>
    have hpclt : pc.val < pc_end.val := by omega
    have hpc45 : pc.val < 45 := by omega
    have hcond : pc < pc_end := hpclt
    have hgpl_pc := List.all_eq_true.mp hgpl_all pc.val (List.mem_range.mpr hpc45)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgpl_pc
    obtain ⟨hloc16, hpat16⟩ := hgpl_pc
    have h29pc : (Usize.wrapping_add N_GL pc).val = 29 + pc.val := by
      rw [hNgl, usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨hsQ, hhsQ, chsQ, vhsQ⟩ := hsc.2 (29 + pc.val) (by omega)
    have er_hs := vec_index_of_getElem? sc (Usize.wrapping_add N_GL pc) (by rw [h29pc]; exact hhsQ)
    have hloc_len : pc.val < GPL_LOCALS.val.length := by rw [GPL_LOCALS.property]; exact hpc45
    have hpat_len : pc.val < GPL_PATS.val.length := by rw [GPL_PATS.property]; exact hpc45
    let locU := GPL_LOCALS.val[pc.val]
    let patU := GPL_PATS.val[pc.val]
    have hlocU_v : locU.val = gplLoc pc.val := by unfold gplLoc; rw [List.getElem?_eq_getElem hloc_len]; rfl
    have hpatU_v : patU.val = gplPat pc.val := by unfold gplPat; rw [List.getElem?_eq_getElem hpat_len]; rfl
    have er_loc : Array.index_usize GPL_LOCALS pc = Result.ok locU :=
      array_index_of_getElem? GPL_LOCALS pc (List.getElem?_eq_getElem hloc_len)
    have er_pat : Array.index_usize GPL_PATS pc = Result.ok patU :=
      array_index_of_getElem? GPL_PATS pc (List.getElem?_eq_getElem hpat_len)
    have hloc_us : (core.convert.num.FromUsizeU8.from locU).val = gplLoc pc.val := by
      rw [from_usize_u8_val, hlocU_v]
    let p_idx := core.convert.num.FromUsizeU8.from patU
    have hpidx_v : p_idx.val = gplPat pc.val := by rw [show p_idx = _ from rfl, from_usize_u8_val, hpatU_v]
    obtain ⟨lowQ, hlowQ, clowQ, vlowQ⟩ := hsel.2 ⟨gplLoc pc.val, hloc16⟩
    have er_low : Array.index_usize sel.low (core.convert.num.FromUsizeU8.from locU) = Result.ok lowQ :=
      array_index_of_getElem? sel.low _ (by rw [hloc_us]; exact hlowQ)
    obtain ⟨r, er_r, b0, b1, b2, b3, b4, hb0, hb1, hb2, hb3, hb4, hrv⟩ := raw_product_pin9 hsQ lowQ chsQ clowQ
    obtain ⟨cur, hcur, hcur_raw, _⟩ := hpat (gplPat pc.val) hpat16
    have hcur_idx : Array.index_usize pat_sel p_idx = Result.ok cur :=
      array_index_of_getElem? pat_sel p_idx (by rw [hpidx_v]; exact hcur)
    -- Update all 5 limbs of pat_sel[p_idx]
    let w0 := U64.wrapping_add (limb cur 0) (limb r 0)
    let w1 := U64.wrapping_add (limb cur 1) (limb r 1)
    let w2 := U64.wrapping_add (limb cur 2) (limb r 2)
    let w3 := U64.wrapping_add (limb cur 3) (limb r 3)
    let w4 := U64.wrapping_add (limb cur 4) (limb r 4)
    have rd5 (a : Array U64 5#usize) (k : Usize) (hk : k.val < 5) :
        Array.index_usize a k = Result.ok (limb a k.val) := by
      have hlt : k.val < a.val.length := by rw [a.property]; exact hk
      exact array_index_of_getElem? a k (by simp [limb, List.getElem?_eq_getElem hlt])
    obtain ⟨a2, ea2, ga2_eq, ga2_ne⟩ := array_update_ok cur 0#usize w0 (by decide)
    have ha2_l (k : ℕ) (hk : k ≠ 0) : limb a2 k = limb cur k := by unfold limb; rw [ga2_ne k (by simpa using hk)]
    obtain ⟨a5, ea5, ga5_eq, ga5_ne⟩ := array_update_ok a2 1#usize w1 (by decide)
    have ha5_l (k : ℕ) (hk : k ≠ 1) : limb a5 k = limb a2 k := by unfold limb; rw [ga5_ne k (by simpa using hk)]
    obtain ⟨a8, ea8, ga8_eq, ga8_ne⟩ := array_update_ok a5 2#usize w2 (by decide)
    have ha8_l (k : ℕ) (hk : k ≠ 2) : limb a8 k = limb a5 k := by unfold limb; rw [ga8_ne k (by simpa using hk)]
    obtain ⟨a11, ea11, ga11_eq, ga11_ne⟩ := array_update_ok a8 3#usize w3 (by decide)
    have ha11_l (k : ℕ) (hk : k ≠ 3) : limb a11 k = limb a8 k := by unfold limb; rw [ga11_ne k (by simpa using hk)]
    obtain ⟨cur', ea14, ga14_eq, ga14_ne⟩ := array_update_ok a11 4#usize w4 (by decide)
    simp only [UScalar.ofNatCore_val_eq] at ga2_eq ga5_eq ga8_eq ga11_eq ga14_eq
    have hcur'_l : limb cur' 0 = w0 ∧ limb cur' 1 = w1 ∧ limb cur' 2 = w2 ∧ limb cur' 3 = w3 ∧ limb cur' 4 = w4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold limb; rw [ga14_ne 0 (by decide), ga11_ne 0 (by decide), ga8_ne 0 (by decide), ga5_ne 0 (by decide), ga2_eq]; rfl
      · unfold limb; rw [ga14_ne 1 (by decide), ga11_ne 1 (by decide), ga8_ne 1 (by decide), ga5_eq]; rfl
      · unfold limb; rw [ga14_ne 2 (by decide), ga11_ne 2 (by decide), ga8_eq]; rfl
      · unfold limb; rw [ga14_ne 3 (by decide), ga11_eq]; rfl
      · unfold limb; rw [ga14_eq]; rfl
    have hroom_cap : (pc.val - pc0.val + 1) * Refine.cap < 18446744073709551616 := by
      change (pc.val - pc0.val + 1) * 137438953408 < 18446744073709551616; omega
    have hfit (k : ℕ) {z : M} (hk : k < 5) (h : Fits (limb r k) Refine.cap z) :
        Fits (U64.wrapping_add (limb cur k) (limb r k)) ((pc.val - pc0.val + 1) * Refine.cap)
          (((limb cur k).val : M) + z) := by
      rw [Nat.add_mul, one_mul] at hroom_cap ⊢
      exact sum_fit ⟨hcur_raw.1 k hk, rfl⟩ h hroom_cap
    have f0 := hfit 0 (by decide) hb0
    have f1 := hfit 1 (by decide) hb1
    have f2 := hfit 2 (by decide) hb2
    have f3 := hfit 3 (by decide) hb3
    have f4 := hfit 4 (by decide) hb4
    have hcur'_ok : RawSumOK cur' ((pc.val - pc0.val + 1) * Refine.cap) (vals (gplPat pc.val) + absF hsQ * absF lowQ) := by
      refine ⟨fun k hk => by
        interval_cases k
        · rw [hcur'_l.1]; exact f0.1
        · rw [hcur'_l.2.1]; exact f1.1
        · rw [hcur'_l.2.2.1]; exact f2.1
        · rw [hcur'_l.2.2.2.1]; exact f3.1
        · rw [hcur'_l.2.2.2.2]; exact f4.1, ?_⟩
      unfold evalU64x5
      rw [hcur'_l.1, hcur'_l.2.1, hcur'_l.2.2.1, hcur'_l.2.2.2.1, hcur'_l.2.2.2.2,
        show (w0.val : M) = _ from f0.2, show (w1.val : M) = _ from f1.2,
        show (w2.val : M) = _ from f2.2, show (w3.val : M) = _ from f3.2,
        show (w4.val : M) = _ from f4.2, eval5_add, hrv]
      exact congrArg (· + absF hsQ * absF lowQ) hcur_raw.2
    let pat_sel1 := Aeneas.Std.Array.set pat_sel p_idx cur'
    have hps_lt : p_idx.val < pat_sel.val.length := by rw [pat_sel.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    have hps_eq : pat_sel1.val[gplPat pc.val]? = some cur' := by
      rw [← hpidx_v]; simp [pat_sel1, Aeneas.Std.Array.set, List.getElem?_set_self hps_lt]
    have hps_ne (p : ℕ) (hne : p ≠ gplPat pc.val) : pat_sel1.val[p]? = pat_sel.val[p]? := by
      simp [pat_sel1, Aeneas.Std.Array.set, List.getElem?_set_ne (by omega : p_idx.val ≠ p)]
    let mask1 := mask ||| (U16.wrapping_shl 1#u16 (UScalar.cast .U32 p_idx))
    have hpidx32 : (UScalar.cast .U32 p_idx).val = gplPat pc.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 p_idx (by change p_idx.val < 4294967296; omega), hpidx_v]
    have hmask_bit (p : ℕ) : mask1.val.testBit p = (mask.val.testBit p || decide (p = gplPat pc.val)) := by
      have hshl := u16_shl_one_val (UScalar.cast .U32 p_idx) (by rw [hpidx32]; omega)
      rw [hpidx32] at hshl
      change ((mask.bv ||| (U16.wrapping_shl 1#u16 (UScalar.cast .U32 p_idx)).bv).toNat).testBit p = _
      rw [BitVec.toNat_or, UScalar.bv_toNat, UScalar.bv_toNat, hshl, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases he : p = gplPat pc.val <;> simp [he, eq_comm]
    have hpc1 : (Usize.wrapping_add pc 1#usize).val = pc.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    let vals1 : ℕ → F := fun p => vals p + if gplPat pc.val = p then absF hsQ * absF lowQ else 0
    have hpat1 : PatSelOK pat_sel1 mask1 ((Usize.wrapping_add pc 1#usize).val - pc0.val) vals1 := by
      rw [hpc1, show pc.val + 1 - pc0.val = pc.val - pc0.val + 1 by omega]
      intro p hp
      by_cases hpe : p = gplPat pc.val
      · subst hpe
        refine ⟨cur', hps_eq, ?_, ?_⟩
        · simpa only [vals1, ↓reduceIte] using hcur'_ok
        · intro hf; rw [hmask_bit] at hf; simp at hf
      · rw [hps_ne p hpe]
        obtain ⟨a, ha, hra, hmz⟩ := hpat p hp
        refine ⟨a, ha, ?_, ?_⟩
        · simp only [vals1, show gplPat pc.val ≠ p from Ne.symm hpe, ↓reduceIte, add_zero]
          exact ⟨fun k hk => le_trans (hra.1 k hk) (Nat.mul_le_mul_right _ (by omega)), hra.2⟩
        · intro hf; rw [hmask_bit] at hf; simp only [hpe, decide_false, Bool.or_false] at hf
          simp only [vals1, show gplPat pc.val ≠ p from Ne.symm hpe, ↓reduceIte, add_zero, hmz hf]
    obtain ⟨pat_sel', mask', erun, hpat'⟩ := ih (Usize.wrapping_add pc 1#usize) (by omega) (by omega)
      pat_sel1 mask1 vals1 hpat1 (by omega)
    refine ⟨pat_sel', mask', ?_, ?_⟩
    · have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body sel sc pc_end pat_sel mask pc =
          Result.ok (ControlFlow.cont (pat_sel1, mask1, Usize.wrapping_add pc 1#usize)) := by
        have himut (arr : Array (Array U64 5#usize) 12#usize) (v : Array U64 5#usize)
            (h : arr.val[p_idx.val]? = some v) :
            Array.index_mut_usize arr p_idx = Result.ok (v, Aeneas.Std.Array.set arr p_idx) := by
          simp [Array.index_mut_usize, Array.index_usize, h]
        have hupd_eq (arr : Array (Array U64 5#usize) 12#usize) (v : Array U64 5#usize) :
            (Aeneas.Std.Array.set arr p_idx v).val[p_idx.val]? = some v := by
          have hlt' : p_idx.val < arr.val.length := by rw [arr.property]; simp only [UScalar.ofNatCore_val_eq]; omega
          simp [Aeneas.Std.Array.set, List.getElem?_set_self hlt']
        have hset_set (arr : Array (Array U64 5#usize) 12#usize) (u v : Array U64 5#usize) :
            Aeneas.Std.Array.set (Aeneas.Std.Array.set arr p_idx u) p_idx v = Aeneas.Std.Array.set arr p_idx v := by
          apply Aeneas.Std.Array.ext; simp [Aeneas.Std.Array.set]
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body
        simp only [eq_aspis_statement_pool_v1_f5w24_copy_N_GL,
          eq_aspis_statement_pool_v1_f5w24_copy_GPL_LOCALS,
          eq_aspis_statement_pool_v1_f5w24_copy_GPL_PATS,
          hcond, ↓reduceIte, bind_lift, er_hs, er_loc, er_low, er_pat, er_r,
          show core.convert.num.FromUsizeU8.from patU = p_idx from rfl,
          rd5 r 0#usize (by decide), rd5 r 1#usize (by decide), rd5 r 2#usize (by decide),
          rd5 r 3#usize (by decide), rd5 r 4#usize (by decide),
          hcur_idx, rd5 cur 0#usize (by decide),
          himut pat_sel cur (by rw [hpidx_v]; exact hcur), UScalar.ofNatCore_val_eq,
          bind_ok, Aeneas.Std.uncurry]
        rw [show U64.wrapping_add (limb cur 0) (limb r 0) = w0 from rfl, ea2, bind_ok]
        simp only [array_index_of_getElem? _ p_idx (hupd_eq _ _), rd5 a2 1#usize (by decide),
          UScalar.ofNatCore_val_eq, ha2_l 1 (by decide), himut _ _ (hupd_eq _ _), bind_lift, bind_ok,
          Aeneas.Std.uncurry]
        rw [show U64.wrapping_add (limb cur 1) (limb r 1) = w1 from rfl, ea5, bind_ok]
        simp only [hset_set, array_index_of_getElem? _ p_idx (hupd_eq _ _), rd5 a5 2#usize (by decide),
          UScalar.ofNatCore_val_eq, ha5_l 2 (by decide), ha2_l 2 (by decide),
          himut _ _ (hupd_eq _ _), bind_lift, bind_ok, Aeneas.Std.uncurry]
        rw [show U64.wrapping_add (limb cur 2) (limb r 2) = w2 from rfl, ea8, bind_ok]
        simp only [hset_set, array_index_of_getElem? _ p_idx (hupd_eq _ _), rd5 a8 3#usize (by decide),
          UScalar.ofNatCore_val_eq, ha8_l 3 (by decide), ha5_l 3 (by decide), ha2_l 3 (by decide),
          himut _ _ (hupd_eq _ _), bind_lift, bind_ok, Aeneas.Std.uncurry]
        rw [show U64.wrapping_add (limb cur 3) (limb r 3) = w3 from rfl, ea11, bind_ok]
        simp only [hset_set, array_index_of_getElem? _ p_idx (hupd_eq _ _), rd5 a11 4#usize (by decide),
          UScalar.ofNatCore_val_eq, ha11_l 4 (by decide), ha8_l 4 (by decide), ha5_l 4 (by decide),
          ha2_l 4 (by decide), himut _ _ (hupd_eq _ _), bind_lift, bind_ok, Aeneas.Std.uncurry]
        rw [show U64.wrapping_add (limb cur 4) (limb r 4) = w4 from rfl, ea14, bind_ok]
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]; simp only [hbody, bind_ok]; exact erun
    · convert hpat' using 1; funext p
      rw [Finset.sum_eq_sum_Ico_succ_bot hpclt, ← add_assoc]
      simp only [vals1, vhsQ, vlowQ, hpc1]

private theorem loop2_loop2_refines
    (pat1 pat2 : Array Quintic 12#usize) (pf1 pf2 : ℕ → F)
    (hpat1 : ∀ p < 12, ∃ q, pat1.val[p]? = some q ∧ CanonF q ∧ absF q = pf1 p)
    (hpat2 : ∀ p < 12, ∃ q, pat2.val[p]? = some q ∧ CanonF q ∧ absF q = pf2 p)
    (pat_sel : Array (Array U64 5#usize) 12#usize) (mask : U16) (cnt : ℕ) (hcnt : cnt ≤ 17)
    (vals : ℕ → F) (hps : PatSelOK pat_sel mask cnt vals)
    (d1 d2 : DD9) (n1 n2 : ℕ) (v1 v2 : F)
    (hd1 : DenseVal9 d1 n1 v1) (hd2 : DenseVal9 d2 n2 v2)
    (p_idx : Usize) (hp_le : p_idx.val ≤ 12) (hn1 : n1 + (12 - p_idx.val) ≤ 16) (hn2 : n2 + (12 - p_idx.val) ≤ 16) :
    ∃ d1' d2' n1' n2',
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 pat1 pat2 pat_sel mask d1 d2 p_idx = Result.ok (d1', d2') ∧
      DenseVal9 d1' n1' (v1 + ∑ p ∈ Finset.Ico p_idx.val 12, vals p * pf1 p) ∧
      DenseVal9 d2' n2' (v2 + ∑ p ∈ Finset.Ico p_idx.val 12, vals p * pf2 p) := by
  have hS := usize_size_ge
  have hPcnt := tables_basic_ok.2.2.2.1
  induction hd : 12 - p_idx.val generalizing d1 d2 n1 n2 v1 v2 p_idx with
  | zero =>
    have h12 : p_idx.val = 12 := by omega
    have hstop : ¬ (p_idx < COPY_PATTERNS_24_COUNT) := by rw [hPcnt]; change ¬ (p_idx.val < 12); omega
    refine ⟨d1, d2, n1, n2, ?_,
      by rw [h12, Finset.Ico_self, Finset.sum_empty, add_zero]; exact hd1,
      by rw [h12, Finset.Ico_self, Finset.sum_empty, add_zero]; exact hd2⟩
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]
    simp [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body,
      eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT, hstop]
  | succ rem ih =>
    have hplt : p_idx.val < 12 := by omega
    have hcond : p_idx < COPY_PATTERNS_24_COUNT := by rw [hPcnt]; exact hplt
    have hp32 : (UScalar.cast .U32 p_idx).val = p_idx.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U32 p_idx (by change p_idx.val < 4294967296; omega)
    have hbit : ((U16.wrapping_shr mask (UScalar.cast .U32 p_idx)) &&& 1#u16).val =
        if mask.val.testBit p_idx.val then 1 else 0 := by
      have hshr : (U16.wrapping_shr mask (UScalar.cast .U32 p_idx)).val = mask.val / 2 ^ p_idx.val := by
        change (mask.bv >>> ((UScalar.cast .U32 p_idx).val % 16)).toNat = _
        rw [BitVec.toNat_ushiftRight, hp32, Nat.mod_eq_of_lt (by omega), UScalar.bv_toNat, Nat.shiftRight_eq_div_pow]
      let u : U16 := U16.wrapping_shr mask (UScalar.cast .U32 p_idx)
      let one16 : U16 := 1#u16
      have hand : (u &&& one16).val = u.val &&& one16.val := by
        change (u.bv &&& one16.bv).toNat = u.bv.toNat &&& one16.bv.toNat
        exact BitVec.toNat_and u.bv one16.bv
      change (u &&& one16).val = _
      rw [hand, show u.val = mask.val / 2 ^ p_idx.val from hshr, show one16.val = 1 from rfl,
        Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      cases h : (mask.val / 2 ^ p_idx.val) % 2 with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp
    have hp1 : (Usize.wrapping_add p_idx 1#usize).val = p_idx.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨r, hr, hrr, hmz⟩ := hps p_idx.val hplt
    cases htb : mask.val.testBit p_idx.val
    · have hzero_bit : ((U16.wrapping_shr mask (UScalar.cast .U32 p_idx)) &&& 1#u16) = 0#u16 :=
        UScalar.eq_of_val_eq (by rw [hbit, htb]; rfl)
      have hv0 : vals p_idx.val = 0 := hmz htb
      obtain ⟨d1', d2', n1', n2', erun, hd1', hd2'⟩ :=
        ih d1 d2 n1 n2 v1 v2 hd1 hd2 (Usize.wrapping_add p_idx 1#usize) (by omega) (by omega) (by omega) (by omega)
      refine ⟨d1', d2', n1', n2', ?_, ?_, ?_⟩
      · have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body pat1 pat2 pat_sel mask d1 d2 p_idx =
            Result.ok (ControlFlow.cont (d1, d2, Usize.wrapping_add p_idx 1#usize)) := by
          unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body
          simp only [eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT, hcond, ↓reduceIte,
            bind_lift, hzero_bit, bne_self_eq_false, Bool.false_eq_true, bind_ok, Aeneas.Std.uncurry]
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]; simp only [hbody, bind_ok]; exact erun
      · rw [Finset.sum_eq_sum_Ico_succ_bot hplt, hv0, zero_mul, zero_add]; simpa only [hp1] using hd1'
      · rw [Finset.sum_eq_sum_Ico_succ_bot hplt, hv0, zero_mul, zero_add]; simpa only [hp1] using hd2'
    · have hne0 : ((U16.wrapping_shr mask (UScalar.cast .U32 p_idx)) &&& 1#u16) != 0#u16 := by
        simp only [bne_iff_ne, ne_eq]
        intro heq; have := congrArg UScalar.val heq; rw [hbit, htb] at this; simp at this
      have hbd (k : ℕ) (hk : k < 5) : (limb r k).val ≤ 4611686009837453316 := by
        have := hrr.1 k hk; change (limb r k).val ≤ cnt * 137438953408 at this; omega
      obtain ⟨i4, ei4, ci4, vi4⟩ := red1_refines (limb r 0) (hbd 0 (by decide))
      obtain ⟨i6, ei6, ci6, vi6⟩ := red1_refines (limb r 1) (hbd 1 (by decide))
      obtain ⟨i8, ei8, ci8, vi8⟩ := red1_refines (limb r 2) (hbd 2 (by decide))
      obtain ⟨i10, ei10, ci10, vi10⟩ := red1_refines (limb r 3) (hbd 3 (by decide))
      obtain ⟨i12, ei12, ci12, vi12⟩ := red1_refines (limb r 4) (hbd 4 (by decide))
      have ei4_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 0) = Result.ok i4 := by
        rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 0 (by decide)) (by decide))]; exact ei4
      have ei6_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 1) = Result.ok i6 := by
        rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 1 (by decide)) (by decide))]; exact ei6
      have ei8_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 2) = Result.ok i8 := by
        rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 2 (by decide)) (by decide))]; exact ei8
      have ei10_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 3) = Result.ok i10 := by
        rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 3 (by decide)) (by decide))]; exact ei10
      have ei12_9 : AspisV2Pin8.solmath_fields.quintic.red1 (limb r 4) = Result.ok i12 := by
        rw [V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt _ (lt_of_le_of_lt (hbd 4 (by decide)) (by decide))]; exact ei12
      let rq : Quintic := Array.make 5#usize [i4, i6, i8, i10, i12]
      have crq : CanonF rq := ⟨ci4, ci6, ci8, ci10, ci12⟩
      have vrq : absF rq = vals p_idx.val := by
        change eval5 (absM31 i4) (absM31 i6) (absM31 i8) (absM31 i10) (absM31 i12) = _
        rw [vi4, vi6, vi8, vi10, vi12]; exact hrr.2
      obtain ⟨q1, hq1, cq1, vq1⟩ := hpat1 p_idx.val hplt
      obtain ⟨q2, hq2, cq2, vq2⟩ := hpat2 p_idx.val hplt
      obtain ⟨d1_1, ed1_1, hd1_1⟩ := dense_step_pin9 hd1 (by change (n1 + 1) * 137438953408 < 18446744073709551616; omega) crq cq1
      obtain ⟨d2_1, ed2_1, hd2_1⟩ := dense_step_pin9 hd2 (by change (n2 + 1) * 137438953408 < 18446744073709551616; omega) crq cq2
      obtain ⟨d1', d2', n1', n2', erun, hd1', hd2'⟩ :=
        ih d1_1 d2_1 (n1 + 1) (n2 + 1) _ _ hd1_1 hd2_1 (Usize.wrapping_add p_idx 1#usize)
          (by omega) (by omega) (by omega) (by omega)
      refine ⟨d1', d2', n1', n2', ?_, ?_, ?_⟩
      · have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body pat1 pat2 pat_sel mask d1 d2 p_idx =
            Result.ok (ControlFlow.cont (d1_1, d2_1, Usize.wrapping_add p_idx 1#usize)) := by
          have rd5 (j : Usize) (hj : j.val < 5) : Array.index_usize r j = Result.ok (limb r j.val) := by
            have hlt : j.val < r.val.length := by rw [r.property]; exact hj
            exact array_index_of_getElem? r j (by simp [limb, List.getElem?_eq_getElem hlt])
          unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body
          simp only [eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT,
            hcond, ↓reduceIte, bind_lift, hne0, array_index_of_getElem? pat_sel p_idx hr,
            rd5 0#usize (by decide), rd5 1#usize (by decide), rd5 2#usize (by decide),
            rd5 3#usize (by decide), rd5 4#usize (by decide), UScalar.ofNatCore_val_eq,
            ei4_9, ei6_9, ei8_9, ei10_9, ei12_9,
            array_index_of_getElem? pat1 p_idx hq1, array_index_of_getElem? pat2 p_idx hq2,
            show Array.make 5#usize [i4, i6, i8, i10, i12] = rq from rfl,
            ed1_1, ed2_1, bind_ok, Aeneas.Std.uncurry]
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]; simp only [hbody, bind_ok]; exact erun
      · rw [Finset.sum_eq_sum_Ico_succ_bot hplt, ← add_assoc]; simpa only [vrq, vq1, hp1] using hd1'
      · rw [Finset.sum_eq_sum_Ico_succ_bot hplt, ← add_assoc]; simpa only [vrq, vq2, hp1] using hd2'

/-! ## Section 6: Reassembling each group `g ∈ {0, 1, 2, 3}` against `Payment.atSlot` -/

private def groupSide (g : ℕ) : Edge → Endpoint :=
  if g < 2 then Edge.src else Edge.dst

private def groupSlot (g : ℕ) : ℕ := g % 2

private theorem group_weight_eq (s : Payment.Statement) (x : Fin 10 → F) (g : ℕ) (hg : g < 4) :
    (∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)), Payment.localSelector x (glLoc c) * scratchVal s x 139 c) =
    ∑ i ∈ Finset.univ.filter (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g),
      if Payment.enabledNK s i then Payment.selector x (groupSide g (Payment.edgeNK i)).r else 0 := by
  obtain ⟨_, _, _, _, hgo0, hgo1, hgo2, hgo3, hgo4, _⟩ := tables_basic_ok
  have hgl_part : ∀ i : LinkNK,
      (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ∈ Finset.Ico (glOff g) (glOff (g + 1)) ↔
      (groupSide g (Payment.edgeNK i)).slot = groupSlot g := by
    intro i; have hp := link_props i
    have hps := hp.p_slot; have hps_lt := hp.p_slot_lt
    have hp_lo := hp.p_gl_lo; have hp_hi := hp.p_gl_hi
    have hcs := hp.c_slot; have hcs_lt := hp.c_slot_lt
    have hc_lo := hp.c_gl_lo; have hc_hi := hp.c_gl_hi
    unfold groupSide groupSlot
    interval_cases g <;> simp only [Finset.mem_Ico, hgo0, hgo1, hgo2, hgo3, hgo4]
    · have : (linkAt i).p_slot.val = 0 ∨ (linkAt i).p_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo0, hgo1] at hp_lo hp_hi; simp only [show (0:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h0]; omega
      · simp only [h1, hgo1, hgo2] at hp_lo hp_hi; simp only [show (0:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h1]; omega
    · have : (linkAt i).p_slot.val = 0 ∨ (linkAt i).p_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo0, hgo1] at hp_lo hp_hi; simp only [show (1:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h0]; omega
      · simp only [h1, hgo1, hgo2] at hp_lo hp_hi; simp only [show (1:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h1]; omega
    · have : (linkAt i).c_slot.val = 0 ∨ (linkAt i).c_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo2, hgo3] at hc_lo hc_hi; simp only [show ¬ ((2:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h0]; omega
      · simp only [h1, hgo3, hgo4] at hc_lo hc_hi; simp only [show ¬ ((2:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h1]; omega
    · have : (linkAt i).c_slot.val = 0 ∨ (linkAt i).c_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo2, hgo3] at hc_lo hc_hi; simp only [show ¬ ((3:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h0]; omega
      · simp only [h1, hgo3, hgo4] at hc_lo hc_hi; simp only [show ¬ ((3:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h1]; omega
  -- Swap sums over c and i
  have hswap : (∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)), Payment.localSelector x (glLoc c) * scratchVal s x 139 c) =
      ∑ i : LinkNK, ∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)),
        if Payment.enabledNK s i = true ∧ (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
          Payment.localSelector x (glLoc c) * Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16)
        else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c hc
    have hc_b := Finset.mem_Ico.mp hc
    unfold scratchVal
    by_cases hg2 : g < 2
    · have hc15 : c < 15 := by interval_cases g <;> simp only [hgo0, hgo1, hgo2] at hc_b <;> omega
      simp only [hc15, hg2, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have h169 : i.val < 139 := i.isLt
      simp only [h169, true_and, mul_ite, mul_zero]
    · have hc15 : ¬ (c < 15) := by interval_cases g <;> simp only [hgo2, hgo3, hgo4] at hc_b <;> omega
      have hc29 : c < 29 := by interval_cases g <;> simp only [hgo2, hgo3, hgo4] at hc_b <;> omega
      simp only [hc15, hc29, hg2, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have h169 : i.val < 139 := i.isLt
      simp only [h169, true_and, mul_ite, mul_zero]
  rw [hswap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : LinkNK => ¬ (groupSide g (Payment.edgeNK i)).slot = groupSlot g),
      ∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)),
        if Payment.enabledNK s i = true ∧ (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
          Payment.localSelector x (glLoc c) * Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16)
        else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hnot : (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ∉ Finset.Ico (glOff g) (glOff (g + 1)) :=
      fun hm => (Finset.mem_filter.mp hi).2 ((hgl_part i).mp hm)
    apply Finset.sum_eq_zero; intro c hc
    have hne : (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ≠ c := fun h => hnot (h ▸ hc)
    simp only [hne, and_false, ↓reduceIte]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  have hmem := (hgl_part i).mpr (Finset.mem_filter.mp hi).2
  have hp := link_props i
  rw [Finset.sum_eq_single (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val)]
  · cases he : Payment.enabledNK s i
    · simp
    · simp only [↓reduceIte, true_and]
      unfold groupSide
      by_cases hg2 : g < 2
      · simp only [hg2, ↓reduceIte, hp.p_gl_loc, ← hp.p_row]
        rw [selector_eq_mul x (linkAt i).p_row.val]; ring
      · simp only [hg2, ↓reduceIte, hp.c_gl_loc, ← hp.c_row]
        rw [selector_eq_mul x (linkAt i).c_row.val]; ring
  · intro c _ hne; simp only [Ne.symm hne, and_false, ↓reduceIte]
  · intro h; exact absurd hmem h

private theorem list_sum_filterMap_range (n : ℕ) (f : ℕ → Option (ℕ × ℕ)) (w : ℕ × ℕ → F) :
    (((List.range n).filterMap f).map w).sum =
      ∑ i : Fin n, match f i.val with | some p => w p | none => 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.filterMap_cons, List.filterMap_nil]
    cases f m <;> simp

private theorem group_tag_eq (x : Fin 10 → F) (g : ℕ) (hg : g < 4) :
    (∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)), Payment.localSelector x (glLoc c) *
      ∑ t ∈ Finset.Ico (tagOff c) (tagOff (c + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) =
    ∑ i ∈ Finset.univ.filter (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g),
      Payment.selector x (groupSide g (Payment.edgeNK i)).r * Payment.tagNK i := by
  obtain ⟨_, _, _, _, hgo0, hgo1, hgo2, hgo3, hgo4, _⟩ := tables_basic_ok
  have hinner (c : ℕ) (hc : c < 29) :
      (∑ t ∈ Finset.Ico (tagOff c) (tagOff (c + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) =
      ∑ i : LinkNK, if (if c < 15 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
        Payment.blockSelector x ((if c < 15 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16) *
          ((linkAt i).tag.val : F) else 0 := by
    have htg := List.all_eq_true.mp tags_all_ok c (List.mem_range.mpr hc)
    unfold checkTagGroup at htg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htg
    obtain ⟨⟨⟨ht_le, _⟩, _⟩, hlist⟩ := htg
    let w : ℕ × ℕ → F := fun p => Payment.blockSelector x p.1 * (p.2 : F)
    have hlhs : (∑ t ∈ Finset.Ico (tagOff c) (tagOff (c + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) =
        (((List.range (tagOff (c + 1) - tagOff c)).map (fun d => (tagBlk (tagOff c + d), tagVal (tagOff c + d)))).map w).sum := by
      rw [Finset.sum_Ico_eq_sum_range, List.map_map]
      have hlist_sum (n : ℕ) (f : ℕ → F) : ((List.range n).map f).sum = ∑ d ∈ Finset.range n, f d := by
        induction n with
        | zero => simp
        | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
      rw [hlist_sum]; rfl
    rw [hlhs, hlist]
    split_ifs with hc15
    · rw [list_sum_filterMap_range 139]
      apply Finset.sum_congr rfl; intro i _
      have hl : i.val < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.length := by rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact i.isLt
      simp only [List.getElem?_eq_getElem hl]
      by_cases he : (linkAt i).p_gl.val = c
      · unfold linkAt at he; simp only [linkAt, he, beq_self_eq_true, ↓reduceIte, w]
      · unfold linkAt at he; simp only [linkAt, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, he]
    · rw [list_sum_filterMap_range 139]
      apply Finset.sum_congr rfl; intro i _
      have hl : i.val < AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val.length := by rw [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact i.isLt
      simp only [List.getElem?_eq_getElem hl]
      by_cases he : (linkAt i).c_gl.val = c
      · unfold linkAt at he; simp only [linkAt, he, beq_self_eq_true, ↓reduceIte, w]
      · unfold linkAt at he; simp only [linkAt, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, he]
  have hgl_part : ∀ i : LinkNK,
      (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ∈ Finset.Ico (glOff g) (glOff (g + 1)) ↔
      (groupSide g (Payment.edgeNK i)).slot = groupSlot g := by
    intro i; have hp := link_props i
    have hps := hp.p_slot; have hps_lt := hp.p_slot_lt
    have hp_lo := hp.p_gl_lo; have hp_hi := hp.p_gl_hi
    have hcs := hp.c_slot; have hcs_lt := hp.c_slot_lt
    have hc_lo := hp.c_gl_lo; have hc_hi := hp.c_gl_hi
    unfold groupSide groupSlot
    interval_cases g <;> simp only [Finset.mem_Ico, hgo0, hgo1, hgo2, hgo3, hgo4]
    · have : (linkAt i).p_slot.val = 0 ∨ (linkAt i).p_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo0, hgo1] at hp_lo hp_hi; simp only [show (0:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h0]; omega
      · simp only [h1, hgo1, hgo2] at hp_lo hp_hi; simp only [show (0:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h1]; omega
    · have : (linkAt i).p_slot.val = 0 ∨ (linkAt i).p_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo0, hgo1] at hp_lo hp_hi; simp only [show (1:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h0]; omega
      · simp only [h1, hgo1, hgo2] at hp_lo hp_hi; simp only [show (1:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h1]; omega
    · have : (linkAt i).c_slot.val = 0 ∨ (linkAt i).c_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo2, hgo3] at hc_lo hc_hi; simp only [show ¬ ((2:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h0]; omega
      · simp only [h1, hgo3, hgo4] at hc_lo hc_hi; simp only [show ¬ ((2:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h1]; omega
    · have : (linkAt i).c_slot.val = 0 ∨ (linkAt i).c_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgo2, hgo3] at hc_lo hc_hi; simp only [show ¬ ((3:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h0]; omega
      · simp only [h1, hgo3, hgo4] at hc_lo hc_hi; simp only [show ¬ ((3:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h1]; omega
  have hswap : (∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)), Payment.localSelector x (glLoc c) *
      ∑ t ∈ Finset.Ico (tagOff c) (tagOff (c + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) =
      ∑ i : LinkNK, ∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)),
        if (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
          Payment.localSelector x (glLoc c) *
            Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16) *
            ((linkAt i).tag.val : F) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c hc
    have hc_b := Finset.mem_Ico.mp hc
    have hc29 : c < 29 := by interval_cases g <;> simp only [hgo0, hgo1, hgo2, hgo3, hgo4] at hc_b <;> omega
    rw [hinner c hc29, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    by_cases hg2 : g < 2
    · have hc15 : c < 15 := by interval_cases g <;> simp only [hgo0, hgo1, hgo2] at hc_b <;> omega
      simp only [hc15, hg2, ↓reduceIte, mul_ite, mul_zero, mul_assoc]
    · have hc15 : ¬ (c < 15) := by interval_cases g <;> simp only [hgo2, hgo3, hgo4] at hc_b <;> omega
      simp only [hc15, hg2, ↓reduceIte, mul_ite, mul_zero, mul_assoc]
  rw [hswap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : LinkNK => ¬ (groupSide g (Payment.edgeNK i)).slot = groupSlot g),
      ∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)),
        if (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
          Payment.localSelector x (glLoc c) *
            Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16) *
            ((linkAt i).tag.val : F) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hnot : (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ∉ Finset.Ico (glOff g) (glOff (g + 1)) :=
      fun hm => (Finset.mem_filter.mp hi).2 ((hgl_part i).mp hm)
    apply Finset.sum_eq_zero; intro c hc
    have hne : (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ≠ c := fun h => hnot (h ▸ hc)
    simp only [hne, ↓reduceIte]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  have hmem := (hgl_part i).mpr (Finset.mem_filter.mp hi).2
  have hp := link_props i
  have htag_eq : ((linkAt i).tag.val : F) = Payment.tagNK i := by
    unfold Payment.tagNK; rw [hp.tag, map_natCast]
  rw [Finset.sum_eq_single (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val)]
  · simp only [↓reduceIte, htag_eq]
    unfold groupSide
    by_cases hg2 : g < 2
    · simp only [hg2, ↓reduceIte, hp.p_gl_loc, ← hp.p_row]
      rw [selector_eq_mul x (linkAt i).p_row.val]; ring
    · simp only [hg2, ↓reduceIte, hp.c_gl_loc, ← hp.c_row]
      rw [selector_eq_mul x (linkAt i).c_row.val]; ring
  · intro c _ hne; simp only [Ne.symm hne, ↓reduceIte]
  · intro h; exact absurd hmem h

private theorem group_pat_eq (s : Payment.Statement) (x : Fin 10 → F) (zf : ℕ → F) (lam : F)
    (g : ℕ) (hg : g < 4) :
    (∑ p ∈ Finset.Ico 0 12,
      (∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        if gplPat pc = p then scratchVal s x 139 (29 + pc) * Payment.localSelector x (gplLoc pc) else 0) *
      patEval zf lam p) =
    ∑ i ∈ Finset.univ.filter (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g),
      Payment.selector x (groupSide g (Payment.edgeNK i)).r *
        patEval zf lam (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hgpo0, hgpo1, hgpo2, hgpo3, hgpo4, _, hgpl_all, _⟩ := tables_basic_ok
  -- Collapse sum over p ∈ [0, 13)
  have hcol : (∑ p ∈ Finset.Ico 0 12,
      (∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        if gplPat pc = p then scratchVal s x 139 (29 + pc) * Payment.localSelector x (gplLoc pc) else 0) *
      patEval zf lam p) =
      ∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        scratchVal s x 139 (29 + pc) * Payment.localSelector x (gplLoc pc) * patEval zf lam (gplPat pc) := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro pc hpc
    have hpc45 : pc < 45 := by have := (Finset.mem_Ico.mp hpc).2; interval_cases g <;> simp only [hgpo0, hgpo1, hgpo2, hgpo3, hgpo4] at this <;> omega
    have hp12 : gplPat pc < 12 := by
      have h := List.all_eq_true.mp hgpl_all pc (List.mem_range.mpr hpc45)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    rw [Finset.sum_eq_single (gplPat pc)]
    · simp
    · intro p _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hp12⟩) h
  rw [hcol]
  have hgpl_part : ∀ i : LinkNK,
      (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val) ∈ Finset.Ico (gplOff g) (gplOff (g + 1)) ↔
      (groupSide g (Payment.edgeNK i)).slot = groupSlot g := by
    intro i; have hp := link_props i
    have hps := hp.p_slot; have hps_lt := hp.p_slot_lt
    have hp_lo := hp.p_gpl_lo; have hp_hi := hp.p_gpl_hi
    have hcs := hp.c_slot; have hcs_lt := hp.c_slot_lt
    have hc_lo := hp.c_gpl_lo; have hc_hi := hp.c_gpl_hi
    unfold groupSide groupSlot
    interval_cases g <;> simp only [Finset.mem_Ico, hgpo0, hgpo1, hgpo2, hgpo3, hgpo4]
    · have : (linkAt i).p_slot.val = 0 ∨ (linkAt i).p_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgpo0, hgpo1] at hp_lo hp_hi; simp only [show (0:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h0]; omega
      · simp only [h1, hgpo1, hgpo2] at hp_lo hp_hi; simp only [show (0:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h1]; omega
    · have : (linkAt i).p_slot.val = 0 ∨ (linkAt i).p_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgpo0, hgpo1] at hp_lo hp_hi; simp only [show (1:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h0]; omega
      · simp only [h1, hgpo1, hgpo2] at hp_lo hp_hi; simp only [show (1:ℕ) < 2 by decide, ↓reduceIte]; rw [← hps, h1]; omega
    · have : (linkAt i).c_slot.val = 0 ∨ (linkAt i).c_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgpo2, hgpo3] at hc_lo hc_hi; simp only [show ¬ ((2:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h0]; omega
      · simp only [h1, hgpo3, hgpo4] at hc_lo hc_hi; simp only [show ¬ ((2:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h1]; omega
    · have : (linkAt i).c_slot.val = 0 ∨ (linkAt i).c_slot.val = 1 := by omega
      rcases this with h0 | h1
      · simp only [h0, hgpo2, hgpo3] at hc_lo hc_hi; simp only [show ¬ ((3:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h0]; omega
      · simp only [h1, hgpo3, hgpo4] at hc_lo hc_hi; simp only [show ¬ ((3:ℕ) < 2) by decide, ↓reduceIte]; rw [← hcs, h1]; omega
  have hswap : (∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
      scratchVal s x 139 (29 + pc) * Payment.localSelector x (gplLoc pc) * patEval zf lam (gplPat pc)) =
      ∑ i : LinkNK, ∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        if (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val) = pc then
          Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16) *
            Payment.localSelector x (gplLoc pc) * patEval zf lam (gplPat pc) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro pc hpc
    have hpc_b := Finset.mem_Ico.mp hpc
    unfold scratchVal
    have h15 : ¬ (29 + pc < 15) := by omega
    have h29 : ¬ (29 + pc < 29) := by omega
    by_cases hg2 : g < 2
    · have h54 : 29 + pc < 54 := by interval_cases g <;> simp only [hgpo0, hgpo1, hgpo2] at hpc_b <;> omega
      simp only [h15, h29, h54, hg2, ↓reduceIte, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      have h169 : i.val < 139 := i.isLt
      have heq : (29 + (linkAt i).p_gpl.val = 29 + pc) ↔ ((linkAt i).p_gpl.val = pc) := by omega
      simp only [h169, true_and, heq, ite_mul, zero_mul]
    · have h54 : ¬ (29 + pc < 54) := by interval_cases g <;> simp only [hgpo2, hgpo3, hgpo4] at hpc_b <;> omega
      simp only [h15, h29, h54, hg2, ↓reduceIte, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      have h169 : i.val < 139 := i.isLt
      have heq : (29 + (linkAt i).c_gpl.val = 29 + pc) ↔ ((linkAt i).c_gpl.val = pc) := by omega
      simp only [h169, true_and, heq, ite_mul, zero_mul]
  rw [hswap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : LinkNK => ¬ (groupSide g (Payment.edgeNK i)).slot = groupSlot g),
      ∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        if (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val) = pc then
          Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16) *
            Payment.localSelector x (gplLoc pc) * patEval zf lam (gplPat pc) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hnot : (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val) ∉ Finset.Ico (gplOff g) (gplOff (g + 1)) :=
      fun hm => (Finset.mem_filter.mp hi).2 ((hgpl_part i).mp hm)
    apply Finset.sum_eq_zero; intro pc hpc
    have hne : (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val) ≠ pc := fun h => hnot (h ▸ hpc)
    simp only [hne, ↓reduceIte]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  have hmem := (hgpl_part i).mpr (Finset.mem_filter.mp hi).2
  have hp := link_props i
  rw [Finset.sum_eq_single (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val)]
  · simp only [↓reduceIte]
    unfold groupSide
    by_cases hg2 : g < 2
    · simp only [hg2, ↓reduceIte, hp.p_gpl_loc, hp.p_gpl_pat, ← hp.p_row]
      rw [selector_eq_mul x (linkAt i).p_row.val]
    · simp only [hg2, ↓reduceIte, hp.c_gpl_loc, hp.c_gpl_pat, ← hp.c_row]
      rw [selector_eq_mul x (linkAt i).c_row.val]
  · intro pc _ hne; simp only [Ne.symm hne, ↓reduceIte]
  · intro h; exact absurd hmem h

private def GroupAccOK (s : Payment.Statement) (x : Fin 10 → F) (zf : ℕ → F)
    (lam1 lam2 : F) (weights values1 values2 : Array Quintic 4#usize) (n : ℕ) : Prop :=
  ∀ g < n,
    let keys := Finset.univ.filter (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g)
    (∃ q, weights.val[g]? = some q ∧ CanonF q ∧
      absF q = ∑ i ∈ keys, if Payment.enabledNK s i then Payment.selector x (groupSide g (Payment.edgeNK i)).r else 0) ∧
    (∃ q, values1.val[g]? = some q ∧ CanonF q ∧
      absF q = ∑ i ∈ keys, Payment.selector x (groupSide g (Payment.edgeNK i)).r *
        (Payment.tagNK i + patEval zf lam1 (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val))) ∧
    (∃ q, values2.val[g]? = some q ∧ CanonF q ∧
      absF q = ∑ i ∈ keys, Payment.selector x (groupSide g (Payment.edgeNK i)).r *
        (Payment.tagNK i + patEval zf lam2 (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val)))

private theorem group_pattern_eq (x : Fin 10 → F) (a : Payment.Opening) (zf : ℕ → F)
    (hz : ∀ (k : ℕ) (hk : k < 24), zf k = a 0 (baseCol ⟨k, by omega⟩))
    (lam : F) (g : ℕ) (hg : g < 4) :
    let keys := Finset.univ.filter (fun i : LinkNK => (groupSide g (Payment.edgeNK i)).slot = groupSlot g)
    (∑ i ∈ keys, Payment.selector x (groupSide g (Payment.edgeNK i)).r *
      (Payment.patternNK (fun c _ => a 0 (baseCol c)) i (groupSide g (Payment.edgeNK i))).eval lam) =
    (∑ i ∈ keys, Payment.selector x (groupSide g (Payment.edgeNK i)).r *
      (Payment.tagNK i + patEval zf lam (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val))) := by
  intro keys
  apply Finset.sum_congr rfl; intro i _
  have hp := link_props i
  congr 1
  by_cases hg2 : g < 2
  · simp only [groupSide, hg2, ↓reduceIte]
    exact pattern_eval_eq a zf hz i (Payment.edgeNK i).src (linkAt i).p_pat.val
      hp.p_pat_spec hp.p_end_le lam
  · simp only [groupSide, hg2, ↓reduceIte]
    exact pattern_eval_eq a zf hz i (Payment.edgeNK i).dst (linkAt i).c_pat.val
      hp.c_pat_spec hp.c_end_le lam

private theorem loop2_refines (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x)
    (sc : alloc.vec.Vec Quintic) (s : Payment.Statement) (hsc : ScratchOK sc s x 74)
    (zf : ℕ → F)
    (lam1 lam2 : F) (pat1 pat2 : Array Quintic 12#usize)
    (hpat1 : ∀ p < 12, ∃ q, pat1.val[p]? = some q ∧ CanonF q ∧ absF q = patEval zf lam1 p)
    (hpat2 : ∀ p < 12, ∃ q, pat2.val[p]? = some q ∧ CanonF q ∧ absF q = patEval zf lam2 p)
    (weights values1 values2 : Array Quintic 4#usize) (g : Usize) (hg : g.val ≤ 4)
    (hacc : GroupAccOK s x zf lam1 lam2 weights values1 values2 g.val) :
    ∃ w' v1' v2',
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2 sel sc pat1 pat2 weights values1 values2 g =
        Result.ok (sel, w', v1', v2') ∧
      GroupAccOK s x zf lam1 lam2 w' v1' v2' 4 := by
  have hS := usize_size_ge
  obtain ⟨_, _, _, _, hgo0, hgo1, hgo2, hgo3, hgo4, hgpo0, hgpo1, hgpo2, hgpo3, hgpo4, _⟩ := tables_basic_ok
  induction hd : 4 - g.val generalizing weights values1 values2 g with
  | zero =>
    have h4 : g.val = 4 := by omega
    have hstop : ¬ (g < 4#usize) := by change ¬ (g.val < 4); omega
    refine ⟨weights, values1, values2, ?_, by rw [h4] at hacc; exact hacc⟩
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2; rw [loop]
    simp [AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2.body, hstop]
  | succ rem ih =>
    have hglt : g.val < 4 := by omega
    have hcond : g < 4#usize := hglt
    have hg1 : (Usize.wrapping_add g 1#usize).val = g.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨wt0, ewt0, hwt0⟩ := dense_init_pin9
    have hglo_len0 : g.val < GL_OFFSETS.val.length := by
      rw [GL_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    have hglo_len1 : g.val + 1 < GL_OFFSETS.val.length := by
      rw [GL_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    let c0 := GL_OFFSETS.val[g.val]
    let c1 := GL_OFFSETS.val[g.val + 1]
    have hc0_v : c0.val = glOff g.val := by unfold glOff; rw [List.getElem?_eq_getElem hglo_len0]; rfl
    have hc1_v : c1.val = glOff (g.val + 1) := by unfold glOff; rw [List.getElem?_eq_getElem hglo_len1]; rfl
    have er_c0 : Array.index_usize GL_OFFSETS g = Result.ok c0 :=
      array_index_of_getElem? GL_OFFSETS g (List.getElem?_eq_getElem hglo_len0)
    have er_c1 : Array.index_usize GL_OFFSETS (Usize.wrapping_add g 1#usize) = Result.ok c1 :=
      array_index_of_getElem? GL_OFFSETS _ (by rw [hg1]; exact List.getElem?_eq_getElem hglo_len1)
    have hc_le : c0.val ≤ c1.val ∧ c1.val ≤ 29 := by
      rw [hc0_v, hc1_v]; have : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 ∨ g.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, hgo0, hgo1, hgo2, hgo3, hgo4]
    obtain ⟨wt1, tag1, eloop0, hwt1, htag1⟩ := loop2_loop0_refines sel x hsel sc s hsc c0 c1
      hc_le.1 hc_le.2 wt0 wt0 0 0 0 0 hwt0 hwt0 (by omega) (by omega)
    obtain ⟨wq, ewq, cwq, vwq⟩ := dense_done_pin9 hwt1
    obtain ⟨weights1, eweights1, gw_eq, gw_ne⟩ := array_update_ok weights g wq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨tagAcc, etagAcc, ctagAcc, vtagAcc⟩ := dense_done_pin9 htag1
    have hgplo_len0 : g.val < GPL_OFFSETS.val.length := by
      rw [GPL_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    have hgplo_len1 : g.val + 1 < GPL_OFFSETS.val.length := by
      rw [GPL_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    let pc0 := GPL_OFFSETS.val[g.val]
    let pc1 := GPL_OFFSETS.val[g.val + 1]
    have hpc0_v : pc0.val = gplOff g.val := by unfold gplOff; rw [List.getElem?_eq_getElem hgplo_len0]; rfl
    have hpc1_v : pc1.val = gplOff (g.val + 1) := by unfold gplOff; rw [List.getElem?_eq_getElem hgplo_len1]; rfl
    have er_pc0 : Array.index_usize GPL_OFFSETS g = Result.ok pc0 :=
      array_index_of_getElem? GPL_OFFSETS g (List.getElem?_eq_getElem hgplo_len0)
    have er_pc1 : Array.index_usize GPL_OFFSETS (Usize.wrapping_add g 1#usize) = Result.ok pc1 :=
      array_index_of_getElem? GPL_OFFSETS _ (by rw [hg1]; exact List.getElem?_eq_getElem hgplo_len1)
    have hpc_le : pc0.val ≤ pc1.val ∧ pc1.val ≤ 45 ∧ pc1.val - pc0.val ≤ 17 := by
      rw [hpc0_v, hpc1_v]; have : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 ∨ g.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, hgpo0, hgpo1, hgpo2, hgpo3, hgpo4]
    let initPS : Array (Array U64 5#usize) 12#usize := Array.repeat 12#usize (Array.repeat 5#usize 0#u64)
    have hinitPS : PatSelOK initPS 0#u16 (pc0.val - pc0.val) (fun _ => 0) := by
      rw [Nat.sub_self]
      intro p hp
      refine ⟨Array.repeat 5#usize 0#u64, ?_, by simpa only [Nat.zero_mul] using raw_sum_zero, fun _ => rfl⟩
      simp only [initPS, Array.repeat_val, List.getElem?_replicate, UScalar.ofNatCore_val_eq, hp, ↓reduceIte]
    obtain ⟨pat_sel1, pat_mask1, eloop1, hps1⟩ := loop2_loop1_refines sel x hsel sc s hsc
      pc0 pc0 pc1 le_rfl hpc_le.1 hpc_le.2.1 hpc_le.2.2 initPS 0#u16 (fun _ => 0) hinitPS
    obtain ⟨d1, d2, _, _, eloop2, hd1, hd2⟩ := loop2_loop2_refines pat1 pat2 (patEval zf lam1) (patEval zf lam2)
      hpat1 hpat2 pat_sel1 pat_mask1 (pc1.val - pc0.val) hpc_le.2.2 _ hps1 wt0 wt0 0 0 0 0 hwt0 hwt0
      0#usize (by decide) (by decide) (by decide)
    obtain ⟨q1, eq1, cq1, vq1⟩ := dense_done_pin9 hd1
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_add tagAcc q1 ctagAcc cq1
    have eq2_9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add tagAcc q1 = Result.ok q2 :=
      (V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon tagAcc q1 (toPin9CanonF ctagAcc) (toPin9CanonF cq1)).1.trans eq2
    obtain ⟨values1_1, evalues1_1, gv1_eq, gv1_ne⟩ := array_update_ok values1 g q2 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨q3, eq3, cq3, vq3⟩ := dense_done_pin9 hd2
    obtain ⟨q4, eq4, cq4, vq4⟩ := f_add tagAcc q3 ctagAcc cq3
    have eq4_9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add tagAcc q3 = Result.ok q4 :=
      (V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon tagAcc q3 (toPin9CanonF ctagAcc) (toPin9CanonF cq3)).1.trans eq4
    obtain ⟨values2_1, evalues2_1, gv2_eq, gv2_ne⟩ := array_update_ok values2 g q4 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hval_eq (lam : F) :
        (∑ c ∈ Finset.Ico (glOff g.val) (glOff (g.val + 1)), Payment.localSelector x (glLoc c) *
          ∑ t ∈ Finset.Ico (tagOff c) (tagOff (c + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) +
        (∑ p ∈ Finset.Ico 0 12,
          (∑ pc ∈ Finset.Ico (gplOff g.val) (gplOff (g.val + 1)),
            if gplPat pc = p then scratchVal s x 139 (29 + pc) * Payment.localSelector x (gplLoc pc) else 0) *
          patEval zf lam p) =
        ∑ i ∈ Finset.univ.filter (fun i : LinkNK => (groupSide g.val (Payment.edgeNK i)).slot = groupSlot g.val),
          Payment.selector x (groupSide g.val (Payment.edgeNK i)).r *
            (Payment.tagNK i + patEval zf lam (if g.val < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val)) := by
      rw [group_tag_eq x g.val hglt, group_pat_eq s x zf lam g.val hglt, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      ring
    have hacc1 : GroupAccOK s x zf lam1 lam2 weights1 values1_1 values2_1 (Usize.wrapping_add g 1#usize).val := by
      rw [hg1]; intro j hj
      by_cases hje : j = g.val
      · subst hje
        refine ⟨⟨wq, gw_eq, cwq, ?_⟩, ⟨q2, gv1_eq, cq2, ?_⟩, ⟨q4, gv2_eq, cq4, ?_⟩⟩
        · rw [vwq, zero_add, hc0_v, hc1_v]; exact group_weight_eq s x g.val hglt
        · rw [vq2, vtagAcc, vq1, zero_add, zero_add, hc0_v, hc1_v, hpc0_v, hpc1_v]
          simp only [UScalar.ofNatCore_val_eq, zero_add]; exact hval_eq lam1
        · rw [vq4, vtagAcc, vq3, zero_add, zero_add, hc0_v, hc1_v, hpc0_v, hpc1_v]
          simp only [UScalar.ofNatCore_val_eq, zero_add]; exact hval_eq lam2
      · rw [gw_ne j hje, gv1_ne j hje, gv2_ne j hje]; exact hacc j (by omega)
    obtain ⟨w', v1', v2', erun, hacc'⟩ := ih weights1 values1_1 values2_1 (Usize.wrapping_add g 1#usize)
      (by omega) hacc1 (by omega)
    refine ⟨w', v1', v2', ?_, hacc'⟩
    have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2.body sc pat1 pat2 sel weights values1 values2 g =
        Result.ok (ControlFlow.cont (sel, weights1, values1_1, values2_1, Usize.wrapping_add g 1#usize)) := by
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2.body
      simp only [eq_aspis_statement_pool_v1_f5w24_copy_GL_OFFSETS,
        eq_aspis_statement_pool_v1_f5w24_copy_GPL_OFFSETS]
      simp only [hcond, ↓reduceIte, ewt0, er_c0, bind_lift, er_c1, eloop0, ewq, eweights1,
        etagAcc, er_pc0, er_pc1,
        show Array.repeat 12#usize (Array.repeat 5#usize 0#u64) = initPS from rfl,
        eloop1, eloop2, eq1, eq2_9, evalues1_1, eq3, eq4_9, evalues2_1,
        bind_ok, Aeneas.Std.uncurry]
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2; rw [loop]; simp only [hbody, bind_ok]; exact erun

/-! ## Section 7: Top-level `evaluate_pair_with_selectors_24` forward refinement (V2-PIN-5) -/

theorem evaluate_pair_with_selectors_24_nk_refines
    (openings : Array Quintic 24#usize) (h1_z h2_z : Quintic)
    (sel : Selectors24) (lam1 chi1 lam2 chi2 : Quintic)
    (append_index : U64) (variant : Variant24)
    (s : Payment.Statement) (x : Fin 10 → F) (a : Payment.Opening)
    (z : Challenges F)
    (hopen : ∀ (k : ℕ) (hk : k < 24), ∃ q, openings.val[k]? = some q ∧ CanonF q ∧ absF q = a 0 (baseCol ⟨k, by omega⟩))
    (ch1 : CanonF h1_z) (vh1 : absF h1_z = a 0 27)
    (ch2 : CanonF h2_z) (vh2 : absF h2_z = a 0 28)
    (hsel : SelectorsOK sel x)
    (clam1 : CanonF lam1) (vlam1 : absF lam1 = z.1.1)
    (cchi1 : CanonF chi1) (vchi1 : absF chi1 = z.1.2)
    (clam2 : CanonF lam2) (vlam2 : absF lam2 = z.2.1)
    (cchi2 : CanonF chi2) (vchi2 : absF chi2 = z.2.2)
    (hidx : append_index.val = s.appendIndex)
    (hvar : VariantMatches variant s)
    (copy : CopyPairTerminal24)
    (hrun : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24 openings h1_z h2_z sel lam1 chi1 lam2 chi2 append_index variant = Result.ok copy) :
    CanonF copy.active ∧ absF copy.active = NKCopy.activeAtNK x ∧
    CanonF copy.residual1 ∧ absF copy.residual1 = NKCopy.helperAtNK s x a z.1 (a 0 27) ∧
    CanonF copy.residual2 ∧ absF copy.residual2 = NKCopy.helperAtNK s x a z.2 (a 0 28) := by
  have hNscr := tables_basic_ok.2.1
  let zf : ℕ → F := fun k => if hk : k < 24 then a 0 (baseCol ⟨k, by omega⟩) else 0
  have hzf : ∀ (k : ℕ) (hk : k < 24), zf k = a 0 (baseCol ⟨k, by omega⟩) := fun k hk => by simp [zf, hk]
  have hopen' : ∀ k < 24, ∃ q, openings.val[k]? = some q ∧ CanonF q ∧ absF q = zf k := fun k hk => by
    obtain ⟨q, hq, cq, vq⟩ := hopen k hk; exact ⟨q, hq, cq, by rw [vq, hzf k hk]⟩
  obtain ⟨sr0, esr0, hsr0_rep, hsr0_len⟩ := from_elem_ok
    (core.clone.CloneArray 5#usize core.clone.CloneU64) (Array.repeat 5#usize 0#u64) N_SCRATCH
    (clone_array5_u64_ok _)
  have hsr0_ok : ScratchRawOK sr0 s x (0#usize).val := by
    rw [hNscr] at hsr0_rep hsr0_len
    refine ⟨hsr0_len, fun k hk => ?_⟩
    refine ⟨Array.repeat 5#usize 0#u64, ?_, ?_⟩
    · rw [hsr0_rep, List.getElem?_replicate]; simp only [UScalar.ofNatCore_val_eq, hk, ↓reduceIte]
    · have hz0 : scratchVal s x 0 k = 0 := by unfold scratchVal; split_ifs <;> simp
      simpa only [UScalar.ofNatCore_val_eq, Nat.zero_mul, hz0] using raw_sum_zero
  obtain ⟨sr1, esr1, hsr1⟩ := loop0_refines sel x hsel append_index variant s hidx hvar sr0 0#usize (by decide) hsr0_ok
  obtain ⟨sc0, esc0, hsc0_rep, hsc0_len⟩ := from_elem_ok
    Quintic.Insts.CoreCloneClone Quintic.ZERO N_SCRATCH rfl
  have hsc0_ok : ScratchOK sc0 s x (0#usize).val := by
    rw [hNscr] at hsc0_len
    exact ⟨hsc0_len, fun k hk => by simp only [UScalar.ofNatCore_val_eq] at hk; omega⟩
  obtain ⟨sc1, esc1, hsc1⟩ := loop1_refines sr1 s x hsr1 sc0 0#usize (by decide) hsc0_ok
  obtain ⟨pat1, epat1, hpat1⟩ := pattern_values_windowed_24_refines openings zf hopen' lam1 clam1
  obtain ⟨pat2, epat2, hpat2⟩ := pattern_values_windowed_24_refines openings zf hopen' lam2 clam2
  obtain ⟨w1, v1, v2, eloop2, hacc⟩ := loop2_refines sel x hsel sc1 s hsc1 zf
    (absF lam1) (absF lam2) pat1 pat2 hpat1 hpat2
    (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO)
    0#usize (by decide) (fun g hg => by simp only [UScalar.ofNatCore_val_eq] at hg; omega)
  obtain ⟨⟨pw0, hpw0, cpw0, vpw0⟩, ⟨pv1_0, hpv1_0, cpv1_0, vpv1_0⟩, ⟨pv2_0, hpv2_0, cpv2_0, vpv2_0⟩⟩ := hacc 0 (by decide)
  obtain ⟨⟨pw1, hpw1, cpw1, vpw1⟩, ⟨pv1_1, hpv1_1, cpv1_1, vpv1_1⟩, ⟨pv2_1, hpv2_1, cpv2_1, vpv2_1⟩⟩ := hacc 1 (by decide)
  obtain ⟨⟨cw0, hcw0, ccw0, vcw0⟩, ⟨cv1_0, hcv1_0, ccv1_0, vcv1_0⟩, ⟨cv2_0, hcv2_0, ccv2_0, vcv2_0⟩⟩ := hacc 2 (by decide)
  obtain ⟨⟨cw1, hcw1, ccw1, vcw1⟩, ⟨cv1_1, hcv1_1, ccv1_1, vcv1_1⟩, ⟨cv2_1, hcv2_1, ccv2_1, vcv2_1⟩⟩ := hacc 3 (by decide)
  obtain ⟨act, eact, cact, vact⟩ := selectors_active_nk_refines hsel
  obtain ⟨q8, eq8, cq8, vq8⟩ := copy_residual_24_refines pv1_0 pv1_1 pw0 pw1 cv1_0 cv1_1 cw0 cw1 h1_z chi1
    cpv1_0 cpv1_1 cpw0 cpw1 ccv1_0 ccv1_1 ccw0 ccw1 ch1 cchi1
  obtain ⟨res1, eres1, cres1, vres1⟩ := f_mul act q8 cact cq8
  obtain ⟨q13, eq13, cq13, vq13⟩ := copy_residual_24_refines pv2_0 pv2_1 pw0 pw1 cv2_0 cv2_1 cw0 cw1 h2_z chi2
    cpv2_0 cpv2_1 cpw0 cpw1 ccv2_0 ccv2_1 ccw0 ccw1 ch2 cchi2
  obtain ⟨res2, eres2, cres2, vres2⟩ := f_mul act q13 cact cq13
  have hopen_canon : V2.NKRefine.FoldpinWeights.CanonArrF openings :=
    canonArrF_of_getElem openings fun i hi q hq => by
      obtain ⟨q', hq', cq', _⟩ := hopen i hi; rw [hq] at hq'; cases hq'; exact cq'
  have epat1_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 openings lam1 = Result.ok pat1 :=
    (V2.NKRefine.FoldpinStatement.pattern_values_windowed_24_eq_canon openings lam1 hopen_canon (toPin9CanonF clam1)).1.trans epat1
  have epat2_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 openings lam2 = Result.ok pat2 :=
    (V2.NKRefine.FoldpinStatement.pattern_values_windowed_24_eq_canon openings lam2 hopen_canon (toPin9CanonF clam2)).1.trans epat2
  have carr2 {a b : Quintic} (ca : CanonF a) (cb : CanonF b) :
      V2.NKRefine.FoldpinWeights.CanonArrF (Array.make 2#usize [a, b]) := by
    unfold V2.NKRefine.FoldpinWeights.CanonArrF
    apply V2.NKRefine.FoldpinWeights.array_make_allP
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact toPin9CanonF ca
    · exact toPin9CanonF cb
  have eq8_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24
      (Array.make 2#usize [pv1_0, pv1_1]) (Array.make 2#usize [pw0, pw1])
      (Array.make 2#usize [cv1_0, cv1_1]) (Array.make 2#usize [cw0, cw1]) h1_z chi1 = Result.ok q8 :=
    (V2.NKRefine.FoldpinStatement.copy_residual_24_eq_canon _ _ _ _ h1_z chi1
      (carr2 cpv1_0 cpv1_1) (carr2 cpw0 cpw1) (carr2 ccv1_0 ccv1_1) (carr2 ccw0 ccw1) (toPin9CanonF ch1) (toPin9CanonF cchi1)).1.trans eq8
  have eres1_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul act q8 = Result.ok res1 :=
    (V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon act q8 (toPin9CanonF cact) (toPin9CanonF cq8)).1.trans eres1
  have eq13_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24
      (Array.make 2#usize [pv2_0, pv2_1]) (Array.make 2#usize [pw0, pw1])
      (Array.make 2#usize [cv2_0, cv2_1]) (Array.make 2#usize [cw0, cw1]) h2_z chi2 = Result.ok q13 :=
    (V2.NKRefine.FoldpinStatement.copy_residual_24_eq_canon _ _ _ _ h2_z chi2
      (carr2 cpv2_0 cpv2_1) (carr2 cpw0 cpw1) (carr2 ccv2_0 ccv2_1) (carr2 ccw0 ccw1) (toPin9CanonF ch2) (toPin9CanonF cchi2)).1.trans eq13
  have eres2_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul act q13 = Result.ok res2 :=
    (V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon act q13 (toPin9CanonF cact) (toPin9CanonF cq13)).1.trans eres2
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24 at hrun
  simp only [eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH,
    eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone] at hrun
  simp only [esr0, esr1, esc0, esc1, bind_ok, Aeneas.Std.uncurry] at hrun
  obtain ⟨u, _, hrest⟩ := bind_result hrun
  simp only [epat1_pin9, epat2_pin9, eloop2, eact,
    array_index_of_getElem? v1 0#usize hpv1_0, array_index_of_getElem? v1 1#usize hpv1_1,
    array_index_of_getElem? w1 0#usize hpw0, array_index_of_getElem? w1 1#usize hpw1,
    array_index_of_getElem? v1 2#usize hcv1_0, array_index_of_getElem? v1 3#usize hcv1_1,
    array_index_of_getElem? w1 2#usize hcw0, array_index_of_getElem? w1 3#usize hcw1,
    eq8_pin9, eres1_pin9,
    array_index_of_getElem? v2 0#usize hpv2_0, array_index_of_getElem? v2 1#usize hpv2_1,
    array_index_of_getElem? v2 2#usize hcv2_0, array_index_of_getElem? v2 3#usize hcv2_1,
    eq13_pin9, eres2_pin9, bind_ok, Aeneas.Std.uncurry] at hrest
  rw [Result.ok.injEq] at hrest
  subst hrest
  have hg0_1 := group_pattern_eq x a zf hzf (absF lam1) 0 (by decide)
  have hg1_1 := group_pattern_eq x a zf hzf (absF lam1) 1 (by decide)
  have hg2_1 := group_pattern_eq x a zf hzf (absF lam1) 2 (by decide)
  have hg3_1 := group_pattern_eq x a zf hzf (absF lam1) 3 (by decide)
  have hg0_2 := group_pattern_eq x a zf hzf (absF lam2) 0 (by decide)
  have hg1_2 := group_pattern_eq x a zf hzf (absF lam2) 1 (by decide)
  have hg2_2 := group_pattern_eq x a zf hzf (absF lam2) 2 (by decide)
  have hg3_2 := group_pattern_eq x a zf hzf (absF lam2) 3 (by decide)
  refine ⟨cact, vact, cres1, ?_, cres2, ?_⟩
  · rw [vres1, vact, vq8, vchi1, vh1, vpv1_0, vpv1_1, vpw0, vpw1, vcv1_0, vcv1_1, vcw0, vcw1]
    rw [← hg0_1, ← hg1_1, ← hg2_1, ← hg3_1, vlam1]
    unfold NKCopy.helperAtNK NKCopy.atSlotNK groupSide groupSlot; simp
  · rw [vres2, vact, vq13, vchi2, vh2, vpv2_0, vpv2_1, vpw0, vpw1, vcv2_0, vcv2_1, vcw0, vcw1]
    rw [← hg0_2, ← hg1_2, ← hg2_2, ← hg3_2, vlam2]
    unfold NKCopy.helperAtNK NKCopy.atSlotNK groupSide groupSlot; simp


/-! ## Section 8: `terminal_f5w24` forward refinement for `AspisV2Pin8` (`TerminalSpecNK`) -/

def TerminalSpecNK (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (claims : Array (Array Quintic 30#usize) 3#usize) (alpha : Samples10) (wide : Samples17)
    (val : Quintic) (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu : F)
    (x : Fin 10 → F) (a : Payment.Opening) : Prop :=
  AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide = Result.ok (.Ok val) →
  (∀ k : Fin 3, ∀ c : Fin 30, ∃ row q, claims.val[k.val]? = some row ∧ row.val[c.val]? = some q ∧
    CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c) →
  (∀ i : Fin 10, ∃ q, alpha.val[i.val]? = some q ∧ CanonF q ∧ absF q = x i) →
  (∀ i : Fin 10, ∃ q, wide.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i) →
  (∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = mu) →
  (∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = theta) →
  (∃ q0 q1 q2 q3,
    wide.val[13]? = some q0 ∧ CanonF q0 ∧ absF q0 = z.1.1 ∧
    wide.val[14]? = some q1 ∧ CanonF q1 ∧ absF q1 = z.1.2 ∧
    wide.val[15]? = some q2 ∧ CanonF q2 ∧ absF q2 = z.2.1 ∧
    wide.val[16]? = some q3 ∧ CanonF q3 ∧ absF q3 = z.2.2) →
  CanonF val ∧
  absF val =
    (∏ i : Fin 10, ((1 - y i) * (1 - x i) + y i * x i)) *
      (Polynomial.ofFn 33 (NKCopy.atPointNK pay.toStatement z x a)).eval theta +
    (mu + mu ^ 2 * (1 - NKCopy.activeAtNK x)) * (a 0 27 + mu ^ 2 * a 0 28)

private theorem try_from_unwrap_ok {N : Usize} (s : Slice Quintic) (hlen : s.val.length = N.val) :
    ∃ a : Array Quintic N,
      core.array.TryFromArrayCopySlice.try_from N Quintic.Insts.CoreMarkerCopy s =
        Result.ok (core.result.Result.Ok a) ∧
      a.val = s.val := by
  have hlen' : s.length = N := hlen
  let a : Array Quintic N := Array.make N s.val hlen
  refine ⟨a, ?_, Array.make_val N s.val hlen⟩
  simp only [core.array.TryFromArrayCopySlice.try_from, hlen', ↓reduceDIte]
  rfl

private theorem z_rand_from_fn_refines (wide : Array Quintic 17#usize) (y : Fin 10 → F)
    (hy : ∀ i : Fin 10, ∃ q, wide.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i) :
    ∃ z_rand : Array Quintic 10#usize,
      core.array.from_fn 10#usize
        terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic wide = Result.ok z_rand ∧
      ∀ i : Fin 10, ∃ q, z_rand.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i := by
  let inst := terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  let post : ℕ → Quintic × Array Quintic 17#usize → Prop := fun j p =>
    p.2 = wide ∧ ∀ h : j < 10, CanonF p.1 ∧ absF p.1 = y ⟨j, h⟩
  have hspec := core.array.from_fn.spec_stateless 10#usize inst wide (post := post)
    (by
      intro i hi
      have hi10 : i.val < 10 := hi
      obtain ⟨q, hq, cq, vq⟩ := hy ⟨i.val, hi10⟩
      have hcall : inst.call_mut wide i = Result.ok (q, wide) := by
        simp only [inst,
          terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
          array_index_of_getElem? wide i hq, bind_ok]
      rw [hcall]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, fun _ => ⟨cq, vq⟩⟩)
    (fun _ _ hp => hp.1)
  rcases outcome (core.array.from_fn 10#usize inst wide) with hdiv | ⟨e, hfail⟩ | ⟨arr, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    refine ⟨arr, hok, fun i => ?_⟩
    have hlt : i.val < arr.val.length := by rw [arr.property]; exact i.isLt
    exact ⟨arr.val[i.val], List.getElem?_eq_getElem hlt, (hspec i.val hlt).2 i.isLt⟩

private theorem terminal_loop1_refines (semantic : Array Quintic 24#usize) (sf : ℕ → F)
    (hs : ∀ k < 24, ∃ q, semantic.val[k]? = some q ∧ CanonF q ∧ absF q = sf k)
    (p_theta : Multiplier) (hp : built p_theta) (comp : Quintic) (ccomp : CanonF comp)
    (i : Usize) (hi : i.val ≤ 24) :
    ∃ out, terminal_f5w24_loop1 semantic p_theta comp i = Result.ok out ∧ CanonF out ∧
      absF out = absF comp * absF p_theta.value ^ i.val +
        ∑ j : Fin 24, if j.val < i.val then sf j.val * absF p_theta.value ^ j.val else 0 := by
  induction hn : i.val generalizing comp i with
  | zero =>
    have hz : i = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨comp, ?_, ccomp, ?_⟩
    · unfold terminal_f5w24_loop1; rw [loop]; simp [terminal_f5w24_loop1.body, hz]
    · simp [hn]
  | succ k ih =>
    have hgt : i > 0#usize := by change (0#usize).val < i.val; simp only [UScalar.ofNatCore_val_eq]; omega
    have hi1 : (Usize.wrapping_sub i 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨qk, hqk, cqk, vqk⟩ := hs k (by omega)
    have er_k := array_index_of_getElem? semantic (Usize.wrapping_sub i 1#usize) (by rw [hi1]; exact hqk)
    obtain ⟨comp1, ecomp1, ccomp1, vcomp1⟩ := prepared_mul_add p_theta comp qk hp ccomp cqk
    obtain ⟨out, eout, cout, vout⟩ := ih comp1 ccomp1 (Usize.wrapping_sub i 1#usize) (by omega) hi1
    refine ⟨out, ?_, cout, ?_⟩
    · have hbody : terminal_f5w24_loop1.body semantic p_theta comp i =
          Result.ok (ControlFlow.cont (comp1, Usize.wrapping_sub i 1#usize)) := by
        simp only [terminal_f5w24_loop1.body, hgt, ↓reduceIte, bind_lift, er_k, ecomp1, bind_ok]
      unfold terminal_f5w24_loop1; rw [loop]; simp only [hbody, bind_ok]; exact eout
    · rw [vout, vcomp1, vqk]
      have hsplit : (∑ j : Fin 24, if j.val < k + 1 then sf j.val * absF p_theta.value ^ j.val else 0) =
          sf k * absF p_theta.value ^ k +
          ∑ j : Fin 24, if j.val < k then sf j.val * absF p_theta.value ^ j.val else 0 := by
        have hk24 : k < 24 := by omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk24⟩ : Fin 24))]
        simp only [show k < k + 1 by omega, ↓reduceIte]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk24⟩ : Fin 24))]
        simp only [lt_irrefl, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hc : j.val < k
        · rw [ite_eq_left (by omega), ite_eq_left hc]
        · rw [ite_eq_right (by omega), ite_eq_right hc]
      rw [hsplit, pow_succ]; ring

private theorem terminal_loop2_refines (poseidon : Array Quintic 7#usize) (pf : ℕ → F)
    (hp0 : ∀ k < 7, ∃ q, poseidon.val[k]? = some q ∧ CanonF q ∧ absF q = pf k)
    (p_theta : Multiplier) (hp : built p_theta) (comp : Quintic) (ccomp : CanonF comp)
    (i : Usize) (hi : i.val ≤ 7) :
    ∃ out, terminal_f5w24_loop2 poseidon p_theta comp i = Result.ok out ∧ CanonF out ∧
      absF out = absF comp * absF p_theta.value ^ i.val +
        ∑ j : Fin 7, if j.val < i.val then pf j.val * absF p_theta.value ^ j.val else 0 := by
  induction hn : i.val generalizing comp i with
  | zero =>
    have hz : i = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨comp, ?_, ccomp, ?_⟩
    · unfold terminal_f5w24_loop2; rw [loop]; simp [terminal_f5w24_loop2.body, hz]
    · simp [hn]
  | succ k ih =>
    have hgt : i > 0#usize := by change (0#usize).val < i.val; simp only [UScalar.ofNatCore_val_eq]; omega
    have hi1 : (Usize.wrapping_sub i 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨qk, hqk, cqk, vqk⟩ := hp0 k (by omega)
    have er_k := array_index_of_getElem? poseidon (Usize.wrapping_sub i 1#usize) (by rw [hi1]; exact hqk)
    obtain ⟨comp1, ecomp1, ccomp1, vcomp1⟩ := prepared_mul_add p_theta comp qk hp ccomp cqk
    obtain ⟨out, eout, cout, vout⟩ := ih comp1 ccomp1 (Usize.wrapping_sub i 1#usize) (by omega) hi1
    refine ⟨out, ?_, cout, ?_⟩
    · have hbody : terminal_f5w24_loop2.body poseidon p_theta comp i =
          Result.ok (ControlFlow.cont (comp1, Usize.wrapping_sub i 1#usize)) := by
        simp only [terminal_f5w24_loop2.body, hgt, ↓reduceIte, bind_lift, er_k, ecomp1, bind_ok]
      unfold terminal_f5w24_loop2; rw [loop]; simp only [hbody, bind_ok]; exact eout
    · rw [vout, vcomp1, vqk]
      have hsplit : (∑ j : Fin 7, if j.val < k + 1 then pf j.val * absF p_theta.value ^ j.val else 0) =
          pf k * absF p_theta.value ^ k +
          ∑ j : Fin 7, if j.val < k then pf j.val * absF p_theta.value ^ j.val else 0 := by
        have hk7 : k < 7 := by omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk7⟩ : Fin 7))]
        simp only [show k < k + 1 by omega, ↓reduceIte]; congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk7⟩ : Fin 7))]
        simp only [lt_irrefl, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hc : j.val < k
        · rw [ite_eq_left (by omega), ite_eq_left hc]
        · rw [ite_eq_right (by omega), ite_eq_right hc]
      rw [hsplit, pow_succ]; ring

private theorem poly_ofFn_33_eval (f : Fin 33 → F) (t : F) :
    (Polynomial.ofFn 33 f).eval t =
      (f 32 * t + f 31) * t ^ 31 +
      (∑ j : Fin 24, f ⟨7 + j.val, by omega⟩ * t ^ j.val) * t ^ 7 +
      ∑ j : Fin 7, f ⟨j.val, by omega⟩ * t ^ j.val := by
  rw [Polynomial.eval_eq_sum_range' (Polynomial.ofFn_natDegree_lt (n := 33) (by decide) f)]
  have hcoeff : ∀ k : Fin 33, (Polynomial.ofFn 33 f).coeff k.val * t ^ k.val = f k * t ^ k.val := by
    intro k; rw [Polynomial.ofFn_coeff_eq_val_of_lt f k.isLt]
  have h1 : (∑ k ∈ Finset.range 33, (Polynomial.ofFn 33 f).coeff k * t ^ k) =
      ∑ k : Fin 33, f k * t ^ k.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun k _ => hcoeff k)
  rw [h1]
  have hsplit1 : (∑ k : Fin 33, f k * t ^ k.val) =
      (∑ j : Fin 7, f ⟨j.val, by omega⟩ * t ^ j.val) +
      (∑ j : Fin 24, f ⟨7 + j.val, by omega⟩ * t ^ (7 + j.val)) +
      (f 31 * t ^ 31 + f 32 * t ^ 32) := by
    let g : ℕ → F := fun k => if h : k < 33 then f ⟨k, h⟩ * t ^ k else 0
    have hl : (∑ k : Fin 33, f k * t ^ k.val) = ∑ k ∈ Finset.range 33, g k := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro k _; simp [g, k.isLt]
    have hsplit_g : (∑ k ∈ Finset.range 33, g k) =
        (∑ x ∈ Finset.range 7, g x) + (∑ x ∈ Finset.range 24, g (7 + x)) + (g 31 + g 32) := by
      rw [show (33 : ℕ) = 32 + 1 by rfl, Finset.sum_range_succ,
        show (32 : ℕ) = 31 + 1 by rfl, Finset.sum_range_succ,
        show (31 : ℕ) = 7 + 24 by rfl, Finset.sum_range_add]; ring
    rw [hl, hsplit_g]
    have hg31 : g 31 = f 31 * t ^ 31 := by simp [g]
    have hg32 : g 32 = f 32 * t ^ 32 := by simp [g]
    have h7 : (∑ x ∈ Finset.range 7, g x) =
        ∑ j : Fin 7, f ⟨j.val, by omega⟩ * t ^ j.val := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro j _; simp [g, show j.val < 33 by omega]
    have h24 : (∑ x ∈ Finset.range 24, g (7 + x)) =
        ∑ j : Fin 24, f ⟨7 + j.val, by omega⟩ * t ^ (7 + j.val) := by
      rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl; intro j _; simp [g, show 7 + j.val < 33 by omega]
    rw [hg31, hg32, h7, h24]
  rw [hsplit1, Finset.sum_mul]
  have h24p : (∑ j : Fin 24, f ⟨7 + j.val, by omega⟩ * t ^ (7 + j.val)) =
      ∑ j : Fin 24, f ⟨7 + j.val, by omega⟩ * t ^ j.val * t ^ 7 := by
    apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
  rw [h24p]; ring

private theorem terminal_f5w24_loop0_eq_canon (sel : Selectors24)
    (hhigh : V2.NKRefine.FoldpinWeights.CanonArrF sel.high) :
    ∀ (steps : ℕ) (acc : Quintic) (b : Usize),
      b.val ≤ 57 → 57 - b.val = steps →
      V2.NKRefine.Pin9VerifierArith.CanonF acc →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 sel acc b =
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 sel acc b := by
  intro steps; induction steps with
  | zero =>
    intro acc b hle hst _
    have hge : ¬ (b < 57#usize) := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    conv => lhs; unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0; rw [loop]
    conv => rhs; unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0; rw [loop]
    simp only [AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body,
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body, hge, ↓reduceIte, bind_ok]
  | succ steps ih =>
    intro acc b hle hst hacc
    have hlt : b < 57#usize := by change b.val < 57; omega
    have hblen : b.val < sel.high.val.length := by rw [sel.high.property]; change b.val < 64; omega
    have hq : Array.index_usize sel.high b = Result.ok sel.high.val[b.val] :=
      array_index_of_getElem? sel.high b (List.getElem?_eq_getElem hblen)
    have cq : V2.NKRefine.Pin9VerifierArith.CanonF sel.high.val[b.val] :=
      V2.NKRefine.FoldpinWeights.array_index_allP hhigh b _ hq
    have hadd := V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon acc sel.high.val[b.val] hacc cq
    obtain ⟨acc1, hacc1, cacc1, _⟩ := f_add acc sel.high.val[b.val]
      ((V2.NKRefine.Pin9VerifierArith.canonF_iff_canon5 acc).mp hacc)
      ((V2.NKRefine.Pin9VerifierArith.canonF_iff_canon5 _).mp cq)
    have cacc1' : V2.NKRefine.Pin9VerifierArith.CanonF acc1 := toPin9CanonF cacc1
    have hacc1_9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add acc sel.high.val[b.val] = Result.ok acc1 :=
      hadd.1.trans hacc1
    have hb1 : (Usize.wrapping_add b 1#usize).val = b.val + 1 := by
      have hS := usize_size_ge
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hL : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 sel acc b =
        AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 sel acc1 (Usize.wrapping_add b 1#usize) := by
      conv => lhs; unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0; rw [loop]
      have hbody : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body sel acc b =
          Result.ok (ControlFlow.cont (acc1, Usize.wrapping_add b 1#usize)) := by
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body
        simp only [hlt, ↓reduceIte, hq, hacc1_9, bind_lift, bind_ok]
      simp only [hbody, bind_ok]; rfl
    have hR : AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 sel acc b =
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 sel acc1 (Usize.wrapping_add b 1#usize) := by
      conv => lhs; unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0; rw [loop]
      have hbody : AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body sel acc b =
          Result.ok (ControlFlow.cont (acc1, Usize.wrapping_add b 1#usize)) := by
        unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body
        simp only [hlt, ↓reduceIte, hq, hacc1, bind_lift, bind_ok]
      simp only [hbody, bind_ok]; rfl
    rw [hL, hR]
    exact ih acc1 (Usize.wrapping_add b 1#usize) (by omega) (by omega) cacc1'

/-! ## Section 2: Top-level `terminal_f5w24` forward refinement discharging `TerminalSpec` -/

theorem terminal_f5w24_nk_refines (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (hStmt : StatementMatch pub pay.toStatement)
    (claims : Array (Array Quintic 30#usize) 3#usize) (alpha : Samples10) (wide : Samples17)
    (val : Quintic) (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu : F)
    (x : Fin 10 → F) (a : Payment.Opening) :
    TerminalSpecNK pub pay claims alpha wide val z theta y mu x a := by
  intro hrun hclaims halpha hy hmu htheta hcopy_ch
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 at hrun
  simp only [
    eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate,
    eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_pool,
    eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_deployment_domain,
    eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24,
    eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy,
    eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_statement_pool_v1_f5w24_terminal_H1_COL_W24,
    eq_aspis_statement_pool_v1_f5w24_terminal_H2_COL_W24,
    eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic,
    eq_aspis_core_field_quintic_Quintic_ONE] at hrun
  -- Peel validation guards (only `.Continue` can yield `.Ok val`)
  obtain ⟨r, _, hrun1⟩ := bind_result hrun
  obtain ⟨cf, _, hrun2⟩ := bind_result hrun1
  cases cf with
  | Break res =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hrun2
    cases res with
    | Ok n => cases n
    | Err _ => simp at hrun2
  | Continue _ =>
    obtain ⟨ap, _, hrun3⟩ := bind_result hrun2
    obtain ⟨ad, _, hrun4⟩ := bind_result hrun3
    obtain ⟨r1, _, hrun5⟩ := bind_result hrun4
    obtain ⟨cf1, _, hrun6⟩ := bind_result hrun5
    cases cf1 with
    | Break res =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hrun6
      cases res with
      | Ok n => cases n
      | Err _ => simp at hrun6
    | Continue _ =>
      -- Slice claims[0..3] into a3, a5, a7 (24-element arrays) and a8 (3-element aux)
      obtain ⟨row0, _, hrow0, _, _, _⟩ := hclaims 0 0
      obtain ⟨row1, _, hrow1, _, _, _⟩ := hclaims 1 0
      obtain ⟨row2, _, hrow2, _, _, _⟩ := hclaims 2 0
      have hrow_elem (k : Fin 3) {row : Array Quintic 30#usize} (hrow : claims.val[k.val]? = some row)
          (c : Fin 30) : ∃ q, row.val[c.val]? = some q ∧ CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c := by
        obtain ⟨row', q, hrow', hq, cq, vq⟩ := hclaims k c
        rw [hrow] at hrow'; injection hrow' with hEq; subst hEq
        exact ⟨q, hq, cq, vq⟩
      obtain ⟨s0, es0, hs0⟩ := array_range_to_ok row0 24#usize (by decide)
      obtain ⟨a3, ea3, ha3⟩ := try_from_unwrap_ok (N := 24#usize) s0 (by rw [hs0, List.length_take, row0.property]; decide)
      obtain ⟨s1, es1, hs1⟩ := array_range_to_ok row1 24#usize (by decide)
      obtain ⟨a5, ea5, ha5⟩ := try_from_unwrap_ok (N := 24#usize) s1 (by rw [hs1, List.length_take, row1.property]; decide)
      obtain ⟨s2, es2, hs2⟩ := array_range_to_ok row2 24#usize (by decide)
      obtain ⟨a7, ea7, ha7⟩ := try_from_unwrap_ok (N := 24#usize) s2 (by rw [hs2, List.length_take, row2.property]; decide)
      obtain ⟨s3, es3, hs3⟩ := array_range_ok row0 24#usize 27#usize (by decide) (by decide)
      obtain ⟨a8, ea8, ha8⟩ := try_from_unwrap_ok (N := 3#usize) s3 (by rw [hs3, List.length_take, List.length_drop, row0.property]; decide)
      let st : Fin 4 → Payment.State := fun b k => a b (baseCol ⟨k % 27, by omega⟩)
      have ha3_v : ∀ k < 24, ∃ q, a3.val[k]? = some q ∧ CanonF q ∧ absF q = st 0 k := by
        intro k hk
        obtain ⟨q, hq, cq, vq⟩ := hrow_elem 0 hrow0 ⟨k, by omega⟩
        refine ⟨q, ?_, cq, ?_⟩
        · rw [ha3, hs0, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq
        · rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl
      have ha5_v : ∀ k < 24, ∃ q, a5.val[k]? = some q ∧ CanonF q ∧ absF q = st 1 k := by
        intro k hk
        obtain ⟨q, hq, cq, vq⟩ := hrow_elem 1 hrow1 ⟨k, by omega⟩
        refine ⟨q, ?_, cq, ?_⟩
        · rw [ha5, hs1, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq
        · rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl
      have ha7_v : ∀ k < 24, ∃ q, a7.val[k]? = some q ∧ CanonF q ∧ absF q = st 2 k := by
        intro k hk
        obtain ⟨q, hq, cq, vq⟩ := hrow_elem 2 hrow2 ⟨k, by omega⟩
        refine ⟨q, ?_, cq, ?_⟩
        · rw [ha7, hs2, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq
        · rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl
      have ha8_v : ∀ k < 3, ∃ q, a8.val[k]? = some q ∧ CanonF q ∧ absF q = st 0 (24 + k) := by
        intro k hk
        obtain ⟨q, hq, cq, vq⟩ := hrow_elem 0 hrow0 ⟨24 + k, by omega⟩
        refine ⟨q, ?_, cq, ?_⟩
        · rw [ha8, hs3, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; omega),
            List.getElem?_drop]; simpa only [UScalar.ofNatCore_val_eq] using hq
        · rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : 24 + k < 27)]; rfl
      -- Selectors, Poseidon block, Poseidon quad, Semantic packed
      obtain ⟨sel, esel, hsel⟩ := boxed_at_point_refines alpha x halpha
      have halpha_canon : V2.NKRefine.FoldpinWeights.CanonArrF alpha :=
        canonArrF_of_getElem alpha fun i hi q hq => by
          obtain ⟨q', hq', cq', _⟩ := halpha ⟨i, hi⟩; rw [hq] at hq'; cases hq'; exact cq'
      have esel_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point alpha = Result.ok sel :=
        (V2.NKRefine.FoldpinStatement.Selectors24_boxed_at_point_eq_canon alpha halpha_canon).1.trans esel
      obtain ⟨pblk, epblk, cpblk, vpblk⟩ := poseidon_block_refines hsel
      have hsel_high_canon : V2.NKRefine.FoldpinWeights.CanonArrF sel.high :=
        canonArrF_of_getElem sel.high fun i hi q hq => by
          obtain ⟨q', hq', cq', _⟩ := hsel.1 ⟨i, hi⟩; rw [hq] at hq'; cases hq'; exact cq'
      have epblk_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 sel Quintic.ZERO 0#usize = Result.ok (sel, pblk) :=
        (terminal_f5w24_loop0_eq_canon sel hsel_high_canon 57 Quintic.ZERO 0#usize (by decide) (by decide) V2.NKRefine.FoldpinWeights.Quintic_ZERO_canon).trans epblk
      have hloc_v : ∀ k < 11, ∃ q, sel.low.val[k]? = some q ∧ CanonF q ∧ absF q = Payment.localSelector x k :=
        fun k hk => hsel.2 ⟨k, by omega⟩
      obtain ⟨poseidon, epos, hpos⟩ := evaluate_poseidon24_quad_f_refines
        { z := a3, succ_z := a5, xor12_z := a7, aux := a8 }
        { block := pblk, «local» := sel.low }
        (st 0) (st 1) (st 2) (Payment.localSelector x)
        ha3_v ha5_v ha7_v ha8_v cpblk hloc_v
      have hquad_canon : V2.NKRefine.FoldpinStatement.CanonQuadOpen { z := a3, succ_z := a5, xor12_z := a7, aux := a8 } :=
        ⟨canonArrF_of_getElem a3 fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := ha3_v i hi; rw [hq] at hq'; cases hq'; exact cq',
         canonArrF_of_getElem a5 fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := ha5_v i hi; rw [hq] at hq'; cases hq'; exact cq',
         canonArrF_of_getElem a7 fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := ha7_v i hi; rw [hq] at hq'; cases hq'; exact cq',
         canonArrF_of_getElem a8 fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := ha8_v i hi; rw [hq] at hq'; cases hq'; exact cq'⟩
      have hpossel_canon : V2.NKRefine.FoldpinStatement.CanonPosSel { block := pblk, «local» := sel.low } :=
        ⟨toPin9CanonF cpblk,
         canonArrF_of_getElem sel.low fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := hsel.2 ⟨i, hi⟩; rw [hq] at hq'; cases hq'; exact cq'⟩
      have epos_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f
          { z := a3, succ_z := a5, xor12_z := a7, aux := a8 } { block := pblk, «local» := sel.low } = Result.ok poseidon :=
        (V2.NKRefine.FoldpinStatement.evaluate_poseidon24_quad_f_eq_canon _ _ hquad_canon hpossel_canon).1.trans epos
      obtain ⟨semantic, esem, hsem⟩ := semantic_packed_24_nk_refines pub pay.toStatement hStmt
        { z := a3, succ_z := a5, xor12_z := a7, aux := a8 } (st 0) (st 1) (st 2) ha3_v ha5_v ha7_v sel x hsel
      -- H1, H2, variant, copy challenges
      obtain ⟨h1_z, hh1, ch1, vh1⟩ := hrow_elem 0 hrow0 ⟨27, by decide⟩
      obtain ⟨h2_z, hh2, ch2, vh2⟩ := hrow_elem 0 hrow0 ⟨28, by decide⟩
      have hH1 : H1_COL_W24 = 27#usize := by unfold H1_COL_W24; rfl
      have hH2 : H2_COL_W24 = 28#usize := by unfold H2_COL_W24; rfl
      have er_h1 : Array.index_usize row0 H1_COL_W24 = Result.ok h1_z := by
        rw [hH1]; exact array_index_of_getElem? row0 27#usize hh1
      have er_h2 : Array.index_usize row0 H2_COL_W24 = Result.ok h2_z := by
        rw [hH2]; exact array_index_of_getElem? row0 28#usize hh2
      have hvar_ex : ∃ variant : Variant24,
          (match pub.payment with
          | .PrivateTransfer _ => Result.ok Variant24.PrivateTransfer
          | .Withdrawal _ => Result.ok Variant24.Withdrawal) = Result.ok variant ∧
          (match variant with | .PrivateTransfer => pay.toStatement.transfer = true | .Withdrawal => pay.toStatement.transfer = false) := by
        have hv := hStmt.payment_variant
        cases hp : pub.payment with
        | PrivateTransfer p => rw [hp] at hv; exact ⟨.PrivateTransfer, rfl, hv.1⟩
        | Withdrawal w => rw [hp] at hv; exact ⟨.Withdrawal, rfl, hv.1⟩
      obtain ⟨variant, evar, hvar⟩ := hvar_ex
      obtain ⟨q13, q14, q15, q16, hq13, cq13, vq13, hq14, cq14, vq14, hq15, cq15, vq15, hq16, cq16, vq16⟩ := hcopy_ch
      -- Peel up to evaluate_pair_with_selectors_24 in hrun6
      simp only [array_index_of_getElem? claims 0#usize hrow0, array_index_of_getElem? claims 1#usize hrow1,
        array_index_of_getElem? claims 2#usize hrow2, es0, es1, es2, es3,
        ea3, ea5, ea7, ea8, core.result.Result.unwrap,
        esel_pin9, epblk_pin9, epos_pin9, esem, er_h1, er_h2,
        array_index_of_getElem? wide 13#usize hq13, array_index_of_getElem? wide 14#usize hq14,
        array_index_of_getElem? wide 15#usize hq15, array_index_of_getElem? wide 16#usize hq16,
        bind_ok, Aeneas.Std.uncurry] at hrun6
      -- Peel variant match
      have hrun7 : (do
          let copy ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24 a3 h1_z h2_z sel q13 q14 q15 q16
            pub.transition.live_snapshot.next_pair_index variant
          let q4 ← Array.index_usize wide 12#usize
          let p_theta ← AspisV2Pin8.aspis_core.field.quintic.Prepared.new q4
          let comp ← AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add p_theta copy.residual2 copy.residual1
          let s4 ← lift (Array.to_slice semantic)
          let i := Slice.len s4
          let comp1 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_theta comp i
          let s5 ← lift (Array.to_slice poseidon)
          let i1 := Slice.len s5
          let comp2 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_theta comp1 i1
          let z_rand ← core.array.from_fn 10#usize
            terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic wide
          let eq ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 z_rand alpha
          let mu ← Array.index_usize wide 10#usize
          let mu2 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.square mu
          let q5 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.sub Quintic.ONE copy.active
          let q6 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul mu2 q5
          let coeff ← AspisV2Pin8.aspis_core.field.quintic.Quintic.add mu q6
          let q7 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul mu2 h2_z
          let h_comb ← AspisV2Pin8.aspis_core.field.quintic.Quintic.add h1_z q7
          let q8 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul eq comp2
          let q9 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul coeff h_comb
          let q10 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.add q8 q9
          Result.ok (core.result.Result.Ok q10)) = Result.ok (core.result.Result.Ok (E := Unit) val) := by
        cases hp : pub.payment <;> simp only [hp, bind_ok] at evar hrun6 <;>
        · rw [Result.ok.injEq] at evar; subst evar; exact hrun6
      obtain ⟨copy, ecopy, hrun8⟩ := bind_result hrun7
      have hopen_a3 : ∀ (k : ℕ) (hk : k < 24), ∃ q, a3.val[k]? = some q ∧ CanonF q ∧ absF q = a 0 (baseCol ⟨k, by omega⟩) := by
        intro k hk
        obtain ⟨q, hq, cq, vq⟩ := ha3_v k hk
        exact ⟨q, hq, cq, by simpa only [st, Nat.mod_eq_of_lt (by omega : k < 27)] using vq⟩
      obtain ⟨cact, vact, cres1, vres1, cres2, vres2⟩ :=
        evaluate_pair_with_selectors_24_nk_refines a3 h1_z h2_z sel q13 q14 q15 q16
          pub.transition.live_snapshot.next_pair_index variant pay.toStatement x a z
          hopen_a3 ch1 vh1 ch2 vh2 hsel cq13 vq13 cq14 vq14 cq15 vq15 cq16 vq16
          hStmt.append_index hvar copy ecopy
      -- Remainder after `copy`
      obtain ⟨qTh, hqTh, cqTh, vqTh⟩ := htheta
      obtain ⟨p_th, ep_th, vp_th, hp_th⟩ := build_multiplier qTh cqTh
      obtain ⟨p_th9, p_th5, ep_th9, ep_th5, hprel_th⟩ := V2.NKRefine.Pin9VerifierArith.Prepared_new_rel_canon qTh (toPin9CanonF cqTh)
      rw [ep_th, Result.ok.injEq] at ep_th5; subst ep_th5
      obtain ⟨comp, ecomp, ccomp, vcomp⟩ := prepared_mul_add p_th copy.residual2 copy.residual1 hp_th cres2 cres1
      have ecomp_pin9 : AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add p_th9 copy.residual2 copy.residual1 = Result.ok comp :=
        (V2.NKRefine.FoldpinWeights.Prepared_mul_add_eq_canon_rel p_th9 p_th copy.residual2 copy.residual1 hprel_th (toPin9CanonF cres2) (toPin9CanonF cres1)).1.trans ecomp
      have hsem_len : Slice.len (Array.to_slice semantic) = 24#usize := by
        apply UScalar.eq_of_val_eq; simp [Array.to_slice, semantic.property]
      have hpos_len : Slice.len (Array.to_slice poseidon) = 7#usize := by
        apply UScalar.eq_of_val_eq; simp [Array.to_slice, poseidon.property]
      have hsem_canon : V2.NKRefine.FoldpinWeights.CanonArrF semantic :=
        canonArrF_of_getElem semantic fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := hsem ⟨i, hi⟩; rw [hq] at hq'; cases hq'; exact cq'
      have hpos_canon : V2.NKRefine.FoldpinWeights.CanonArrF poseidon :=
        canonArrF_of_getElem poseidon fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := hpos ⟨i, hi⟩; rw [hq] at hq'; cases hq'; exact cq'
      obtain ⟨comp1, ecomp1, ccomp1, vcomp1⟩ := terminal_loop1_refines semantic
        (fun k => ∑ r : Fin 1024, Payment.selector x r.val * Payment.pack (Payment.paymentNK pay.toStatement r.val (st 0) (st 1) (st 2)) k)
        (fun k hk => hsem ⟨k, hk⟩) p_th hp_th comp ccomp 24#usize (by decide)
      have ecomp1_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_th9 comp 24#usize = Result.ok comp1 :=
        (V2.NKRefine.FoldpinStatement.terminal_f5w24_loop1_eq_canon semantic p_th9 p_th comp 24#usize hsem_canon hprel_th (toPin9CanonF ccomp)).1.trans ecomp1
      obtain ⟨comp2, ecomp2, ccomp2, vcomp2⟩ := terminal_loop2_refines poseidon
        (Payment.evaluatePoseidon24Quad (Payment.localSelector x) (absF pblk) (st 0) (st 1) (st 2))
        (fun k hk => hpos ⟨k, hk⟩) p_th hp_th comp1 ccomp1 7#usize (by decide)
      have ecomp2_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_th9 comp1 7#usize = Result.ok comp2 :=
        (V2.NKRefine.FoldpinStatement.terminal_f5w24_loop2_eq_canon poseidon p_th9 p_th comp1 7#usize hpos_canon hprel_th (toPin9CanonF ccomp1)).1.trans ecomp2
      obtain ⟨z_rand, ez_rand, hz_rand⟩ := z_rand_from_fn_refines wide y hy
      have hz_rand_canon : V2.NKRefine.FoldpinWeights.CanonArrF z_rand :=
        canonArrF_of_getElem z_rand fun i hi q hq => by obtain ⟨q', hq', cq', _⟩ := hz_rand ⟨i, hi⟩; rw [hq] at hq'; cases hq'; exact cq'
      obtain ⟨eqQ, eeqQ, ceqQ, veqQ⟩ := equality_value_24_refines z_rand alpha y x hz_rand halpha
      have eeqQ_pin9 : AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 z_rand alpha = Result.ok eqQ :=
        (V2.NKRefine.FoldpinStatement.equality_value_24_eq_canon z_rand alpha hz_rand_canon halpha_canon).1.trans eeqQ
      obtain ⟨qMu, hqMu, cqMu, vqMu⟩ := hmu
      obtain ⟨mu2, emu2, cmu2, vmu2⟩ := f_square qMu cqMu
      have emu2_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.square qMu = Result.ok mu2 :=
        (V2.NKRefine.FoldpinWeights.Quintic_square_eq_canon qMu (toPin9CanonF cqMu)).1.trans emu2
      obtain ⟨q5, eq5, cq5, vq5⟩ := f_sub Quintic.ONE copy.active canon_quintic_one cact
      have eq5_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.sub Quintic.ONE copy.active = Result.ok q5 :=
        (V2.NKRefine.FoldpinWeights.Quintic_sub_eq_canon Quintic.ONE copy.active (toPin9CanonF canon_quintic_one) (toPin9CanonF cact)).1.trans eq5
      obtain ⟨q6, eq6, cq6, vq6⟩ := f_mul mu2 q5 cmu2 cq5
      have eq6_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul mu2 q5 = Result.ok q6 :=
        (V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon mu2 q5 (toPin9CanonF cmu2) (toPin9CanonF cq5)).1.trans eq6
      obtain ⟨coeff, ecoeff, ccoeff, vcoeff⟩ := f_add qMu q6 cqMu cq6
      have ecoeff_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add qMu q6 = Result.ok coeff :=
        (V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon qMu q6 (toPin9CanonF cqMu) (toPin9CanonF cq6)).1.trans ecoeff
      obtain ⟨q7, eq7, cq7, vq7⟩ := f_mul mu2 h2_z cmu2 ch2
      have eq7_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul mu2 h2_z = Result.ok q7 :=
        (V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon mu2 h2_z (toPin9CanonF cmu2) (toPin9CanonF ch2)).1.trans eq7
      obtain ⟨h_comb, eh_comb, ch_comb, vh_comb⟩ := f_add h1_z q7 ch1 cq7
      have eh_comb_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add h1_z q7 = Result.ok h_comb :=
        (V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon h1_z q7 (toPin9CanonF ch1) (toPin9CanonF cq7)).1.trans eh_comb
      obtain ⟨q8, eq8, cq8, vq8⟩ := f_mul eqQ comp2 ceqQ ccomp2
      have eq8_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul eqQ comp2 = Result.ok q8 :=
        (V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon eqQ comp2 (toPin9CanonF ceqQ) (toPin9CanonF ccomp2)).1.trans eq8
      obtain ⟨q9, eq9, cq9, vq9⟩ := f_mul coeff h_comb ccoeff ch_comb
      have eq9_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul coeff h_comb = Result.ok q9 :=
        (V2.NKRefine.FoldpinWeights.Quintic_mul_eq_canon coeff h_comb (toPin9CanonF ccoeff) (toPin9CanonF ch_comb)).1.trans eq9
      obtain ⟨q10, eq10, cq10, vq10⟩ := f_add q8 q9 cq8 cq9
      have eq10_pin9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add q8 q9 = Result.ok q10 :=
        (V2.NKRefine.FoldpinWeights.Quintic_add_eq_canon q8 q9 (toPin9CanonF cq8) (toPin9CanonF cq9)).1.trans eq10
      simp only [array_index_of_getElem? wide 12#usize hqTh, ep_th9, ecomp_pin9, bind_lift,
        hsem_len, ecomp1_pin9, hpos_len, ecomp2_pin9, ez_rand, eeqQ_pin9,
        array_index_of_getElem? wide 10#usize hqMu, emu2_pin9, eq5_pin9, eq6_pin9, ecoeff_pin9, eq7_pin9, eh_comb_pin9,
        eq8_pin9, eq9_pin9, eq10_pin9, bind_ok] at hrun8
      rw [Result.ok.injEq, core.result.Result.Ok.injEq] at hrun8
      subst hrun8
      refine ⟨cq10, ?_⟩
      rw [vq10, vq8, vq9, veqQ, vcoeff, vq6, vq5, absF_one, vact, vh_comb, vq7, vmu2, vqMu, vh1, vh2]
      have hcomp2 : absF comp2 = (Polynomial.ofFn 33 (NKCopy.atPointNK pay.toStatement z x a)).eval theta := by
        rw [vcomp2, vcomp1, vcomp, vp_th, vqTh, vres2, vres1, vpblk, poly_ofFn_33_eval]
        simp only [UScalar.ofNatCore_val_eq]
        have h7 : (∑ j : Fin 7, if j.val < 7 then
            Payment.evaluatePoseidon24Quad (Payment.localSelector x) (Payment.block x) (st 0) (st 1) (st 2) j.val * theta ^ j.val else 0) =
            ∑ j : Fin 7, NKCopy.atPointNK pay.toStatement z x a ⟨j.val, by omega⟩ * theta ^ j.val := by
          apply Finset.sum_congr rfl; intro j _
          simp only [j.isLt, ↓reduceIte, NKCopy.atPointNK]; rfl
        have h24 : (∑ j : Fin 24, if j.val < 24 then
            (∑ r : Fin 1024, Payment.selector x r.val * Payment.pack (Payment.paymentNK pay.toStatement r.val (st 0) (st 1) (st 2)) j.val) * theta ^ j.val else 0) =
            ∑ j : Fin 24, NKCopy.atPointNK pay.toStatement z x a ⟨7 + j.val, by omega⟩ * theta ^ j.val := by
          apply Finset.sum_congr rfl; intro j _
          simp only [j.isLt, ↓reduceIte, NKCopy.atPointNK, show ¬ (7 + j.val < 7) by omega,
            show 7 + j.val < 31 by omega, Nat.add_sub_cancel_left]; rfl
        have h31 : NKCopy.atPointNK pay.toStatement z x a 31 = NKCopy.helperAtNK pay.toStatement x a z.1 (a 0 27) := by
          unfold NKCopy.atPointNK; simp
        have h32 : NKCopy.atPointNK pay.toStatement z x a 32 = NKCopy.helperAtNK pay.toStatement x a z.2 (a 0 28) := by
          unfold NKCopy.atPointNK; simp
        rw [h7, h24, h31, h32]; ring
      rw [hcomp2]
      have ha27 : a ⟨(0 : Fin 3).val, by decide⟩ ⟨27, by decide⟩ = a 0 27 := rfl
      have ha28 : a ⟨(0 : Fin 3).val, by decide⟩ ⟨28, by decide⟩ = a 0 28 := rfl
      rw [ha27, ha28]


#print axioms evaluate_pair_with_selectors_24_nk_refines
#print axioms terminal_f5w24_nk_refines

end
end V2.NKRefine.VerifierCopy
