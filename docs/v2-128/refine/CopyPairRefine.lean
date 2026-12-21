import SelectorsRefine

namespace V2.Refine.OnlineProof
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open aspis_statement.pool_v1.f5w24_copy aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP V2.Sound.IOP.Payment V2.Refine
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## Section 1: Basic cast, `Vec`, `red_u64`, `link_weight_24`, and `copy_residual_24` helpers -/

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

/-! ## Section 2: `recipient_salt_offsets_from_powers` and `pattern_values_and_offsets_24` refinement (V2-PIN-3) -/

def patSpec (p : ℕ) : ℕ × ℕ :=
  match p with
  | 0 => (0, 24)
  | 1 => (0, 10)
  | 2 => (1, 10)
  | 3 => (2, 10)
  | 4 => (10, 10)
  | 5 => (10, 4)
  | 6 => (0, 6)
  | 7 => (0, 1)
  | 8 => (1, 1)
  | 9 => (2, 1)
  | 10 => (6, 1)
  | 11 => (10, 1)
  | 12 => (12, 1)
  | 13 => (14, 4)
  | 14 => (18, 6)
  | _ => (9, 1)

def patEval (zf : ℕ → F) (lam : F) (p : ℕ) : F :=
  lam * ∑ k ∈ Finset.range (patSpec p).2, zf ((patSpec p).1 + k) * lam ^ k

def offHeadEval (lam : F) : F :=
  lam * ∑ k ∈ Finset.range 4, algebraMap M F (V2Model.recipientSaltOffset24 ⟨k % 10, by omega⟩) * lam ^ k

def offTailEval (lam : F) : F :=
  lam * ∑ k ∈ Finset.range 6, algebraMap M F (V2Model.recipientSaltOffset24 ⟨(4 + k) % 10, by omega⟩) * lam ^ k

private theorem pattern_eval_eq (a : Payment.Opening) (zf : ℕ → F)
    (hz : ∀ (k : ℕ) (hk : k < 24), zf k = a 0 (baseCol ⟨k, by omega⟩))
    (i : Link3) (e : Endpoint) (p : ℕ) (hp : patSpec p = (e.start, e.width))
    (hb : e.start + e.width ≤ 24) (lam : F) :
    (Payment.Pin3.pattern (fun c _ => a 0 (baseCol c)) i e).eval lam =
      Payment.Pin3.tag i + patEval zf lam p +
      lam * ∑ k ∈ Finset.range e.width, Payment.Pin3.offset i e k * lam ^ k := by
  unfold Payment.Pin3.pattern patEval
  have heval_sum : ∀ (t : Finset ℕ) (f : ℕ → Polynomial F),
      (∑ k ∈ t, f k).eval lam = ∑ k ∈ t, (f k).eval lam := fun t f =>
    by simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom lam) f t
  rw [hp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, heval_sum]
  have hsum_split :
      (∑ k ∈ Finset.range e.width,
        (Polynomial.C (Payment.cell (fun c _ => a 0 (baseCol c)) e.r (e.start + k) + Payment.Pin3.offset i e k) *
          Polynomial.X ^ k).eval lam) =
      (∑ k ∈ Finset.range e.width, zf (e.start + k) * lam ^ k) +
      (∑ k ∈ Finset.range e.width, Payment.Pin3.offset i e k * lam ^ k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hlt : e.start + k < 24 := by have := Finset.mem_range.mp hk; omega
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    unfold Payment.cell
    rw [hz (e.start + k) hlt]
    simp only [Nat.mod_eq_of_lt (by omega : e.start + k < 27)]
    ring
  rw [hsum_split]; ring

private theorem salt_offset_match (k : Fin 10) :
    ∃ m, aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24.val[k.val]? = some m ∧
      CanonM31 m ∧ absM31 m = V2Model.recipientSaltOffset24 k := by
  fin_cases k
  · exact ⟨2077941481#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨1005082356#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨734589257#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨1592074048#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨74581386#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨900724382#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨1661902918#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨821263164#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨163435780#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩
  · exact ⟨1376008410#u32, by simp [aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24], by unfold CanonM31 p; decide, by unfold absM31 V2Model.recipientSaltOffset24; decide⟩

private theorem recipient_salt_offsets_refines (pw : Array Quintic 10#usize) (lam : F)
    (hpw : ∀ k < 10, ∃ q, pw.val[k]? = some q ∧ CanonF q ∧ absF q = lam ^ (k + 1)) :
    ∃ oh ot, recipient_salt_offsets_from_powers pw = Result.ok (oh, ot) ∧
      CanonF oh ∧ absF oh = offHeadEval lam ∧
      CanonF ot ∧ absF ot = offTailEval lam := by
  have hS := usize_size_ge
  have rpw (k : Usize) (hk : k.val < 10) :
      ∃ q, Array.index_usize pw k = Result.ok q ∧ CanonF q ∧ absF q = lam ^ (k.val + 1) := by
    obtain ⟨q, hq, cq, vq⟩ := hpw k.val hk
    exact ⟨q, array_index_of_getElem? pw k hq, cq, vq⟩
  have roff (k : Usize) (hk : k.val < 10) :
      ∃ m, Array.index_usize aspis_statement.poseidon24.RECIPIENT_SALT_OFFSET_24 k =
        Result.ok m ∧ CanonM31 m ∧ absM31 m = V2Model.recipientSaltOffset24 ⟨k.val, hk⟩ := by
    obtain ⟨m, hm, cm, vm⟩ := salt_offset_match ⟨k.val, hk⟩
    exact ⟨m, array_index_of_getElem? _ _ hm, cm, vm⟩
  obtain ⟨dh0, edh0, hdh0⟩ := scalar_dot_init
  obtain ⟨p0, ep0, cp0, vp0⟩ := rpw 0#usize (by decide)
  obtain ⟨p1, ep1, cp1, vp1⟩ := rpw 1#usize (by decide)
  obtain ⟨p2, ep2, cp2, vp2⟩ := rpw 2#usize (by decide)
  obtain ⟨p3, ep3, cp3, vp3⟩ := rpw 3#usize (by decide)
  obtain ⟨p4, ep4, cp4, vp4⟩ := rpw 4#usize (by decide)
  obtain ⟨p5, ep5, cp5, vp5⟩ := rpw 5#usize (by decide)
  obtain ⟨m0, em0, cm0, vm0⟩ := roff 0#usize (by decide)
  obtain ⟨m1, em1, cm1, vm1⟩ := roff 1#usize (by decide)
  obtain ⟨m2, em2, cm2, vm2⟩ := roff 2#usize (by decide)
  obtain ⟨m3, em3, cm3, vm3⟩ := roff 3#usize (by decide)
  obtain ⟨m4, em4, cm4, vm4⟩ := roff 4#usize (by decide)
  obtain ⟨m5, em5, cm5, vm5⟩ := roff 5#usize (by decide)
  obtain ⟨m6, em6, cm6, vm6⟩ := roff 6#usize (by decide)
  obtain ⟨m7, em7, cm7, vm7⟩ := roff 7#usize (by decide)
  obtain ⟨m8, em8, cm8, vm8⟩ := roff 8#usize (by decide)
  obtain ⟨m9, em9, cm9, vm9⟩ := roff 9#usize (by decide)
  obtain ⟨dh1, edh1, hdh1⟩ := scalar_dot_push hdh0 (by omega) cp0 cm0
  obtain ⟨dh2, edh2, hdh2⟩ := scalar_dot_push hdh1 (by omega) cp1 cm1
  obtain ⟨dh3, edh3, hdh3⟩ := scalar_dot_push hdh2 (by omega) cp2 cm2
  obtain ⟨dh4, edh4, hdh4⟩ := scalar_dot_push hdh3 (by omega) cp3 cm3
  obtain ⟨dt1, edt1, hdt1⟩ := scalar_dot_push hdh0 (by omega) cp0 cm4
  obtain ⟨dt2, edt2, hdt2⟩ := scalar_dot_push hdt1 (by omega) cp1 cm5
  obtain ⟨dt3, edt3, hdt3⟩ := scalar_dot_push hdt2 (by omega) cp2 cm6
  obtain ⟨dt4, edt4, hdt4⟩ := scalar_dot_push hdt3 (by omega) cp3 cm7
  obtain ⟨dt5, edt5, hdt5⟩ := scalar_dot_push hdt4 (by omega) cp4 cm8
  obtain ⟨dt6, edt6, hdt6⟩ := scalar_dot_push hdt5 (by omega) cp5 cm9
  obtain ⟨oh, eoh, coh, voh⟩ := scalar_dot_finish hdh4
  obtain ⟨ot, eot, cot, vot⟩ := scalar_dot_finish hdt6
  refine ⟨oh, ot, ?_, coh, ?_, cot, ?_⟩
  · unfold recipient_salt_offsets_from_powers
    simp only [edh0, ep0, ep1, ep2, ep3, ep4, ep5,
      em0, em1, em2, em3, em4, em5, em6, em7, em8, em9,
      edh1, edh2, edh3, edh4, edt1, edt2, edt3, edt4, edt5, edt6, eoh, eot, bind_ok]
  · rw [voh, vp0, vp1, vp2, vp3, vm0, vm1, vm2, vm3]
    unfold offHeadEval
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, UScalar.ofNatCore_val_eq]
    ring
  · rw [vot, vp0, vp1, vp2, vp3, vp4, vp5, vm4, vm5, vm6, vm7, vm8, vm9]
    unfold offTailEval
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, UScalar.ofNatCore_val_eq]
    ring

private theorem pattern_powers_loop_refines (p_lam : Multiplier) (hp : built p_lam)
    (powers : Array Quintic 10#usize) (i : Usize) (hi1 : 1 ≤ i.val) (hi10 : i.val ≤ 10)
    (hpre : ∀ k < i.val, ∃ q, powers.val[k]? = some q ∧ CanonF q ∧ absF q = absF p_lam.value ^ (k + 1)) :
    ∃ out, pattern_values_and_offsets_24_loop p_lam powers i = Result.ok out ∧
      ∀ k < 10, ∃ q, out.val[k]? = some q ∧ CanonF q ∧ absF q = absF p_lam.value ^ (k + 1) := by
  have hS := usize_size_ge
  induction hd : 10 - i.val generalizing powers i with
  | zero =>
    have h10 : i.val = 10 := by omega
    have hstop : ¬ (i < 10#usize) := by change ¬ (i.val < 10); omega
    refine ⟨powers, ?_, fun k hk => hpre k (by omega)⟩
    unfold pattern_values_and_offsets_24_loop; rw [loop]
    simp [pattern_values_and_offsets_24_loop.body, hstop]
  | succ rem ih =>
    have hilt : i.val < 10 := by omega
    have hcond : i < 10#usize := hilt
    have him1 : (Usize.wrapping_sub i 1#usize).val = i.val - 1 := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨prev, hprev, cprev, vprev⟩ := hpre (i.val - 1) (by omega)
    obtain ⟨q1, eq1, cq1, vq1⟩ := prepared_mul p_lam prev hp cprev
    obtain ⟨a, ea, ga_eq, ga_ne⟩ := array_update_ok powers i q1 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hip1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hpre1 : ∀ k < (Usize.wrapping_add i 1#usize).val,
        ∃ q, a.val[k]? = some q ∧ CanonF q ∧ absF q = absF p_lam.value ^ (k + 1) := by
      intro k hk; rw [hip1] at hk
      by_cases hke : k = i.val
      · subst hke
        refine ⟨q1, ga_eq, cq1, ?_⟩
        rw [vq1, vprev, show i.val - 1 + 1 = i.val by omega, pow_succ]
      · rw [ga_ne k hke]; exact hpre k (by omega)
    obtain ⟨out, eout, hout⟩ := ih a (Usize.wrapping_add i 1#usize) (by omega) (by omega) hpre1 (by omega)
    refine ⟨out, ?_, hout⟩
    have hbody : pattern_values_and_offsets_24_loop.body p_lam powers i =
        Result.ok (ControlFlow.cont (a, Usize.wrapping_add i 1#usize)) := by
      simp only [pattern_values_and_offsets_24_loop.body, hcond, ↓reduceIte, bind_lift,
        array_index_of_getElem? powers (Usize.wrapping_sub i 1#usize) (by rw [him1]; exact hprev),
        eq1, ea, bind_ok]
    unfold pattern_values_and_offsets_24_loop; rw [loop]; simp only [hbody, bind_ok]; exact eout

theorem pattern_values_and_offsets_24_refines (z : Array Quintic 24#usize) (zf : ℕ → F)
    (hz : ∀ k < 24, ∃ q, z.val[k]? = some q ∧ CanonF q ∧ absF q = zf k)
    (lam : Quintic) (clam : CanonF lam) :
    ∃ out oh ot, pattern_values_and_offsets_24 z lam = Result.ok (out, oh, ot) ∧
      (∀ p < 16, ∃ q, out.val[p]? = some q ∧ CanonF q ∧ absF q = patEval zf (absF lam) p) ∧
      CanonF oh ∧ absF oh = offHeadEval (absF lam) ∧
      CanonF ot ∧ absF ot = offTailEval (absF lam) := by
  obtain ⟨p_lam, ep_lam, vp_lam, hp_lam⟩ := build_multiplier lam clam
  obtain ⟨p0, ep0, gp0_eq, gp0_ne⟩ := array_update_ok (Array.repeat 10#usize Quintic.ZERO) 0#usize lam (by decide)
  obtain ⟨pw, epw, hpw⟩ := pattern_powers_loop_refines p_lam hp_lam p0 1#usize (by decide) (by decide)
    (fun k hk => by
      have hk0 : k = 0 := by simp only [UScalar.ofNatCore_val_eq] at hk; omega
      subst hk0; exact ⟨lam, gp0_eq, clam, by rw [vp_lam, pow_one]⟩)
  have hpw' : ∀ k < 10, ∃ q, pw.val[k]? = some q ∧ CanonF q ∧ absF q = absF lam ^ (k + 1) := fun k hk => by
    obtain ⟨q, hq, cq, vq⟩ := hpw k hk; exact ⟨q, hq, cq, by rw [vq, vp_lam]⟩
  obtain ⟨oh, ot, eroff, coh, voh, cot, vot⟩ := recipient_salt_offsets_refines pw (absF lam) hpw'
  have rpw (k : Usize) (hk : k.val < 10) :
      ∃ q, Array.index_usize pw k = Result.ok q ∧ CanonF q ∧ absF q = absF lam ^ (k.val + 1) := by
    obtain ⟨q, hq, cq, vq⟩ := hpw' k.val hk
    exact ⟨q, array_index_of_getElem? pw k hq, cq, vq⟩
  have rz (k : Usize) (hk : k.val < 24) :
      ∃ q, Array.index_usize z k = Result.ok q ∧ CanonF q ∧ absF q = zf k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hz k.val hk
    exact ⟨q, array_index_of_getElem? z k hq, cq, vq⟩
  obtain ⟨z0, ez0, cz0, vz0⟩ := rz 0#usize (by decide)
  obtain ⟨lz0, elz0, clz0, vlz0⟩ := prepared_mul p_lam z0 hp_lam cz0
  obtain ⟨z1, ez1, cz1, vz1⟩ := rz 1#usize (by decide)
  obtain ⟨lz1, elz1, clz1, vlz1⟩ := prepared_mul p_lam z1 hp_lam cz1
  obtain ⟨z2, ez2, cz2, vz2⟩ := rz 2#usize (by decide)
  obtain ⟨lz2, elz2, clz2, vlz2⟩ := prepared_mul p_lam z2 hp_lam cz2
  obtain ⟨z6, ez6, cz6, vz6⟩ := rz 6#usize (by decide)
  obtain ⟨lz6, elz6, clz6, vlz6⟩ := prepared_mul p_lam z6 hp_lam cz6
  obtain ⟨z9, ez9, cz9, vz9⟩ := rz 9#usize (by decide)
  obtain ⟨lz9, elz9, clz9, vlz9⟩ := prepared_mul p_lam z9 hp_lam cz9
  obtain ⟨z10, ez10, cz10, vz10⟩ := rz 10#usize (by decide)
  obtain ⟨lz10, elz10, clz10, vlz10⟩ := prepared_mul p_lam z10 hp_lam cz10
  obtain ⟨z12, ez12, cz12, vz12⟩ := rz 12#usize (by decide)
  obtain ⟨lz12, elz12, clz12, vlz12⟩ := prepared_mul p_lam z12 hp_lam cz12
  obtain ⟨d, ed, hd⟩ := dense_init
  obtain ⟨pw1, epw1, cpw1, vpw1⟩ := rpw 1#usize (by decide)
  obtain ⟨z3, ez3, cz3, vz3⟩ := rz 3#usize (by decide)
  obtain ⟨d1, ed1, hd1⟩ := dense_step hd (by decide) cpw1 cz3
  obtain ⟨pw2, epw2, cpw2, vpw2⟩ := rpw 2#usize (by decide)
  obtain ⟨z4, ez4, cz4, vz4⟩ := rz 4#usize (by decide)
  obtain ⟨d2, ed2, hd2⟩ := dense_step hd1 (by decide) cpw2 cz4
  obtain ⟨pw3, epw3, cpw3, vpw3⟩ := rpw 3#usize (by decide)
  obtain ⟨z5, ez5, cz5, vz5⟩ := rz 5#usize (by decide)
  obtain ⟨d3, ed3, hd3⟩ := dense_step hd2 (by decide) cpw3 cz5
  obtain ⟨q13, eq13, cq13, vq13⟩ := dense_done hd3
  obtain ⟨w2_4, ew2_4, cw2_4, vw2_4⟩ := f_add lz2 q13 clz2 cq13
  obtain ⟨pw4, epw4, cpw4, vpw4⟩ := rpw 4#usize (by decide)
  obtain ⟨d4, ed4, hd4⟩ := dense_step hd (by decide) cpw4 cz6
  obtain ⟨pw5, epw5, cpw5, vpw5⟩ := rpw 5#usize (by decide)
  obtain ⟨z7, ez7, cz7, vz7⟩ := rz 7#usize (by decide)
  obtain ⟨d5, ed5, hd5⟩ := dense_step hd4 (by decide) cpw5 cz7
  obtain ⟨pw6, epw6, cpw6, vpw6⟩ := rpw 6#usize (by decide)
  obtain ⟨z8, ez8, cz8, vz8⟩ := rz 8#usize (by decide)
  obtain ⟨d6, ed6, hd6⟩ := dense_step hd5 (by decide) cpw6 cz8
  obtain ⟨pw7, epw7, cpw7, vpw7⟩ := rpw 7#usize (by decide)
  obtain ⟨d7, ed7, hd7⟩ := dense_step hd6 (by decide) cpw7 cz9
  obtain ⟨w2_tail, ew2_tail, cw2_tail, vw2_tail⟩ := dense_done hd7
  obtain ⟨pw8, epw8, cpw8, vpw8⟩ := rpw 8#usize (by decide)
  obtain ⟨t9, et9, ct9, vt9⟩ := f_mul pw8 z10 cpw8 cz10
  obtain ⟨pw9, epw9, cpw9, vpw9⟩ := rpw 9#usize (by decide)
  obtain ⟨z11, ez11, cz11, vz11⟩ := rz 11#usize (by decide)
  obtain ⟨t10, et10, ct10, vt10⟩ := f_mul pw9 z11 cpw9 cz11
  obtain ⟨q23, eq23, cq23, vq23⟩ := f_add w2_4 w2_tail cw2_4 cw2_tail
  obtain ⟨w2_pre, ew2_pre, cw2_pre, vw2_pre⟩ := f_add q23 t9 cq23 ct9
  obtain ⟨w2, ew2, cw2, vw2⟩ := f_add w2_pre t10 cw2_pre ct10
  obtain ⟨q24, eq24, cq24, vq24⟩ := f_add z1 w2_pre cz1 cw2_pre
  obtain ⟨w1, ew1, cw1, vw1⟩ := prepared_mul p_lam q24 hp_lam cq24
  obtain ⟨q25, eq25, cq25, vq25⟩ := f_add z1 w2_4 cz1 cw2_4
  obtain ⟨q26, eq26, cq26, vq26⟩ := prepared_mul p_lam q25 hp_lam cq25
  obtain ⟨q27, eq27, cq27, vq27⟩ := f_add z0 q26 cz0 cq26
  obtain ⟨w0_6, ew0_6, cw0_6, vw0_6⟩ := prepared_mul p_lam q27 hp_lam cq27
  obtain ⟨q28, eq28, cq28, vq28⟩ := f_mul pw1 w2_tail cpw1 cw2_tail
  obtain ⟨w0, ew0, cw0, vw0⟩ := f_add w0_6 q28 cw0_6 cq28
  obtain ⟨d8, ed8, hd8⟩ := dense_step hd (by decide) cpw1 cz11
  obtain ⟨d9, ed9, hd9⟩ := dense_step hd8 (by decide) cpw2 cz12
  obtain ⟨z13, ez13, cz13, vz13⟩ := rz 13#usize (by decide)
  obtain ⟨d10, ed10, hd10⟩ := dense_step hd9 (by decide) cpw3 cz13
  obtain ⟨q30, eq30, cq30, vq30⟩ := dense_done hd10
  obtain ⟨w10_4, ew10_4, cw10_4, vw10_4⟩ := f_add lz10 q30 clz10 cq30
  obtain ⟨pw0, epw0, cpw0, vpw0⟩ := rpw 0#usize (by decide)
  obtain ⟨z14, ez14, cz14, vz14⟩ := rz 14#usize (by decide)
  obtain ⟨d11, ed11, hd11⟩ := dense_step hd (by decide) cpw0 cz14
  obtain ⟨z15, ez15, cz15, vz15⟩ := rz 15#usize (by decide)
  obtain ⟨d12, ed12, hd12⟩ := dense_step hd11 (by decide) cpw1 cz15
  obtain ⟨z16, ez16, cz16, vz16⟩ := rz 16#usize (by decide)
  obtain ⟨d13, ed13, hd13⟩ := dense_step hd12 (by decide) cpw2 cz16
  obtain ⟨z17, ez17, cz17, vz17⟩ := rz 17#usize (by decide)
  obtain ⟨d14, ed14, hd14⟩ := dense_step hd13 (by decide) cpw3 cz17
  obtain ⟨w14_4, ew14_4, cw14_4, vw14_4⟩ := dense_done hd14
  obtain ⟨z18, ez18, cz18, vz18⟩ := rz 18#usize (by decide)
  obtain ⟨d15, ed15, hd15⟩ := dense_step hd (by decide) cpw0 cz18
  obtain ⟨z19, ez19, cz19, vz19⟩ := rz 19#usize (by decide)
  obtain ⟨d16, ed16, hd16⟩ := dense_step hd15 (by decide) cpw1 cz19
  obtain ⟨w18_2, ew18_2, cw18_2, vw18_2⟩ := dense_done hd16
  obtain ⟨z20, ez20, cz20, vz20⟩ := rz 20#usize (by decide)
  obtain ⟨d17, ed17, hd17⟩ := dense_step hd (by decide) cpw0 cz20
  obtain ⟨z21, ez21, cz21, vz21⟩ := rz 21#usize (by decide)
  obtain ⟨d18, ed18, hd18⟩ := dense_step hd17 (by decide) cpw1 cz21
  obtain ⟨z22, ez22, cz22, vz22⟩ := rz 22#usize (by decide)
  obtain ⟨d19, ed19, hd19⟩ := dense_step hd18 (by decide) cpw2 cz22
  obtain ⟨z23, ez23, cz23, vz23⟩ := rz 23#usize (by decide)
  obtain ⟨d20, ed20, hd20⟩ := dense_step hd19 (by decide) cpw3 cz23
  obtain ⟨tail4, etail4, ctail4, vtail4⟩ := dense_done hd20
  obtain ⟨d21, ed21, hd21⟩ := dense_step hd (by decide) cpw3 cw14_4
  obtain ⟨d22, ed22, hd22⟩ := dense_step hd21 (by decide) cpw7 cw18_2
  obtain ⟨q42, eq42, cq42, vq42⟩ := dense_done hd22
  obtain ⟨w10, ew10, cw10, vw10⟩ := f_add w10_4 q42 cw10_4 cq42
  obtain ⟨q43, eq43, cq43, vq43⟩ := f_mul pw1 tail4 cpw1 ctail4
  obtain ⟨w18_6, ew18_6, cw18_6, vw18_6⟩ := f_add w18_2 q43 cw18_2 cq43
  obtain ⟨lam20, elam20, clam20, vlam20⟩ := f_square pw9 cpw9
  obtain ⟨d23, ed23, hd23⟩ := dense_step hd (by decide) cpw9 cw10
  obtain ⟨d24, ed24, hd24⟩ := dense_step hd23 (by decide) clam20 ctail4
  obtain ⟨q44, eq44, cq44, vq44⟩ := dense_done hd24
  obtain ⟨full24, efull24, cfull24, vfull24⟩ := f_add w0 q44 cw0 cq44
  refine ⟨Array.make 16#usize [full24, w0, w1, w2, w10, w10_4, w0_6, lz0, lz1, lz2, lz6, lz10, lz12, w14_4, w18_6, lz9],
    oh, ot, ?_, ?_, coh, voh, cot, vot⟩
  · unfold pattern_values_and_offsets_24
    simp only [ep_lam, ep0, epw, eroff, ez0, elz0, ez1, elz1, ez2, elz2, ez6, elz6, ez9, elz9,
      ez10, elz10, ez12, elz12, ed, epw1, ez3, ed1, epw2, ez4, ed2, epw3, ez5, ed3, eq13, ew2_4,
      epw4, ed4, epw5, ez7, ed5, epw6, ez8, ed6, epw7, ed7, ew2_tail, epw8, et9,
      epw9, ez11, et10, eq23, ew2_pre, ew2, eq24, ew1, eq25, eq26, eq27, ew0_6, eq28, ew0,
      bind_ok]
    simp only [ed8, ed9, ez13, ed10, eq30, ew10_4, epw0, ez14, ed11, ez15, ed12, ez16, ed13,
      ez17, ed14, ew14_4, ez18, ed15, ez19, ed16, ew18_2, ez20, ed17, ez21, ed18,
      ez22, ed19, ez23, ed20, etail4, ed21, ed22, eq42, ew10, eq43, ew18_6, elam20, ed23, ed24,
      eq44, efull24, bind_ok]
    rfl
  · simp only [UScalar.ofNatCore_val_eq] at vz0 vz1 vz2 vz3 vz4 vz5 vz6 vz7 vz8 vz9 vz10 vz11 vz12 vz13 vz14 vz15 vz16 vz17 vz18 vz19 vz20 vz21 vz22 vz23 vpw0 vpw1 vpw2 vpw3 vpw4 vpw5 vpw6 vpw7 vpw8 vpw9
    have hlz0 : absF lz0 = absF lam * zf 0 := by rw [vlz0, vp_lam, vz0]; ring
    have hlz1 : absF lz1 = absF lam * zf 1 := by rw [vlz1, vp_lam, vz1]; ring
    have hlz2 : absF lz2 = absF lam * zf 2 := by rw [vlz2, vp_lam, vz2]; ring
    have hlz6 : absF lz6 = absF lam * zf 6 := by rw [vlz6, vp_lam, vz6]; ring
    have hlz9 : absF lz9 = absF lam * zf 9 := by rw [vlz9, vp_lam, vz9]; ring
    have hlz10 : absF lz10 = absF lam * zf 10 := by rw [vlz10, vp_lam, vz10]; ring
    have hlz12 : absF lz12 = absF lam * zf 12 := by rw [vlz12, vp_lam, vz12]; ring
    have hw2_4 : absF w2_4 = absF lam * (zf 2 + zf 3 * absF lam + zf 4 * absF lam ^ 2 + zf 5 * absF lam ^ 3) := by
      rw [vw2_4, hlz2, vq13, vpw1, vpw2, vpw3, vz3, vz4, vz5]; ring
    have hw2_t : absF w2_tail = absF lam ^ 5 * (zf 6 + zf 7 * absF lam + zf 8 * absF lam ^ 2 + zf 9 * absF lam ^ 3) := by
      rw [vw2_tail, vpw4, vpw5, vpw6, vpw7, vz6, vz7, vz8, vz9]; ring
    have hw2_p : absF w2_pre = absF lam * (zf 2 + zf 3 * absF lam + zf 4 * absF lam ^ 2 + zf 5 * absF lam ^ 3 +
        zf 6 * absF lam ^ 4 + zf 7 * absF lam ^ 5 + zf 8 * absF lam ^ 6 + zf 9 * absF lam ^ 7 +
        zf 10 * absF lam ^ 8) := by
      rw [vw2_pre, vq23, hw2_4, hw2_t, vt9, vpw8, vz10]; ring
    have hw2_e : absF w2 = absF lam * (zf 2 + zf 3 * absF lam + zf 4 * absF lam ^ 2 + zf 5 * absF lam ^ 3 +
        zf 6 * absF lam ^ 4 + zf 7 * absF lam ^ 5 + zf 8 * absF lam ^ 6 + zf 9 * absF lam ^ 7 +
        zf 10 * absF lam ^ 8 + zf 11 * absF lam ^ 9) := by
      rw [vw2, hw2_p, vt10, vpw9, vz11]; ring
    have hw1_e : absF w1 = absF lam * (zf 1 + zf 2 * absF lam + zf 3 * absF lam ^ 2 + zf 4 * absF lam ^ 3 +
        zf 5 * absF lam ^ 4 + zf 6 * absF lam ^ 5 + zf 7 * absF lam ^ 6 + zf 8 * absF lam ^ 7 +
        zf 9 * absF lam ^ 8 + zf 10 * absF lam ^ 9) := by
      rw [vw1, vp_lam, vq24, vz1, hw2_p]; ring
    have hw0_6_e : absF w0_6 = absF lam * (zf 0 + zf 1 * absF lam + zf 2 * absF lam ^ 2 + zf 3 * absF lam ^ 3 +
        zf 4 * absF lam ^ 4 + zf 5 * absF lam ^ 5) := by
      rw [vw0_6, vp_lam, vq27, vz0, vq26, vp_lam, vq25, vz1, hw2_4]; ring
    have hw0_e : absF w0 = absF lam * (zf 0 + zf 1 * absF lam + zf 2 * absF lam ^ 2 + zf 3 * absF lam ^ 3 +
        zf 4 * absF lam ^ 4 + zf 5 * absF lam ^ 5 + zf 6 * absF lam ^ 6 + zf 7 * absF lam ^ 7 +
        zf 8 * absF lam ^ 8 + zf 9 * absF lam ^ 9) := by
      rw [vw0, hw0_6_e, vq28, vpw1, hw2_t]; ring
    have hw10_4_e : absF w10_4 = absF lam * (zf 10 + zf 11 * absF lam + zf 12 * absF lam ^ 2 + zf 13 * absF lam ^ 3) := by
      rw [vw10_4, hlz10, vq30, vpw1, vpw2, vpw3, vz11, vz12, vz13]; ring
    have hw14_4_e : absF w14_4 = absF lam * (zf 14 + zf 15 * absF lam + zf 16 * absF lam ^ 2 + zf 17 * absF lam ^ 3) := by
      rw [vw14_4, vpw0, vpw1, vpw2, vpw3, vz14, vz15, vz16, vz17]; ring
    have hw18_2_e : absF w18_2 = absF lam * (zf 18 + zf 19 * absF lam) := by
      rw [vw18_2, vpw0, vpw1, vz18, vz19]; ring
    have ht4_e : absF tail4 = absF lam * (zf 20 + zf 21 * absF lam + zf 22 * absF lam ^ 2 + zf 23 * absF lam ^ 3) := by
      rw [vtail4, vpw0, vpw1, vpw2, vpw3, vz20, vz21, vz22, vz23]; ring
    have hw10_e : absF w10 = absF lam * (zf 10 + zf 11 * absF lam + zf 12 * absF lam ^ 2 + zf 13 * absF lam ^ 3 +
        zf 14 * absF lam ^ 4 + zf 15 * absF lam ^ 5 + zf 16 * absF lam ^ 6 + zf 17 * absF lam ^ 7 +
        zf 18 * absF lam ^ 8 + zf 19 * absF lam ^ 9) := by
      rw [vw10, hw10_4_e, vq42, vpw3, hw14_4_e, vpw7, hw18_2_e]; ring
    have hw18_6_e : absF w18_6 = absF lam * (zf 18 + zf 19 * absF lam + zf 20 * absF lam ^ 2 +
        zf 21 * absF lam ^ 3 + zf 22 * absF lam ^ 4 + zf 23 * absF lam ^ 5) := by
      rw [vw18_6, hw18_2_e, vq43, vpw1, ht4_e]; ring
    have hfull_e : absF full24 = absF lam * (zf 0 + zf 1 * absF lam + zf 2 * absF lam ^ 2 + zf 3 * absF lam ^ 3 +
        zf 4 * absF lam ^ 4 + zf 5 * absF lam ^ 5 + zf 6 * absF lam ^ 6 + zf 7 * absF lam ^ 7 +
        zf 8 * absF lam ^ 8 + zf 9 * absF lam ^ 9 + zf 10 * absF lam ^ 10 + zf 11 * absF lam ^ 11 +
        zf 12 * absF lam ^ 12 + zf 13 * absF lam ^ 13 + zf 14 * absF lam ^ 14 + zf 15 * absF lam ^ 15 +
        zf 16 * absF lam ^ 16 + zf 17 * absF lam ^ 17 + zf 18 * absF lam ^ 18 + zf 19 * absF lam ^ 19 +
        zf 20 * absF lam ^ 20 + zf 21 * absF lam ^ 21 + zf 22 * absF lam ^ 22 + zf 23 * absF lam ^ 23) := by
      rw [vfull24, hw0_e, vq44, vpw9, hw10_e, vlam20, vpw9, ht4_e]; ring
    intro p hp
    interval_cases p
    · exact ⟨full24, rfl, cfull24, by
        rw [hfull_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨w0, rfl, cw0, by
        rw [hw0_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨w1, rfl, cw1, by
        rw [hw1_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨w2, rfl, cw2, by
        rw [hw2_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨w10, rfl, cw10, by
        rw [hw10_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨w10_4, rfl, cw10_4, by
        rw [hw10_4_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨w0_6, rfl, cw0_6, by
        rw [hw0_6_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨lz0, rfl, clz0, by rw [hlz0]; unfold patEval patSpec; simp⟩
    · exact ⟨lz1, rfl, clz1, by rw [hlz1]; unfold patEval patSpec; simp⟩
    · exact ⟨lz2, rfl, clz2, by rw [hlz2]; unfold patEval patSpec; simp⟩
    · exact ⟨lz6, rfl, clz6, by rw [hlz6]; unfold patEval patSpec; simp⟩
    · exact ⟨lz10, rfl, clz10, by rw [hlz10]; unfold patEval patSpec; simp⟩
    · exact ⟨lz12, rfl, clz12, by rw [hlz12]; unfold patEval patSpec; simp⟩
    · exact ⟨w14_4, rfl, cw14_4, by
        rw [hw14_4_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨w18_6, rfl, cw18_6, by
        rw [hw18_6_e]; unfold patEval patSpec
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring⟩
    · exact ⟨lz9, rfl, clz9, by rw [hlz9]; unfold patEval patSpec; simp⟩

/-! ## Section 3: Static copy-table correspondence with `Payment.Pin3.edges` -/

private def glOff (g : ℕ) : ℕ := (GL_OFFSETS.val[g]?.getD 0#usize).val
private def glLoc (c : ℕ) : ℕ := (GL_LOCALS.val[c]?.getD 0#u8).val
private def gplOff (g : ℕ) : ℕ := (GPL_OFFSETS.val[g]?.getD 0#usize).val
private def gplLoc (pc : ℕ) : ℕ := (GPL_LOCALS.val[pc]?.getD 0#u8).val
private def gplPat (pc : ℕ) : ℕ := (GPL_PATS.val[pc]?.getD 0#u8).val
private def tagOff (c : ℕ) : ℕ := (TAG_OFFSETS.val[c]?.getD 0#u16).val
private def tagBlk (t : ℕ) : ℕ := (TAG_BLOCKS.val[t]?.getD 0#u8).val
private def tagVal (t : ℕ) : ℕ := (TAG_VALS.val[t]?.getD 0#u32).val

private def checkLink (i : ℕ) : Bool :=
  match COPY_LINKS_24.val[i]?, Payment.Pin3.edges[i]? with
  | some lk, some ed =>
    lk.tag.val == 1140850688 + i &&
    lk.wk.val == ed.kind && lk.wk.val < 5 &&
    lk.wl.val == ed.level && lk.wl.val < 64 &&
    lk.p_row.val == ed.src.r && lk.p_row.val < 1024 &&
    lk.p_slot.val == ed.src.slot && lk.p_slot.val < 2 &&
    lk.p_pat.val < 16 && patSpec lk.p_pat.val == (ed.src.start, ed.src.width) &&
    ed.src.start + ed.src.width ≤ 24 &&
    lk.p_gl.val < 15 &&
    glOff lk.p_slot.val ≤ lk.p_gl.val && lk.p_gl.val < glOff (lk.p_slot.val + 1) &&
    glLoc lk.p_gl.val == lk.p_row.val % 16 &&
    lk.p_gpl.val < 28 &&
    gplOff lk.p_slot.val ≤ lk.p_gpl.val && lk.p_gpl.val < gplOff (lk.p_slot.val + 1) &&
    gplLoc lk.p_gpl.val == lk.p_row.val % 16 &&
    gplPat lk.p_gpl.val == lk.p_pat.val &&
    lk.c_row.val == ed.dst.r && lk.c_row.val < 1024 &&
    lk.c_slot.val == ed.dst.slot && lk.c_slot.val < 2 &&
    lk.c_pat.val < 16 && patSpec lk.c_pat.val == (ed.dst.start, ed.dst.width) &&
    ed.dst.start + ed.dst.width ≤ 24 &&
    15 ≤ lk.c_gl.val && lk.c_gl.val < 32 &&
    glOff (2 + lk.c_slot.val) ≤ lk.c_gl.val && lk.c_gl.val < glOff (2 + lk.c_slot.val + 1) &&
    glLoc lk.c_gl.val == lk.c_row.val % 16 &&
    28 ≤ lk.c_gpl.val && lk.c_gpl.val < 51 &&
    gplOff (2 + lk.c_slot.val) ≤ lk.c_gpl.val && lk.c_gpl.val < gplOff (2 + lk.c_slot.val + 1) &&
    gplLoc lk.c_gpl.val == lk.c_row.val % 16 &&
    gplPat lk.c_gpl.val == lk.c_pat.val
  | _, _ => false

private def checkTagGroup (c : ℕ) : Bool :=
  let t0 := tagOff c
  let t1 := tagOff (c + 1)
  t0 ≤ t1 && t1 ≤ 278 && t1 - t0 ≤ 52 &&
  let got := (List.range (t1 - t0)).map (fun d => (tagBlk (t0 + d), tagVal (t0 + d)))
  let exp :=
    if c < 15 then
      (List.range 139).filterMap (fun i =>
        match COPY_LINKS_24.val[i]? with
        | some lk => if lk.p_gl.val == c then some (lk.p_row.val / 16, lk.tag.val) else none
        | none => none)
    else
      (List.range 139).filterMap (fun i =>
        match COPY_LINKS_24.val[i]? with
        | some lk => if lk.c_gl.val == c then some (lk.c_row.val / 16, lk.tag.val) else none
        | none => none)
  got == exp

private theorem tables_basic_ok :
    N_GL = 32#usize ∧ N_SCRATCH = 83#usize ∧ COPY_LINKS_24_COUNT = 139#usize ∧
    COPY_PATTERNS_24_COUNT = 16#usize ∧
    glOff 0 = 0 ∧ glOff 1 = 9 ∧ glOff 2 = 15 ∧ glOff 3 = 27 ∧ glOff 4 = 32 ∧
    gplOff 0 = 0 ∧ gplOff 1 = 19 ∧ gplOff 2 = 28 ∧ gplOff 3 = 45 ∧ gplOff 4 = 51 ∧
    (List.range 32).all (fun c => glLoc c < 16) = true ∧
    (List.range 51).all (fun pc => gplLoc pc < 16 && gplPat pc < 16) = true ∧
    (List.range 278).all (fun t => tagBlk t < 64 && 1140850688 ≤ tagVal t && tagVal t < 1140850827) = true := by
  unfold N_GL N_SCRATCH COPY_LINKS_24_COUNT COPY_PATTERNS_24_COUNT
    glOff gplOff glLoc gplLoc gplPat tagBlk tagVal
    GL_OFFSETS GPL_OFFSETS GL_LOCALS GPL_LOCALS GPL_PATS TAG_BLOCKS TAG_VALS
  decide

private theorem links_all_ok : (List.range 139).all checkLink = true := by
  unfold checkLink glOff glLoc gplOff gplLoc gplPat patSpec
    COPY_LINKS_24 Payment.Pin3.edges Payment.edges GL_OFFSETS GL_LOCALS GPL_OFFSETS GPL_LOCALS GPL_PATS
  decide

private theorem tags_all_ok : (List.range 32).all checkTagGroup = true := by
  unfold checkTagGroup tagOff tagBlk tagVal
    TAG_OFFSETS TAG_BLOCKS TAG_VALS COPY_LINKS_24
  decide

private def linkAt (i : Fin 139) : CopyLink24 :=
  COPY_LINKS_24.val[i.val]'(by rw [COPY_LINKS_24.property]; exact i.isLt)

private theorem link_ok (i : Fin 139) : checkLink i.val = true := by
  have h := List.all_eq_true.mp links_all_ok i.val (List.mem_range.mpr i.isLt)
  exact h

private structure LinkProps (i : Fin 139) : Prop where
  tag : (linkAt i).tag.val = 1140850688 + i.val
  wk : (linkAt i).wk.val = (Payment.Pin3.edge i).kind
  wk_lt : (linkAt i).wk.val < 5
  wl : (linkAt i).wl.val = (Payment.Pin3.edge i).level
  wl_lt : (linkAt i).wl.val < 64
  p_row : (linkAt i).p_row.val = (Payment.Pin3.edge i).src.r
  p_row_lt : (linkAt i).p_row.val < 1024
  p_slot : (linkAt i).p_slot.val = (Payment.Pin3.edge i).src.slot
  p_slot_lt : (linkAt i).p_slot.val < 2
  p_pat_lt : (linkAt i).p_pat.val < 16
  p_pat_spec : patSpec (linkAt i).p_pat.val = ((Payment.Pin3.edge i).src.start, (Payment.Pin3.edge i).src.width)
  p_end_le : (Payment.Pin3.edge i).src.start + (Payment.Pin3.edge i).src.width ≤ 24
  p_gl_lt : (linkAt i).p_gl.val < 15
  p_gl_lo : glOff (linkAt i).p_slot.val ≤ (linkAt i).p_gl.val
  p_gl_hi : (linkAt i).p_gl.val < glOff ((linkAt i).p_slot.val + 1)
  p_gl_loc : glLoc (linkAt i).p_gl.val = (linkAt i).p_row.val % 16
  p_gpl_lt : (linkAt i).p_gpl.val < 28
  p_gpl_lo : gplOff (linkAt i).p_slot.val ≤ (linkAt i).p_gpl.val
  p_gpl_hi : (linkAt i).p_gpl.val < gplOff ((linkAt i).p_slot.val + 1)
  p_gpl_loc : gplLoc (linkAt i).p_gpl.val = (linkAt i).p_row.val % 16
  p_gpl_pat : gplPat (linkAt i).p_gpl.val = (linkAt i).p_pat.val
  c_row : (linkAt i).c_row.val = (Payment.Pin3.edge i).dst.r
  c_row_lt : (linkAt i).c_row.val < 1024
  c_slot : (linkAt i).c_slot.val = (Payment.Pin3.edge i).dst.slot
  c_slot_lt : (linkAt i).c_slot.val < 2
  c_pat_lt : (linkAt i).c_pat.val < 16
  c_pat_spec : patSpec (linkAt i).c_pat.val = ((Payment.Pin3.edge i).dst.start, (Payment.Pin3.edge i).dst.width)
  c_end_le : (Payment.Pin3.edge i).dst.start + (Payment.Pin3.edge i).dst.width ≤ 24
  c_gl_ge : 15 ≤ (linkAt i).c_gl.val
  c_gl_lt : (linkAt i).c_gl.val < 32
  c_gl_lo : glOff (2 + (linkAt i).c_slot.val) ≤ (linkAt i).c_gl.val
  c_gl_hi : (linkAt i).c_gl.val < glOff (2 + (linkAt i).c_slot.val + 1)
  c_gl_loc : glLoc (linkAt i).c_gl.val = (linkAt i).c_row.val % 16
  c_gpl_ge : 28 ≤ (linkAt i).c_gpl.val
  c_gpl_lt : (linkAt i).c_gpl.val < 51
  c_gpl_lo : gplOff (2 + (linkAt i).c_slot.val) ≤ (linkAt i).c_gpl.val
  c_gpl_hi : (linkAt i).c_gpl.val < gplOff (2 + (linkAt i).c_slot.val + 1)
  c_gpl_loc : gplLoc (linkAt i).c_gpl.val = (linkAt i).c_row.val % 16
  c_gpl_pat : gplPat (linkAt i).c_gpl.val = (linkAt i).c_pat.val

private theorem link_props (i : Fin 139) : LinkProps i := by
  have hc := link_ok i
  have hl1 : i.val < COPY_LINKS_24.val.length := by rw [COPY_LINKS_24.property]; exact i.isLt
  have hl2 : i.val < Payment.Pin3.edges.length := by rw [Payment.Pin3.length_edges]; exact i.isLt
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
    ∑ i : Fin 139, if i.val < idx ∧ Payment.Pin3.enabled s i = true ∧ (linkAt i).p_gl.val = k then
      Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0
  else if k < 32 then
    ∑ i : Fin 139, if i.val < idx ∧ Payment.Pin3.enabled s i = true ∧ (linkAt i).c_gl.val = k then
      Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0
  else if k < 60 then
    ∑ i : Fin 139, if i.val < idx ∧ 32 + (linkAt i).p_gpl.val = k then
      Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0
  else
    ∑ i : Fin 139, if i.val < idx ∧ 32 + (linkAt i).c_gpl.val = k then
      Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0

private def ScratchRawOK (v : alloc.vec.Vec (Array U64 5#usize)) (s : Payment.Statement)
    (x : Fin 10 → F) (idx : ℕ) : Prop :=
  v.val.length = 83 ∧
  ∀ k < 83, ∃ a, v.val[k]? = some a ∧ RawSumOK a (idx * 2147483647) (scratchVal s x idx k)

private theorem loop0_refines (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x)
    (append_index : U64) (variant : Variant24) (s : Payment.Statement)
    (hidx : append_index.val = s.appendIndex)
    (hvar : match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false)
    (sr : alloc.vec.Vec (Array U64 5#usize)) (idx : Usize) (hi : idx.val ≤ 139)
    (hsr : ScratchRawOK sr s x idx.val) :
    ∃ sr', evaluate_pair_with_selectors_24_loop0 sel append_index variant sr idx = Result.ok (sel, sr') ∧
      ScratchRawOK sr' s x 139 := by
  have hS := usize_size_ge
  obtain ⟨hNgl, hNscr, hCnt, _⟩ := tables_basic_ok
  induction hd : 139 - idx.val generalizing sr idx with
  | zero =>
    have h169 : idx.val = 139 := by omega
    have hstop : ¬ (idx < COPY_LINKS_24_COUNT) := by
      rw [hCnt]; change ¬ (idx.val < 139); omega
    refine ⟨sr, ?_, by rw [h169] at hsr; exact hsr⟩
    unfold evaluate_pair_with_selectors_24_loop0; rw [loop]
    simp [evaluate_pair_with_selectors_24_loop0.body, hstop]
  | succ rem ih =>
    have hilt : idx.val < 139 := by omega
    have hcond : idx < COPY_LINKS_24_COUNT := by rw [hCnt]; exact hilt
    let fi : Fin 139 := ⟨idx.val, hilt⟩
    let lk := linkAt fi
    have hlk_get : COPY_LINKS_24.val[idx.val]? = some lk := by
      have hl : idx.val < COPY_LINKS_24.val.length := by rw [COPY_LINKS_24.property]; exact hilt
      exact List.getElem?_eq_getElem hl
    have hlk_read : Array.index_usize COPY_LINKS_24 idx = Result.ok lk :=
      array_index_of_getElem? COPY_LINKS_24 idx hlk_get
    have hp := link_props fi
    have hp_row_lt : lk.p_row.val < 1024 := hp.p_row_lt
    have hc_row_lt : lk.c_row.val < 1024 := hp.c_row_lt
    have hp_gl_lt : lk.p_gl.val < 15 := hp.p_gl_lt
    have hc_gl_ge : 15 ≤ lk.c_gl.val := hp.c_gl_ge
    have hc_gl_lt : lk.c_gl.val < 32 := hp.c_gl_lt
    have hp_gpl_lt : lk.p_gpl.val < 28 := hp.p_gpl_lt
    have hc_gpl_ge : 28 ≤ lk.c_gpl.val := hp.c_gpl_ge
    have hc_gpl_lt : lk.c_gpl.val < 51 := hp.c_gpl_lt
    have hact_eq : link_weight_24 lk.wk lk.wl append_index variant = Result.ok (Payment.Pin3.enabled s fi) := by
      rw [link_weight_24_refines lk.wk lk.wl append_index variant s hidx hvar hp.wk_lt hp.wl_lt]
      congr 1; unfold Payment.Pin3.enabled; dsimp only [lk]; rw [← hp.wk, ← hp.wl]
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
        (if Payment.Pin3.enabled s fi then do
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
        sr1.val.length = 83 ∧
        (∀ k < 83, ∃ a, sr1.val[k]? = some a ∧
          if k < 32 then RawSumOK a ((idx.val + 1) * 2147483647) (scratchVal s x (idx.val + 1) k)
          else RawSumOK a (idx.val * 2147483647) (scratchVal s x idx.val k)) := by
      have hsplit_gl (k : ℕ) (hk : k < 32) :
          scratchVal s x (idx.val + 1) k = scratchVal s x idx.val k +
            if Payment.Pin3.enabled s fi = true then
              (if k < 15 ∧ lk.p_gl.val = k then Payment.blockSelector x (lk.p_row.val / 16)
               else if 15 ≤ k ∧ lk.c_gl.val = k then Payment.blockSelector x (lk.c_row.val / 16) else 0)
            else 0 := by
        unfold scratchVal
        by_cases hk15 : k < 15
        · simp only [hk15, ↓reduceIte, show ¬ (15 ≤ k) by omega, false_and]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ Payment.Pin3.enabled s i = true ∧ (linkAt i).p_gl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0) =
              ∑ i : Fin 139, if i.val < idx.val ∧ Payment.Pin3.enabled s i = true ∧ (linkAt i).p_gl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0 := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
            simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
            apply Finset.sum_congr rfl; intro i hi'
            have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
            by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
          rw [hrest]; congr 1
          cases he : Payment.Pin3.enabled s fi <;> by_cases hkl : lk.p_gl.val = k <;> simp [fi, lk, he, hkl]
        · simp only [hk15, hk, ↓reduceIte, false_and, show 15 ≤ k by omega, true_and]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ Payment.Pin3.enabled s i = true ∧ (linkAt i).c_gl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0) =
              ∑ i : Fin 139, if i.val < idx.val ∧ Payment.Pin3.enabled s i = true ∧ (linkAt i).c_gl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0 := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
            simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
            apply Finset.sum_congr rfl; intro i hi'
            have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
            by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
          rw [hrest]; congr 1
          cases he : Payment.Pin3.enabled s fi <;> by_cases hkl : lk.c_gl.val = k <;> simp [fi, lk, he, hkl]
      cases he : Payment.Pin3.enabled s fi
      · refine ⟨sr, by simp [he], hsr.1, fun k hk => ?_⟩
        obtain ⟨a, ha, hra⟩ := hsr.2 k hk
        refine ⟨a, ha, ?_⟩
        by_cases hk32 : k < 32
        · simp only [hk32, ↓reduceIte, hsplit_gl k hk32, he, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact ⟨fun j hj => le_trans (hra.1 j hj) (Nat.mul_le_mul_right _ (by omega)), hra.2⟩
        · simp only [hk32, ↓reduceIte]; exact hra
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
        · by_cases hk32 : k < 32
          · simp only [hk32, ↓reduceIte]
            by_cases hkc : k = lk.c_gl.val
            · subst hkc
              refine ⟨dC', by rw [← hcgl_v]; exact eqC dC', ?_⟩
              rw [hsplit_gl lk.c_gl.val hk32, he]; simp only [show ¬ (lk.c_gl.val < 15) by omega, show 15 ≤ lk.c_gl.val by omega, ↓reduceIte, true_and, false_and]
              rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
              simpa only [vqC] using hrC'
            · rw [neC dC' k (by omega)]
              by_cases hkp : k = lk.p_gl.val
              · subst hkp
                refine ⟨dP', by rw [← hpgl_v]; exact eqP dP', ?_⟩
                rw [hsplit_gl lk.p_gl.val hk32, he]; simp only [show lk.p_gl.val < 15 by omega, ↓reduceIte, true_and]
                rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
                simpa only [vqP] using hrP'
              · rw [neP dP' k (by omega)]
                obtain ⟨a, ha, hra⟩ := hsr.2 k hk
                refine ⟨a, ha, ?_⟩
                rw [hsplit_gl k hk32, he]
                simp only [show lk.p_gl.val ≠ k from Ne.symm hkp, show lk.c_gl.val ≠ k from Ne.symm hkc,
                  and_false, ↓reduceIte, add_zero]
                exact ⟨fun j hj => le_trans (hra.1 j hj) (Nat.mul_le_mul_right _ (by omega)), hra.2⟩
          · simp only [hk32, ↓reduceIte]
            rw [neC dC' k (by omega), neP dP' k (by omega)]
            exact hsr.2 k hk
    obtain ⟨sr1, esr1, hsr1_len, hsr1_v⟩ := hcond_step
    -- Unconditional update of 30 + p_gpl (30..52) and 30 + c_gpl (53..72)
    have hpgpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)).val = 32 + lk.p_gpl.val := by
      rw [hNgl, usize_add_val_lt (by rw [from_usize_u8_val]; simp only [UScalar.ofNatCore_val_eq]; omega),
        from_usize_u8_val]; rfl
    have hcgpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)).val = 32 + lk.c_gpl.val := by
      rw [hNgl, usize_add_val_lt (by rw [from_usize_u8_val]; simp only [UScalar.ofNatCore_val_eq]; omega),
        from_usize_u8_val]; rfl
    obtain ⟨dP, hdP, hrP⟩ := hsr1_v (32 + lk.p_gpl.val) (by omega)
    simp only [show ¬ (32 + lk.p_gpl.val < 32) by omega, ↓reduceIte] at hrP
    obtain ⟨backP, ebackP, lenP, eqP, neP⟩ := vec_index_mut_of_getElem? sr1
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)) (by rw [hpgpl_v]; exact hdP)
    obtain ⟨dP', edP', hrP'⟩ := add_quintic_to_raw dP qP hrP cqP (by omega)
    let sr2 := backP dP'
    obtain ⟨dC, hdC, hrC⟩ := hsr1_v (32 + lk.c_gpl.val) (by omega)
    simp only [show ¬ (32 + lk.c_gpl.val < 32) by omega, ↓reduceIte] at hrC
    have hdC2 : sr2.val[32 + lk.c_gpl.val]? = some dC := by
      rw [show sr2 = backP dP' from rfl, neP dP' (32 + lk.c_gpl.val) (by omega)]; exact hdC
    obtain ⟨backC, ebackC, lenC, eqC, neC⟩ := vec_index_mut_of_getElem? sr2
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)) (by rw [hcgpl_v]; exact hdC2)
    obtain ⟨dC', edC', hrC'⟩ := add_quintic_to_raw dC qC hrC cqC (by omega)
    let sr_next := backC dC'
    have hidx1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hsplit_gpl (k : ℕ) (hk1 : 32 ≤ k) (hk2 : k < 83) :
        scratchVal s x (idx.val + 1) k = scratchVal s x idx.val k +
          (if k < 60 ∧ 32 + lk.p_gpl.val = k then Payment.blockSelector x (lk.p_row.val / 16)
           else if 60 ≤ k ∧ 32 + lk.c_gpl.val = k then Payment.blockSelector x (lk.c_row.val / 16) else 0) := by
      unfold scratchVal
      have h15 : ¬ (k < 15) := by omega
      have h32 : ¬ (k < 32) := by omega
      by_cases hk60 : k < 60
      · simp only [h15, h32, hk60, ↓reduceIte, show ¬ (60 ≤ k) by omega, false_and, true_and]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
        have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ 32 + (linkAt i).p_gpl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0) =
            ∑ i : Fin 139, if i.val < idx.val ∧ 32 + (linkAt i).p_gpl.val = k then Payment.blockSelector x ((linkAt i).p_row.val / 16) else 0 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
          apply Finset.sum_congr rfl; intro i hi'
          have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
          by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
        rw [hrest]; congr 1
        by_cases hkl : 32 + lk.p_gpl.val = k <;> simp [fi, lk, hkl]
      · simp only [h15, h32, hk60, ↓reduceIte, show 60 ≤ k by omega, true_and, false_and]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
        have hrest : (∑ i ∈ Finset.univ.erase fi, if i.val < idx.val + 1 ∧ 32 + (linkAt i).c_gpl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0) =
            ∑ i : Fin 139, if i.val < idx.val ∧ 32 + (linkAt i).c_gpl.val = k then Payment.blockSelector x ((linkAt i).c_row.val / 16) else 0 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fi)]
          simp only [fi, lt_irrefl, false_and, ↓reduceIte, add_zero]
          apply Finset.sum_congr rfl; intro i hi'
          have hne : i.val ≠ idx.val := fun h => (Finset.mem_erase.mp hi').1 (Fin.ext h)
          by_cases hc : i.val < idx.val <;> simp [hc, show i.val < idx.val + 1 ↔ i.val < idx.val by omega]
        rw [hrest]; congr 1
        by_cases hkl : 32 + lk.c_gpl.val = k <;> simp [fi, lk, hkl]
    have hsr_next : ScratchRawOK sr_next s x (Usize.wrapping_add idx 1#usize).val := by
      rw [hidx1]
      refine ⟨by rw [show sr_next = backC dC' from rfl, lenC, lenP, hsr1_len], fun k hk => ?_⟩
      by_cases hk32 : k < 32
      · rw [show sr_next = backC dC' from rfl, neC dC' k (by omega), neP dP' k (by omega)]
        obtain ⟨a, ha, hra⟩ := hsr1_v k hk
        simp only [hk32, ↓reduceIte] at hra
        exact ⟨a, ha, hra⟩
      · by_cases hkc : k = 32 + lk.c_gpl.val
        · subst hkc
          refine ⟨dC', by rw [show sr_next = backC dC' from rfl, ← hcgpl_v]; exact eqC dC', ?_⟩
          rw [hsplit_gpl (32 + lk.c_gpl.val) (by omega) hk]
          simp only [show ¬ (32 + lk.c_gpl.val < 60) by omega, show 60 ≤ 32 + lk.c_gpl.val by omega, ↓reduceIte, true_and, false_and]
          rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
          simpa only [vqC] using hrC'
        · rw [show sr_next = backC dC' from rfl, neC dC' k (by omega)]
          by_cases hkp : k = 32 + lk.p_gpl.val
          · subst hkp
            refine ⟨dP', by rw [← hpgpl_v]; exact eqP dP', ?_⟩
            rw [hsplit_gpl (32 + lk.p_gpl.val) (by omega) hk]
            simp only [show 32 + lk.p_gpl.val < 60 by omega, ↓reduceIte, true_and]
            rw [show (idx.val + 1) * 2147483647 = idx.val * 2147483647 + 2147483647 by ring]
            simpa only [vqP] using hrP'
          · rw [neP dP' k (by omega)]
            obtain ⟨a, ha, hra⟩ := hsr1_v k hk
            simp only [hk32, ↓reduceIte] at hra
            refine ⟨a, ha, ?_⟩
            rw [hsplit_gpl k (by omega) hk]
            simp only [show 32 + lk.p_gpl.val ≠ k from Ne.symm hkp, show 32 + lk.c_gpl.val ≠ k from Ne.symm hkc,
              and_false, ↓reduceIte, add_zero]
            exact ⟨fun j hj => le_trans (hra.1 j hj) (by omega), hra.2⟩
    obtain ⟨sr', esr', hsr'⟩ := ih sr_next (Usize.wrapping_add idx 1#usize) (by omega) hsr_next (by omega)
    refine ⟨sr', ?_, hsr'⟩
    have hbody : evaluate_pair_with_selectors_24_loop0.body sel append_index variant sr idx =
        Result.ok (ControlFlow.cont (sr_next, Usize.wrapping_add idx 1#usize)) := by
      unfold evaluate_pair_with_selectors_24_loop0.body
      simp only [hcond, ↓reduceIte, hlk_read, hact_eq, bind_lift, er_qP, er_qC, bind_ok]
      simp only [bind_lift] at esr1
      simp only [esr1, bind_ok, ebackP, Aeneas.Std.uncurry]
      rw [edP']
      simp only [show backP dP' = sr2 from rfl, ebackC, bind_ok, Aeneas.Std.uncurry]
      rw [edC']
    unfold evaluate_pair_with_selectors_24_loop0; rw [loop]; simp only [hbody, bind_ok]; exact esr'

private def ScratchOK (v : alloc.vec.Vec Quintic) (s : Payment.Statement) (x : Fin 10 → F) (n : ℕ) : Prop :=
  v.val.length = 83 ∧
  ∀ k < n, ∃ q, v.val[k]? = some q ∧ CanonF q ∧ absF q = scratchVal s x 139 k

private theorem loop1_refines (sr : alloc.vec.Vec (Array U64 5#usize)) (s : Payment.Statement)
    (x : Fin 10 → F) (hsr : ScratchRawOK sr s x 139)
    (sc : alloc.vec.Vec Quintic) (k : Usize) (hk : k.val ≤ 83) (hsc : ScratchOK sc s x k.val) :
    ∃ sc', evaluate_pair_with_selectors_24_loop1 sr sc k = Result.ok sc' ∧
      ScratchOK sc' s x 83 := by
  have hS := usize_size_ge
  obtain ⟨_, hNscr, _⟩ := tables_basic_ok
  induction hd : 83 - k.val generalizing sc k with
  | zero =>
    have h83 : k.val = 83 := by omega
    have hstop : ¬ (k < N_SCRATCH) := by rw [hNscr]; change ¬ (k.val < 83); omega
    refine ⟨sc, ?_, by rw [h83] at hsc; exact hsc⟩
    unfold evaluate_pair_with_selectors_24_loop1; rw [loop]
    simp [evaluate_pair_with_selectors_24_loop1.body, hstop]
  | succ rem ih =>
    have hklt : k.val < 83 := by omega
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
    have hbody : evaluate_pair_with_selectors_24_loop1.body sr sc k =
        Result.ok (ControlFlow.cont (back q, Usize.wrapping_add k 1#usize)) := by
      have rd (j : Usize) (hj : j.val < 5) : Array.index_usize r j = Result.ok (limb r j.val) := by
        have hlt : j.val < r.val.length := by rw [r.property]; exact hj
        exact array_index_of_getElem? r j (by simp [limb, List.getElem?_eq_getElem hlt])
      unfold evaluate_pair_with_selectors_24_loop1.body
      simp only [hcond, ↓reduceIte, er_r, rd 0#usize (by decide), rd 1#usize (by decide),
        rd 2#usize (by decide), rd 3#usize (by decide), rd 4#usize (by decide),
        UScalar.ofNatCore_val_eq, ei1, ei3, ei5, ei7, ei9, eback, bind_lift, bind_ok,
        Aeneas.Std.uncurry, q]
    unfold evaluate_pair_with_selectors_24_loop1; rw [loop]; simp only [hbody, bind_ok]; exact esc'

/-! ## Section 5: Loop 2 (per-group weights, tags, and pattern sums) -/

private theorem tag_inner_loop_refines (high : Array Quintic 64#usize) (x : Fin 10 → F)
    (hhigh : ∀ b : Fin 64, ∃ q, high.val[b.val]? = some q ∧ CanonF q ∧ absF q = Payment.blockSelector x b.val)
    (t0 t1 : Usize) (ht0 : t0.val ≤ t1.val) (ht1 : t1.val ≤ 278) (hspan : t1.val - t0.val ≤ 52)
    (sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 : U64) (cnt : ℕ) (t : Usize)
    (ht_lo : t0.val ≤ t.val) (ht_hi : t.val ≤ t1.val) (hcnt : cnt = t.val - t0.val)
    (hsh_b : ∀ k < 5, (limb (five sh0 sh1 sh2 sh3 sh4) k).val ≤ cnt * 2147483647)
    (hsd_b : ∀ k < 5, (limb (five sd0 sd1 sd2 sd3 sd4) k).val ≤ cnt * (2147483647 * 139))
    (vh : F) (vd : F)
    (hsh_v : evalU64x5 (five sh0 sh1 sh2 sh3 sh4) = vh)
    (hsd_v : evalU64x5 (five sd0 sd1 sd2 sd3 sd4) = vd) :
    ∃ sh0' sh1' sh2' sh3' sh4' sd0' sd1' sd2' sd3' sd4',
      evaluate_pair_with_selectors_24_loop2_loop0_loop0 high t1 sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 t =
        Result.ok (sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4') ∧
      (∀ k < 5, (limb (five sh0' sh1' sh2' sh3' sh4') k).val ≤ 52 * 2147483647) ∧
      (∀ k < 5, (limb (five sd0' sd1' sd2' sd3' sd4') k).val ≤ 52 * (2147483647 * 139)) ∧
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
    unfold evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]
    simp [evaluate_pair_with_selectors_24_loop2_loop0_loop0.body, hstop]
  | succ rem ih =>
    have htlt : t.val < t1.val := by omega
    have ht278 : t.val < 278 := by omega
    have hcond : t < t1 := htlt
    have htb_t := List.all_eq_true.mp htb_all t.val (List.mem_range.mpr ht278)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htb_t
    obtain ⟨⟨hblk64, htv_lo⟩, htv_hi⟩ := htb_t
    have htb_len : t.val < TAG_BLOCKS.val.length := by rw [TAG_BLOCKS.property]; exact ht278
    have htv_len : t.val < TAG_VALS.val.length := by rw [TAG_VALS.property]; exact ht278
    let blkU := TAG_BLOCKS.val[t.val]
    let tvU := TAG_VALS.val[t.val]
    have hblkU_v : blkU.val = tagBlk t.val := by
      unfold tagBlk; rw [List.getElem?_eq_getElem htb_len]; rfl
    have htvU_v : tvU.val = tagVal t.val := by
      unfold tagVal; rw [List.getElem?_eq_getElem htv_len]; rfl
    have er_blk : Array.index_usize TAG_BLOCKS t = Result.ok blkU :=
      array_index_of_getElem? TAG_BLOCKS t (List.getElem?_eq_getElem htb_len)
    have er_tv : Array.index_usize TAG_VALS t = Result.ok tvU :=
      array_index_of_getElem? TAG_VALS t (List.getElem?_eq_getElem htv_len)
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
    have hcnt52 : cnt < 52 := by omega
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
    · have hbody : evaluate_pair_with_selectors_24_loop2_loop0_loop0.body high t1 sh0 sh1 sh2 sh3 sh4
          sd0 sd1 sd2 sd3 sd4 t =
          Result.ok (ControlFlow.cont (sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4',
            Usize.wrapping_add t 1#usize)) := by
        have rq (j : Usize) (hj : j.val < 5) : Array.index_usize q j = Result.ok (limb q j.val) := by
          have hlt : j.val < q.val.length := by rw [q.property]; exact hj
          exact array_index_of_getElem? q j (by simp [limb, List.getElem?_eq_getElem hlt])
        unfold evaluate_pair_with_selectors_24_loop2_loop0_loop0.body
        simp only [hcond, ↓reduceIte, er_blk, bind_lift, er_q, er_tv,
          rq 0#usize (by decide), rq 1#usize (by decide), rq 2#usize (by decide),
          rq 3#usize (by decide), rq 4#usize (by decide), UScalar.ofNatCore_val_eq,
          bind_ok, sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4', h0, h1, h2, h3, h4, d64, diffU]
      unfold evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]
      simp only [hbody, bind_ok]; exact erun
    · rw [hva, ht_next, Finset.sum_eq_sum_Ico_succ_bot htlt]; ring
    · rw [hvb, ht_next, Finset.sum_eq_sum_Ico_succ_bot htlt]; ring

private theorem tag_combine_refines (sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 : U64)
    (vh vd : F)
    (hsh_b : ∀ k < 5, (limb (five sh0 sh1 sh2 sh3 sh4) k).val ≤ 52 * 2147483647)
    (hsd_b : ∀ k < 5, (limb (five sd0 sd1 sd2 sd3 sd4) k).val ≤ 52 * (2147483647 * 139))
    (hsh_v : evalU64x5 (five sh0 sh1 sh2 sh3 sh4) = vh)
    (hsd_v : evalU64x5 (five sd0 sd1 sd2 sd3 sd4) = vd) :
    ∃ q,
      (∀ {β : Type} (cont : Quintic → Result β),
        (do
          let i5 ← fold_m31 sh0
          let i8 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i5 evaluate_pair_with_selectors_24.TAG_BASE) sd0)
          let i9 ← fold_m31 sh1
          let i12 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i9 evaluate_pair_with_selectors_24.TAG_BASE) sd1)
          let i13 ← fold_m31 sh2
          let i16 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i13 evaluate_pair_with_selectors_24.TAG_BASE) sd2)
          let i17 ← fold_m31 sh3
          let i20 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i17 evaluate_pair_with_selectors_24.TAG_BASE) sd3)
          let i21 ← fold_m31 sh4
          let i24 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i21 evaluate_pair_with_selectors_24.TAG_BASE) sd4)
          cont (Array.make 5#usize [i8, i12, i16, i20, i24])) = cont q) ∧
      CanonF q ∧ absF q = vh * (1140850688 : F) + vd := by
  have one (sh sd : U64) (hb_sh : sh.val ≤ 52 * 2147483647) (hb_sd : sd.val ≤ 52 * (2147483647 * 139)) :
      ∃ z, (∀ {β : Type} (cont : U32 → Result β),
        (do
          let i5 ← fold_m31 sh
          let i8 ← red_u64 (U64.wrapping_add (U64.wrapping_mul i5 evaluate_pair_with_selectors_24.TAG_BASE) sd)
          cont i8) = cont z) ∧ CanonM31 z ∧
        absM31 z = (sh.val : M) * (1140850688 : M) + (sd.val : M) := by
    let f := fold64 sh
    have hf_b : f.val ≤ 10737418238 := by
      rw [show f = fold64 sh from rfl, fold_val]
      exact mersenneFold_u64_bound _ (by have := U64.le_max sh; omega)
    have hf_m : (f.val : M) = (sh.val : M) := by
      rw [show f = fold64 sh from rfl, fold_val, mersenneFold_residue]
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
      rw [fold_eq, bind_ok]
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
    (sc : alloc.vec.Vec Quintic) (s : Payment.Statement) (hsc : ScratchOK sc s x 83)
    (c c_end : Usize) (hc : c.val ≤ c_end.val) (hc_end : c_end.val ≤ 32)
    (wt_dot tag_dot : DenseDot) (nw nt : ℕ) (vw vt : F)
    (hwt : DenseVal wt_dot nw vw) (htag : DenseVal tag_dot nt vt)
    (hroom_w : nw + (c_end.val - c.val) ≤ 32) (hroom_t : nt + (c_end.val - c.val) ≤ 32) :
    ∃ wt' tag',
      evaluate_pair_with_selectors_24_loop2_loop0 sel sc wt_dot tag_dot c c_end =
        Result.ok (sel, wt', tag') ∧
      DenseVal wt' (nw + (c_end.val - c.val))
        (vw + ∑ j ∈ Finset.Ico c.val c_end.val, Payment.localSelector x (glLoc j) * scratchVal s x 139 j) ∧
      DenseVal tag' (nt + (c_end.val - c.val))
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
    unfold evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]
    simp [evaluate_pair_with_selectors_24_loop2_loop0.body, hstop]
  | succ rem ih =>
    have hclt : c.val < c_end.val := by omega
    have hc32 : c.val < 32 := by omega
    have hcond : c < c_end := hclt
    have hgll_len : c.val < GL_LOCALS.val.length := by rw [GL_LOCALS.property]; exact hc32
    let locU := GL_LOCALS.val[c.val]
    have hlocU_v : locU.val = glLoc c.val := by unfold glLoc; rw [List.getElem?_eq_getElem hgll_len]; rfl
    have hloc16 : glLoc c.val < 16 := of_decide_eq_true (List.all_eq_true.mp hgll_all c.val (List.mem_range.mpr hc32))
    have er_loc : Array.index_usize GL_LOCALS c = Result.ok locU :=
      array_index_of_getElem? GL_LOCALS c (List.getElem?_eq_getElem hgll_len)
    have hloc_us : (core.convert.num.FromUsizeU8.from locU).val = glLoc c.val := by
      rw [from_usize_u8_val, hlocU_v]
    obtain ⟨lowQ, hlowQ, clowQ, vlowQ⟩ := hsel.2 ⟨glLoc c.val, hloc16⟩
    have er_low : Array.index_usize sel.low (core.convert.num.FromUsizeU8.from locU) = Result.ok lowQ :=
      array_index_of_getElem? sel.low _ (by rw [hloc_us]; exact hlowQ)
    obtain ⟨scQ, hscQ, cscQ, vscQ⟩ := hsc.2 c.val (by omega)
    have er_sc := vec_index_of_getElem? sc c hscQ
    obtain ⟨wt1, ewt1, hwt1⟩ := dense_step hwt (by change (nw + 1) * 137438953408 < 18446744073709551616; omega) clowQ cscQ
    -- TAG_OFFSETS reads
    have hto0_len : c.val < TAG_OFFSETS.val.length := by
      rw [TAG_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    have hto1_len : c.val + 1 < TAG_OFFSETS.val.length := by
      rw [TAG_OFFSETS.property]; simp only [UScalar.ofNatCore_val_eq]; omega
    have hc1 : (Usize.wrapping_add c 1#usize).val = c.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    let to0U := TAG_OFFSETS.val[c.val]
    let to1U := TAG_OFFSETS.val[c.val + 1]
    have hto0_v : to0U.val = tagOff c.val := by unfold tagOff; rw [List.getElem?_eq_getElem hto0_len]; rfl
    have hto1_v : to1U.val = tagOff (c.val + 1) := by unfold tagOff; rw [List.getElem?_eq_getElem hto1_len]; rfl
    have er_to0 : Array.index_usize TAG_OFFSETS c = Result.ok to0U :=
      array_index_of_getElem? TAG_OFFSETS c (List.getElem?_eq_getElem hto0_len)
    have er_to1 : Array.index_usize TAG_OFFSETS (Usize.wrapping_add c 1#usize) = Result.ok to1U :=
      array_index_of_getElem? TAG_OFFSETS _ (by rw [hc1]; exact List.getElem?_eq_getElem hto1_len)
    let t0 := core.convert.num.FromUsizeU16.from to0U
    let t1 := core.convert.num.FromUsizeU16.from to1U
    have ht0_v : t0.val = tagOff c.val := by rw [show t0 = _ from rfl, from_usize_u16_val, hto0_v]
    have ht1_v : t1.val = tagOff (c.val + 1) := by rw [show t1 = _ from rfl, from_usize_u16_val, hto1_v]
    have htg := List.all_eq_true.mp tags_all_ok c.val (List.mem_range.mpr hc32)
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
    obtain ⟨tag1, etag1, htag1⟩ := dense_step htag (by change (nt + 1) * 137438953408 < 18446744073709551616; omega) clowQ ctq
    obtain ⟨wt', tag', erun, hwt', htag'⟩ := ih (Usize.wrapping_add c 1#usize) (by omega)
      wt1 tag1 (nw + 1) (nt + 1) _ _ hwt1 htag1 (by omega) (by omega) (by omega)
    refine ⟨wt', tag', ?_, ?_, ?_⟩
    · have hbody : evaluate_pair_with_selectors_24_loop2_loop0.body sel sc c_end wt_dot tag_dot c =
          Result.ok (ControlFlow.cont (wt1, tag1, Usize.wrapping_add c 1#usize)) := by
        unfold evaluate_pair_with_selectors_24_loop2_loop0.body
        simp only [hcond, ↓reduceIte, er_loc, bind_lift, er_low, er_sc, ewt1, er_to0, er_to1,
          show core.convert.num.FromUsizeU16.from to0U = t0 from rfl,
          show core.convert.num.FromUsizeU16.from to1U = t1 from rfl,
          einner, bind_ok, Aeneas.Std.uncurry]
        rw [etq (fun q => do let tag_dot1 ← DenseDot.push tag_dot lowQ q; Result.ok (ControlFlow.cont (wt1, tag_dot1, Usize.wrapping_add c 1#usize)))]
        simp only [etag1, bind_ok]
      unfold evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]; simp only [hbody, bind_ok]; exact erun
    · rw [hc1, vlowQ, vscQ] at hwt'
      convert hwt' using 1
      · omega
      · rw [Finset.sum_eq_sum_Ico_succ_bot hclt]; ring
    · rw [hc1, vlowQ, vtq'] at htag'
      convert htag' using 1
      · omega
      · rw [Finset.sum_eq_sum_Ico_succ_bot hclt]; ring

private def PatSelOK (pat_sel : Array (Array U64 5#usize) 16#usize) (mask : U16)
    (cnt : ℕ) (vals : ℕ → F) : Prop :=
  ∀ p < 16, ∃ a, pat_sel.val[p]? = some a ∧
    RawSumOK a (cnt * Refine.cap) (vals p) ∧
    (mask.val.testBit p = false → vals p = 0)

private theorem u16_shl_one_val (k : U32) (hk : k.val < 16) :
    (U16.wrapping_shl 1#u16 k).val = 2 ^ k.val := by
  change ((1#u16).bv <<< (k.val % 16)).toNat = 2 ^ k.val
  have h16 : 2 ^ k.val < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hk
  rw [Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft, UScalar.bv_toNat, UScalar.ofNatCore_val_eq,
    Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by change 2 ^ k.val < 65536; omega)]

private theorem loop2_loop1_refines (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x)
    (sc : alloc.vec.Vec Quintic) (s : Payment.Statement) (hsc : ScratchOK sc s x 83)
    (pc0 pc pc_end : Usize) (hpc_lo : pc0.val ≤ pc.val) (hpc_hi : pc.val ≤ pc_end.val)
    (hpc_end : pc_end.val ≤ 51) (hspan : pc_end.val - pc0.val ≤ 19)
    (pat_sel : Array (Array U64 5#usize) 16#usize) (mask : U16) (vals : ℕ → F)
    (hpat : PatSelOK pat_sel mask (pc.val - pc0.val) vals) :
    ∃ pat_sel' mask',
      evaluate_pair_with_selectors_24_loop2_loop1 sel sc pat_sel mask pc pc_end =
        Result.ok (sel, pat_sel', mask') ∧
      PatSelOK pat_sel' mask' (pc_end.val - pc0.val) (fun p =>
        vals p + ∑ j ∈ Finset.Ico pc.val pc_end.val,
          if gplPat j = p then scratchVal s x 139 (32 + j) * Payment.localSelector x (gplLoc j) else 0) := by
  have hS := usize_size_ge
  have hNgl := tables_basic_ok.1
  have hgpl_all := tables_basic_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  induction hd : pc_end.val - pc.val generalizing pc pat_sel mask vals with
  | zero =>
    have heq : pc.val = pc_end.val := by omega
    have hstop : ¬ (pc < pc_end) := by change ¬ (pc.val < pc_end.val); omega
    refine ⟨pat_sel, mask, ?_, ?_⟩
    · unfold evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]
      simp [evaluate_pair_with_selectors_24_loop2_loop1.body, hstop]
    · simpa only [heq, Finset.Ico_self, Finset.sum_empty, add_zero] using hpat
  | succ rem ih =>
    have hpclt : pc.val < pc_end.val := by omega
    have hpc51 : pc.val < 51 := by omega
    have hcond : pc < pc_end := hpclt
    have hgpl_pc := List.all_eq_true.mp hgpl_all pc.val (List.mem_range.mpr hpc51)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgpl_pc
    obtain ⟨hloc16, hpat16⟩ := hgpl_pc
    have h32pc : (Usize.wrapping_add N_GL pc).val = 32 + pc.val := by
      rw [hNgl, usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨hsQ, hhsQ, chsQ, vhsQ⟩ := hsc.2 (32 + pc.val) (by omega)
    have er_hs := vec_index_of_getElem? sc (Usize.wrapping_add N_GL pc) (by rw [h32pc]; exact hhsQ)
    have hloc_len : pc.val < GPL_LOCALS.val.length := by rw [GPL_LOCALS.property]; exact hpc51
    have hpat_len : pc.val < GPL_PATS.val.length := by rw [GPL_PATS.property]; exact hpc51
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
    obtain ⟨r, er_r, b0, b1, b2, b3, b4, hb0, hb1, hb2, hb3, hb4, hrv⟩ := raw_product hsQ lowQ chsQ clowQ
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
      have hshl := u16_shl_one_val (UScalar.cast .U32 p_idx) (by rw [hpidx32]; exact hpat16)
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
    · have hbody : evaluate_pair_with_selectors_24_loop2_loop1.body sel sc pc_end pat_sel mask pc =
          Result.ok (ControlFlow.cont (pat_sel1, mask1, Usize.wrapping_add pc 1#usize)) := by
        have himut (arr : Array (Array U64 5#usize) 16#usize) (v : Array U64 5#usize)
            (h : arr.val[p_idx.val]? = some v) :
            Array.index_mut_usize arr p_idx = Result.ok (v, Aeneas.Std.Array.set arr p_idx) := by
          simp [Array.index_mut_usize, Array.index_usize, h]
        have hupd_eq (arr : Array (Array U64 5#usize) 16#usize) (v : Array U64 5#usize) :
            (Aeneas.Std.Array.set arr p_idx v).val[p_idx.val]? = some v := by
          have hlt' : p_idx.val < arr.val.length := by rw [arr.property]; simp only [UScalar.ofNatCore_val_eq]; omega
          simp [Aeneas.Std.Array.set, List.getElem?_set_self hlt']
        have hset_set (arr : Array (Array U64 5#usize) 16#usize) (u v : Array U64 5#usize) :
            Aeneas.Std.Array.set (Aeneas.Std.Array.set arr p_idx u) p_idx v = Aeneas.Std.Array.set arr p_idx v := by
          apply Aeneas.Std.Array.ext; simp [Aeneas.Std.Array.set]
        unfold evaluate_pair_with_selectors_24_loop2_loop1.body
        simp only [hcond, ↓reduceIte, bind_lift, er_hs, er_loc, er_low, er_pat, er_r,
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
      unfold evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]; simp only [hbody, bind_ok]; exact erun
    · convert hpat' using 1; funext p
      rw [Finset.sum_eq_sum_Ico_succ_bot hpclt, ← add_assoc]
      simp only [vals1, vhsQ, vlowQ, hpc1]

private theorem loop2_loop2_refines
    (pat1 pat2 : Array Quintic 16#usize) (pf1 pf2 : ℕ → F)
    (hpat1 : ∀ p < 16, ∃ q, pat1.val[p]? = some q ∧ CanonF q ∧ absF q = pf1 p)
    (hpat2 : ∀ p < 16, ∃ q, pat2.val[p]? = some q ∧ CanonF q ∧ absF q = pf2 p)
    (pat_sel : Array (Array U64 5#usize) 16#usize) (mask : U16) (cnt : ℕ) (hcnt : cnt ≤ 19)
    (vals : ℕ → F) (hps : PatSelOK pat_sel mask cnt vals)
    (d1 d2 : DenseDot) (n1 n2 : ℕ) (v1 v2 : F)
    (hd1 : DenseVal d1 n1 v1) (hd2 : DenseVal d2 n2 v2)
    (p_idx : Usize) (hp_le : p_idx.val ≤ 16) (hn1 : n1 + (16 - p_idx.val) ≤ 16) (hn2 : n2 + (16 - p_idx.val) ≤ 16) :
    ∃ d1' d2' n1' n2',
      evaluate_pair_with_selectors_24_loop2_loop2 pat1 pat2 pat_sel mask d1 d2 p_idx = Result.ok (d1', d2') ∧
      DenseVal d1' n1' (v1 + ∑ p ∈ Finset.Ico p_idx.val 16, vals p * pf1 p) ∧
      DenseVal d2' n2' (v2 + ∑ p ∈ Finset.Ico p_idx.val 16, vals p * pf2 p) := by
  have hS := usize_size_ge
  have hPcnt := tables_basic_ok.2.2.2.1
  induction hd : 16 - p_idx.val generalizing d1 d2 n1 n2 v1 v2 p_idx with
  | zero =>
    have h16 : p_idx.val = 16 := by omega
    have hstop : ¬ (p_idx < COPY_PATTERNS_24_COUNT) := by rw [hPcnt]; change ¬ (p_idx.val < 16); omega
    refine ⟨d1, d2, n1, n2, ?_,
      by rw [h16, Finset.Ico_self, Finset.sum_empty, add_zero]; exact hd1,
      by rw [h16, Finset.Ico_self, Finset.sum_empty, add_zero]; exact hd2⟩
    unfold evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]
    simp [evaluate_pair_with_selectors_24_loop2_loop2.body, hstop]
  | succ rem ih =>
    have hplt : p_idx.val < 16 := by omega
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
      · have hbody : evaluate_pair_with_selectors_24_loop2_loop2.body pat1 pat2 pat_sel mask d1 d2 p_idx =
            Result.ok (ControlFlow.cont (d1, d2, Usize.wrapping_add p_idx 1#usize)) := by
          unfold evaluate_pair_with_selectors_24_loop2_loop2.body
          simp only [hcond, ↓reduceIte, bind_lift, hzero_bit, bne_self_eq_false, Bool.false_eq_true, bind_ok, Aeneas.Std.uncurry]
        unfold evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]; simp only [hbody, bind_ok]; exact erun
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
      let rq : Quintic := Array.make 5#usize [i4, i6, i8, i10, i12]
      have crq : CanonF rq := ⟨ci4, ci6, ci8, ci10, ci12⟩
      have vrq : absF rq = vals p_idx.val := by
        change eval5 (absM31 i4) (absM31 i6) (absM31 i8) (absM31 i10) (absM31 i12) = _
        rw [vi4, vi6, vi8, vi10, vi12]; exact hrr.2
      obtain ⟨q1, hq1, cq1, vq1⟩ := hpat1 p_idx.val hplt
      obtain ⟨q2, hq2, cq2, vq2⟩ := hpat2 p_idx.val hplt
      obtain ⟨d1_1, ed1_1, hd1_1⟩ := dense_step hd1 (by change (n1 + 1) * 137438953408 < 18446744073709551616; omega) crq cq1
      obtain ⟨d2_1, ed2_1, hd2_1⟩ := dense_step hd2 (by change (n2 + 1) * 137438953408 < 18446744073709551616; omega) crq cq2
      obtain ⟨d1', d2', n1', n2', erun, hd1', hd2'⟩ :=
        ih d1_1 d2_1 (n1 + 1) (n2 + 1) _ _ hd1_1 hd2_1 (Usize.wrapping_add p_idx 1#usize)
          (by omega) (by omega) (by omega) (by omega)
      refine ⟨d1', d2', n1', n2', ?_, ?_, ?_⟩
      · have hbody : evaluate_pair_with_selectors_24_loop2_loop2.body pat1 pat2 pat_sel mask d1 d2 p_idx =
            Result.ok (ControlFlow.cont (d1_1, d2_1, Usize.wrapping_add p_idx 1#usize)) := by
          have rd5 (j : Usize) (hj : j.val < 5) : Array.index_usize r j = Result.ok (limb r j.val) := by
            have hlt : j.val < r.val.length := by rw [r.property]; exact hj
            exact array_index_of_getElem? r j (by simp [limb, List.getElem?_eq_getElem hlt])
          unfold evaluate_pair_with_selectors_24_loop2_loop2.body
          simp only [hcond, ↓reduceIte, bind_lift, hne0, array_index_of_getElem? pat_sel p_idx hr,
            rd5 0#usize (by decide), rd5 1#usize (by decide), rd5 2#usize (by decide),
            rd5 3#usize (by decide), rd5 4#usize (by decide), UScalar.ofNatCore_val_eq,
            ei4, ei6, ei8, ei10, ei12,
            array_index_of_getElem? pat1 p_idx hq1, array_index_of_getElem? pat2 p_idx hq2,
            show Array.make 5#usize [i4, i6, i8, i10, i12] = rq from rfl,
            ed1_1, ed2_1, bind_ok, Aeneas.Std.uncurry]
        unfold evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]; simp only [hbody, bind_ok]; exact erun
      · rw [Finset.sum_eq_sum_Ico_succ_bot hplt, ← add_assoc]; simpa only [vrq, vq1, hp1] using hd1'
      · rw [Finset.sum_eq_sum_Ico_succ_bot hplt, ← add_assoc]; simpa only [vrq, vq2, hp1] using hd2'

/-! ## Section 6: Reassembling each group `g ∈ {0, 1, 2, 3}` against `Payment.atSlot` -/

private def groupSide (g : ℕ) : Edge → Endpoint :=
  if g < 2 then Edge.src else Edge.dst

private def groupSlot (g : ℕ) : ℕ := g % 2

private theorem group_weight_eq (s : Payment.Statement) (x : Fin 10 → F) (g : ℕ) (hg : g < 4) :
    (∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)), Payment.localSelector x (glLoc c) * scratchVal s x 139 c) =
    ∑ i ∈ Finset.univ.filter (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g),
      if Payment.Pin3.enabled s i then Payment.selector x (groupSide g (Payment.Pin3.edge i)).r else 0 := by
  obtain ⟨_, _, _, _, hgo0, hgo1, hgo2, hgo3, hgo4, _⟩ := tables_basic_ok
  have hgl_part : ∀ i : Link3,
      (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ∈ Finset.Ico (glOff g) (glOff (g + 1)) ↔
      (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g := by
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
      ∑ i : Link3, ∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)),
        if Payment.Pin3.enabled s i = true ∧ (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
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
      have hc32 : c < 32 := by interval_cases g <;> simp only [hgo2, hgo3, hgo4] at hc_b <;> omega
      simp only [hc15, hc32, hg2, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have h169 : i.val < 139 := i.isLt
      simp only [h169, true_and, mul_ite, mul_zero]
  rw [hswap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Link3 => ¬ (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g),
      ∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)),
        if Payment.Pin3.enabled s i = true ∧ (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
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
  · cases he : Payment.Pin3.enabled s i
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
    ∑ i ∈ Finset.univ.filter (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g),
      Payment.selector x (groupSide g (Payment.Pin3.edge i)).r * Payment.Pin3.tag i := by
  obtain ⟨_, _, _, _, hgo0, hgo1, hgo2, hgo3, hgo4, _⟩ := tables_basic_ok
  have hinner (c : ℕ) (hc : c < 32) :
      (∑ t ∈ Finset.Ico (tagOff c) (tagOff (c + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) =
      ∑ i : Link3, if (if c < 15 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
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
      have hl : i.val < COPY_LINKS_24.val.length := by rw [COPY_LINKS_24.property]; exact i.isLt
      simp only [List.getElem?_eq_getElem hl]
      by_cases he : (linkAt i).p_gl.val = c
      · unfold linkAt at he; simp only [linkAt, he, beq_self_eq_true, ↓reduceIte, w]
      · unfold linkAt at he; simp only [linkAt, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, he]
    · rw [list_sum_filterMap_range 139]
      apply Finset.sum_congr rfl; intro i _
      have hl : i.val < COPY_LINKS_24.val.length := by rw [COPY_LINKS_24.property]; exact i.isLt
      simp only [List.getElem?_eq_getElem hl]
      by_cases he : (linkAt i).c_gl.val = c
      · unfold linkAt at he; simp only [linkAt, he, beq_self_eq_true, ↓reduceIte, w]
      · unfold linkAt at he; simp only [linkAt, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, he]
  have hgl_part : ∀ i : Link3,
      (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) ∈ Finset.Ico (glOff g) (glOff (g + 1)) ↔
      (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g := by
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
      ∑ i : Link3, ∑ c ∈ Finset.Ico (glOff g) (glOff (g + 1)),
        if (if g < 2 then (linkAt i).p_gl.val else (linkAt i).c_gl.val) = c then
          Payment.localSelector x (glLoc c) *
            Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16) *
            ((linkAt i).tag.val : F) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c hc
    have hc_b := Finset.mem_Ico.mp hc
    have hc32 : c < 32 := by interval_cases g <;> simp only [hgo0, hgo1, hgo2, hgo3, hgo4] at hc_b <;> omega
    rw [hinner c hc32, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    by_cases hg2 : g < 2
    · have hc15 : c < 15 := by interval_cases g <;> simp only [hgo0, hgo1, hgo2] at hc_b <;> omega
      simp only [hc15, hg2, ↓reduceIte, mul_ite, mul_zero, mul_assoc]
    · have hc15 : ¬ (c < 15) := by interval_cases g <;> simp only [hgo2, hgo3, hgo4] at hc_b <;> omega
      simp only [hc15, hg2, ↓reduceIte, mul_ite, mul_zero, mul_assoc]
  rw [hswap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Link3 => ¬ (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g),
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
  have htag_eq : ((linkAt i).tag.val : F) = Payment.Pin3.tag i := by
    unfold Payment.Pin3.tag; rw [hp.tag, map_natCast]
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
    (∑ p ∈ Finset.Ico 0 16,
      (∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        if gplPat pc = p then scratchVal s x 139 (32 + pc) * Payment.localSelector x (gplLoc pc) else 0) *
      patEval zf lam p) =
    ∑ i ∈ Finset.univ.filter (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g),
      Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
        patEval zf lam (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hgpo0, hgpo1, hgpo2, hgpo3, hgpo4, _, hgpl_all, _⟩ := tables_basic_ok
  -- Collapse sum over p ∈ [0, 13)
  have hcol : (∑ p ∈ Finset.Ico 0 16,
      (∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        if gplPat pc = p then scratchVal s x 139 (32 + pc) * Payment.localSelector x (gplLoc pc) else 0) *
      patEval zf lam p) =
      ∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        scratchVal s x 139 (32 + pc) * Payment.localSelector x (gplLoc pc) * patEval zf lam (gplPat pc) := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro pc hpc
    have hpc51 : pc < 51 := by have := (Finset.mem_Ico.mp hpc).2; interval_cases g <;> simp only [hgpo0, hgpo1, hgpo2, hgpo3, hgpo4] at this <;> omega
    have hp16 : gplPat pc < 16 := by
      have h := List.all_eq_true.mp hgpl_all pc (List.mem_range.mpr hpc51)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    rw [Finset.sum_eq_single (gplPat pc)]
    · simp
    · intro p _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hp16⟩) h
  rw [hcol]
  have hgpl_part : ∀ i : Link3,
      (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val) ∈ Finset.Ico (gplOff g) (gplOff (g + 1)) ↔
      (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g := by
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
      scratchVal s x 139 (32 + pc) * Payment.localSelector x (gplLoc pc) * patEval zf lam (gplPat pc)) =
      ∑ i : Link3, ∑ pc ∈ Finset.Ico (gplOff g) (gplOff (g + 1)),
        if (if g < 2 then (linkAt i).p_gpl.val else (linkAt i).c_gpl.val) = pc then
          Payment.blockSelector x ((if g < 2 then (linkAt i).p_row.val else (linkAt i).c_row.val) / 16) *
            Payment.localSelector x (gplLoc pc) * patEval zf lam (gplPat pc) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro pc hpc
    have hpc_b := Finset.mem_Ico.mp hpc
    unfold scratchVal
    have h15 : ¬ (32 + pc < 15) := by omega
    have h32 : ¬ (32 + pc < 32) := by omega
    by_cases hg2 : g < 2
    · have h60 : 32 + pc < 60 := by interval_cases g <;> simp only [hgpo0, hgpo1, hgpo2] at hpc_b <;> omega
      simp only [h15, h32, h60, hg2, ↓reduceIte, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      have h169 : i.val < 139 := i.isLt
      have heq : (32 + (linkAt i).p_gpl.val = 32 + pc) ↔ ((linkAt i).p_gpl.val = pc) := by omega
      simp only [h169, true_and, heq, ite_mul, zero_mul]
    · have h60 : ¬ (32 + pc < 60) := by interval_cases g <;> simp only [hgpo2, hgpo3, hgpo4] at hpc_b <;> omega
      simp only [h15, h32, h60, hg2, ↓reduceIte, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      have h169 : i.val < 139 := i.isLt
      have heq : (32 + (linkAt i).c_gpl.val = 32 + pc) ↔ ((linkAt i).c_gpl.val = pc) := by omega
      simp only [h169, true_and, heq, ite_mul, zero_mul]
  rw [hswap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Link3 => ¬ (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g),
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
    let keys := Finset.univ.filter (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g)
    (∃ q, weights.val[g]? = some q ∧ CanonF q ∧
      absF q = ∑ i ∈ keys, if Payment.Pin3.enabled s i then Payment.selector x (groupSide g (Payment.Pin3.edge i)).r else 0) ∧
    (∃ q, values1.val[g]? = some q ∧ CanonF q ∧
      absF q = ∑ i ∈ keys, Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
        (Payment.Pin3.tag i + patEval zf lam1 (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val))) ∧
    (∃ q, values2.val[g]? = some q ∧ CanonF q ∧
      absF q = ∑ i ∈ keys, Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
        (Payment.Pin3.tag i + patEval zf lam2 (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val)))

private theorem group_pattern_eq (x : Fin 10 → F) (a : Payment.Opening) (zf : ℕ → F)
    (hz : ∀ (k : ℕ) (hk : k < 24), zf k = a 0 (baseCol ⟨k, by omega⟩))
    (lam : F) (g : ℕ) (hg : g < 4) :
    let keys := Finset.univ.filter (fun i : Link3 => (groupSide g (Payment.Pin3.edge i)).slot = groupSlot g)
    (∑ i ∈ keys, Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
      (Payment.Pin3.pattern (fun c _ => a 0 (baseCol c)) i (groupSide g (Payment.Pin3.edge i))).eval lam) =
    (∑ i ∈ keys, Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
      (Payment.Pin3.tag i + patEval zf lam (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val))) +
    (if g = 0 then Payment.selector x 492 * offHeadEval lam
     else if g = 1 then Payment.selector x 508 * offTailEval lam
     else 0) := by
  intro keys
  have hterm : ∀ i ∈ keys,
      Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
        (Payment.Pin3.pattern (fun c _ => a 0 (baseCol c)) i (groupSide g (Payment.Pin3.edge i))).eval lam =
      Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
        (Payment.Pin3.tag i + patEval zf lam (if g < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val)) +
      Payment.selector x (groupSide g (Payment.Pin3.edge i)).r *
        (lam * ∑ k ∈ Finset.range (groupSide g (Payment.Pin3.edge i)).width,
          Payment.Pin3.offset i (groupSide g (Payment.Pin3.edge i)) k * lam ^ k) := by
    intro i _
    have hp := link_props i
    rw [← mul_add]; congr 1
    by_cases hg2 : g < 2
    · simp only [groupSide, hg2, ↓reduceIte]
      exact pattern_eval_eq a zf hz i (Payment.Pin3.edge i).src (linkAt i).p_pat.val
        hp.p_pat_spec hp.p_end_le lam
    · simp only [groupSide, hg2, ↓reduceIte]
      exact pattern_eval_eq a zf hz i (Payment.Pin3.edge i).dst (linkAt i).c_pat.val
        hp.c_pat_spec hp.c_end_le lam
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have he135 : Payment.Pin3.edge ⟨135, by decide⟩ = ⟨1, 0, ⟨492, 0, 10, 4⟩, ⟨444, 0, 10, 4⟩⟩ := by
    simp only [Payment.Pin3.edge, Payment.Pin3.edges,
      List.getElem_append_right (by rw [Payment.length_edges]; decide : Payment.edges.length ≤ 135),
      Payment.length_edges]; rfl
  have he136 : Payment.Pin3.edge ⟨136, by decide⟩ = ⟨1, 0, ⟨508, 1, 0, 6⟩, ⟨460, 0, 0, 6⟩⟩ := by
    simp only [Payment.Pin3.edge, Payment.Pin3.edges,
      List.getElem_append_right (by rw [Payment.length_edges]; decide : Payment.edges.length ≤ 136),
      Payment.length_edges]; rfl
  dsimp only [keys]
  clear hterm keys
  interval_cases g
  · simp only [↓reduceIte]
    have hmem135 : (⟨135, by decide⟩ : Link3) ∈
        Finset.univ.filter (fun i : Link3 => (groupSide 0 (Payment.Pin3.edge i)).slot = groupSlot 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, groupSide, groupSlot, he135,
        show (0 : ℕ) < 2 by decide, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨135, by decide⟩ : Link3)]
    · simp only [groupSide, show (0 : ℕ) < 2 by decide, ↓reduceIte, he135, Payment.Pin3.offset,
        offHeadEval, and_self]
    · intro i hi hne
      have hne135 : i.val ≠ 135 := fun h => hne (Fin.ext h)
      have hoff0 : ∀ k, Payment.Pin3.offset i (groupSide 0 (Payment.Pin3.edge i)) k = 0 := by
        intro k; unfold Payment.Pin3.offset
        by_cases h136 : i.val = 136
        · have hi' : i = ⟨136, by decide⟩ := Fin.ext h136
          subst hi'
          have hmem : (⟨136, by decide⟩ : Link3) ∉
              Finset.univ.filter (fun i : Link3 => (groupSide 0 (Payment.Pin3.edge i)).slot = groupSlot 0) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, groupSide, groupSlot, he136,
              show (0 : ℕ) < 2 by decide, ↓reduceIte]
            decide
          exact absurd hi hmem
        · simp [hne135, h136]
      simp [hoff0]
    · intro h; exact absurd hmem135 h
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hmem136 : (⟨136, by decide⟩ : Link3) ∈
        Finset.univ.filter (fun i : Link3 => (groupSide 1 (Payment.Pin3.edge i)).slot = groupSlot 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, groupSide, groupSlot, he136,
        show (1 : ℕ) < 2 by decide, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨136, by decide⟩ : Link3)]
    · simp only [groupSide, show (1 : ℕ) < 2 by decide, ↓reduceIte, he136, Payment.Pin3.offset, offTailEval,
        show (136 : ℕ) ≠ 135 by decide, false_and, and_self]
    · intro i hi hne
      have hne136 : i.val ≠ 136 := fun h => hne (Fin.ext h)
      have hoff0 : ∀ k, Payment.Pin3.offset i (groupSide 1 (Payment.Pin3.edge i)) k = 0 := by
        intro k; unfold Payment.Pin3.offset
        by_cases h135 : i.val = 135
        · have hi' : i = ⟨135, by decide⟩ := Fin.ext h135
          subst hi'
          have hmem : (⟨135, by decide⟩ : Link3) ∉
              Finset.univ.filter (fun i : Link3 => (groupSide 1 (Payment.Pin3.edge i)).slot = groupSlot 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, groupSide, groupSlot, he135,
              show (1 : ℕ) < 2 by decide, ↓reduceIte]
            decide
          exact absurd hi hmem
        · simp [h135, hne136]
      simp [hoff0]
    · intro h; exact absurd hmem136 h
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    apply Finset.sum_eq_zero; intro i _
    have hoff0 : ∀ k, Payment.Pin3.offset i (groupSide 2 (Payment.Pin3.edge i)) k = 0 := by
      intro k
      by_cases h135 : i.val = 135
      · have hi : i = ⟨135, by decide⟩ := Fin.ext h135
        subst hi
        have hs : groupSide 2 (Payment.Pin3.edge ⟨135, by decide⟩) = ⟨444, 0, 10, 4⟩ := by
          rw [he135]; rfl
        rw [hs]; simp [Payment.Pin3.offset]
      · by_cases h136 : i.val = 136
        · have hi : i = ⟨136, by decide⟩ := Fin.ext h136
          subst hi
          have hs : groupSide 2 (Payment.Pin3.edge ⟨136, by decide⟩) = ⟨460, 0, 0, 6⟩ := by
            rw [he136]; rfl
          rw [hs]; simp [Payment.Pin3.offset]
        · unfold Payment.Pin3.offset; simp [h135, h136]
    simp [hoff0]
  · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    apply Finset.sum_eq_zero; intro i _
    have hoff0 : ∀ k, Payment.Pin3.offset i (groupSide 3 (Payment.Pin3.edge i)) k = 0 := by
      intro k
      by_cases h135 : i.val = 135
      · have hi : i = ⟨135, by decide⟩ := Fin.ext h135
        subst hi
        have hs : groupSide 3 (Payment.Pin3.edge ⟨135, by decide⟩) = ⟨444, 0, 10, 4⟩ := by
          rw [he135]; rfl
        rw [hs]; simp [Payment.Pin3.offset]
      · by_cases h136 : i.val = 136
        · have hi : i = ⟨136, by decide⟩ := Fin.ext h136
          subst hi
          have hs : groupSide 3 (Payment.Pin3.edge ⟨136, by decide⟩) = ⟨460, 0, 0, 6⟩ := by
            rw [he136]; rfl
          rw [hs]; simp [Payment.Pin3.offset]
        · unfold Payment.Pin3.offset; simp [h135, h136]
    simp [hoff0]

private theorem loop2_refines (sel : Selectors24) (x : Fin 10 → F) (hsel : SelectorsOK sel x)
    (sc : alloc.vec.Vec Quintic) (s : Payment.Statement) (hsc : ScratchOK sc s x 83)
    (zf : ℕ → F)
    (lam1 lam2 : F) (pat1 pat2 : Array Quintic 16#usize)
    (hpat1 : ∀ p < 16, ∃ q, pat1.val[p]? = some q ∧ CanonF q ∧ absF q = patEval zf lam1 p)
    (hpat2 : ∀ p < 16, ∃ q, pat2.val[p]? = some q ∧ CanonF q ∧ absF q = patEval zf lam2 p)
    (weights values1 values2 : Array Quintic 4#usize) (g : Usize) (hg : g.val ≤ 4)
    (hacc : GroupAccOK s x zf lam1 lam2 weights values1 values2 g.val) :
    ∃ w' v1' v2',
      evaluate_pair_with_selectors_24_loop2 sel sc pat1 pat2 weights values1 values2 g =
        Result.ok (sel, w', v1', v2') ∧
      GroupAccOK s x zf lam1 lam2 w' v1' v2' 4 := by
  have hS := usize_size_ge
  obtain ⟨_, _, _, _, hgo0, hgo1, hgo2, hgo3, hgo4, hgpo0, hgpo1, hgpo2, hgpo3, hgpo4, _⟩ := tables_basic_ok
  induction hd : 4 - g.val generalizing weights values1 values2 g with
  | zero =>
    have h4 : g.val = 4 := by omega
    have hstop : ¬ (g < 4#usize) := by change ¬ (g.val < 4); omega
    refine ⟨weights, values1, values2, ?_, by rw [h4] at hacc; exact hacc⟩
    unfold evaluate_pair_with_selectors_24_loop2; rw [loop]
    simp [evaluate_pair_with_selectors_24_loop2.body, hstop]
  | succ rem ih =>
    have hglt : g.val < 4 := by omega
    have hcond : g < 4#usize := hglt
    have hg1 : (Usize.wrapping_add g 1#usize).val = g.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨wt0, ewt0, hwt0⟩ := dense_init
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
    have hc_le : c0.val ≤ c1.val ∧ c1.val ≤ 32 := by
      rw [hc0_v, hc1_v]; have : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 ∨ g.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, hgo0, hgo1, hgo2, hgo3, hgo4]
    obtain ⟨wt1, tag1, eloop0, hwt1, htag1⟩ := loop2_loop0_refines sel x hsel sc s hsc c0 c1
      hc_le.1 hc_le.2 wt0 wt0 0 0 0 0 hwt0 hwt0 (by omega) (by omega)
    obtain ⟨wq, ewq, cwq, vwq⟩ := dense_done hwt1
    obtain ⟨weights1, eweights1, gw_eq, gw_ne⟩ := array_update_ok weights g wq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨tagAcc, etagAcc, ctagAcc, vtagAcc⟩ := dense_done htag1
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
    have hpc_le : pc0.val ≤ pc1.val ∧ pc1.val ≤ 51 ∧ pc1.val - pc0.val ≤ 19 := by
      rw [hpc0_v, hpc1_v]; have : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 ∨ g.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, hgpo0, hgpo1, hgpo2, hgpo3, hgpo4]
    let initPS : Array (Array U64 5#usize) 16#usize := Array.repeat 16#usize (Array.repeat 5#usize 0#u64)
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
    obtain ⟨q1, eq1, cq1, vq1⟩ := dense_done hd1
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_add tagAcc q1 ctagAcc cq1
    obtain ⟨values1_1, evalues1_1, gv1_eq, gv1_ne⟩ := array_update_ok values1 g q2 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨q3, eq3, cq3, vq3⟩ := dense_done hd2
    obtain ⟨q4, eq4, cq4, vq4⟩ := f_add tagAcc q3 ctagAcc cq3
    obtain ⟨values2_1, evalues2_1, gv2_eq, gv2_ne⟩ := array_update_ok values2 g q4 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hval_eq (lam : F) :
        (∑ c ∈ Finset.Ico (glOff g.val) (glOff (g.val + 1)), Payment.localSelector x (glLoc c) *
          ∑ t ∈ Finset.Ico (tagOff c) (tagOff (c + 1)), Payment.blockSelector x (tagBlk t) * (tagVal t : F)) +
        (∑ p ∈ Finset.Ico 0 16,
          (∑ pc ∈ Finset.Ico (gplOff g.val) (gplOff (g.val + 1)),
            if gplPat pc = p then scratchVal s x 139 (32 + pc) * Payment.localSelector x (gplLoc pc) else 0) *
          patEval zf lam p) =
        ∑ i ∈ Finset.univ.filter (fun i : Link3 => (groupSide g.val (Payment.Pin3.edge i)).slot = groupSlot g.val),
          Payment.selector x (groupSide g.val (Payment.Pin3.edge i)).r *
            (Payment.Pin3.tag i + patEval zf lam (if g.val < 2 then (linkAt i).p_pat.val else (linkAt i).c_pat.val)) := by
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
    have hbody : evaluate_pair_with_selectors_24_loop2.body sc pat1 pat2 sel weights values1 values2 g =
        Result.ok (ControlFlow.cont (sel, weights1, values1_1, values2_1, Usize.wrapping_add g 1#usize)) := by
      unfold evaluate_pair_with_selectors_24_loop2.body
      simp only [hcond, ↓reduceIte, ewt0, er_c0, bind_lift, er_c1, eloop0, ewq, eweights1,
        etagAcc, er_pc0, er_pc1,
        show Array.repeat 16#usize (Array.repeat 5#usize 0#u64) = initPS from rfl,
        eloop1, eloop2, eq1, eq2, evalues1_1, eq3, eq4, evalues2_1,
        bind_ok, Aeneas.Std.uncurry]
    unfold evaluate_pair_with_selectors_24_loop2; rw [loop]; simp only [hbody, bind_ok]; exact erun

/-! ## Section 7: Top-level `evaluate_pair_with_selectors_24` forward refinement (V2-PIN-3) -/

def VariantMatches (variant : Variant24) (s : Payment.Statement) : Prop :=
  match variant with | .PrivateTransfer => s.transfer = true | .Withdrawal => s.transfer = false

private theorem head_producer_row_val : RECIPIENT_SALT_HEAD_PRODUCER_ROW = Result.ok 492#usize := by
  unfold RECIPIENT_SALT_HEAD_PRODUCER_ROW
  rw [usize_mul_result 30#usize 16#usize 480#usize (by decide), bind_ok]
  exact usize_add_result 480#usize 12#usize 492#usize (by decide)

private theorem tail_producer_row_val : RECIPIENT_SALT_TAIL_PRODUCER_ROW = Result.ok 508#usize := by
  unfold RECIPIENT_SALT_TAIL_PRODUCER_ROW
  rw [usize_mul_result 31#usize 16#usize 496#usize (by decide), bind_ok]
  exact usize_add_result 496#usize 12#usize 508#usize (by decide)

theorem evaluate_pair_with_selectors_24_refines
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
    (hrun : evaluate_pair_with_selectors_24 openings h1_z h2_z sel lam1 chi1 lam2 chi2 append_index variant = Result.ok copy) :
    CanonF copy.active ∧ absF copy.active = Payment.Pin3.activeAt x ∧
    CanonF copy.residual1 ∧ absF copy.residual1 = Payment.Pin3.helperAt s x a z.1 (a 0 27) ∧
    CanonF copy.residual2 ∧ absF copy.residual2 = Payment.Pin3.helperAt s x a z.2 (a 0 28) := by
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
  obtain ⟨pat1, oh1, ot1, epat1, hpat1, coh1, voh1, cot1, vot1⟩ :=
    pattern_values_and_offsets_24_refines openings zf hopen' lam1 clam1
  obtain ⟨pat2, oh2, ot2, epat2, hpat2, coh2, voh2, cot2, vot2⟩ :=
    pattern_values_and_offsets_24_refines openings zf hopen' lam2 clam2
  obtain ⟨w1, v1, v2, eloop2, hacc⟩ := loop2_refines sel x hsel sc1 s hsc1 zf
    (absF lam1) (absF lam2) pat1 pat2 hpat1 hpat2
    (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO)
    0#usize (by decide) (fun g hg => by simp only [UScalar.ofNatCore_val_eq] at hg; omega)
  obtain ⟨s492, es492, cs492, vs492⟩ := selectors_row_refines hsel 492#usize (by decide)
  obtain ⟨s508, es508, cs508, vs508⟩ := selectors_row_refines hsel 508#usize (by decide)
  obtain ⟨⟨pw0, hpw0, cpw0, vpw0⟩, ⟨pv1_0, hpv1_0, cpv1_0, vpv1_0⟩, ⟨pv2_0, hpv2_0, cpv2_0, vpv2_0⟩⟩ := hacc 0 (by decide)
  obtain ⟨⟨pw1, hpw1, cpw1, vpw1⟩, ⟨pv1_1, hpv1_1, cpv1_1, vpv1_1⟩, ⟨pv2_1, hpv2_1, cpv2_1, vpv2_1⟩⟩ := hacc 1 (by decide)
  obtain ⟨⟨cw0, hcw0, ccw0, vcw0⟩, ⟨cv1_0, hcv1_0, ccv1_0, vcv1_0⟩, ⟨cv2_0, hcv2_0, ccv2_0, vcv2_0⟩⟩ := hacc 2 (by decide)
  obtain ⟨⟨cw1, hcw1, ccw1, vcw1⟩, ⟨cv1_1, hcv1_1, ccv1_1, vcv1_1⟩, ⟨cv2_1, hcv2_1, ccv2_1, vcv2_1⟩⟩ := hacc 3 (by decide)
  obtain ⟨o1h, eo1h, co1h, vo1h⟩ := f_mul s492 oh1 cs492 coh1
  obtain ⟨pv1_0', epv1_0', cpv1_0', vpv1_0'⟩ := f_add pv1_0 o1h cpv1_0 co1h
  obtain ⟨v1_2, ev1_2, gv12_eq, gv12_ne⟩ := array_update_ok v1 0#usize pv1_0' (by decide)
  obtain ⟨o1t, eo1t, co1t, vo1t⟩ := f_mul s508 ot1 cs508 cot1
  obtain ⟨pv1_1', epv1_1', cpv1_1', vpv1_1'⟩ := f_add pv1_1 o1t cpv1_1 co1t
  obtain ⟨v1_3, ev1_3, gv13_eq, gv13_ne⟩ := array_update_ok v1_2 1#usize pv1_1' (by decide)
  obtain ⟨o2h, eo2h, co2h, vo2h⟩ := f_mul s492 oh2 cs492 coh2
  obtain ⟨pv2_0', epv2_0', cpv2_0', vpv2_0'⟩ := f_add pv2_0 o2h cpv2_0 co2h
  obtain ⟨v2_2, ev2_2, gv22_eq, gv22_ne⟩ := array_update_ok v2 0#usize pv2_0' (by decide)
  obtain ⟨o2t, eo2t, co2t, vo2t⟩ := f_mul s508 ot2 cs508 cot2
  obtain ⟨pv2_1', epv2_1', cpv2_1', vpv2_1'⟩ := f_add pv2_1 o2t cpv2_1 co2t
  obtain ⟨v2_3, ev2_3, gv23_eq, gv23_ne⟩ := array_update_ok v2_2 1#usize pv2_1' (by decide)
  obtain ⟨act, eact, cact, vact⟩ := selectors_active_refines hsel
  obtain ⟨q20, eq20, cq20, vq20⟩ := copy_residual_24_refines pv1_0' pv1_1' pw0 pw1 cv1_0 cv1_1 cw0 cw1 h1_z chi1
    cpv1_0' cpv1_1' cpw0 cpw1 ccv1_0 ccv1_1 ccw0 ccw1 ch1 cchi1
  obtain ⟨res1, eres1, cres1, vres1⟩ := f_mul act q20 cact cq20
  obtain ⟨q25, eq25, cq25, vq25⟩ := copy_residual_24_refines pv2_0' pv2_1' pw0 pw1 cv2_0 cv2_1 cw0 cw1 h2_z chi2
    cpv2_0' cpv2_1' cpw0 cpw1 ccv2_0 ccv2_1 ccw0 ccw1 ch2 cchi2
  obtain ⟨res2, eres2, cres2, vres2⟩ := f_mul act q25 cact cq25
  have hv12_1 : v1_2.val[1]? = some pv1_1 := by rw [gv12_ne 1 (by decide)]; exact hpv1_1
  have hv13_0 : v1_3.val[0]? = some pv1_0' := by rw [gv13_ne 0 (by decide)]; exact gv12_eq
  have hv13_2 : v1_3.val[2]? = some cv1_0 := by rw [gv13_ne 2 (by decide), gv12_ne 2 (by decide)]; exact hcv1_0
  have hv13_3 : v1_3.val[3]? = some cv1_1 := by rw [gv13_ne 3 (by decide), gv12_ne 3 (by decide)]; exact hcv1_1
  have hv22_1 : v2_2.val[1]? = some pv2_1 := by rw [gv22_ne 1 (by decide)]; exact hpv2_1
  have hv23_0 : v2_3.val[0]? = some pv2_0' := by rw [gv23_ne 0 (by decide)]; exact gv22_eq
  have hv23_2 : v2_3.val[2]? = some cv2_0 := by rw [gv23_ne 2 (by decide), gv22_ne 2 (by decide)]; exact hcv2_0
  have hv23_3 : v2_3.val[3]? = some cv2_1 := by rw [gv23_ne 3 (by decide), gv22_ne 3 (by decide)]; exact hcv2_1
  unfold evaluate_pair_with_selectors_24 at hrun
  simp only [esr0, esr1, esc0, esc1, bind_ok, Aeneas.Std.uncurry] at hrun
  obtain ⟨u, _, hrest⟩ := bind_result hrun
  simp only [epat1, epat2, eloop2, head_producer_row_val, es492, tail_producer_row_val, es508,
    array_index_of_getElem? v1 0#usize hpv1_0, eo1h, epv1_0', ev1_2,
    array_index_of_getElem? v1_2 1#usize hv12_1, eo1t, epv1_1', ev1_3,
    array_index_of_getElem? v2 0#usize hpv2_0, eo2h, epv2_0', ev2_2,
    array_index_of_getElem? v2_2 1#usize hv22_1, eo2t, epv2_1', ev2_3,
    eact,
    array_index_of_getElem? v1_3 0#usize hv13_0, array_index_of_getElem? v1_3 1#usize gv13_eq,
    array_index_of_getElem? w1 0#usize hpw0, array_index_of_getElem? w1 1#usize hpw1,
    array_index_of_getElem? v1_3 2#usize hv13_2, array_index_of_getElem? v1_3 3#usize hv13_3,
    array_index_of_getElem? w1 2#usize hcw0, array_index_of_getElem? w1 3#usize hcw1,
    eq20, eres1,
    array_index_of_getElem? v2_3 0#usize hv23_0, array_index_of_getElem? v2_3 1#usize gv23_eq,
    array_index_of_getElem? v2_3 2#usize hv23_2, array_index_of_getElem? v2_3 3#usize hv23_3,
    eq25, eres2, bind_ok, Aeneas.Std.uncurry] at hrest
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
  simp only [↓reduceIte, show (1:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide,
    show (3:ℕ) ≠ 0 by decide, show (3:ℕ) ≠ 1 by decide, add_zero] at hg0_1 hg1_1 hg2_1 hg3_1 hg0_2 hg1_2 hg2_2 hg3_2
  refine ⟨cact, vact, cres1, ?_, cres2, ?_⟩
  · rw [vres1, vact, vq20, vchi1, vh1, vpv1_0', vo1h, vs492, voh1, vpv1_0,
      vpv1_1', vo1t, vs508, vot1, vpv1_1, vpw0, vpw1, vcv1_0, vcv1_1, vcw0, vcw1]
    simp only [UScalar.ofNatCore_val_eq]
    rw [← hg0_1, ← hg1_1, ← hg2_1, ← hg3_1, vlam1]
    unfold Payment.Pin3.helperAt Payment.Pin3.atSlot groupSide groupSlot; simp
  · rw [vres2, vact, vq25, vchi2, vh2, vpv2_0', vo2h, vs492, voh2, vpv2_0,
      vpv2_1', vo2t, vs508, vot2, vpv2_1, vpw0, vpw1, vcv2_0, vcv2_1, vcw0, vcw1]
    simp only [UScalar.ofNatCore_val_eq]
    rw [← hg0_2, ← hg1_2, ← hg2_2, ← hg3_2, vlam2]
    unfold Payment.Pin3.helperAt Payment.Pin3.atSlot groupSide groupSlot; simp

#print axioms pattern_values_and_offsets_24_refines
#print axioms evaluate_pair_with_selectors_24_refines

end
end V2.Refine.OnlineProof
