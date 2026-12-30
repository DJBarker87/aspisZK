import nkwallet.arith.ProverCopyNK
import nkwallet.arith.SumcheckDriverProverNK
import nkwallet.arith.ArithDecisionNK
import ArithTerminal

/-!
# V2-PIN-8 Total Terminal Evaluator (`ArithTerminalNK`)

Proves `payment_terminal_nk : TerminalF5W24SpecNK pub (terminalNK pay.toStatement)` for
`AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24` by combining pure
totality of `evaluate_pair_with_selectors_24` (139 links, 278 tags) and `terminal_f5w24` with
`ProverCopyNK.terminal_f5w24_nk_refines`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithTerminalNK

open Aeneas Aeneas.Std V2.Sound V2.Sound.RO.Exchange
open AspisV2Prover AspisV2Prover.aspis_core.field.quintic AspisV2Prover.aspis_core.field.decic
open AspisV2Prover.f5w24_verify AspisV2Prover.f5w24_format
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy AspisV2Prover.aspis_statement.pool_v1.f5w24_types
open AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon
open V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover8.Term
open V2.NKWallet.Arith V2.NKWallet.Arith.ProverLeaf
open V2.NKWallet.Arith.ProverBlocks V2.NKWallet.Arith.SelectorsActive V2.NKWallet.Arith.ProverCopy
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def DropScratchRawOk : Prop :=
  ∀ v : alloc.vec.Vec (Array U64 5#usize), core.mem.drop v = Result.ok ()

private theorem array_update_eq {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) :
    Array.update a i x = Result.ok (Aeneas.Std.Array.set a i x) := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlt]

private theorem from_elem_ok_rev {T : Type} (cloneInst : core.clone.Clone T) (x : T) (n : Usize)
    (hcl : cloneInst.clone x = Result.ok x) :
    ∃ v, alloc.vec.from_elem cloneInst x n = Result.ok v ∧
      v.val = List.replicate n.val x ∧ v.val.length = n.val := by
  have hspec := alloc.vec.from_elem_spec cloneInst x n hcl
  rcases outcome (alloc.vec.from_elem cloneInst x n) with hdiv | ⟨e, hfail⟩ | ⟨v, hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec
    exact ⟨v, hok, hspec.1, by rw [hspec.1, List.length_replicate]⟩

private theorem clone_array5_u64_ok_rev (a : Array U64 5#usize) :
    (core.clone.CloneArray 5#usize core.clone.CloneU64).clone a = Result.ok a := by
  have hspec := core.array.CloneArray.clone_spec core.clone.CloneU64 a
    (fun x => by simp [core.clone.impls.CloneU64.clone])
  rcases outcome (core.array.CloneArray.clone core.clone.CloneU64 a) with hdiv | ⟨e, hfail⟩ | ⟨a', hok⟩
  · rw [hdiv, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  · rw [hfail, Aeneas.Std.WP.spec_fail] at hspec; exact False.elim hspec
  · rw [hok, Aeneas.Std.WP.spec_ok] at hspec; exact hspec ▸ hok

private theorem array_idx_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], array_index_of_getElem? a i (List.getElem?_eq_getElem hlt), List.getElem?_eq_getElem hlt⟩

private theorem array_idx_mut_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x back, Array.index_mut_usize a i = Result.ok (x, back) := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], a.set i, by simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hlt]⟩

private theorem vec_idx_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x := by
  simp only [alloc.vec.Vec.index, Slice.index_usize]
  change (match v.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some x => Result.ok x) = _
  rw [h]

private theorem vec_idx_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x :=
  ⟨v.val[i.val], vec_idx_eq v i (List.getElem?_eq_getElem hi)⟩

private theorem vec_idx_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    ∃ x back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back) ∧
      ∀ y, (back y).val.length = v.val.length := by
  refine ⟨v.val[i.val], v.set i, ?_, fun y => by simp [alloc.vec.Vec.set]⟩
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
    List.getElem?_eq_getElem hi]

private theorem fold_m31_total (x : U64) : ∃ y, fold_m31 x = Result.ok y := by
  simp only [fold_m31, bind_lift]; exact ⟨_, rfl⟩

private theorem red1_total (x : U64) : ∃ y, red1 x = Result.ok y := by
  unfold red1; obtain ⟨v, hv⟩ := fold_m31_total x; rw [hv, bind_ok]
  split_ifs <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

private theorem red1_pin9_total (x : U64) :
    ∃ y, AspisV2ProverPin8.aspis_core.field.quintic.red1 x = Result.ok y := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.red1
  obtain ⟨r, hr, _⟩ := V2.NKWallet.Arith.Pin9ProverArith.rem_p_u64_ok x
  rw [hr, bind_ok]; exact ⟨_, rfl⟩

private theorem red_u64_total (x : U64) : ∃ y, red_u64 x = Result.ok y := by
  unfold red_u64
  obtain ⟨v0, hv0⟩ := fold_m31_total x; rw [hv0, bind_ok]
  obtain ⟨v1, hv1⟩ := fold_m31_total v0; rw [hv1, bind_ok]
  split_ifs <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

private theorem mul_raw_total (x y : Quintic) : ∃ r, Quintic.mul_raw x y = Result.ok r := by
  unfold Quintic.mul_raw
  obtain ⟨x0, hx0, _⟩ := array_idx_ok x 0#usize (by decide)
  obtain ⟨x1, hx1, _⟩ := array_idx_ok x 1#usize (by decide)
  obtain ⟨x2, hx2, _⟩ := array_idx_ok x 2#usize (by decide)
  obtain ⟨x3, hx3, _⟩ := array_idx_ok x 3#usize (by decide)
  obtain ⟨x4, hx4, _⟩ := array_idx_ok x 4#usize (by decide)
  obtain ⟨y0, hy0, _⟩ := array_idx_ok y 0#usize (by decide)
  obtain ⟨y1, hy1, _⟩ := array_idx_ok y 1#usize (by decide)
  obtain ⟨y2, hy2, _⟩ := array_idx_ok y 2#usize (by decide)
  obtain ⟨y3, hy3, _⟩ := array_idx_ok y 3#usize (by decide)
  obtain ⟨y4, hy4, _⟩ := array_idx_ok y 4#usize (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4, fold_m31, bind_lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem dense_push_total (d : DenseDot) (x y : Quintic) :
    ∃ d', DenseDot.push d x y = Result.ok d' := by
  unfold DenseDot.push
  obtain ⟨r, hr⟩ := mul_raw_total x y
  obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
  obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
  obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
  obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
  obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
  obtain ⟨s0, hs0, _⟩ := array_idx_ok d.sums 0#usize (by decide)
  have hu0 := array_update_eq d.sums 0#usize (U64.wrapping_add s0 r0) (by decide)
  set a0 := Aeneas.Std.Array.set d.sums 0#usize (U64.wrapping_add s0 r0)
  obtain ⟨s1, hs1, _⟩ := array_idx_ok a0 1#usize (by decide)
  have hu1 := array_update_eq a0 1#usize (U64.wrapping_add s1 r1) (by decide)
  set a1 := Aeneas.Std.Array.set a0 1#usize (U64.wrapping_add s1 r1)
  obtain ⟨s2, hs2, _⟩ := array_idx_ok a1 2#usize (by decide)
  have hu2 := array_update_eq a1 2#usize (U64.wrapping_add s2 r2) (by decide)
  set a2 := Aeneas.Std.Array.set a1 2#usize (U64.wrapping_add s2 r2)
  obtain ⟨s3, hs3, _⟩ := array_idx_ok a2 3#usize (by decide)
  have hu3 := array_update_eq a2 3#usize (U64.wrapping_add s3 r3) (by decide)
  set a3 := Aeneas.Std.Array.set a2 3#usize (U64.wrapping_add s3 r3)
  obtain ⟨s4, hs4, _⟩ := array_idx_ok a3 4#usize (by decide)
  have hu4 := array_update_eq a3 4#usize (U64.wrapping_add s4 r4) (by decide)
  simp only [hr, hr0, hr1, hr2, hr3, hr4, hs0, hu0, hs1, hu1, hs2, hu2, hs3, hu3, hs4, hu4,
    bind_lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem dense_finish_total (d : DenseDot) : ∃ q, DenseDot.finish d = Result.ok q := by
  unfold DenseDot.finish
  obtain ⟨s0, hs0, _⟩ := array_idx_ok d.sums 0#usize (by decide)
  obtain ⟨s1, hs1, _⟩ := array_idx_ok d.sums 1#usize (by decide)
  obtain ⟨s2, hs2, _⟩ := array_idx_ok d.sums 2#usize (by decide)
  obtain ⟨s3, hs3, _⟩ := array_idx_ok d.sums 3#usize (by decide)
  obtain ⟨s4, hs4, _⟩ := array_idx_ok d.sums 4#usize (by decide)
  obtain ⟨r0, hr0⟩ := red_u64_total s0
  obtain ⟨r1, hr1⟩ := red_u64_total s1
  obtain ⟨r2, hr2⟩ := red_u64_total s2
  obtain ⟨r3, hr3⟩ := red_u64_total s3
  obtain ⟨r4, hr4⟩ := red_u64_total s4
  simp only [hs0, hs1, hs2, hs3, hs4, hr0, hr1, hr2, hr3, hr4, bind_ok]
  exact ⟨_, rfl⟩

private theorem quintic_add_loop_total (x y : Quintic) :
    ∀ (rem : ℕ) (i : Usize) (out : Array U32 5#usize), i.val + rem = 5 →
      ∃ z, Quintic.add_loop x y out i = Result.ok z := by
  intro rem
  induction rem with
  | zero =>
    intro i out hsum
    have hstop : ¬ i < 5#usize := show ¬ i.val < 5 by omega
    refine ⟨out, ?_⟩
    unfold Quintic.add_loop; rw [loop]
    simp only [Quintic.add_loop.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro i out hsum
    have hilt : i.val < 5 := by omega
    have hcond : i < 5#usize := hilt
    obtain ⟨x_i, hx_i, _⟩ := array_idx_ok x i hilt
    obtain ⟨y_i, hy_i, _⟩ := array_idx_ok y i hilt
    set s := U32.wrapping_add x_i y_i
    set s1 := if s ≥ P_U32 then U32.wrapping_sub s P_U32 else s
    have hu := array_update_eq out i s1 hilt
    have hS : 6 < UScalar.size .Usize := UScalar.hSize 6#usize
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : Quintic.add_loop.body x y out i =
        Result.ok (.cont (x, y, Aeneas.Std.Array.set out i s1, Usize.wrapping_add i 1#usize)) := by
      unfold Quintic.add_loop.body
      simp only [hcond, ↓reduceIte, hx_i, hy_i, bind_lift, bind_ok]
      by_cases hc : x_i.wrapping_add y_i ≥ P_U32
      · simp only [s1, s, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
      · simp only [s1, s, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
    obtain ⟨z, hz⟩ := ih (Usize.wrapping_add i 1#usize) (Aeneas.Std.Array.set out i s1) (by omega)
    refine ⟨z, ?_⟩
    unfold Quintic.add_loop; rw [loop]; simp only [hbody, bind_ok]; exact hz

private theorem quintic_add_total (x y : Quintic) : ∃ z, Quintic.add x y = Result.ok z := by
  obtain ⟨z, hz⟩ := quintic_add_loop_total x y 5 0#usize (Array.repeat 5#usize 0#u32) (by decide)
  exact ⟨z, by simp only [Quintic.add, hz, bind_ok]⟩

private theorem quintic_sub_loop_total (x y : Quintic) :
    ∀ (rem : ℕ) (i : Usize) (out : Array U32 5#usize), i.val + rem = 5 →
      ∃ z, Quintic.sub_loop x y out i = Result.ok z := by
  intro rem
  induction rem with
  | zero =>
    intro i out hsum
    have hstop : ¬ i < 5#usize := show ¬ i.val < 5 by omega
    refine ⟨out, ?_⟩
    unfold Quintic.sub_loop; rw [loop]
    simp only [Quintic.sub_loop.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro i out hsum
    have hilt : i.val < 5 := by omega
    have hcond : i < 5#usize := hilt
    obtain ⟨x_i, hx_i, _⟩ := array_idx_ok x i hilt
    obtain ⟨y_i, hy_i, _⟩ := array_idx_ok y i hilt
    set s1 := if x_i ≥ y_i then U32.wrapping_sub x_i y_i else U32.wrapping_add x_i (U32.wrapping_sub P_U32 y_i)
    have hu := array_update_eq out i s1 hilt
    have hS : 6 < UScalar.size .Usize := UScalar.hSize 6#usize
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : Quintic.sub_loop.body x y out i =
        Result.ok (.cont (x, y, Aeneas.Std.Array.set out i s1, Usize.wrapping_add i 1#usize)) := by
      unfold Quintic.sub_loop.body
      simp only [hcond, ↓reduceIte, hx_i, hy_i, bind_lift, bind_ok]
      by_cases hc : x_i ≥ y_i
      · simp only [s1, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
      · simp only [s1, hc, ↓reduceIte, bind_ok] at hu ⊢; rw [hu, bind_ok]
    obtain ⟨z, hz⟩ := ih (Usize.wrapping_add i 1#usize) (Aeneas.Std.Array.set out i s1) (by omega)
    refine ⟨z, ?_⟩
    unfold Quintic.sub_loop; rw [loop]; simp only [hbody, bind_ok]; exact hz

private theorem quintic_sub_total (x y : Quintic) : ∃ z, Quintic.sub x y = Result.ok z := by
  obtain ⟨z, hz⟩ := quintic_sub_loop_total x y 5 0#usize (Array.repeat 5#usize 0#u32) (by decide)
  exact ⟨z, by simp only [Quintic.sub, hz, bind_ok]⟩

private theorem quintic_mul_total (x y : Quintic) : ∃ z, Quintic.mul x y = Result.ok z := by
  unfold Quintic.mul
  obtain ⟨r, hr⟩ := mul_raw_total x y
  obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
  obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
  obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
  obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
  obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
  obtain ⟨u0, hu0⟩ := red1_total r0
  obtain ⟨u1, hu1⟩ := red1_total r1
  obtain ⟨u2, hu2⟩ := red1_total r2
  obtain ⟨u3, hu3⟩ := red1_total r3
  obtain ⟨u4, hu4⟩ := red1_total r4
  simp only [hr, hr0, hr1, hr2, hr3, hr4, hu0, hu1, hu2, hu3, hu4, bind_ok]
  exact ⟨_, rfl⟩

private theorem link_weight_total (wk wl : U8) (idx : U64) (variant : Variant24) :
    ∃ b, link_weight_24 wk wl idx variant = Result.ok b := by
  unfold link_weight_24
  split <;> first | (simp only [bind_lift]; exact ⟨_, rfl⟩) | (cases variant <;> exact ⟨_, rfl⟩)

private theorem copy_residual_total (pv pw cv cw : Array Quintic 2#usize) (h chi : Quintic) :
    ∃ q, copy_residual_24 pv pw cv cw h chi = Result.ok q := by
  unfold copy_residual_24
  obtain ⟨pv0, hpv0, _⟩ := array_idx_ok pv 0#usize (by decide)
  obtain ⟨pv1, hpv1, _⟩ := array_idx_ok pv 1#usize (by decide)
  obtain ⟨cv0, hcv0, _⟩ := array_idx_ok cv 0#usize (by decide)
  obtain ⟨cv1, hcv1, _⟩ := array_idx_ok cv 1#usize (by decide)
  obtain ⟨pw0, hpw0, _⟩ := array_idx_ok pw 0#usize (by decide)
  obtain ⟨pw1, hpw1, _⟩ := array_idx_ok pw 1#usize (by decide)
  obtain ⟨cw0, hcw0, _⟩ := array_idx_ok cw 0#usize (by decide)
  obtain ⟨cw1, hcw1, _⟩ := array_idx_ok cw 1#usize (by decide)
  obtain ⟨d0, hd0⟩ := quintic_sub_total chi pv0
  obtain ⟨d1, hd1⟩ := quintic_sub_total chi pv1
  obtain ⟨d2, hd2⟩ := quintic_sub_total chi cv0
  obtain ⟨d3, hd3⟩ := quintic_sub_total chi cv1
  obtain ⟨pd, hpd⟩ := quintic_mul_total d0 d1
  obtain ⟨cd, hcd⟩ := quintic_mul_total d2 d3
  obtain ⟨q5, hq5⟩ := quintic_mul_total pw0 d1
  obtain ⟨q7, hq7⟩ := quintic_mul_total pw1 d0
  obtain ⟨pn, hpn⟩ := quintic_add_total q5 q7
  obtain ⟨q9, hq9⟩ := quintic_mul_total cw0 d3
  obtain ⟨q11, hq11⟩ := quintic_mul_total cw1 d2
  obtain ⟨cn, hcn⟩ := quintic_add_total q9 q11
  obtain ⟨q12, hq12⟩ := quintic_mul_total h cd
  obtain ⟨q13, hq13⟩ := quintic_add_total q12 cn
  obtain ⟨q14, hq14⟩ := quintic_mul_total pd q13
  obtain ⟨q15, hq15⟩ := quintic_mul_total cd pn
  obtain ⟨unm, hunm⟩ := quintic_sub_total q14 q15
  obtain ⟨q16, hq16⟩ := quintic_mul_total pd cd
  obtain ⟨res, hres⟩ := quintic_mul_total q16 unm
  simp only [hpv0, hpv1, hcv0, hcv1, hpw0, hpw1, hcw0, hcw1,
    hd0, hd1, hd2, hd3, hpd, hcd, hq5, hq7, hpn, hq9, hq11, hcn, hq12, hq13, hq14, hq15, hunm,
    hq16, hres, bind_ok]
  exact ⟨res, rfl⟩

private theorem copy_tables_bounds :
    N_GL = 29#usize ∧ N_SCRATCH = 74#usize ∧ AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT = 139#usize ∧
    COPY_PATTERNS_24_COUNT = 12#usize ∧
    (∀ i : Fin 139,
      let lk := AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[i.val]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property, UScalar.ofNatCore_val_eq]; exact i.isLt)
      (U16.wrapping_shr lk.p_row 4#u32).val < 64 ∧
      (U16.wrapping_shr lk.c_row 4#u32).val < 64 ∧
      lk.p_gl.val < 74 ∧ lk.c_gl.val < 74 ∧
      29 + lk.p_gpl.val < 74 ∧ 29 + lk.c_gpl.val < 74) ∧
    (∀ g : Fin 4,
      let c0 := (GL_OFFSETS.val[g.val]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      let c1 := (GL_OFFSETS.val[g.val + 1]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      let p0 := (GPL_OFFSETS.val[g.val]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      let p1 := (GPL_OFFSETS.val[g.val + 1]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val
      c0 ≤ c1 ∧ c1 ≤ 29 ∧ p0 ≤ p1 ∧ p1 ≤ 45) ∧
    (∀ c : Fin 29,
      (GL_LOCALS.val[c.val]'(by simp only [GL_LOCALS.property, UScalar.ofNatCore_val_eq]; exact c.isLt)).val < 16 ∧
      (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val ≤
        (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val + 1]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val ∧
      (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val + 1]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)).val ≤ 278) ∧
    (∀ t : Fin 278, (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.val[t.val]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.property, UScalar.ofNatCore_val_eq]; exact t.isLt)).val < 64) ∧
    (∀ pc : Fin 45,
      (GPL_LOCALS.val[pc.val]'(by simp only [GPL_LOCALS.property, UScalar.ofNatCore_val_eq]; exact pc.isLt)).val < 16 ∧
      (GPL_PATS.val[pc.val]'(by simp only [GPL_PATS.property, UScalar.ofNatCore_val_eq]; exact pc.isLt)).val < 12) := by
  unfold N_GL N_SCRATCH AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT COPY_PATTERNS_24_COUNT
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24 GL_OFFSETS GPL_OFFSETS GL_LOCALS AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS GPL_LOCALS GPL_PATS
  decide

private theorem add_quintic_to_raw_total (sr : alloc.vec.Vec (Array U64 5#usize))
    (hsr : sr.val.length = 74) (idx : Usize) (hidx : idx.val < 74) (q : Quintic) :
    ∃ sr', (do
      let (dst, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize)) sr idx
      let i0 ← Array.index_usize q 0#usize
      let i1 ← lift (UScalar.cast .U64 i0)
      let i2 ← Array.index_usize dst 0#usize
      let i3 ← lift (Std.U64.wrapping_add i2 i1)
      let d1 ← Array.update dst 0#usize i3
      let i4 ← Array.index_usize q 1#usize
      let i5 ← lift (UScalar.cast .U64 i4)
      let i6 ← Array.index_usize d1 1#usize
      let i7 ← lift (Std.U64.wrapping_add i6 i5)
      let d2 ← Array.update d1 1#usize i7
      let i8 ← Array.index_usize q 2#usize
      let i9 ← lift (UScalar.cast .U64 i8)
      let i10 ← Array.index_usize d2 2#usize
      let i11 ← lift (Std.U64.wrapping_add i10 i9)
      let d3 ← Array.update d2 2#usize i11
      let i12 ← Array.index_usize q 3#usize
      let i13 ← lift (UScalar.cast .U64 i12)
      let i14 ← Array.index_usize d3 3#usize
      let i15 ← lift (Std.U64.wrapping_add i14 i13)
      let d4 ← Array.update d3 3#usize i15
      let i16 ← Array.index_usize q 4#usize
      let i17 ← lift (UScalar.cast .U64 i16)
      let i18 ← Array.index_usize d4 4#usize
      let i19 ← lift (Std.U64.wrapping_add i18 i17)
      let d5 ← Array.update d4 4#usize i19
      Result.ok (back d5)) = Result.ok sr' ∧ sr'.val.length = 74 := by
  obtain ⟨dst, back, hmut, hlen⟩ := vec_idx_mut_ok sr idx (by omega)
  obtain ⟨q0, hq0, _⟩ := array_idx_ok q 0#usize (by decide)
  obtain ⟨q1, hq1, _⟩ := array_idx_ok q 1#usize (by decide)
  obtain ⟨q2, hq2, _⟩ := array_idx_ok q 2#usize (by decide)
  obtain ⟨q3, hq3, _⟩ := array_idx_ok q 3#usize (by decide)
  obtain ⟨q4, hq4, _⟩ := array_idx_ok q 4#usize (by decide)
  obtain ⟨s0, hs0, _⟩ := array_idx_ok dst 0#usize (by decide)
  have hu0 := array_update_eq dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0)) (by decide)
  set d1 := Aeneas.Std.Array.set dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0))
  obtain ⟨s1, hs1, _⟩ := array_idx_ok d1 1#usize (by decide)
  have hu1 := array_update_eq d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1)) (by decide)
  set d2 := Aeneas.Std.Array.set d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1))
  obtain ⟨s2, hs2, _⟩ := array_idx_ok d2 2#usize (by decide)
  have hu2 := array_update_eq d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2)) (by decide)
  set d3 := Aeneas.Std.Array.set d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2))
  obtain ⟨s3, hs3, _⟩ := array_idx_ok d3 3#usize (by decide)
  have hu3 := array_update_eq d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3)) (by decide)
  set d4 := Aeneas.Std.Array.set d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3))
  obtain ⟨s4, hs4, _⟩ := array_idx_ok d4 4#usize (by decide)
  have hu4 := array_update_eq d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4)) (by decide)
  set d5 := Aeneas.Std.Array.set d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4))
  refine ⟨back d5, ?_, by rw [hlen, hsr]⟩
  simp only [hmut, hq0, hq1, hq2, hq3, hq4, hs0, hu0, hs1, hu1, hs2, hu2, hs3, hu3, hs4, hu4,
    bind_lift, bind_ok, Aeneas.Std.uncurry]

private theorem add_quintic_to_raw_cont {β : Type} (sr : alloc.vec.Vec (Array U64 5#usize))
    (hsr : sr.val.length = 74) (idx : Usize) (hidx : idx.val < 74) (q : Quintic)
    (k : alloc.vec.Vec (Array U64 5#usize) → Result β) :
    ∃ sr', sr'.val.length = 74 ∧ (do
      let (dst, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize)) sr idx
      let i0 ← Array.index_usize q 0#usize
      let i1 ← lift (UScalar.cast .U64 i0)
      let i2 ← Array.index_usize dst 0#usize
      let i3 ← lift (Std.U64.wrapping_add i2 i1)
      let d1 ← Array.update dst 0#usize i3
      let i4 ← Array.index_usize q 1#usize
      let i5 ← lift (UScalar.cast .U64 i4)
      let i6 ← Array.index_usize d1 1#usize
      let i7 ← lift (Std.U64.wrapping_add i6 i5)
      let d2 ← Array.update d1 1#usize i7
      let i8 ← Array.index_usize q 2#usize
      let i9 ← lift (UScalar.cast .U64 i8)
      let i10 ← Array.index_usize d2 2#usize
      let i11 ← lift (Std.U64.wrapping_add i10 i9)
      let d3 ← Array.update d2 2#usize i11
      let i12 ← Array.index_usize q 3#usize
      let i13 ← lift (UScalar.cast .U64 i12)
      let i14 ← Array.index_usize d3 3#usize
      let i15 ← lift (Std.U64.wrapping_add i14 i13)
      let d4 ← Array.update d3 3#usize i15
      let i16 ← Array.index_usize q 4#usize
      let i17 ← lift (UScalar.cast .U64 i16)
      let i18 ← Array.index_usize d4 4#usize
      let i19 ← lift (Std.U64.wrapping_add i18 i17)
      let d5 ← Array.update d4 4#usize i19
      k (back d5)) = k sr' := by
  obtain ⟨dst, back, hmut, hlen⟩ := vec_idx_mut_ok sr idx (by omega)
  obtain ⟨q0, hq0, _⟩ := array_idx_ok q 0#usize (by decide)
  obtain ⟨q1, hq1, _⟩ := array_idx_ok q 1#usize (by decide)
  obtain ⟨q2, hq2, _⟩ := array_idx_ok q 2#usize (by decide)
  obtain ⟨q3, hq3, _⟩ := array_idx_ok q 3#usize (by decide)
  obtain ⟨q4, hq4, _⟩ := array_idx_ok q 4#usize (by decide)
  obtain ⟨s0, hs0, _⟩ := array_idx_ok dst 0#usize (by decide)
  have hu0 := array_update_eq dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0)) (by decide)
  set d1 := Aeneas.Std.Array.set dst 0#usize (U64.wrapping_add s0 (UScalar.cast .U64 q0))
  obtain ⟨s1, hs1, _⟩ := array_idx_ok d1 1#usize (by decide)
  have hu1 := array_update_eq d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1)) (by decide)
  set d2 := Aeneas.Std.Array.set d1 1#usize (U64.wrapping_add s1 (UScalar.cast .U64 q1))
  obtain ⟨s2, hs2, _⟩ := array_idx_ok d2 2#usize (by decide)
  have hu2 := array_update_eq d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2)) (by decide)
  set d3 := Aeneas.Std.Array.set d2 2#usize (U64.wrapping_add s2 (UScalar.cast .U64 q2))
  obtain ⟨s3, hs3, _⟩ := array_idx_ok d3 3#usize (by decide)
  have hu3 := array_update_eq d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3)) (by decide)
  set d4 := Aeneas.Std.Array.set d3 3#usize (U64.wrapping_add s3 (UScalar.cast .U64 q3))
  obtain ⟨s4, hs4, _⟩ := array_idx_ok d4 4#usize (by decide)
  have hu4 := array_update_eq d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4)) (by decide)
  set d5 := Aeneas.Std.Array.set d4 4#usize (U64.wrapping_add s4 (UScalar.cast .U64 q4))
  refine ⟨back d5, by rw [hlen, hsr], ?_⟩
  simp only [hmut, hq0, hq1, hq2, hq3, hq4, hs0, hu0, hs1, hu1, hs2, hu2, hs3, hu3, hs4, hu4,
    bind_lift, bind_ok, Aeneas.Std.uncurry]

private theorem from_usize_u8_val_rev (x : U8) : (core.convert.num.FromUsizeU8.from x).val = x.val := by
  have hS := usize_size_ge; rw [UScalar.size_def] at hS
  have hx := x.hBounds
  change (UScalar.cast .Usize x).val = x.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  change x.val < 256 at hx; omega

private theorem from_usize_u16_val_rev (x : U16) : (core.convert.num.FromUsizeU16.from x).val = x.val := by
  have hS := usize_size_ge; rw [UScalar.size_def] at hS
  have hx := x.hBounds
  change (UScalar.cast .Usize x).val = x.val
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  change x.val < 65536 at hx; omega

private theorem copy_loop0_total (sel : Selectors24) (append_index : U64) (variant : Variant24) :
    ∀ (rem : ℕ) (idx : Usize) (sr : alloc.vec.Vec (Array U64 5#usize)),
      idx.val + rem = 139 → sr.val.length = 74 →
      ∃ sr', AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0 sel append_index variant sr idx =
          Result.ok (sel, sr') ∧ sr'.val.length = 74 := by
  intro rem
  induction rem with
  | zero =>
    intro idx sr hsum hlen
    have hstop : ¬ idx < AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT := by
      rw [copy_tables_bounds.2.2.1]; change ¬ idx.val < 139; omega
    refine ⟨sr, ?_, hlen⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0; rw [loop]
    simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0.body, hstop, ↓reduceIte, bind_ok]
  | succ k ih =>
    intro idx sr hsum hlen
    have hilt : idx.val < 139 := by omega
    have hcond : idx < AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24_COUNT := by rw [copy_tables_bounds.2.2.1]; exact hilt
    have hlk_at : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[idx.val]? = some (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[idx.val]'(by rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact hilt)) :=
      List.getElem?_eq_getElem (by rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact hilt)
    set lk := AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.val[idx.val]'(by rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24.property]; exact hilt)
    have hlk_idx : Array.index_usize AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24 idx = Result.ok lk := array_index_of_getElem? AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_LINKS_24 idx hlk_at
    obtain ⟨hp_row, hc_row, hp_gl, hc_gl, hp_gpl, hc_gpl⟩ := copy_tables_bounds.2.2.2.2.1 ⟨idx.val, hilt⟩
    obtain ⟨act, hact⟩ := link_weight_total lk.wk lk.wl append_index variant
    obtain ⟨q, hq, _⟩ := array_idx_ok sel.high (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.p_row 4#u32))
      (by rw [from_usize_u16_val_rev]; exact hp_row)
    obtain ⟨q1, hq1, _⟩ := array_idx_ok sel.high (core.convert.num.FromUsizeU16.from (U16.wrapping_shr lk.c_row 4#u32))
      (by rw [from_usize_u16_val_rev]; exact hc_row)
    have hS : 140 < UScalar.size .Usize := UScalar.hSize 140#usize
    have hidx1 : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hstep1 : ∃ sr1,
        (if act then do
          let (dst, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
            sr (core.convert.num.FromUsizeU8.from lk.p_gl)
          let i5 ← Array.index_usize q 0#usize; let i6 ← lift (UScalar.cast .U64 i5)
          let i7 ← Array.index_usize dst 0#usize; let i8 ← lift (Std.U64.wrapping_add i7 i6)
          let dst1 ← Array.update dst 0#usize i8
          let i9 ← Array.index_usize q 1#usize; let i10 ← lift (UScalar.cast .U64 i9)
          let i11 ← Array.index_usize dst1 1#usize; let i12 ← lift (Std.U64.wrapping_add i11 i10)
          let dst2 ← Array.update dst1 1#usize i12
          let i13 ← Array.index_usize q 2#usize; let i14 ← lift (UScalar.cast .U64 i13)
          let i15 ← Array.index_usize dst2 2#usize; let i16 ← lift (Std.U64.wrapping_add i15 i14)
          let dst3 ← Array.update dst2 2#usize i16
          let i17 ← Array.index_usize q 3#usize; let i18 ← lift (UScalar.cast .U64 i17)
          let i19 ← Array.index_usize dst3 3#usize; let i20 ← lift (Std.U64.wrapping_add i19 i18)
          let dst4 ← Array.update dst3 3#usize i20
          let i21 ← Array.index_usize q 4#usize; let i22 ← lift (UScalar.cast .U64 i21)
          let i23 ← Array.index_usize dst4 4#usize; let i24 ← lift (Std.U64.wrapping_add i23 i22)
          let dst5 ← Array.update dst4 4#usize i24
          let sr2 := back dst5
          let (dst6, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
            sr2 (core.convert.num.FromUsizeU8.from lk.c_gl)
          let i26 ← Array.index_usize q1 0#usize; let i27 ← lift (UScalar.cast .U64 i26)
          let i28 ← Array.index_usize dst6 0#usize; let i29 ← lift (Std.U64.wrapping_add i28 i27)
          let dst7 ← Array.update dst6 0#usize i29
          let i30 ← Array.index_usize q1 1#usize; let i31 ← lift (UScalar.cast .U64 i30)
          let i32 ← Array.index_usize dst7 1#usize; let i33 ← lift (Std.U64.wrapping_add i32 i31)
          let dst8 ← Array.update dst7 1#usize i33
          let i34 ← Array.index_usize q1 2#usize; let i35 ← lift (UScalar.cast .U64 i34)
          let i36 ← Array.index_usize dst8 2#usize; let i37 ← lift (Std.U64.wrapping_add i36 i35)
          let dst9 ← Array.update dst8 2#usize i37
          let i38 ← Array.index_usize q1 3#usize; let i39 ← lift (UScalar.cast .U64 i38)
          let i40 ← Array.index_usize dst9 3#usize; let i41 ← lift (Std.U64.wrapping_add i40 i39)
          let dst10 ← Array.update dst9 3#usize i41
          let i42 ← Array.index_usize q1 4#usize; let i43 ← lift (UScalar.cast .U64 i42)
          let i44 ← Array.index_usize dst10 4#usize; let i45 ← lift (Std.U64.wrapping_add i44 i43)
          let a ← Array.update dst10 4#usize i45
          Result.ok (back1 a)
        else Result.ok sr) = Result.ok sr1 ∧ sr1.val.length = 74 := by
      cases act
      · exact ⟨sr, rfl, hlen⟩
      · simp only [↓reduceIte]
        obtain ⟨sr2, hlen2, eq1⟩ := add_quintic_to_raw_cont sr hlen
          (core.convert.num.FromUsizeU8.from lk.p_gl) (by rw [from_usize_u8_val_rev]; exact hp_gl) q
          (fun sr2 => do
            let (dst6, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
              sr2 (core.convert.num.FromUsizeU8.from lk.c_gl)
            let i26 ← Array.index_usize q1 0#usize; let i27 ← lift (UScalar.cast .U64 i26)
            let i28 ← Array.index_usize dst6 0#usize; let i29 ← lift (Std.U64.wrapping_add i28 i27)
            let dst7 ← Array.update dst6 0#usize i29
            let i30 ← Array.index_usize q1 1#usize; let i31 ← lift (UScalar.cast .U64 i30)
            let i32 ← Array.index_usize dst7 1#usize; let i33 ← lift (Std.U64.wrapping_add i32 i31)
            let dst8 ← Array.update dst7 1#usize i33
            let i34 ← Array.index_usize q1 2#usize; let i35 ← lift (UScalar.cast .U64 i34)
            let i36 ← Array.index_usize dst8 2#usize; let i37 ← lift (Std.U64.wrapping_add i36 i35)
            let dst9 ← Array.update dst8 2#usize i37
            let i38 ← Array.index_usize q1 3#usize; let i39 ← lift (UScalar.cast .U64 i38)
            let i40 ← Array.index_usize dst9 3#usize; let i41 ← lift (Std.U64.wrapping_add i40 i39)
            let dst10 ← Array.update dst9 3#usize i41
            let i42 ← Array.index_usize q1 4#usize; let i43 ← lift (UScalar.cast .U64 i42)
            let i44 ← Array.index_usize dst10 4#usize; let i45 ← lift (Std.U64.wrapping_add i44 i43)
            let a ← Array.update dst10 4#usize i45
            Result.ok (back1 a))
        obtain ⟨sr3, esr3, hlen3⟩ := add_quintic_to_raw_total sr2 hlen2
          (core.convert.num.FromUsizeU8.from lk.c_gl) (by rw [from_usize_u8_val_rev]; exact hc_gl) q1
        exact ⟨sr3, eq1.trans esr3, hlen3⟩
    obtain ⟨sr1, esr1, hlen1⟩ := hstep1
    have hp_gpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)).val < 74 := by
      have h29 : N_GL.val = 29 := by rw [copy_tables_bounds.1]; rfl
      have hltS : 29 + lk.p_gpl.val < UScalar.size .Usize :=
        Nat.lt_trans hp_gpl (Nat.lt_trans (by decide : 74 < 140) hS)
      rw [Usize.wrapping_add_val_eq, h29, from_usize_u8_val_rev, Nat.mod_eq_of_lt hltS]; exact hp_gpl
    have hc_gpl_v : (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)).val < 74 := by
      have h29 : N_GL.val = 29 := by rw [copy_tables_bounds.1]; rfl
      have hltS : 29 + lk.c_gpl.val < UScalar.size .Usize :=
        Nat.lt_trans hc_gpl (Nat.lt_trans (by decide : 74 < 140) hS)
      rw [Usize.wrapping_add_val_eq, h29, from_usize_u8_val_rev, Nat.mod_eq_of_lt hltS]; exact hc_gpl
    obtain ⟨sr2, hlen2, eq2⟩ := add_quintic_to_raw_cont sr1 hlen1
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.p_gpl)) hp_gpl_v q
      (fun sr2 => do
        let (dst6, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array U64 5#usize))
          sr2 (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl))
        let i26 ← Array.index_usize q1 0#usize; let i27 ← lift (UScalar.cast .U64 i26)
        let i28 ← Array.index_usize dst6 0#usize; let i29 ← lift (Std.U64.wrapping_add i28 i27)
        let dst7 ← Array.update dst6 0#usize i29
        let i30 ← Array.index_usize q1 1#usize; let i31 ← lift (UScalar.cast .U64 i30)
        let i32 ← Array.index_usize dst7 1#usize; let i33 ← lift (Std.U64.wrapping_add i32 i31)
        let dst8 ← Array.update dst7 1#usize i33
        let i34 ← Array.index_usize q1 2#usize; let i35 ← lift (UScalar.cast .U64 i34)
        let i36 ← Array.index_usize dst8 2#usize; let i37 ← lift (Std.U64.wrapping_add i36 i35)
        let dst9 ← Array.update dst8 2#usize i37
        let i38 ← Array.index_usize q1 3#usize; let i39 ← lift (UScalar.cast .U64 i38)
        let i40 ← Array.index_usize dst9 3#usize; let i41 ← lift (Std.U64.wrapping_add i40 i39)
        let dst10 ← Array.update dst9 3#usize i41
        let i42 ← Array.index_usize q1 4#usize; let i43 ← lift (UScalar.cast .U64 i42)
        let i44 ← Array.index_usize dst10 4#usize; let i45 ← lift (Std.U64.wrapping_add i44 i43)
        let a ← Array.update dst10 4#usize i45
        Result.ok (ControlFlow.cont (β := Selectors24 × alloc.vec.Vec (Array U64 5#usize))
          (back1 a, Usize.wrapping_add idx 1#usize)))
    obtain ⟨sr3, hlen3, eq3⟩ := add_quintic_to_raw_cont sr2 hlen2
      (Usize.wrapping_add N_GL (core.convert.num.FromUsizeU8.from lk.c_gpl)) hc_gpl_v q1
      (fun sr3 => Result.ok (ControlFlow.cont (β := Selectors24 × alloc.vec.Vec (Array U64 5#usize))
        (sr3, Usize.wrapping_add idx 1#usize)))
    obtain ⟨sr', esr', hlen'⟩ := ih (Usize.wrapping_add idx 1#usize) sr3 (by omega) hlen3
    refine ⟨sr', ?_, hlen'⟩
    have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0.body sel append_index variant sr idx =
        Result.ok (.cont (sr3, Usize.wrapping_add idx 1#usize)) := by
      unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0.body
      simp only [eq_aspis_statement_pool_v1_f5w24_copy_link_weight_24,
        eq_aspis_statement_pool_v1_f5w24_copy_N_GL]
      simp only [hcond, ↓reduceIte, hlk_idx, hact, hq, hq1, bind_lift, bind_ok]
      have esr1' := esr1; simp only [bind_lift] at esr1'
      rw [esr1', bind_ok]
      have eq2' := eq2.trans eq3; simp only [bind_lift] at eq2'
      exact eq2'
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop0; rw [loop]; simp only [hbody, bind_ok]
    exact esr'

private theorem copy_loop1_total (sr : alloc.vec.Vec (Array U64 5#usize)) (hsr : sr.val.length = 74) :
    ∀ (rem : ℕ) (k : Usize) (sc : alloc.vec.Vec Quintic),
      k.val + rem = 74 → sc.val.length = 74 →
      ∃ sc', AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 sr sc k = Result.ok sc' ∧ sc'.val.length = 74 := by
  intro rem
  induction rem with
  | zero =>
    intro k sc hsum hlen
    have hstop : ¬ k < N_SCRATCH := by rw [copy_tables_bounds.2.1]; change ¬ k.val < 74; omega
    refine ⟨sc, ?_, hlen⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1; rw [loop]
    simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body, eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro k sc hsum hlen
    have hklt : k.val < 74 := by omega
    have hcond : k < N_SCRATCH := by rw [copy_tables_bounds.2.1]; exact hklt
    obtain ⟨r, hr⟩ := vec_idx_ok sr k (by omega)
    obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
    obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
    obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
    obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
    obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
    obtain ⟨u0, hu0⟩ := red1_pin9_total r0
    obtain ⟨u1, hu1⟩ := red1_pin9_total r1
    obtain ⟨u2, hu2⟩ := red1_pin9_total r2
    obtain ⟨u3, hu3⟩ := red1_pin9_total r3
    obtain ⟨u4, hu4⟩ := red1_pin9_total r4
    obtain ⟨_, back, hmut, hblen⟩ := vec_idx_mut_ok sc k (by omega)
    have hS : 84 < UScalar.size .Usize := UScalar.hSize 84#usize
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    set sc1 := back (Array.make 5#usize [u0, u1, u2, u3, u4])
    obtain ⟨sc', esc', hlen'⟩ := ih (Usize.wrapping_add k 1#usize) sc1 (by omega) (by rw [hblen, hlen])
    refine ⟨sc', ?_, hlen'⟩
    have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body sr sc k =
        Result.ok (.cont (sc1, Usize.wrapping_add k 1#usize)) := by
      simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body, eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH, hcond, ↓reduceIte, hr,
        hr0, hr1, hr2, hr3, hr4, hu0, hu1, hu2, hu3, hu4, hmut, bind_lift, bind_ok, Aeneas.Std.uncurry]
      rfl
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1; rw [loop]; simp only [hbody, bind_ok]
    exact esc'

private theorem copy_loop2_loop0_loop0_total (a : Array Quintic 64#usize) (t1 : Usize) (ht1 : t1.val ≤ 278) :
    ∀ (rem : ℕ) (t : Usize) (sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 : U64),
      t.val + rem = t1.val →
      ∃ out, AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0 a t1 sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 t =
        Result.ok out := by
  intro rem
  induction rem with
  | zero =>
    intro t sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 hsum
    have hstop : ¬ t < t1 := show ¬ t.val < t1.val by omega
    refine ⟨(sh0, sh1, sh2, sh3, sh4, sd0, sd1, sd2, sd3, sd4), ?_⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]
    simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0.body, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro t sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 hsum
    have htlt : t.val < t1.val := by omega
    have ht278 : t.val < 278 := by omega
    have hcond : t < t1 := htlt
    have htb_at : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.val[t.val]? = some (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.val[t.val]'(by rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.property]; exact ht278)) :=
      List.getElem?_eq_getElem (by rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.property]; exact ht278)
    have htb : Array.index_usize AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS t = Result.ok (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.val[t.val]'(by rw [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS.property]; exact ht278)) :=
      array_index_of_getElem? AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_BLOCKS t htb_at
    have hblk := copy_tables_bounds.2.2.2.2.2.2.2.1 ⟨t.val, ht278⟩
    obtain ⟨q, hq, _⟩ := array_idx_ok a (core.convert.num.FromUsizeU8.from _) (by rw [from_usize_u8_val_rev]; exact hblk)
    obtain ⟨tv, htv, _⟩ := array_idx_ok AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_VALS t ht278
    obtain ⟨q0, hq0, _⟩ := array_idx_ok q 0#usize (by decide)
    obtain ⟨q1, hq1, _⟩ := array_idx_ok q 1#usize (by decide)
    obtain ⟨q2, hq2, _⟩ := array_idx_ok q 2#usize (by decide)
    obtain ⟨q3, hq3, _⟩ := array_idx_ok q 3#usize (by decide)
    obtain ⟨q4, hq4, _⟩ := array_idx_ok q 4#usize (by decide)
    have hS : 281 < UScalar.size .Usize := UScalar.hSize 281#usize
    have ht2 : (Usize.wrapping_add t 1#usize).val = t.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbody : ∃ sh0' sh1' sh2' sh3' sh4' sd0' sd1' sd2' sd3' sd4',
        AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0.body a t1 sh0 sh1 sh2 sh3 sh4 sd0 sd1 sd2 sd3 sd4 t =
        Result.ok (.cont (sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4', Usize.wrapping_add t 1#usize)) := by
      simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0.body, hcond, ↓reduceIte,
        htb, hq, htv, hq0, hq1, hq2, hq3, hq4, bind_lift, bind_ok]
      exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    obtain ⟨sh0', sh1', sh2', sh3', sh4', sd0', sd1', sd2', sd3', sd4', hbody⟩ := hbody
    obtain ⟨out, hout⟩ := ih (Usize.wrapping_add t 1#usize) sh0' sh1' sh2' sh3' sh4' sd0' sd1' sd2' sd3' sd4' (by omega)
    refine ⟨out, ?_⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0_loop0; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_loop0_total (sel : Selectors24) (sc : alloc.vec.Vec Quintic)
    (hsc : sc.val.length = 74) (c_end : Usize) (hc_end : c_end.val ≤ 29) :
    ∀ (rem : ℕ) (c : Usize) (wd td : DenseDot),
      c.val + rem = c_end.val →
      ∃ wd' td', AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0 sel sc wd td c c_end =
        Result.ok (sel, wd', td') := by
  intro rem
  induction rem with
  | zero =>
    intro c wd td hsum
    have hstop : ¬ c < c_end := show ¬ c.val < c_end.val by omega
    refine ⟨wd, td, ?_⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]
    simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0.body, eq_aspis_statement_pool_v1_f5w24_copy_GL_LOCALS, eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red_u64, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro c wd td hsum
    have hclt : c.val < c_end.val := by omega
    have hc29 : c.val < 29 := by omega
    have hcond : c < c_end := hclt
    obtain ⟨hloc, hto_le, hto_hi⟩ := copy_tables_bounds.2.2.2.2.2.2.1 ⟨c.val, hc29⟩
    have hgl_at : GL_LOCALS.val[c.val]? = some (GL_LOCALS.val[c.val]'(by rw [GL_LOCALS.property]; exact hc29)) :=
      List.getElem?_eq_getElem (by rw [GL_LOCALS.property]; exact hc29)
    have hgl := array_index_of_getElem? GL_LOCALS c hgl_at
    obtain ⟨low, hlow, _⟩ := array_idx_ok sel.low (core.convert.num.FromUsizeU8.from _) (by rw [from_usize_u8_val_rev]; exact hloc)
    obtain ⟨hs, hhs⟩ := vec_idx_ok sc c (by omega)
    obtain ⟨wd1, hwd1⟩ := dense_push_total wd low hs
    have hS : 34 < UScalar.size .Usize := UScalar.hSize 34#usize
    have hc1 : (Usize.wrapping_add c 1#usize).val = c.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hto0_at : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val]? = some (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)) :=
      List.getElem?_eq_getElem (by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    have hto0 := array_index_of_getElem? AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS c hto0_at
    have hto1_at : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[(Usize.wrapping_add c 1#usize).val]? =
        some (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val + 1]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)) := by
      rw [hc1]; exact List.getElem?_eq_getElem (by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    have hto1 := array_index_of_getElem? AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS (Usize.wrapping_add c 1#usize) hto1_at
    set t0u := core.convert.num.FromUsizeU16.from (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    set t1u := core.convert.num.FromUsizeU16.from (AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.val[c.val + 1]'(by simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.TAG_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have ht0v : t0u.val ≤ t1u.val := by rw [from_usize_u16_val_rev, from_usize_u16_val_rev]; exact hto_le
    have ht1v : t1u.val ≤ 278 := by rw [from_usize_u16_val_rev]; exact hto_hi
    obtain ⟨⟨sh0, sh1, sh2, sh3, sh4, sd0, sd1, sd2, sd3, sd4⟩, hinner⟩ :=
      copy_loop2_loop0_loop0_total sel.high t1u ht1v (t1u.val - t0u.val) t0u 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64 (by omega)
    obtain ⟨f0, hf0⟩ := fold_m31_total sh0; obtain ⟨u0, hu0⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f0 AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE) sd0)
    obtain ⟨f1, hf1⟩ := fold_m31_total sh1; obtain ⟨u1, hu1⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f1 AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE) sd1)
    obtain ⟨f2, hf2⟩ := fold_m31_total sh2; obtain ⟨u2, hu2⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f2 AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE) sd2)
    obtain ⟨f3, hf3⟩ := fold_m31_total sh3; obtain ⟨u3, hu3⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f3 AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE) sd3)
    obtain ⟨f4, hf4⟩ := fold_m31_total sh4; obtain ⟨u4, hu4⟩ := red_u64_total (U64.wrapping_add (U64.wrapping_mul f4 AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE) sd4)
    obtain ⟨td1, htd1⟩ := dense_push_total td low (Array.make 5#usize [u0, u1, u2, u3, u4])
    obtain ⟨wd', td', hout⟩ := ih (Usize.wrapping_add c 1#usize) wd1 td1 (by omega)
    refine ⟨wd', td', ?_⟩
    have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0.body sel sc c_end wd td c =
        Result.ok (.cont (wd1, td1, Usize.wrapping_add c 1#usize)) := by
      dsimp only [t0u, t1u] at hinner
      simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0.body, eq_aspis_statement_pool_v1_f5w24_copy_GL_LOCALS, eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red_u64, hcond, ↓reduceIte,
        hgl, hlow, hhs, hwd1, hto0, hto1, hinner, hf0, hu0, hf1, hu1, hf2, hu2, hf3, hu3, hf4, hu4,
        htd1, bind_lift, bind_ok, Aeneas.Std.uncurry]
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop0; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_loop1_total (sel : Selectors24) (sc : alloc.vec.Vec Quintic)
    (hsc : sc.val.length = 74) (pc_end : Usize) (hpc_end : pc_end.val ≤ 45) :
    ∀ (rem : ℕ) (pc : Usize) (ps : Array (Array U64 5#usize) 12#usize) (pm : U16),
      pc.val + rem = pc_end.val →
      ∃ ps' pm', AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 sel sc ps pm pc pc_end =
        Result.ok (sel, ps', pm') := by
  intro rem
  induction rem with
  | zero =>
    intro pc ps pm hsum
    have hstop : ¬ pc < pc_end := show ¬ pc.val < pc_end.val by omega
    refine ⟨ps, pm, ?_⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]
    simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body, eq_aspis_statement_pool_v1_f5w24_copy_N_GL, eq_aspis_statement_pool_v1_f5w24_copy_GPL_LOCALS, eq_aspis_statement_pool_v1_f5w24_copy_GPL_PATS, eq_aspis_core_field_quintic_Quintic_mul_raw, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro pc ps pm hsum
    have hpclt : pc.val < pc_end.val := by omega
    have hpc45 : pc.val < 45 := by omega
    have hcond : pc < pc_end := hpclt
    obtain ⟨hloc, hpat⟩ := copy_tables_bounds.2.2.2.2.2.2.2.2 ⟨pc.val, hpc45⟩
    have hS : 84 < UScalar.size .Usize := UScalar.hSize 84#usize
    have hsc_i : (Usize.wrapping_add N_GL pc).val < 74 := by
      rw [copy_tables_bounds.1, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨hs, hhs⟩ := vec_idx_ok sc (Usize.wrapping_add N_GL pc) (by omega)
    have hgl_at : GPL_LOCALS.val[pc.val]? = some (GPL_LOCALS.val[pc.val]'(by rw [GPL_LOCALS.property]; exact hpc45)) :=
      List.getElem?_eq_getElem (by rw [GPL_LOCALS.property]; exact hpc45)
    have hgl := array_index_of_getElem? GPL_LOCALS pc hgl_at
    obtain ⟨low, hlow, _⟩ := array_idx_ok sel.low (core.convert.num.FromUsizeU8.from _) (by rw [from_usize_u8_val_rev]; exact hloc)
    have hgp_at : GPL_PATS.val[pc.val]? = some (GPL_PATS.val[pc.val]'(by rw [GPL_PATS.property]; exact hpc45)) :=
      List.getElem?_eq_getElem (by rw [GPL_PATS.property]; exact hpc45)
    have hgp := array_index_of_getElem? GPL_PATS pc hgp_at
    set pidx := core.convert.num.FromUsizeU8.from (GPL_PATS.val[pc.val]'(by rw [GPL_PATS.property]; exact hpc45))
    have hpidx : pidx.val < 12 := by rw [from_usize_u8_val_rev]; exact hpat
    obtain ⟨r, hr⟩ := mul_raw_total hs low
    obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide)
    obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide)
    obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide)
    obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide)
    obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide)
    obtain ⟨a0, ha0, _⟩ := array_idx_ok ps pidx hpidx
    obtain ⟨s0, hs0, _⟩ := array_idx_ok a0 0#usize (by decide)
    obtain ⟨a0', b0, hb0⟩ := array_idx_mut_ok ps pidx hpidx
    have hu0 := array_update_eq a0' 0#usize (U64.wrapping_add s0 r0) (by decide)
    set ps1 := b0 (Aeneas.Std.Array.set a0' 0#usize (U64.wrapping_add s0 r0))
    obtain ⟨a1, ha1, _⟩ := array_idx_ok ps1 pidx hpidx
    obtain ⟨s1, hs1, _⟩ := array_idx_ok a1 1#usize (by decide)
    obtain ⟨a1', b1, hb1⟩ := array_idx_mut_ok ps1 pidx hpidx
    have hu1 := array_update_eq a1' 1#usize (U64.wrapping_add s1 r1) (by decide)
    set ps2 := b1 (Aeneas.Std.Array.set a1' 1#usize (U64.wrapping_add s1 r1))
    obtain ⟨a2, ha2, _⟩ := array_idx_ok ps2 pidx hpidx
    obtain ⟨s2, hs2, _⟩ := array_idx_ok a2 2#usize (by decide)
    obtain ⟨a2', b2, hb2⟩ := array_idx_mut_ok ps2 pidx hpidx
    have hu2 := array_update_eq a2' 2#usize (U64.wrapping_add s2 r2) (by decide)
    set ps3 := b2 (Aeneas.Std.Array.set a2' 2#usize (U64.wrapping_add s2 r2))
    obtain ⟨a3, ha3, _⟩ := array_idx_ok ps3 pidx hpidx
    obtain ⟨s3, hs3, _⟩ := array_idx_ok a3 3#usize (by decide)
    obtain ⟨a3', b3, hb3⟩ := array_idx_mut_ok ps3 pidx hpidx
    have hu3 := array_update_eq a3' 3#usize (U64.wrapping_add s3 r3) (by decide)
    set ps4 := b3 (Aeneas.Std.Array.set a3' 3#usize (U64.wrapping_add s3 r3))
    obtain ⟨a4, ha4, _⟩ := array_idx_ok ps4 pidx hpidx
    obtain ⟨s4, hs4, _⟩ := array_idx_ok a4 4#usize (by decide)
    obtain ⟨a4', b4, hb4⟩ := array_idx_mut_ok ps4 pidx hpidx
    have hu4 := array_update_eq a4' 4#usize (U64.wrapping_add s4 r4) (by decide)
    have hpc1 : (Usize.wrapping_add pc 1#usize).val = pc.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨ps', pm', hout⟩ := ih (Usize.wrapping_add pc 1#usize) _ _ (by omega)
    refine ⟨ps', pm', ?_⟩
    have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body sel sc pc_end ps pm pc =
        Result.ok (.cont (b4 (Aeneas.Std.Array.set a4' 4#usize (U64.wrapping_add s4 r4)),
          pm ||| U16.wrapping_shl 1#u16 (UScalar.cast .U32 pidx), Usize.wrapping_add pc 1#usize)) := by
      dsimp only [pidx, ps1, ps2, ps3, ps4] at ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4
      simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body, eq_aspis_statement_pool_v1_f5w24_copy_N_GL, eq_aspis_statement_pool_v1_f5w24_copy_GPL_LOCALS, eq_aspis_statement_pool_v1_f5w24_copy_GPL_PATS, eq_aspis_core_field_quintic_Quintic_mul_raw, hcond, ↓reduceIte,
        hhs, hgl, hlow, hgp, hr, hr0, hr1, hr2, hr3, hr4,
        ha0, hs0, hb0, hu0, ha1, hs1, hb1, hu1, ha2, hs2, hb2, hu2, ha3, hs3, hb3, hu3, ha4, hs4, hb4, hu4,
        bind_lift, bind_ok, Aeneas.Std.uncurry]
      rfl
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_loop2_total (pat1 pat2 : Array Quintic 12#usize)
    (ps : Array (Array U64 5#usize) 12#usize) (pm : U16) :
    ∀ (rem : ℕ) (p_idx : Usize) (d1 d2 : DenseDot),
      p_idx.val + rem = 12 →
      ∃ d1' d2', AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 pat1 pat2 ps pm d1 d2 p_idx =
        Result.ok (d1', d2') := by
  intro rem
  induction rem with
  | zero =>
    intro p_idx d1 d2 hsum
    have hstop : ¬ p_idx < COPY_PATTERNS_24_COUNT := by
      rw [copy_tables_bounds.2.2.2.1]; change ¬ p_idx.val < 12; omega
    refine ⟨d1, d2, ?_⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]
    simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body, eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT, eq_aspis_core_field_quintic_DenseDot_push, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro p_idx d1 d2 hsum
    have hplt : p_idx.val < 12 := by omega
    have hcond : p_idx < COPY_PATTERNS_24_COUNT := by rw [copy_tables_bounds.2.2.2.1]; exact hplt
    have hS : 17 < UScalar.size .Usize := UScalar.hSize 17#usize
    have hp1 : (Usize.wrapping_add p_idx 1#usize).val = p_idx.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbranch : ∃ d11 d21,
        (if ((U16.wrapping_shr pm (UScalar.cast .U32 p_idx)) &&& 1#u16) != 0#u16 then do
          let r ← Array.index_usize ps p_idx
          let i3 ← Array.index_usize r 0#usize; let i4 ← AspisV2ProverPin8.aspis_core.field.quintic.red1 i3
          let i5 ← Array.index_usize r 1#usize; let i6 ← AspisV2ProverPin8.aspis_core.field.quintic.red1 i5
          let i7 ← Array.index_usize r 2#usize; let i8 ← AspisV2ProverPin8.aspis_core.field.quintic.red1 i7
          let i9 ← Array.index_usize r 3#usize; let i10 ← AspisV2ProverPin8.aspis_core.field.quintic.red1 i9
          let i11 ← Array.index_usize r 4#usize; let i12 ← AspisV2ProverPin8.aspis_core.field.quintic.red1 i11
          let q ← Array.index_usize pat1 p_idx
          let d12 ← DenseDot.push d1 (Array.make 5#usize [i4, i6, i8, i10, i12]) q
          let q1 ← Array.index_usize pat2 p_idx
          let d22 ← DenseDot.push d2 (Array.make 5#usize [i4, i6, i8, i10, i12]) q1
          Result.ok (d12, d22)
        else Result.ok (d1, d2)) = Result.ok (d11, d21) := by
      split_ifs
      · obtain ⟨r, hr, _⟩ := array_idx_ok ps p_idx hplt
        obtain ⟨r0, hr0, _⟩ := array_idx_ok r 0#usize (by decide); obtain ⟨u0, hu0⟩ := red1_pin9_total r0
        obtain ⟨r1, hr1, _⟩ := array_idx_ok r 1#usize (by decide); obtain ⟨u1, hu1⟩ := red1_pin9_total r1
        obtain ⟨r2, hr2, _⟩ := array_idx_ok r 2#usize (by decide); obtain ⟨u2, hu2⟩ := red1_pin9_total r2
        obtain ⟨r3, hr3, _⟩ := array_idx_ok r 3#usize (by decide); obtain ⟨u3, hu3⟩ := red1_pin9_total r3
        obtain ⟨r4, hr4, _⟩ := array_idx_ok r 4#usize (by decide); obtain ⟨u4, hu4⟩ := red1_pin9_total r4
        obtain ⟨q, hq, _⟩ := array_idx_ok pat1 p_idx hplt
        obtain ⟨d12, hd12⟩ := dense_push_total d1 (Array.make 5#usize [u0, u1, u2, u3, u4]) q
        obtain ⟨q1, hq1, _⟩ := array_idx_ok pat2 p_idx hplt
        obtain ⟨d22, hd22⟩ := dense_push_total d2 (Array.make 5#usize [u0, u1, u2, u3, u4]) q1
        refine ⟨d12, d22, ?_⟩
        simp only [hr, hr0, hr1, hr2, hr3, hr4, hu0, hu1, hu2, hu3, hu4, hq, hd12, hq1, hd22, bind_ok]
      · exact ⟨d1, d2, rfl⟩
    obtain ⟨d11, d21, hbr⟩ := hbranch
    obtain ⟨d1', d2', hout⟩ := ih (Usize.wrapping_add p_idx 1#usize) d11 d21 (by omega)
    refine ⟨d1', d2', ?_⟩
    have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body pat1 pat2 ps pm d1 d2 p_idx =
        Result.ok (.cont (d11, d21, Usize.wrapping_add p_idx 1#usize)) := by
      simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body, eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT, eq_aspis_core_field_quintic_DenseDot_push, hcond, ↓reduceIte, bind_lift]
      rw [hbr, bind_ok]; rfl
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2; rw [loop]; simp only [hbody, bind_ok]
    exact hout

private theorem copy_loop2_total (sel : Selectors24) (sc : alloc.vec.Vec Quintic) (hsc : sc.val.length = 74)
    (pat1 pat2 : Array Quintic 12#usize) :
    ∀ (rem : ℕ) (g : Usize) (w v1 v2 : Array Quintic 4#usize),
      g.val + rem = 4 →
      ∃ w' v1' v2', AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2 sel sc pat1 pat2 w v1 v2 g =
        Result.ok (sel, w', v1', v2') := by
  intro rem
  induction rem with
  | zero =>
    intro g w v1 v2 hsum
    have hstop : ¬ g < 4#usize := show ¬ g.val < 4 by omega
    refine ⟨w, v1, v2, ?_⟩
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2; rw [loop]
    simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2.body, eq_aspis_statement_pool_v1_f5w24_copy_GL_OFFSETS, eq_aspis_statement_pool_v1_f5w24_copy_GPL_OFFSETS, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_Quintic_add, hstop, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro g w v1 v2 hsum
    have hglt : g.val < 4 := by omega
    have hcond : g < 4#usize := hglt
    have hS : 5 < UScalar.size .Usize := UScalar.hSize 5#usize
    have hg1 : (Usize.wrapping_add g 1#usize).val = g.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hc_le, hc_hi, hp_le, hp_hi⟩ := copy_tables_bounds.2.2.2.2.2.1 ⟨g.val, hglt⟩
    set c0 := GL_OFFSETS.val[g.val]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    set c1 := GL_OFFSETS.val[g.val + 1]'(by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    set p0 := GPL_OFFSETS.val[g.val]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    set p1 := GPL_OFFSETS.val[g.val + 1]'(by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega)
    have hc0_idx : Array.index_usize GL_OFFSETS g = Result.ok c0 :=
      array_index_of_getElem? GL_OFFSETS g (List.getElem?_eq_getElem (by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hc1_idx : Array.index_usize GL_OFFSETS (Usize.wrapping_add g 1#usize) = Result.ok c1 :=
      array_index_of_getElem? GL_OFFSETS (Usize.wrapping_add g 1#usize)
        (by rw [hg1]; exact List.getElem?_eq_getElem (by simp only [GL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hp0_idx : Array.index_usize GPL_OFFSETS g = Result.ok p0 :=
      array_index_of_getElem? GPL_OFFSETS g (List.getElem?_eq_getElem (by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hp1_idx : Array.index_usize GPL_OFFSETS (Usize.wrapping_add g 1#usize) = Result.ok p1 :=
      array_index_of_getElem? GPL_OFFSETS (Usize.wrapping_add g 1#usize)
        (by rw [hg1]; exact List.getElem?_eq_getElem (by simp only [GPL_OFFSETS.property, UScalar.ofNatCore_val_eq]; omega))
    have hdd : DenseDot.new = Result.ok { sums := Array.repeat 5#usize 0#u64 } := rfl
    obtain ⟨wd1, td1, hl0⟩ := copy_loop2_loop0_total sel sc hsc c1 hc_hi (c1.val - c0.val) c0
      { sums := Array.repeat 5#usize 0#u64 } { sums := Array.repeat 5#usize 0#u64 } (by omega)
    obtain ⟨qw, hqw⟩ := dense_finish_total wd1
    have huw := array_update_eq w g qw hglt
    obtain ⟨qtag, hqtag⟩ := dense_finish_total td1
    obtain ⟨ps1, pm1, hl1⟩ := copy_loop2_loop1_total sel sc hsc p1 hp_hi (p1.val - p0.val) p0
      (Array.repeat 12#usize (Array.repeat 5#usize 0#u64)) 0#u16 (by omega)
    obtain ⟨d1', d2', hl2⟩ := copy_loop2_loop2_total pat1 pat2 ps1 pm1 12 0#usize
      { sums := Array.repeat 5#usize 0#u64 } { sums := Array.repeat 5#usize 0#u64 } (by decide)
    obtain ⟨q1, hq1⟩ := dense_finish_total d1'
    obtain ⟨q2, hq2⟩ := quintic_add_total qtag q1
    have huv1 := array_update_eq v1 g q2 hglt
    obtain ⟨q3, hq3⟩ := dense_finish_total d2'
    obtain ⟨q4, hq4⟩ := quintic_add_total qtag q3
    have huv2 := array_update_eq v2 g q4 hglt
    obtain ⟨w', v1', v2', hout⟩ := ih (Usize.wrapping_add g 1#usize) _ _ _ (by omega)
    refine ⟨w', v1', v2', ?_⟩
    have hbody : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2.body sc pat1 pat2 sel w v1 v2 g =
        Result.ok (.cont (sel, Aeneas.Std.Array.set w g qw, Aeneas.Std.Array.set v1 g q2,
          Aeneas.Std.Array.set v2 g q4, Usize.wrapping_add g 1#usize)) := by
      simp only [AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2.body, eq_aspis_statement_pool_v1_f5w24_copy_GL_OFFSETS, eq_aspis_statement_pool_v1_f5w24_copy_GPL_OFFSETS, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_Quintic_add, hcond, ↓reduceIte,
        hdd, hc0_idx, hc1_idx, hl0, hqw, huw, hqtag, hp0_idx, hp1_idx, hl1, hl2,
        hq1, hq2, huv1, hq3, hq4, huv2, bind_lift, bind_ok, Aeneas.Std.uncurry]
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2; rw [loop]; simp only [hbody, bind_ok]
    exact hout

theorem evaluate_pair_with_selectors_24_nk_total
    (hDrop : DropScratchRawOk)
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
    (hvar : VariantMatches variant s) :
    ∃ copy, AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24 openings h1_z h2_z sel lam1 chi1 lam2 chi2 append_index variant =
        Result.ok copy ∧
      CanonF copy.active ∧ absF copy.active = NKCopy.activeAtNK x ∧
      CanonF copy.residual1 ∧ absF copy.residual1 = NKCopy.helperAtNK s x a z.1 (a 0 27) ∧
      CanonF copy.residual2 ∧ absF copy.residual2 = NKCopy.helperAtNK s x a z.2 (a 0 28) := by
  have hNscr : N_SCRATCH = 74#usize := copy_tables_bounds.2.1
  let zf : ℕ → F := fun k => if hk : k < 24 then a 0 (baseCol ⟨k, by omega⟩) else 0
  have hzf : ∀ (k : ℕ) (hk : k < 24), zf k = a 0 (baseCol ⟨k, by omega⟩) := fun k hk => by simp [zf, hk]
  have hopen' : ∀ k < 24, ∃ q, openings.val[k]? = some q ∧ CanonF q ∧ absF q = zf k := fun k hk => by
    obtain ⟨q, hq, cq, vq⟩ := hopen k hk; exact ⟨q, hq, cq, by rw [vq, hzf k hk]⟩
  obtain ⟨sr0, esr0, _, hsr0_len⟩ := from_elem_ok_rev
    (core.clone.CloneArray 5#usize core.clone.CloneU64) (Array.repeat 5#usize 0#u64) N_SCRATCH
    (clone_array5_u64_ok_rev _)
  rw [hNscr] at hsr0_len
  obtain ⟨sr1, esr1, hsr1_len⟩ := copy_loop0_total sel append_index variant 139 0#usize sr0 (by decide) hsr0_len
  obtain ⟨sc0, esc0, _, hsc0_len⟩ := from_elem_ok_rev
    Quintic.Insts.CoreCloneClone Quintic.ZERO N_SCRATCH rfl
  rw [hNscr] at hsc0_len
  obtain ⟨sc1, esc1, hsc1_len⟩ := copy_loop1_total sr1 hsr1_len 74 0#usize sc0 (by decide) hsc0_len
  obtain ⟨pat1, epat1, _⟩ := pattern_values_windowed_24_refines openings zf hopen' lam1 clam1
  obtain ⟨pat2, epat2, _⟩ := pattern_values_windowed_24_refines openings zf hopen' lam2 clam2
  obtain ⟨w1, v1, v2, eloop2⟩ := copy_loop2_total sel sc1 hsc1_len pat1 pat2 4 0#usize
    (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO) (Array.repeat 4#usize Quintic.ZERO) (by decide)
  obtain ⟨act, eact, _, _⟩ := V2.NKWallet.Arith.SelectorsActive.selectors_active_nk_refines hsel
  obtain ⟨rv1_0, hrv1_0, _⟩ := array_idx_ok v1 0#usize (by decide)
  obtain ⟨rv1_1, hrv1_1, _⟩ := array_idx_ok v1 1#usize (by decide)
  obtain ⟨pw0, hpw0, _⟩ := array_idx_ok w1 0#usize (by decide)
  obtain ⟨pw1, hpw1, _⟩ := array_idx_ok w1 1#usize (by decide)
  obtain ⟨cv1_0, hcv1_0, _⟩ := array_idx_ok v1 2#usize (by decide)
  obtain ⟨cv1_1, hcv1_1, _⟩ := array_idx_ok v1 3#usize (by decide)
  obtain ⟨cw0, hcw0, _⟩ := array_idx_ok w1 2#usize (by decide)
  obtain ⟨cw1, hcw1, _⟩ := array_idx_ok w1 3#usize (by decide)
  obtain ⟨q8, eq8⟩ := copy_residual_total (Array.make 2#usize [rv1_0, rv1_1]) (Array.make 2#usize [pw0, pw1])
    (Array.make 2#usize [cv1_0, cv1_1]) (Array.make 2#usize [cw0, cw1]) h1_z chi1
  obtain ⟨res1, eres1⟩ := quintic_mul_total act q8
  obtain ⟨rv2_0, hrv2_0, _⟩ := array_idx_ok v2 0#usize (by decide)
  obtain ⟨rv2_1, hrv2_1, _⟩ := array_idx_ok v2 1#usize (by decide)
  obtain ⟨cv2_0, hcv2_0, _⟩ := array_idx_ok v2 2#usize (by decide)
  obtain ⟨cv2_1, hcv2_1, _⟩ := array_idx_ok v2 3#usize (by decide)
  obtain ⟨q13, eq13⟩ := copy_residual_total (Array.make 2#usize [rv2_0, rv2_1]) (Array.make 2#usize [pw0, pw1])
    (Array.make 2#usize [cv2_0, cv2_1]) (Array.make 2#usize [cw0, cw1]) h2_z chi2
  obtain ⟨res2, eres2⟩ := quintic_mul_total act q13
  let copy : CopyPairTerminal24 := { active := act, residual1 := res1, residual2 := res2 }
  have hrun : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24 openings h1_z h2_z sel lam1 chi1 lam2 chi2 append_index variant =
      Result.ok copy := by
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24
    simp only [eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH, eq_aspis_core_field_quintic_Quintic_ZERO,
      eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone,
      eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24,
      eq_aspis_statement_pool_v1_f5w24_copy_copy_residual_24,
      eq_aspis_core_field_quintic_Quintic_mul,
      esr0, esr1, esc0, esc1, hDrop sr1, epat1, epat2, eloop2,
      eact, hrv1_0, hrv1_1, hpw0, hpw1, hcv1_0, hcv1_1, hcw0, hcw1, eq8, eres1,
      hrv2_0, hrv2_1, hcv2_0, hcv2_1, eq13, eres2, bind_ok, Aeneas.Std.uncurry]
    rfl
  exact ⟨copy, hrun, V2.NKWallet.Arith.ProverCopy.evaluate_pair_with_selectors_24_nk_refines openings h1_z h2_z sel lam1 chi1 lam2 chi2
    append_index variant s x a z hopen ch1 vh1 ch2 vh2 hsel clam1 vlam1 cchi1 vchi1 clam2 vlam2
    cchi2 vchi2 hidx hvar copy hrun⟩

private theorem term_loop1_total (semantic : Array Quintic 24#usize)
    (hs : ∀ k < 24, ∃ q, semantic.val[k]? = some q ∧ CanonF q)
    (p_theta : Multiplier) (hp : built p_theta) (comp : Quintic) (ccomp : CanonF comp)
    (i : Usize) (hi : i.val ≤ 24) :
    ∃ out, terminal_f5w24_loop1 semantic p_theta comp i = Result.ok out ∧ CanonF out := by
  induction hn : i.val generalizing comp i with
  | zero =>
    have hz : i = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨comp, ?_, ccomp⟩
    unfold terminal_f5w24_loop1; rw [loop]; simp [terminal_f5w24_loop1.body, hz]
  | succ k ih =>
    have hgt : i > 0#usize := by change (0#usize).val < i.val; simp only [UScalar.ofNatCore_val_eq]; omega
    have hi1 : (Usize.wrapping_sub i 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨qk, hqk, cqk⟩ := hs k (by omega)
    have er_k := array_index_of_getElem? semantic (Usize.wrapping_sub i 1#usize) (by rw [hi1]; exact hqk)
    obtain ⟨comp1, ecomp1, ccomp1, _⟩ := prepared_mul_add p_theta comp qk hp ccomp cqk
    obtain ⟨out, eout, cout⟩ := ih comp1 ccomp1 (Usize.wrapping_sub i 1#usize) (by omega) hi1
    refine ⟨out, ?_, cout⟩
    have hbody : terminal_f5w24_loop1.body semantic p_theta comp i =
        Result.ok (ControlFlow.cont (comp1, Usize.wrapping_sub i 1#usize)) := by
      simp only [terminal_f5w24_loop1.body, hgt, ↓reduceIte, bind_lift, er_k, ecomp1, bind_ok]
    unfold terminal_f5w24_loop1; rw [loop]; simp only [hbody, bind_ok]; exact eout

private theorem term_loop2_total (poseidon : Array Quintic 7#usize)
    (hp0 : ∀ k < 7, ∃ q, poseidon.val[k]? = some q ∧ CanonF q)
    (p_theta : Multiplier) (hp : built p_theta) (comp : Quintic) (ccomp : CanonF comp)
    (i : Usize) (hi : i.val ≤ 7) :
    ∃ out, terminal_f5w24_loop2 poseidon p_theta comp i = Result.ok out ∧ CanonF out := by
  induction hn : i.val generalizing comp i with
  | zero =>
    have hz : i = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨comp, ?_, ccomp⟩
    unfold terminal_f5w24_loop2; rw [loop]; simp [terminal_f5w24_loop2.body, hz]
  | succ k ih =>
    have hgt : i > 0#usize := by change (0#usize).val < i.val; simp only [UScalar.ofNatCore_val_eq]; omega
    have hi1 : (Usize.wrapping_sub i 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨qk, hqk, cqk⟩ := hp0 k (by omega)
    have er_k := array_index_of_getElem? poseidon (Usize.wrapping_sub i 1#usize) (by rw [hi1]; exact hqk)
    obtain ⟨comp1, ecomp1, ccomp1, _⟩ := prepared_mul_add p_theta comp qk hp ccomp cqk
    obtain ⟨out, eout, cout⟩ := ih comp1 ccomp1 (Usize.wrapping_sub i 1#usize) (by omega) hi1
    refine ⟨out, ?_, cout⟩
    have hbody : terminal_f5w24_loop2.body poseidon p_theta comp i =
        Result.ok (ControlFlow.cont (comp1, Usize.wrapping_sub i 1#usize)) := by
      simp only [terminal_f5w24_loop2.body, hgt, ↓reduceIte, bind_lift, er_k, ecomp1, bind_ok]
    unfold terminal_f5w24_loop2; rw [loop]; simp only [hbody, bind_ok]; exact eout

private theorem z_rand_from_fn_rev (wide : Array Quintic 17#usize) (y : Fin 10 → F)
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

theorem terminal_f5w24_nk_total (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (hValid : PaymentPublic24Valid pub.payment) (hTrans : V2.Prover8.Term.TransitionOK pub) (hStmt : StatementMatch pub pay.toStatement)
    (hDrop : DropScratchRawOk)
    (claims : Array (Array Quintic 30#usize) 3#usize) (alpha : Array Quintic 10#usize) (wide : Array Quintic 17#usize)
    (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu : F) (x : Fin 10 → F)
    (a : Payment.Opening)
    (hclaims : ∀ (k : Fin 3) (c : Fin 30), ∃ row q, claims.val[k.val]? = some row ∧
      row.val[c.val]? = some q ∧ CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c)
    (halpha : ∀ k : Fin 10, ∃ q, alpha.val[k.val]? = some q ∧ CanonF q ∧ absF q = x k)
    (hy : ∀ k : Fin 10, ∃ q, wide.val[k.val]? = some q ∧ CanonF q ∧ absF q = y k)
    (hmu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = mu)
    (htheta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = theta)
    (hcopy_ch : ∃ q13 q14 q15 q16,
      wide.val[13]? = some q13 ∧ CanonF q13 ∧ absF q13 = z.1.1 ∧
      wide.val[14]? = some q14 ∧ CanonF q14 ∧ absF q14 = z.1.2 ∧
      wide.val[15]? = some q15 ∧ CanonF q15 ∧ absF q15 = z.2.1 ∧
      wide.val[16]? = some q16 ∧ CanonF q16 ∧ absF q16 = z.2.2) :
    ∃ val, AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide = Result.ok (.Ok val) ∧
      CanonF val ∧
      absF val = (∏ i : Fin 10, ((1 - y i) * (1 - x i) + y i * x i)) *
          (Polynomial.ofFn 33 (NKCopy.atPointNK pay.toStatement z x a)).eval theta +
        (mu + mu ^ 2 * (1 - NKCopy.activeAtNK x)) * (a 0 27 + mu ^ 2 * a 0 28) := by
  have hv_pay := payment_public24_validate_ok _ hValid
  obtain ⟨ap, ad, eap, ead, hv_tr⟩ := hTrans
  have htfu : ∀ {N : Usize} (s : Slice Quintic), s.val.length = N.val →
      ∃ arr : Array Quintic N,
        core.array.TryFromArrayCopySlice.try_from N Quintic.Insts.CoreMarkerCopy s = Result.ok (.Ok arr) ∧
        arr.val = s.val := by
    intro N s hlen
    let arr : Array Quintic N := Array.from s.val hlen
    refine ⟨arr, ?_, by simp [arr]⟩
    simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, hlen, arr]
  obtain ⟨row0, _, hrow0, _, _, _⟩ := hclaims 0 0
  obtain ⟨row1, _, hrow1, _, _, _⟩ := hclaims 1 0
  obtain ⟨row2, _, hrow2, _, _, _⟩ := hclaims 2 0
  have hrow_elem (k : Fin 3) {row : Array Quintic 30#usize} (hrow : claims.val[k.val]? = some row)
      (c : Fin 30) : ∃ q, row.val[c.val]? = some q ∧ CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c := by
    obtain ⟨row', q, hrow', hq, cq, vq⟩ := hclaims k c
    rw [hrow] at hrow'; injection hrow' with hEq; subst hEq
    exact ⟨q, hq, cq, vq⟩
  obtain ⟨s0, es0, hs0⟩ := array_range_to_ok row0 24#usize (by decide)
  obtain ⟨a3, ea3, ha3⟩ := htfu (N := 24#usize) s0 (by rw [hs0, List.length_take, row0.property]; decide)
  obtain ⟨s1, es1, hs1⟩ := array_range_to_ok row1 24#usize (by decide)
  obtain ⟨a5, ea5, ha5⟩ := htfu (N := 24#usize) s1 (by rw [hs1, List.length_take, row1.property]; decide)
  obtain ⟨s2, es2, hs2⟩ := array_range_to_ok row2 24#usize (by decide)
  obtain ⟨a7, ea7, ha7⟩ := htfu (N := 24#usize) s2 (by rw [hs2, List.length_take, row2.property]; decide)
  obtain ⟨s3, es3, hs3⟩ := array_range_ok row0 24#usize 27#usize (by decide) (by decide)
  obtain ⟨a8, ea8, ha8⟩ := htfu (N := 3#usize) s3 (by rw [hs3, List.length_take, List.length_drop, row0.property]; decide)
  let st : Fin 4 → Payment.State := fun b k => a b (baseCol ⟨k % 27, by omega⟩)
  have ha3_v : ∀ k < 24, ∃ q, a3.val[k]? = some q ∧ CanonF q ∧ absF q = st 0 k := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 0 hrow0 ⟨k, by omega⟩
    exact ⟨q, by rw [ha3, hs0, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl⟩
  have ha5_v : ∀ k < 24, ∃ q, a5.val[k]? = some q ∧ CanonF q ∧ absF q = st 1 k := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 1 hrow1 ⟨k, by omega⟩
    exact ⟨q, by rw [ha5, hs1, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl⟩
  have ha7_v : ∀ k < 24, ∃ q, a7.val[k]? = some q ∧ CanonF q ∧ absF q = st 2 k := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 2 hrow2 ⟨k, by omega⟩
    exact ⟨q, by rw [ha7, hs2, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; exact hk)]; exact hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : k < 27)]; rfl⟩
  have ha8_v : ∀ k < 3, ∃ q, a8.val[k]? = some q ∧ CanonF q ∧ absF q = st 0 (24 + k) := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := hrow_elem 0 hrow0 ⟨24 + k, by omega⟩
    exact ⟨q, by rw [ha8, hs3, List.getElem?_take_of_lt (by simp only [UScalar.ofNatCore_val_eq]; omega), List.getElem?_drop]; simpa only [UScalar.ofNatCore_val_eq] using hq,
      cq, by rw [vq]; simp only [st, Nat.mod_eq_of_lt (by omega : 24 + k < 27)]; rfl⟩
  obtain ⟨sel, esel, hsel⟩ := boxed_at_point_refines alpha x halpha
  obtain ⟨pblk, epblk, cpblk, _⟩ := poseidon_block_refines hsel
  have hloc_v : ∀ k < 11, ∃ q, sel.low.val[k]? = some q ∧ CanonF q ∧ absF q = Payment.localSelector x k :=
    fun k hk => hsel.2 ⟨k, by omega⟩
  obtain ⟨poseidon, epos, hpos⟩ := evaluate_poseidon24_quad_f_refines
    { z := a3, succ_z := a5, xor12_z := a7, aux := a8 }
    { block := pblk, «local» := sel.low }
    (st 0) (st 1) (st 2) (Payment.localSelector x)
    ha3_v ha5_v ha7_v ha8_v cpblk hloc_v
  obtain ⟨semantic, esem, hsem⟩ := V2.NKWallet.Arith.ProverBlocks.semantic_packed_24_nk_refines pub pay.toStatement hStmt
    { z := a3, succ_z := a5, xor12_z := a7, aux := a8 } (st 0) (st 1) (st 2) ha3_v ha5_v ha7_v sel x hsel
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
      VariantMatches variant pay.toStatement := by
    have hv := hStmt.payment_variant
    cases hp : pub.payment with
    | PrivateTransfer p => rw [hp] at hv; exact ⟨.PrivateTransfer, rfl, hv.1⟩
    | Withdrawal w => rw [hp] at hv; exact ⟨.Withdrawal, rfl, hv.1⟩
  obtain ⟨variant, evar, hvar⟩ := hvar_ex
  rcases hcopy_ch with ⟨q13, q14, q15, q16, hq13, cq13, vq13, hq14, cq14, vq14, hq15, cq15, vq15, hq16, cq16, vq16⟩
  have hcopy_ch' : ∃ q13 q14 q15 q16,
      wide.val[13]? = some q13 ∧ CanonF q13 ∧ absF q13 = z.1.1 ∧
      wide.val[14]? = some q14 ∧ CanonF q14 ∧ absF q14 = z.1.2 ∧
      wide.val[15]? = some q15 ∧ CanonF q15 ∧ absF q15 = z.2.1 ∧
      wide.val[16]? = some q16 ∧ CanonF q16 ∧ absF q16 = z.2.2 :=
    ⟨q13, q14, q15, q16, hq13, cq13, vq13, hq14, cq14, vq14, hq15, cq15, vq15, hq16, cq16, vq16⟩
  have hopen_a3 : ∀ (k : ℕ) (hk : k < 24), ∃ q, a3.val[k]? = some q ∧ CanonF q ∧ absF q = a 0 (baseCol ⟨k, by omega⟩) := by
    intro k hk; obtain ⟨q, hq, cq, vq⟩ := ha3_v k hk
    exact ⟨q, hq, cq, by simpa only [st, Nat.mod_eq_of_lt (by omega : k < 27)] using vq⟩
  obtain ⟨copy, ecopy, cact, _, cres1, _, cres2, _⟩ :=
    evaluate_pair_with_selectors_24_nk_total hDrop a3 h1_z h2_z sel q13 q14 q15 q16
      pub.transition.live_snapshot.next_pair_index variant pay.toStatement x a z
      hopen_a3 ch1 vh1 ch2 vh2 hsel cq13 vq13 cq14 vq14 cq15 vq15 cq16 vq16
      hStmt.append_index hvar
  rcases htheta with ⟨qTh, hqTh, cqTh, vqTh⟩
  obtain ⟨p_th, ep_th, _, hp_th⟩ := build_multiplier qTh cqTh
  obtain ⟨comp, ecomp, ccomp, _⟩ := prepared_mul_add p_th copy.residual2 copy.residual1 hp_th cres2 cres1
  have hsem_len : Slice.len (Array.to_slice semantic) = 24#usize := by
    apply UScalar.eq_of_val_eq; simp [Array.to_slice, semantic.property]
  have hpos_len : Slice.len (Array.to_slice poseidon) = 7#usize := by
    apply UScalar.eq_of_val_eq; simp [Array.to_slice, poseidon.property]
  obtain ⟨comp1, ecomp1, ccomp1⟩ := term_loop1_total semantic
    (fun k hk => by obtain ⟨q, hq, cq, _⟩ := hsem ⟨k, hk⟩; exact ⟨q, hq, cq⟩) p_th hp_th comp ccomp 24#usize (by decide)
  obtain ⟨comp2, ecomp2, ccomp2⟩ := term_loop2_total poseidon
    (fun k hk => by obtain ⟨q, hq, cq, _⟩ := hpos ⟨k, hk⟩; exact ⟨q, hq, cq⟩) p_th hp_th comp1 ccomp1 7#usize (by decide)
  obtain ⟨z_rand, ez_rand, hz_rand⟩ := z_rand_from_fn_rev wide y hy
  obtain ⟨eqQ, eeqQ, ceqQ, _⟩ := equality_value_24_refines z_rand alpha y x hz_rand halpha
  rcases hmu with ⟨qMu, hqMu, cqMu, vqMu⟩
  obtain ⟨mu2, emu2, cmu2, _⟩ := f_square qMu cqMu
  obtain ⟨q5, eq5, cq5, _⟩ := f_sub Quintic.ONE copy.active canon_quintic_one cact
  obtain ⟨q6, eq6, cq6, _⟩ := f_mul mu2 q5 cmu2 cq5
  obtain ⟨coeff, ecoeff, ccoeff, _⟩ := f_add qMu q6 cqMu cq6
  obtain ⟨q7, eq7, cq7, _⟩ := f_mul mu2 h2_z cmu2 ch2
  obtain ⟨h_comb, eh_comb, ch_comb, _⟩ := f_add h1_z q7 ch1 cq7
  obtain ⟨q8, eq8, cq8, _⟩ := f_mul eqQ comp2 ceqQ ccomp2
  obtain ⟨q9, eq9, cq9, _⟩ := f_mul coeff h_comb ccoeff ch_comb
  obtain ⟨q10, eq10, _, _⟩ := f_add q8 q9 cq8 cq9
  have hrun : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide = Result.ok (.Ok q10) := by
    unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24
    simp only [eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate,
      eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_pool,
      eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_deployment_domain,
      eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24,
      eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy,
      eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_boxed_at_point,
      eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop0,
      eq_aspis_core_field_quintic_Quintic_ZERO,
      eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f,
      eq_aspis_statement_pool_v1_f5w24_terminal_H1_COL_W24,
      eq_aspis_statement_pool_v1_f5w24_terminal_H2_COL_W24,
      eq_aspis_core_field_quintic_Prepared_new,
      eq_aspis_core_field_quintic_Prepared_mul_add,
      eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop1,
      eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop2,
      eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic,
      eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24,
      eq_aspis_core_field_quintic_Quintic_square,
      eq_aspis_core_field_quintic_Quintic_ONE,
      eq_aspis_core_field_quintic_Quintic_sub,
      eq_aspis_core_field_quintic_Quintic_mul,
      eq_aspis_core_field_quintic_Quintic_add,
      hv_pay, core.result.Result.Insts.CoreOpsTry.branch, eap, ead, hv_tr,
      array_index_of_getElem? claims 0#usize hrow0, array_index_of_getElem? claims 1#usize hrow1,
      array_index_of_getElem? claims 2#usize hrow2, es0, es1, es2, es3,
      ea3, ea5, ea7, ea8, core.result.Result.unwrap,
      esel, epblk, epos, esem, er_h1, er_h2,
      array_index_of_getElem? wide 13#usize hq13, array_index_of_getElem? wide 14#usize hq14,
      array_index_of_getElem? wide 15#usize hq15, array_index_of_getElem? wide 16#usize hq16,
      bind_ok, Aeneas.Std.uncurry]
    cases hp : pub.payment <;> simp only [hp, bind_ok] at evar ⊢ <;>
    · rw [Result.ok.injEq] at evar; subst evar
      simp only [ecopy, array_index_of_getElem? wide 12#usize hqTh, ep_th, ecomp, bind_lift,
        hsem_len, ecomp1, hpos_len, ecomp2, ez_rand, eeqQ,
        array_index_of_getElem? wide 10#usize hqMu, emu2, eq5, eq6, ecoeff, eq7, eh_comb,
        eq8, eq9, eq10, bind_ok]
  exact ⟨q10, hrun, V2.NKWallet.Arith.ProverCopy.terminal_f5w24_nk_refines pub pay hStmt claims alpha wide q10 z theta y mu x a
    hrun hclaims halpha hy ⟨qMu, hqMu, cqMu, vqMu⟩ ⟨qTh, hqTh, cqTh, vqTh⟩ hcopy_ch'⟩
/-- Universal V2-PIN-8 `TerminalF5W24SpecNK` discharge for any valid `PairForestTerminalStatement24`
matching `pay : Payment.Public` (both `PrivateTransfer` and `Withdrawal`). -/
theorem payment_terminal_nk (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (hStmt : StatementMatch pub pay.toStatement) (hValid : PaymentPublic24Valid pub.payment)
    (hTrans : V2.Prover8.Term.TransitionOK pub) :
    TerminalF5W24SpecNK pub (V2.NKWallet.Arith.terminalNK pay.toStatement) := by
  intro claims pt wide hc hpt hw
  let cf : Fin 3 → Fin 30 → F :=
    fun p l => absF ((claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).val[l.val]'(by
      rw [(claims.val[p.val]'(by rw [claims.property]; exact p.isLt)).property]; exact l.isLt))
  let xf : Fin 10 → F := fun i => absF (pt.val[i.val]'(by rw [pt.property]; exact i.isLt))
  let wf : Fin 17 → F := fun j => absF (wide.val[j.val]'(by rw [wide.property]; exact j.isLt))
  let a : Payment.Opening := V2.Prover7.extend cf
  let z : Challenges F := V2.Prover7.copyCoins wf
  let y : Fin 10 → F := fun i => wf ⟨i.val, by omega⟩
  have hclaims : ∀ (k : Fin 3) (c : Fin 30), ∃ row q,
      claims.val[k.val]? = some row ∧ row.val[c.val]? = some q ∧
      CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c := by
    intro k c
    refine ⟨claims.val[k.val]'(by rw [claims.property]; exact k.isLt),
      (claims.val[k.val]'(by rw [claims.property]; exact k.isLt)).val[c.val]'(by
        rw [(claims.val[k.val]'(by rw [claims.property]; exact k.isLt)).property]; exact c.isLt),
      List.getElem?_eq_getElem (by rw [claims.property]; exact k.isLt),
      List.getElem?_eq_getElem (by rw [(claims.val[k.val]'(by rw [claims.property]; exact k.isLt)).property]; exact c.isLt),
      hc k c, ?_⟩
    simp only [a, V2.Prover7.extend, k.isLt, dite_eq_left, cf]
  have halpha : ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧ absF q = xf i := fun i =>
    ⟨pt.val[i.val]'(by rw [pt.property]; exact i.isLt),
     List.getElem?_eq_getElem (by rw [pt.property]; exact i.isLt), hpt i, rfl⟩
  have hy : ∀ i : Fin 10, ∃ q, wide.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i := fun i =>
    ⟨wide.val[i.val]'(by rw [wide.property]; exact Nat.lt_trans i.isLt (by decide)),
     List.getElem?_eq_getElem (by rw [wide.property]; exact Nat.lt_trans i.isLt (by decide)), hw ⟨i.val, by omega⟩, rfl⟩
  have hmu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = wf 10 :=
    ⟨wide.val[10]'(by rw [wide.property]; decide),
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 10, rfl⟩
  have htheta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = wf 12 :=
    ⟨wide.val[12]'(by rw [wide.property]; decide),
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 12, rfl⟩
  have hcc : ∃ q0 q1 q2 q3,
      wide.val[13]? = some q0 ∧ CanonF q0 ∧ absF q0 = z.1.1 ∧
      wide.val[14]? = some q1 ∧ CanonF q1 ∧ absF q1 = z.1.2 ∧
      wide.val[15]? = some q2 ∧ CanonF q2 ∧ absF q2 = z.2.1 ∧
      wide.val[16]? = some q3 ∧ CanonF q3 ∧ absF q3 = z.2.2 :=
    ⟨wide.val[13]'(by rw [wide.property]; decide),
     wide.val[14]'(by rw [wide.property]; decide),
     wide.val[15]'(by rw [wide.property]; decide),
     wide.val[16]'(by rw [wide.property]; decide),
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 13, rfl,
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 14, rfl,
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 15, rfl,
     List.getElem?_eq_getElem (by rw [wide.property]; decide), hw 16, rfl⟩
  obtain ⟨val, hrun, hcval, hval⟩ := terminal_f5w24_nk_total pub pay hValid hTrans hStmt (fun _ => rfl)
    claims pt wide z (wf 12) y (wf 10) xf a hclaims halpha hy hmu htheta hcc
  exact ⟨val, hrun, hcval, hval⟩

#print axioms evaluate_pair_with_selectors_24_nk_total
#print axioms terminal_f5w24_nk_total
#print axioms payment_terminal_nk
end V2.NKWallet.Join.ArithTerminalNK
