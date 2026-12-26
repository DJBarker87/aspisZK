import PoseidonQuadRefine
import SemanticPackedRefine
import CopyPairRefine

namespace V2.Refine.OnlineProof
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open aspis_statement.pool_v1.f5w24_terminal aspis_statement.pool_v1.f5w24_copy
open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP V2.Sound.IOP.Payment V2.Refine
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## Section 1: Helpers for `try_from` / `unwrap`, `z_rand`, and Horner loops -/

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

/-! ## Section 2: Top-level `terminal_f5w24` forward refinement discharging `TerminalSpec` -/

theorem terminal_f5w24_refines (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (hStmt : StatementMatch pub pay.toStatement)
    (claims : Array (Array Quintic 30#usize) 3#usize) (alpha : Samples10) (wide : Samples17)
    (val : Quintic) (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu : F)
    (x : Fin 10 → F) (a : Payment.Opening) :
    TerminalSpec pub pay claims alpha wide val z theta y mu x a := by
  intro hrun hclaims halpha hy hmu htheta hcopy_ch
  unfold terminal_f5w24 at hrun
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
      obtain ⟨pblk, epblk, cpblk, vpblk⟩ := poseidon_block_refines hsel
      have hloc_v : ∀ k < 11, ∃ q, sel.low.val[k]? = some q ∧ CanonF q ∧ absF q = Payment.localSelector x k :=
        fun k hk => hsel.2 ⟨k, by omega⟩
      obtain ⟨poseidon, epos, hpos⟩ := evaluate_poseidon24_quad_f_refines
        { z := a3, succ_z := a5, xor12_z := a7, aux := a8 }
        { block := pblk, «local» := sel.low }
        (st 0) (st 1) (st 2) (Payment.localSelector x)
        ha3_v ha5_v ha7_v ha8_v cpblk hloc_v
      obtain ⟨semantic, esem, hsem⟩ := semantic_packed_24_refines pub pay.toStatement hStmt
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
        esel, epblk, epos, esem, er_h1, er_h2,
        array_index_of_getElem? wide 13#usize hq13, array_index_of_getElem? wide 14#usize hq14,
        array_index_of_getElem? wide 15#usize hq15, array_index_of_getElem? wide 16#usize hq16,
        bind_ok, Aeneas.Std.uncurry] at hrun6
      -- Peel variant match
      have hrun7 : (do
          let copy ← evaluate_pair_with_selectors_24 a3 h1_z h2_z sel q13 q14 q15 q16
            pub.transition.live_snapshot.next_pair_index variant
          let q4 ← Array.index_usize wide 12#usize
          let p_theta ← Prepared.new q4
          let comp ← Prepared.mul_add p_theta copy.residual2 copy.residual1
          let s4 ← lift (Array.to_slice semantic)
          let i := Slice.len s4
          let comp1 ← terminal_f5w24_loop1 semantic p_theta comp i
          let s5 ← lift (Array.to_slice poseidon)
          let i1 := Slice.len s5
          let comp2 ← terminal_f5w24_loop2 poseidon p_theta comp1 i1
          let z_rand ← core.array.from_fn 10#usize
            terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic wide
          let eq ← equality_value_24 z_rand alpha
          let mu ← Array.index_usize wide 10#usize
          let mu2 ← Quintic.square mu
          let q5 ← Quintic.sub Quintic.ONE copy.active
          let q6 ← Quintic.mul mu2 q5
          let coeff ← Quintic.add mu q6
          let q7 ← Quintic.mul mu2 h2_z
          let h_comb ← Quintic.add h1_z q7
          let q8 ← Quintic.mul eq comp2
          let q9 ← Quintic.mul coeff h_comb
          let q10 ← Quintic.add q8 q9
          Result.ok (core.result.Result.Ok q10)) = Result.ok (core.result.Result.Ok (E := Unit) val) := by
        cases hp : pub.payment <;> simp only [hp, bind_ok] at evar hrun6 <;>
        · rw [Result.ok.injEq] at evar; subst evar; exact hrun6
      obtain ⟨copy, ecopy, hrun8⟩ := bind_result hrun7
      have hopen_a3 : ∀ (k : ℕ) (hk : k < 24), ∃ q, a3.val[k]? = some q ∧ CanonF q ∧ absF q = a 0 (baseCol ⟨k, by omega⟩) := by
        intro k hk
        obtain ⟨q, hq, cq, vq⟩ := ha3_v k hk
        exact ⟨q, hq, cq, by simpa only [st, Nat.mod_eq_of_lt (by omega : k < 27)] using vq⟩
      obtain ⟨cact, vact, cres1, vres1, cres2, vres2⟩ :=
        evaluate_pair_with_selectors_24_refines a3 h1_z h2_z sel q13 q14 q15 q16
          pub.transition.live_snapshot.next_pair_index variant pay.toStatement x a z
          hopen_a3 ch1 vh1 ch2 vh2 hsel cq13 vq13 cq14 vq14 cq15 vq15 cq16 vq16
          hStmt.append_index hvar copy ecopy
      -- Remainder after `copy`
      obtain ⟨qTh, hqTh, cqTh, vqTh⟩ := htheta
      obtain ⟨p_th, ep_th, vp_th, hp_th⟩ := build_multiplier qTh cqTh
      obtain ⟨comp, ecomp, ccomp, vcomp⟩ := prepared_mul_add p_th copy.residual2 copy.residual1 hp_th cres2 cres1
      have hsem_len : Slice.len (Array.to_slice semantic) = 24#usize := by
        apply UScalar.eq_of_val_eq; simp [Array.to_slice, semantic.property]
      have hpos_len : Slice.len (Array.to_slice poseidon) = 7#usize := by
        apply UScalar.eq_of_val_eq; simp [Array.to_slice, poseidon.property]
      obtain ⟨comp1, ecomp1, ccomp1, vcomp1⟩ := terminal_loop1_refines semantic
        (fun k => ∑ r : Fin 1024, Payment.selector x r.val * Payment.pack (Payment.Pin3.payment pay.toStatement r.val (st 0) (st 1) (st 2)) k)
        (fun k hk => hsem ⟨k, hk⟩) p_th hp_th comp ccomp 24#usize (by decide)
      obtain ⟨comp2, ecomp2, ccomp2, vcomp2⟩ := terminal_loop2_refines poseidon
        (Payment.evaluatePoseidon24Quad (Payment.localSelector x) (absF pblk) (st 0) (st 1) (st 2))
        (fun k hk => hpos ⟨k, hk⟩) p_th hp_th comp1 ccomp1 7#usize (by decide)
      obtain ⟨z_rand, ez_rand, hz_rand⟩ := z_rand_from_fn_refines wide y hy
      obtain ⟨eqQ, eeqQ, ceqQ, veqQ⟩ := equality_value_24_refines z_rand alpha y x hz_rand halpha
      obtain ⟨qMu, hqMu, cqMu, vqMu⟩ := hmu
      obtain ⟨mu2, emu2, cmu2, vmu2⟩ := f_square qMu cqMu
      obtain ⟨q5, eq5, cq5, vq5⟩ := f_sub Quintic.ONE copy.active canon_quintic_one cact
      obtain ⟨q6, eq6, cq6, vq6⟩ := f_mul mu2 q5 cmu2 cq5
      obtain ⟨coeff, ecoeff, ccoeff, vcoeff⟩ := f_add qMu q6 cqMu cq6
      obtain ⟨q7, eq7, cq7, vq7⟩ := f_mul mu2 h2_z cmu2 ch2
      obtain ⟨h_comb, eh_comb, ch_comb, vh_comb⟩ := f_add h1_z q7 ch1 cq7
      obtain ⟨q8, eq8, cq8, vq8⟩ := f_mul eqQ comp2 ceqQ ccomp2
      obtain ⟨q9, eq9, cq9, vq9⟩ := f_mul coeff h_comb ccoeff ch_comb
      obtain ⟨q10, eq10, cq10, vq10⟩ := f_add q8 q9 cq8 cq9
      simp only [array_index_of_getElem? wide 12#usize hqTh, ep_th, ecomp, bind_lift,
        hsem_len, ecomp1, hpos_len, ecomp2, ez_rand, eeqQ,
        array_index_of_getElem? wide 10#usize hqMu, emu2, eq5, eq6, ecoeff, eq7, eh_comb,
        eq8, eq9, eq10, bind_ok] at hrun8
      rw [Result.ok.injEq, core.result.Result.Ok.injEq] at hrun8
      subst hrun8
      refine ⟨cq10, ?_⟩
      rw [vq10, vq8, vq9, veqQ, vcoeff, vq6, vq5, absF_one, vact, vh_comb, vq7, vmu2, vqMu, vh1, vh2]
      have hcomp2 : absF comp2 = (Polynomial.ofFn 33 (Payment.Pin3.atPoint pay.toStatement z x a)).eval theta := by
        rw [vcomp2, vcomp1, vcomp, vp_th, vqTh, vres2, vres1, vpblk, poly_ofFn_33_eval]
        simp only [UScalar.ofNatCore_val_eq]
        have h7 : (∑ j : Fin 7, if j.val < 7 then
            Payment.evaluatePoseidon24Quad (Payment.localSelector x) (Payment.block x) (st 0) (st 1) (st 2) j.val * theta ^ j.val else 0) =
            ∑ j : Fin 7, Payment.Pin3.atPoint pay.toStatement z x a ⟨j.val, by omega⟩ * theta ^ j.val := by
          apply Finset.sum_congr rfl; intro j _
          simp only [j.isLt, ↓reduceIte, Payment.Pin3.atPoint]; rfl
        have h24 : (∑ j : Fin 24, if j.val < 24 then
            (∑ r : Fin 1024, Payment.selector x r.val * Payment.pack (Payment.Pin3.payment pay.toStatement r.val (st 0) (st 1) (st 2)) j.val) * theta ^ j.val else 0) =
            ∑ j : Fin 24, Payment.Pin3.atPoint pay.toStatement z x a ⟨7 + j.val, by omega⟩ * theta ^ j.val := by
          apply Finset.sum_congr rfl; intro j _
          simp only [j.isLt, ↓reduceIte, Payment.Pin3.atPoint, show ¬ (7 + j.val < 7) by omega,
            show 7 + j.val < 31 by omega, Nat.add_sub_cancel_left]; rfl
        have h31 : Payment.Pin3.atPoint pay.toStatement z x a 31 = Payment.Pin3.helperAt pay.toStatement x a z.1 (a 0 27) := by
          unfold Payment.Pin3.atPoint; simp
        have h32 : Payment.Pin3.atPoint pay.toStatement z x a 32 = Payment.Pin3.helperAt pay.toStatement x a z.2 (a 0 28) := by
          unfold Payment.Pin3.atPoint; simp
        rw [h7, h24, h31, h32]; ring
      rw [hcomp2]
      have ha27 : a ⟨(0 : Fin 3).val, by decide⟩ ⟨27, by decide⟩ = a 0 27 := rfl
      have ha28 : a ⟨(0 : Fin 3).val, by decide⟩ ⟨28, by decide⟩ = a 0 28 := rfl
      rw [ha27, ha28]

#print axioms terminal_f5w24_refines

end
end V2.Refine.OnlineProof
