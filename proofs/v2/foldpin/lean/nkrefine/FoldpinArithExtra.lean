import nkrefine.Pin9VerifierArith

/-!
# FOLDPIN Verifier Arithmetic Extra (`FoldpinArithExtra`)

Proves Decic multiplication (`Decic.mul`, `Decic.mul_add`, `Decic.mul_f`, `Decic.mul_f_add`),
`Quintic.mul_m31`, `Decic.mul_m31`, `pack_base4`, `frob_apply`, `inv_f`, `Quintic.pow5`,
`DenseDotRel`, and `ScalarDotRel` for FOLDPIN (`sbpf-mod64-fold`).
-/

namespace V2.NKRefine.Pin9VerifierArith
open Aeneas Aeneas.Std
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem bind_vis_eq {α β : Type} (e : RustEffect.Input) (k₁ : PEmpty → Result α)
    (f₁ f₂ : α → Result β) : (Result.vis e k₁ >>= f₁) = (Result.vis e k₁ >>= f₂) := by
  simp only [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r

private theorem bind_div_eq {α β : Type} (f₁ f₂ : α → Result β) :
    ((Result.div : Result α) >>= f₁) = ((Result.div : Result α) >>= f₂) := by
  simp only [Bind.bind, Aeneas.Std.bind_div]

theorem Quintic_add_canon (a b : AspisV2.aspis_core.field.quintic.Quintic)
    (ha : CanonF a) (hb : CanonF b) :
    ∃ q, AspisV2.aspis_core.field.quintic.Quintic.add a b = Result.ok q ∧ CanonF q := by
  have hloop : ∀ (steps : ℕ) (out : Array Std.U32 5#usize) (i : Usize),
      i.val ≤ 5 → 5 - i.val = steps →
      (∀ k < i.val, (out.val[k]?.getD 0#u32).val < 2147483647) →
      ∃ q, AspisV2.aspis_core.field.quintic.Quintic.add_loop a b out i = Result.ok q ∧ CanonF q := by
    intro steps
    induction steps with
    | zero =>
      intro out i hi_le hi hinv
      have hge : ¬ i < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      refine ⟨out, ?_, fun k hk => hinv k (by omega)⟩
      unfold AspisV2.aspis_core.field.quintic.Quintic.add_loop; rw [loop]
      simp only [AspisV2.aspis_core.field.quintic.Quintic.add_loop.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ steps ih =>
      intro out i hi_le hi hinv
      have hi5 : i.val < 5 := by omega
      have hlt : i < 5#usize := hi5
      obtain ⟨ai, hai, gai⟩ := arr5_idx_ok a i hi5
      obtain ⟨bi, hbi, gbi⟩ := arr5_idx_ok b i hi5
      have cai : ai.val < 2147483647 := by have := ha i.val hi5; rw [gai] at this; exact this
      have cbi : bi.val < 2147483647 := by have := hb i.val hi5; rw [gbi] at this; exact this
      have hs : (Std.U32.wrapping_add ai bi).val = ai.val + bi.val := by
        rw [Std.U32.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt (by change ai.val + bi.val < 4294967296; omega)
      set s := Std.U32.wrapping_add ai bi
      set v := if s ≥ AspisV2.aspis_core.field.quintic.P_U32
        then Std.U32.wrapping_sub s AspisV2.aspis_core.field.quintic.P_U32 else s
      have hv : v.val < 2147483647 := by
        dsimp only [v]
        split_ifs with hge
        · rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, p_u32_val]
          have hge' : 2147483647 ≤ s.val := by rw [← p_u32_val]; exact hge
          change (s.val + (4294967296 - 2147483647)) % 4294967296 < 2147483647; omega
        · have hlt' : s.val < 2147483647 := by rw [← p_u32_val]; exact lt_of_not_ge hge
          exact hlt'
      have hlen : i.val < out.val.length := by rw [out.property]; exact hi5
      set out1 : Array Std.U32 5#usize := Array.from (out.val.set i.val v) (by rw [List.length_set, out.property])
      have hu : Array.update out i v = Result.ok out1 := by
        simp [Array.update, List.getElem?_eq_getElem hlen, out1]
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq]
        have hnb : 32 ≤ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
        have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hnb)
        exact Nat.mod_eq_of_lt (by omega)
      have hinv1 : ∀ k < (Std.Usize.wrapping_add i 1#usize).val, (out1.val[k]?.getD 0#u32).val < 2147483647 := by
        intro k hk
        by_cases hki : k = i.val
        · subst hki; simp [out1, List.getElem?_set_self hlen, hv]
        · simp only [out1, Array.from_val, List.getElem?_set_ne (Ne.symm hki)]; exact hinv k (by omega)
      obtain ⟨q, hq, cq⟩ := ih out1 (Std.Usize.wrapping_add i 1#usize) (by omega) (by omega) hinv1
      refine ⟨q, ?_, cq⟩
      unfold AspisV2.aspis_core.field.quintic.Quintic.add_loop; rw [loop]
      have hstep : AspisV2.aspis_core.field.quintic.Quintic.add_loop.body a b out i =
          Result.ok (ControlFlow.cont (a, b, out1, Std.Usize.wrapping_add i 1#usize)) := by
        unfold AspisV2.aspis_core.field.quintic.Quintic.add_loop.body
        simp only [hlt, ↓reduceIte, hai, hbi, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hif : (if s ≥ AspisV2.aspis_core.field.quintic.P_U32 then
            Result.ok (Std.U32.wrapping_sub s AspisV2.aspis_core.field.quintic.P_U32) else Result.ok s) = Result.ok v := by
          dsimp only [v]; split_ifs <;> rfl
        dsimp only [s] at hif
        rw [hif]; simp only [Aeneas.Std.bind_ok, hu]
      simp only [hstep, Aeneas.Std.bind_ok]
      unfold AspisV2.aspis_core.field.quintic.Quintic.add_loop at hq; exact hq
  unfold AspisV2.aspis_core.field.quintic.Quintic.add
  obtain ⟨q, hq, cq⟩ := hloop 5 (Array.repeat 5#usize 0#u32) 0#usize (by decide) (by simp) (fun k hk => by simp at hk)
  refine ⟨q, ?_, cq⟩
  simp only [hq, Aeneas.Std.bind_ok]

private theorem u64_mul_ok (a b c : Std.U64) (hc : a.val * b.val = c.val)
    (hb : a.val * b.val ≤ 18446744073709551615) :
    a * b = Result.ok c := by
  have hle : a.val * b.val ≤ UScalar.max .U64 := by
    rw [UScalar.max_def]; change a.val * b.val ≤ 18446744073709551615; exact hb
  have hspec := @UScalar.mul_spec .U64 a b hle
  cases h : (a * b) with
  | ret r =>
    rw [h] at hspec
    have hv : r.val = a.val * b.val := by simpa [Aeneas.Std.WP.spec_ok] using hspec
    congr 1; apply UScalar.val_eq_imp; omega
  | vis e k => rw [h] at hspec; cases e; simp at hspec
  | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec

private theorem decic_lo_red1 (xn yn xo yo : Std.U64)
    (hxn : xn.val ≤ 17179869168) (hyn : yn.val ≤ 17179869168)
    (hxo : xo.val ≤ 85899345904) (hyo : yo.val ≤ 85899345904)
    (mx : xn.val % 2147483647 = xo.val % 2147483647)
    (my : yn.val % 2147483647 = yo.val % 2147483647) :
    ∃ z, AspisV2Pin8.aspis_core.field.quintic.red1 (Std.U64.wrapping_sub (Std.U64.wrapping_add xn 137438953408#u64) yn) = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_sub (Std.U64.wrapping_add xo 137438953408#u64) yo) = Result.ok z ∧
      z.val < 2147483647 := by
  have hc64 : (137438953408#u64).val = 137438953408 := UScalar.ofNatCore_val_eq _
  have hn1 : (Std.U64.wrapping_add xn 137438953408#u64).val = xn.val + 137438953408 := by
    clear mx my; rw [u64_add_val_of_lt, hc64]; rw [hc64]; omega
  have hn2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add xn 137438953408#u64) yn).val = xn.val + 137438953408 - yn.val := by
    clear mx my; rw [u64_sub_val_of_le, hn1]; omega
  have ho1 : (Std.U64.wrapping_add xo 137438953408#u64).val = xo.val + 137438953408 := by
    clear mx my; rw [u64_add_val_of_lt, hc64]; rw [hc64]; omega
  have ho2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add xo 137438953408#u64) yo).val = xo.val + 137438953408 - yo.val := by
    clear mx my; rw [u64_sub_val_of_le, ho1]; omega
  have hlt : (Std.U64.wrapping_sub (Std.U64.wrapping_add xo 137438953408#u64) yo).val < 2147483647 * 2147483648 := by
    clear mx my; rw [ho2]; omega
  have hle1 : yn.val ≤ xn.val + 137438953408 := by clear mx my; omega
  have hle2 : yo.val ≤ xo.val + 137438953408 := by clear mx my; omega
  obtain ⟨z, hz, _, cz⟩ := red1_pin9_ok (Std.U64.wrapping_sub (Std.U64.wrapping_add xn 137438953408#u64) yn)
  refine ⟨z, hz, ?_, cz⟩
  rw [← red1_eq_of_mod_lt _ _ hlt (by
    rw [hn2, ho2]
    exact sub_mod_congr (by decide) hle1 hle2 (add_mod_congr mx rfl) my)]; exact hz

private theorem decic_hi_red1 (zn xn yn zo xo yo : Std.U64)
    (hzn : zn.val ≤ 17179869168) (hxn : xn.val ≤ 17179869168) (hyn : yn.val ≤ 17179869168)
    (hzo : zo.val ≤ 85899345904) (hxo : xo.val ≤ 85899345904) (hyo : yo.val ≤ 85899345904)
    (mz : zn.val % 2147483647 = zo.val % 2147483647)
    (mx : xn.val % 2147483647 = xo.val % 2147483647)
    (my : yn.val % 2147483647 = yo.val % 2147483647) :
    ∃ z, AspisV2Pin8.aspis_core.field.quintic.red1 (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn) yn) = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo) yo) = Result.ok z ∧
      z.val < 2147483647 := by
  have hc128 : (274877906816#u64).val = 274877906816 := UScalar.ofNatCore_val_eq _
  have hn1 : (Std.U64.wrapping_add zn 274877906816#u64).val = zn.val + 274877906816 := by
    clear mz mx my; rw [u64_add_val_of_lt, hc128]; rw [hc128]; omega
  have hn2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn).val = zn.val + 274877906816 - xn.val := by
    clear mz mx my; rw [u64_sub_val_of_le, hn1]; omega
  have hn3 : (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn) yn).val = zn.val + 274877906816 - xn.val - yn.val := by
    clear mz mx my; rw [u64_sub_val_of_le, hn2]; omega
  have ho1 : (Std.U64.wrapping_add zo 274877906816#u64).val = zo.val + 274877906816 := by
    clear mz mx my; rw [u64_add_val_of_lt, hc128]; rw [hc128]; omega
  have ho2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo).val = zo.val + 274877906816 - xo.val := by
    clear mz mx my; rw [u64_sub_val_of_le, ho1]; omega
  have ho3 : (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo) yo).val = zo.val + 274877906816 - xo.val - yo.val := by
    clear mz mx my; rw [u64_sub_val_of_le, ho2]; omega
  have hlt : (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo) yo).val < 2147483647 * 2147483648 := by
    clear mz mx my; rw [ho3]; omega
  have hle1 : xn.val ≤ zn.val + 274877906816 := by clear mz mx my; omega
  have hle2 : xo.val ≤ zo.val + 274877906816 := by clear mz mx my; omega
  have hle3 : yn.val ≤ zn.val + 274877906816 - xn.val := by clear mz mx my; omega
  have hle4 : yo.val ≤ zo.val + 274877906816 - xo.val := by clear mz mx my; omega
  obtain ⟨z, hz, _, cz⟩ := red1_pin9_ok (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn) yn)
  refine ⟨z, hz, ?_, cz⟩
  rw [← red1_eq_of_mod_lt _ _ hlt (by
    rw [hn3, ho3]
    exact sub_mod_congr (by decide) hle3 hle4
      (sub_mod_congr (by decide) hle1 hle2 (add_mod_congr mz rfl) mx) my)]; exact hz

private theorem decic_lo_add_red1 (xn yn xo yo : Std.U64) (d : Std.U32)
    (hxn : xn.val ≤ 17179869168) (hyn : yn.val ≤ 17179869168)
    (hxo : xo.val ≤ 85899345904) (hyo : yo.val ≤ 85899345904)
    (mx : xn.val % 2147483647 = xo.val % 2147483647)
    (my : yn.val % 2147483647 = yo.val % 2147483647) :
    ∃ z, AspisV2Pin8.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_add xn 137438953408#u64) yn) (UScalar.cast .U64 d)) = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_add xo 137438953408#u64) yo) (UScalar.cast .U64 d)) = Result.ok z ∧
      z.val < 2147483647 := by
  have hd := cast_u32_u64_le d
  have hc64 : (137438953408#u64).val = 137438953408 := UScalar.ofNatCore_val_eq _
  have hn1 : (Std.U64.wrapping_add xn 137438953408#u64).val = xn.val + 137438953408 := by
    clear mx my; rw [u64_add_val_of_lt, hc64]; rw [hc64]; omega
  have hn2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add xn 137438953408#u64) yn).val = xn.val + 137438953408 - yn.val := by
    clear mx my; rw [u64_sub_val_of_le, hn1]; omega
  have hn3 : (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_add xn 137438953408#u64) yn) (UScalar.cast .U64 d)).val =
      xn.val + 137438953408 - yn.val + (UScalar.cast .U64 d).val := by clear mx my; rw [u64_add_val_of_lt, hn2]; omega
  have ho1 : (Std.U64.wrapping_add xo 137438953408#u64).val = xo.val + 137438953408 := by
    clear mx my; rw [u64_add_val_of_lt, hc64]; rw [hc64]; omega
  have ho2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add xo 137438953408#u64) yo).val = xo.val + 137438953408 - yo.val := by
    clear mx my; rw [u64_sub_val_of_le, ho1]; omega
  have ho3 : (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_add xo 137438953408#u64) yo) (UScalar.cast .U64 d)).val =
      xo.val + 137438953408 - yo.val + (UScalar.cast .U64 d).val := by clear mx my; rw [u64_add_val_of_lt, ho2]; omega
  have hlt : (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_add xo 137438953408#u64) yo) (UScalar.cast .U64 d)).val < 2147483647 * 2147483648 := by
    clear mx my; rw [ho3]; omega
  have hle1 : yn.val ≤ xn.val + 137438953408 := by clear mx my; omega
  have hle2 : yo.val ≤ xo.val + 137438953408 := by clear mx my; omega
  obtain ⟨z, hz, _, cz⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_add xn 137438953408#u64) yn) (UScalar.cast .U64 d))
  refine ⟨z, hz, ?_, cz⟩
  rw [← red1_eq_of_mod_lt _ _ hlt (by
    rw [hn3, ho3]
    exact add_mod_congr (sub_mod_congr (by decide) hle1 hle2 (add_mod_congr mx rfl) my) rfl)]; exact hz

private theorem decic_hi_add_red1 (zn xn yn zo xo yo : Std.U64) (d : Std.U32)
    (hzn : zn.val ≤ 17179869168) (hxn : xn.val ≤ 17179869168) (hyn : yn.val ≤ 17179869168)
    (hzo : zo.val ≤ 85899345904) (hxo : xo.val ≤ 85899345904) (hyo : yo.val ≤ 85899345904)
    (mz : zn.val % 2147483647 = zo.val % 2147483647)
    (mx : xn.val % 2147483647 = xo.val % 2147483647)
    (my : yn.val % 2147483647 = yo.val % 2147483647) :
    ∃ z, AspisV2Pin8.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn) yn) (UScalar.cast .U64 d)) = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo) yo) (UScalar.cast .U64 d)) = Result.ok z ∧
      z.val < 2147483647 := by
  have hd := cast_u32_u64_le d
  have hc128 : (274877906816#u64).val = 274877906816 := UScalar.ofNatCore_val_eq _
  have hn1 : (Std.U64.wrapping_add zn 274877906816#u64).val = zn.val + 274877906816 := by
    clear mz mx my; rw [u64_add_val_of_lt, hc128]; rw [hc128]; omega
  have hn2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn).val = zn.val + 274877906816 - xn.val := by
    clear mz mx my; rw [u64_sub_val_of_le, hn1]; omega
  have hn3 : (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn) yn).val = zn.val + 274877906816 - xn.val - yn.val := by
    clear mz mx my; rw [u64_sub_val_of_le, hn2]; omega
  have hn4 : (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn) yn) (UScalar.cast .U64 d)).val =
      zn.val + 274877906816 - xn.val - yn.val + (UScalar.cast .U64 d).val := by clear mz mx my; rw [u64_add_val_of_lt, hn3]; omega
  have ho1 : (Std.U64.wrapping_add zo 274877906816#u64).val = zo.val + 274877906816 := by
    clear mz mx my; rw [u64_add_val_of_lt, hc128]; rw [hc128]; omega
  have ho2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo).val = zo.val + 274877906816 - xo.val := by
    clear mz mx my; rw [u64_sub_val_of_le, ho1]; omega
  have ho3 : (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo) yo).val = zo.val + 274877906816 - xo.val - yo.val := by
    clear mz mx my; rw [u64_sub_val_of_le, ho2]; omega
  have ho4 : (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo) yo) (UScalar.cast .U64 d)).val =
      zo.val + 274877906816 - xo.val - yo.val + (UScalar.cast .U64 d).val := by clear mz mx my; rw [u64_add_val_of_lt, ho3]; omega
  have hlt : (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zo 274877906816#u64) xo) yo) (UScalar.cast .U64 d)).val < 2147483647 * 2147483648 := by
    clear mz mx my; rw [ho4]; omega
  have hle1 : xn.val ≤ zn.val + 274877906816 := by clear mz mx my; omega
  have hle2 : xo.val ≤ zo.val + 274877906816 := by clear mz mx my; omega
  have hle3 : yn.val ≤ zn.val + 274877906816 - xn.val := by clear mz mx my; omega
  have hle4 : yo.val ≤ zo.val + 274877906816 - xo.val := by clear mz mx my; omega
  obtain ⟨z, hz, _, cz⟩ := red1_pin9_ok (Std.U64.wrapping_add (Std.U64.wrapping_sub (Std.U64.wrapping_sub (Std.U64.wrapping_add zn 274877906816#u64) xn) yn) (UScalar.cast .U64 d))
  refine ⟨z, hz, ?_, cz⟩
  rw [← red1_eq_of_mod_lt _ _ hlt (by
    rw [hn4, ho4]
    exact add_mod_congr (sub_mod_congr (by decide) hle3 hle4
      (sub_mod_congr (by decide) hle1 hle2 (add_mod_congr mz rfl) mx) my) rfl)]; exact hz

/-- Component A: exact equality and canonical output for `Decic.mul` on canonical inputs. -/
theorem Decic_mul_eq_of_canon (self rhs : AspisV2.aspis_core.field.decic.Decic)
    (hs : CanonG self) (hr : CanonG rhs) :
    ∃ g, AspisV2Pin8.aspis_core.field.decic.Decic.mul self rhs = Result.ok g ∧
      AspisV2.aspis_core.field.decic.Decic.mul self rhs = Result.ok g ∧
      CanonG g := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul
    AspisV2.aspis_core.field.decic.Decic.mul
  have ho64 : AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF64 =
      AspisV2.aspis_core.field.decic.Decic.mul.OFF64 := by
    unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF64
      AspisV2.aspis_core.field.decic.Decic.mul.OFF64; rw [p_u64_eq]
  have ho128 : AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF128 =
      AspisV2.aspis_core.field.decic.Decic.mul.OFF128 := by
    unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul.OFF128
      AspisV2.aspis_core.field.decic.Decic.mul.OFF128; rw [p_u64_eq]
  have ho64_v : AspisV2.aspis_core.field.decic.Decic.mul.OFF64 = Result.ok 137438953408#u64 := by
    unfold AspisV2.aspis_core.field.decic.Decic.mul.OFF64
    exact u64_mul_ok 64#u64 AspisV2.aspis_core.field.quintic.P_U64 137438953408#u64
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq])
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq]; omega)
  have ho128_v : AspisV2.aspis_core.field.decic.Decic.mul.OFF128 = Result.ok 274877906816#u64 := by
    unfold AspisV2.aspis_core.field.decic.Decic.mul.OFF128
    exact u64_mul_ok 128#u64 AspisV2.aspis_core.field.quintic.P_U64 274877906816#u64
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq])
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [quintic_add_eq, ho64, ho128, ho64_v, ho128_v]
  obtain ⟨p00n, p01n, p02n, p03n, p04n, p00o, p01o, p02o, p03o, p04o, hp0n, hp0o,
    b00n, b01n, b02n, b03n, b04n, b00o, b01o, b02o, b03o, b04o, m00, m01, m02, m03, m04⟩ :=
    mul_raw_rel_of_le_p self.lo rhs.lo hs.1.lePF hr.1.lePF
  obtain ⟨p10n, p11n, p12n, p13n, p14n, p10o, p11o, p12o, p13o, p14o, hp1n, hp1o,
    b10n, b11n, b12n, b13n, b14n, b10o, b11o, b12o, b13o, b14o, m10, m11, m12, m13, m14⟩ :=
    mul_raw_rel_of_le_p self.hi rhs.hi hs.2.lePF hr.2.lePF
  obtain ⟨sa, hsa, csa⟩ := Quintic_add_canon self.lo self.hi hs.1 hs.2
  obtain ⟨sb, hsb, csb⟩ := Quintic_add_canon rhs.lo rhs.hi hr.1 hr.2
  obtain ⟨p20n, p21n, p22n, p23n, p24n, p20o, p21o, p22o, p23o, p24o, hp2n, hp2o,
    b20n, b21n, b22n, b23n, b24n, b20o, b21o, b22o, b23o, b24o, m20, m21, m22, m23, m24⟩ :=
    mul_raw_rel_of_le_p sa sb csa.lePF csb.lePF
  rw [hp0n, hp0o, hp1n, hp1o, hsa, hsb]; simp only [Aeneas.Std.bind_ok]
  rw [hp2n, hp2o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨an0, an1, an2, an3, an4⟩ := arr5_mk_idx p00n p01n p02n p03n p04n
  obtain ⟨bn0, bn1, bn2, bn3, bn4⟩ := arr5_mk_idx p10n p11n p12n p13n p14n
  obtain ⟨cn0, cn1, cn2, cn3, cn4⟩ := arr5_mk_idx p20n p21n p22n p23n p24n
  obtain ⟨ao0, ao1, ao2, ao3, ao4⟩ := arr5_mk_idx p00o p01o p02o p03o p04o
  obtain ⟨bo0, bo1, bo2, bo3, bo4⟩ := arr5_mk_idx p10o p11o p12o p13o p14o
  obtain ⟨co0, co1, co2, co3, co4⟩ := arr5_mk_idx p20o p21o p22o p23o p24o
  simp only [an0, an1, an2, an3, an4, bn0, bn1, bn2, bn3, bn4, cn0, cn1, cn2, cn3, cn4,
    ao0, ao1, ao2, ao3, ao4, bo0, bo1, bo2, bo3, bo4, co0, co1, co2, co3, co4,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨l0, hl0n, hl0o, cl0⟩ := decic_lo_red1 _ _ _ _ b00n b10n b00o b10o m00 m10
  obtain ⟨l1, hl1n, hl1o, cl1⟩ := decic_lo_red1 _ _ _ _ b01n b11n b01o b11o m01 m11
  obtain ⟨l2, hl2n, hl2o, cl2⟩ := decic_lo_red1 _ _ _ _ b02n b12n b02o b12o m02 m12
  obtain ⟨l3, hl3n, hl3o, cl3⟩ := decic_lo_red1 _ _ _ _ b03n b13n b03o b13o m03 m13
  obtain ⟨l4, hl4n, hl4o, cl4⟩ := decic_lo_red1 _ _ _ _ b04n b14n b04o b14o m04 m14
  obtain ⟨h0, hh0n, hh0o, ch0⟩ := decic_hi_red1 _ _ _ _ _ _ b20n b00n b10n b20o b00o b10o m20 m00 m10
  obtain ⟨h1, hh1n, hh1o, ch1⟩ := decic_hi_red1 _ _ _ _ _ _ b21n b01n b11n b21o b01o b11o m21 m01 m11
  obtain ⟨h2, hh2n, hh2o, ch2⟩ := decic_hi_red1 _ _ _ _ _ _ b22n b02n b12n b22o b02o b12o m22 m02 m12
  obtain ⟨h3, hh3n, hh3o, ch3⟩ := decic_hi_red1 _ _ _ _ _ _ b23n b03n b13n b23o b03o b13o m23 m03 m13
  obtain ⟨h4, hh4n, hh4o, ch4⟩ := decic_hi_red1 _ _ _ _ _ _ b24n b04n b14n b24o b04o b14o m24 m04 m14
  refine ⟨{ lo := Array.make 5#usize [l0, l1, l2, l3, l4], hi := Array.make 5#usize [h0, h1, h2, h3, h4] }, ?_, ?_,
    ⟨fun i hi => by match i, hi with | 0, _ => exact cl0 | 1, _ => exact cl1 | 2, _ => exact cl2 | 3, _ => exact cl3 | 4, _ => exact cl4,
     fun i hi => by match i, hi with | 0, _ => exact ch0 | 1, _ => exact ch1 | 2, _ => exact ch2 | 3, _ => exact ch3 | 4, _ => exact ch4⟩⟩
  · rw [hl0n]; simp only [Aeneas.Std.bind_ok]; rw [hl1n]; simp only [Aeneas.Std.bind_ok]
    rw [hl2n]; simp only [Aeneas.Std.bind_ok]; rw [hl3n]; simp only [Aeneas.Std.bind_ok]
    rw [hl4n]; simp only [Aeneas.Std.bind_ok]; rw [hh0n]; simp only [Aeneas.Std.bind_ok]
    rw [hh1n]; simp only [Aeneas.Std.bind_ok]; rw [hh2n]; simp only [Aeneas.Std.bind_ok]
    rw [hh3n]; simp only [Aeneas.Std.bind_ok]; rw [hh4n]; simp only [Aeneas.Std.bind_ok]
  · rw [hl0o]; simp only [Aeneas.Std.bind_ok]; rw [hl1o]; simp only [Aeneas.Std.bind_ok]
    rw [hl2o]; simp only [Aeneas.Std.bind_ok]; rw [hl3o]; simp only [Aeneas.Std.bind_ok]
    rw [hl4o]; simp only [Aeneas.Std.bind_ok]; rw [hh0o]; simp only [Aeneas.Std.bind_ok]
    rw [hh1o]; simp only [Aeneas.Std.bind_ok]; rw [hh2o]; simp only [Aeneas.Std.bind_ok]
    rw [hh3o]; simp only [Aeneas.Std.bind_ok]; rw [hh4o]; simp only [Aeneas.Std.bind_ok]

/-- Component A: exact equality and canonical output for `Decic.mul_add` on canonical inputs. -/
theorem Decic_mul_add_eq_of_canon (self rhs add : AspisV2.aspis_core.field.decic.Decic)
    (hs : CanonG self) (hr : CanonG rhs) (_ha : CanonG add) :
    ∃ g, AspisV2Pin8.aspis_core.field.decic.Decic.mul_add self rhs add = Result.ok g ∧
      AspisV2.aspis_core.field.decic.Decic.mul_add self rhs add = Result.ok g ∧
      CanonG g := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_add
    AspisV2.aspis_core.field.decic.Decic.mul_add
  have ho64 : AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF64 =
      AspisV2.aspis_core.field.decic.Decic.mul_add.OFF64 := by
    unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF64
      AspisV2.aspis_core.field.decic.Decic.mul_add.OFF64; rw [p_u64_eq]
  have ho128 : AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF128 =
      AspisV2.aspis_core.field.decic.Decic.mul_add.OFF128 := by
    unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_add.OFF128
      AspisV2.aspis_core.field.decic.Decic.mul_add.OFF128; rw [p_u64_eq]
  have ho64_v : AspisV2.aspis_core.field.decic.Decic.mul_add.OFF64 = Result.ok 137438953408#u64 := by
    unfold AspisV2.aspis_core.field.decic.Decic.mul_add.OFF64
    exact u64_mul_ok 64#u64 AspisV2.aspis_core.field.quintic.P_U64 137438953408#u64
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq])
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq]; omega)
  have ho128_v : AspisV2.aspis_core.field.decic.Decic.mul_add.OFF128 = Result.ok 274877906816#u64 := by
    unfold AspisV2.aspis_core.field.decic.Decic.mul_add.OFF128
    exact u64_mul_ok 128#u64 AspisV2.aspis_core.field.quintic.P_U64 274877906816#u64
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq])
      (by rw [p_u64_val]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [quintic_add_eq, ho64, ho128, ho64_v, ho128_v]
  obtain ⟨p00n, p01n, p02n, p03n, p04n, p00o, p01o, p02o, p03o, p04o, hp0n, hp0o,
    b00n, b01n, b02n, b03n, b04n, b00o, b01o, b02o, b03o, b04o, m00, m01, m02, m03, m04⟩ :=
    mul_raw_rel_of_le_p self.lo rhs.lo hs.1.lePF hr.1.lePF
  obtain ⟨p10n, p11n, p12n, p13n, p14n, p10o, p11o, p12o, p13o, p14o, hp1n, hp1o,
    b10n, b11n, b12n, b13n, b14n, b10o, b11o, b12o, b13o, b14o, m10, m11, m12, m13, m14⟩ :=
    mul_raw_rel_of_le_p self.hi rhs.hi hs.2.lePF hr.2.lePF
  obtain ⟨sa, hsa, csa⟩ := Quintic_add_canon self.lo self.hi hs.1 hs.2
  obtain ⟨sb, hsb, csb⟩ := Quintic_add_canon rhs.lo rhs.hi hr.1 hr.2
  obtain ⟨p20n, p21n, p22n, p23n, p24n, p20o, p21o, p22o, p23o, p24o, hp2n, hp2o,
    b20n, b21n, b22n, b23n, b24n, b20o, b21o, b22o, b23o, b24o, m20, m21, m22, m23, m24⟩ :=
    mul_raw_rel_of_le_p sa sb csa.lePF csb.lePF
  obtain ⟨dl0, hdl0, _⟩ := arr5_idx_ok add.lo 0#usize (by decide)
  obtain ⟨dl1, hdl1, _⟩ := arr5_idx_ok add.lo 1#usize (by decide)
  obtain ⟨dl2, hdl2, _⟩ := arr5_idx_ok add.lo 2#usize (by decide)
  obtain ⟨dl3, hdl3, _⟩ := arr5_idx_ok add.lo 3#usize (by decide)
  obtain ⟨dl4, hdl4, _⟩ := arr5_idx_ok add.lo 4#usize (by decide)
  obtain ⟨dh0, hdh0, _⟩ := arr5_idx_ok add.hi 0#usize (by decide)
  obtain ⟨dh1, hdh1, _⟩ := arr5_idx_ok add.hi 1#usize (by decide)
  obtain ⟨dh2, hdh2, _⟩ := arr5_idx_ok add.hi 2#usize (by decide)
  obtain ⟨dh3, hdh3, _⟩ := arr5_idx_ok add.hi 3#usize (by decide)
  obtain ⟨dh4, hdh4, _⟩ := arr5_idx_ok add.hi 4#usize (by decide)
  rw [hp0n, hp0o, hp1n, hp1o, hsa, hsb]; simp only [Aeneas.Std.bind_ok]
  rw [hp2n, hp2o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨an0, an1, an2, an3, an4⟩ := arr5_mk_idx p00n p01n p02n p03n p04n
  obtain ⟨bn0, bn1, bn2, bn3, bn4⟩ := arr5_mk_idx p10n p11n p12n p13n p14n
  obtain ⟨cn0, cn1, cn2, cn3, cn4⟩ := arr5_mk_idx p20n p21n p22n p23n p24n
  obtain ⟨ao0, ao1, ao2, ao3, ao4⟩ := arr5_mk_idx p00o p01o p02o p03o p04o
  obtain ⟨bo0, bo1, bo2, bo3, bo4⟩ := arr5_mk_idx p10o p11o p12o p13o p14o
  obtain ⟨co0, co1, co2, co3, co4⟩ := arr5_mk_idx p20o p21o p22o p23o p24o
  simp only [an0, an1, an2, an3, an4, bn0, bn1, bn2, bn3, bn4, cn0, cn1, cn2, cn3, cn4,
    ao0, ao1, ao2, ao3, ao4, bo0, bo1, bo2, bo3, bo4, co0, co1, co2, co3, co4,
    hdl0, hdl1, hdl2, hdl3, hdl4, hdh0, hdh1, hdh2, hdh3, hdh4,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨l0, hl0n, hl0o, cl0⟩ := decic_lo_add_red1 _ _ _ _ dl0 b00n b10n b00o b10o m00 m10
  obtain ⟨l1, hl1n, hl1o, cl1⟩ := decic_lo_add_red1 _ _ _ _ dl1 b01n b11n b01o b11o m01 m11
  obtain ⟨l2, hl2n, hl2o, cl2⟩ := decic_lo_add_red1 _ _ _ _ dl2 b02n b12n b02o b12o m02 m12
  obtain ⟨l3, hl3n, hl3o, cl3⟩ := decic_lo_add_red1 _ _ _ _ dl3 b03n b13n b03o b13o m03 m13
  obtain ⟨l4, hl4n, hl4o, cl4⟩ := decic_lo_add_red1 _ _ _ _ dl4 b04n b14n b04o b14o m04 m14
  obtain ⟨h0, hh0n, hh0o, ch0⟩ := decic_hi_add_red1 _ _ _ _ _ _ dh0 b20n b00n b10n b20o b00o b10o m20 m00 m10
  obtain ⟨h1, hh1n, hh1o, ch1⟩ := decic_hi_add_red1 _ _ _ _ _ _ dh1 b21n b01n b11n b21o b01o b11o m21 m01 m11
  obtain ⟨h2, hh2n, hh2o, ch2⟩ := decic_hi_add_red1 _ _ _ _ _ _ dh2 b22n b02n b12n b22o b02o b12o m22 m02 m12
  obtain ⟨h3, hh3n, hh3o, ch3⟩ := decic_hi_add_red1 _ _ _ _ _ _ dh3 b23n b03n b13n b23o b03o b13o m23 m03 m13
  obtain ⟨h4, hh4n, hh4o, ch4⟩ := decic_hi_add_red1 _ _ _ _ _ _ dh4 b24n b04n b14n b24o b04o b14o m24 m04 m14
  refine ⟨{ lo := Array.make 5#usize [l0, l1, l2, l3, l4], hi := Array.make 5#usize [h0, h1, h2, h3, h4] }, ?_, ?_,
    ⟨fun i hi => by match i, hi with | 0, _ => exact cl0 | 1, _ => exact cl1 | 2, _ => exact cl2 | 3, _ => exact cl3 | 4, _ => exact cl4,
     fun i hi => by match i, hi with | 0, _ => exact ch0 | 1, _ => exact ch1 | 2, _ => exact ch2 | 3, _ => exact ch3 | 4, _ => exact ch4⟩⟩
  · rw [hl0n]; simp only [Aeneas.Std.bind_ok]; rw [hl1n]; simp only [Aeneas.Std.bind_ok]
    rw [hl2n]; simp only [Aeneas.Std.bind_ok]; rw [hl3n]; simp only [Aeneas.Std.bind_ok]
    rw [hl4n]; simp only [Aeneas.Std.bind_ok]; rw [hh0n]; simp only [Aeneas.Std.bind_ok]
    rw [hh1n]; simp only [Aeneas.Std.bind_ok]; rw [hh2n]; simp only [Aeneas.Std.bind_ok]
    rw [hh3n]; simp only [Aeneas.Std.bind_ok]; rw [hh4n]; simp only [Aeneas.Std.bind_ok]
  · rw [hl0o]; simp only [Aeneas.Std.bind_ok]; rw [hl1o]; simp only [Aeneas.Std.bind_ok]
    rw [hl2o]; simp only [Aeneas.Std.bind_ok]; rw [hl3o]; simp only [Aeneas.Std.bind_ok]
    rw [hl4o]; simp only [Aeneas.Std.bind_ok]; rw [hh0o]; simp only [Aeneas.Std.bind_ok]
    rw [hh1o]; simp only [Aeneas.Std.bind_ok]; rw [hh2o]; simp only [Aeneas.Std.bind_ok]
    rw [hh3o]; simp only [Aeneas.Std.bind_ok]; rw [hh4o]; simp only [Aeneas.Std.bind_ok]

theorem Decic_mul_f_eq_of_canon (self : AspisV2.aspis_core.field.decic.Decic)
    (rhs : AspisV2.aspis_core.field.quintic.Quintic) (hs : CanonG self) (hr : CanonF rhs) :
    ∃ g, AspisV2Pin8.aspis_core.field.decic.Decic.mul_f self rhs = Result.ok g ∧
      AspisV2.aspis_core.field.decic.Decic.mul_f self rhs = Result.ok g ∧ CanonG g := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_f AspisV2.aspis_core.field.decic.Decic.mul_f
  obtain ⟨lo, hlo9, hlo5, clo⟩ := Quintic_mul_eq_of_le_p self.lo rhs hs.1.lePF hr.lePF
  obtain ⟨hi, hhi9, hhi5, chi⟩ := Quintic_mul_eq_of_le_p self.hi rhs hs.2.lePF hr.lePF
  rw [hlo9, hlo5, hhi9, hhi5]; simp only [Aeneas.Std.bind_ok]
  exact ⟨{ lo, hi }, rfl, rfl, clo, chi⟩

theorem Decic_mul_f_add_eq_of_canon (self : AspisV2.aspis_core.field.decic.Decic)
    (rhs : AspisV2.aspis_core.field.quintic.Quintic) (add : AspisV2.aspis_core.field.decic.Decic)
    (hs : CanonG self) (hr : CanonF rhs) (ha : CanonG add) :
    ∃ g, AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add self rhs add = Result.ok g ∧
      AspisV2.aspis_core.field.decic.Decic.mul_f_add self rhs add = Result.ok g ∧ CanonG g := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add AspisV2.aspis_core.field.decic.Decic.mul_f_add
  obtain ⟨lo, hlo9, hlo5, clo⟩ := Quintic_mul_add_eq_of_le_p self.lo rhs add.lo hs.1.lePF hr.lePF ha.1
  obtain ⟨hi, hhi9, hhi5, chi⟩ := Quintic_mul_add_eq_of_le_p self.hi rhs add.hi hs.2.lePF hr.lePF ha.2
  rw [hlo9, hlo5, hhi9, hhi5]; simp only [Aeneas.Std.bind_ok]
  exact ⟨{ lo, hi }, rfl, rfl, clo, chi⟩

/-! ### `mul_m31`, `pack_base4`, `frob_apply`, `m31_inv`, `inv_f`, `pow5` -/

theorem Quintic_mul_m31_eq_of_lt
    (self : AspisV2.aspis_core.field.quintic.Quintic) (rhs : AspisV2.aspis_core.field.M31)
    (h : ∀ i (hi : i < 5), (self.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self rhs := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31
    AspisV2.aspis_core.field.quintic.Quintic.mul_m31
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok self 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hb : ∀ (a : Std.U32), a.val * rhs.val < 2147483647 * 2147483648 →
      (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 rhs)).val < 2147483647 * 2147483648 := by
    intro a ha
    rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    · exact ha
    · rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4
  have h0 := h 0 (by decide); rw [ga0] at h0
  have h1 := h 1 (by decide); rw [ga1] at h1
  have h2 := h 2 (by decide); rw [ga2] at h2
  have h3 := h 3 (by decide); rw [ga3] at h3
  have h4 := h 4 (by decide); rw [ga4] at h4
  rw [red1_eq_of_lt _ (hb a0 h0), red1_eq_of_lt _ (hb a1 h1), red1_eq_of_lt _ (hb a2 h2),
      red1_eq_of_lt _ (hb a3 h3), red1_eq_of_lt _ (hb a4 h4)]

theorem Quintic_mul_m31_eq_of_rhs_lt
    (self : AspisV2.aspis_core.field.quintic.Quintic) (rhs : AspisV2.aspis_core.field.M31)
    (hrhs : rhs.val ≤ 1073741823) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self rhs := by
  apply Quintic_mul_m31_eq_of_lt
  intro i _
  have hlt := (self.val[i]?.getD 0#u32).hBounds
  change (self.val[i]?.getD 0#u32).val < 4294967296 at hlt
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hlt) hrhs) (by decide)

theorem Decic_mul_m31_eq_of_lt
    (self : AspisV2.aspis_core.field.decic.Decic) (rhs : AspisV2.aspis_core.field.M31)
    (hlo : ∀ i (hi : i < 5), (self.lo.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648)
    (hhi : ∀ i (hi : i < 5), (self.hi.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 self rhs =
      AspisV2.aspis_core.field.decic.Decic.mul_m31 self rhs := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31
    AspisV2.aspis_core.field.decic.Decic.mul_m31
  rw [Quintic_mul_m31_eq_of_lt self.lo rhs hlo, Quintic_mul_m31_eq_of_lt self.hi rhs hhi]

theorem Decic_mul_m31_eq_of_rhs_lt
    (self : AspisV2.aspis_core.field.decic.Decic) (rhs : AspisV2.aspis_core.field.M31)
    (hrhs : rhs.val ≤ 1073741823) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 self rhs =
      AspisV2.aspis_core.field.decic.Decic.mul_m31 self rhs := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31
    AspisV2.aspis_core.field.decic.Decic.mul_m31
  rw [Quintic_mul_m31_eq_of_rhs_lt self.lo rhs hrhs, Quintic_mul_m31_eq_of_rhs_lt self.hi rhs hrhs]

/-- Unconditional bare function equality for `pack_base4`. -/
theorem eq_pin9_pack_base4 :
    AspisV2Pin8.aspis_core.field.quintic.pack_base4 =
      AspisV2.aspis_core.field.quintic.pack_base4 := by
  funext x
  unfold AspisV2Pin8.aspis_core.field.quintic.pack_base4
    AspisV2.aspis_core.field.quintic.pack_base4
  cases hx0 : Slice.index_usize x 0#usize with
  | vis _ _ => exact bind_vis_eq _ _ _ _
  | div => exact bind_div_eq _ _
  | ret x0 =>
    simp only [Aeneas.Std.bind_ok]
    cases hx1 : Slice.index_usize x 1#usize with
    | vis _ _ => exact bind_vis_eq _ _ _ _
    | div => exact bind_div_eq _ _
    | ret x1 =>
      simp only [Aeneas.Std.bind_ok]
      cases hx2 : Slice.index_usize x 2#usize with
      | vis _ _ => exact bind_vis_eq _ _ _ _
      | div => exact bind_div_eq _ _
      | ret x2 =>
        simp only [Aeneas.Std.bind_ok]
        cases hx3 : Slice.index_usize x 3#usize with
        | vis _ _ => exact bind_vis_eq _ _ _ _
        | div => exact bind_div_eq _ _
        | ret x3 =>
          simp only [Aeneas.Std.bind_ok]
          obtain ⟨a00, ha00, _⟩ := arr5_idx_ok x0 0#usize (by decide)
          obtain ⟨a01, ha01, _⟩ := arr5_idx_ok x0 1#usize (by decide)
          obtain ⟨a02, ha02, _⟩ := arr5_idx_ok x0 2#usize (by decide)
          obtain ⟨a03, ha03, _⟩ := arr5_idx_ok x0 3#usize (by decide)
          obtain ⟨a04, ha04, _⟩ := arr5_idx_ok x0 4#usize (by decide)
          obtain ⟨a10, ha10, _⟩ := arr5_idx_ok x1 0#usize (by decide)
          obtain ⟨a11, ha11, _⟩ := arr5_idx_ok x1 1#usize (by decide)
          obtain ⟨a12, ha12, _⟩ := arr5_idx_ok x1 2#usize (by decide)
          obtain ⟨a13, ha13, _⟩ := arr5_idx_ok x1 3#usize (by decide)
          obtain ⟨a14, ha14, _⟩ := arr5_idx_ok x1 4#usize (by decide)
          obtain ⟨a20, ha20, _⟩ := arr5_idx_ok x2 0#usize (by decide)
          obtain ⟨a21, ha21, _⟩ := arr5_idx_ok x2 1#usize (by decide)
          obtain ⟨a22, ha22, _⟩ := arr5_idx_ok x2 2#usize (by decide)
          obtain ⟨a23, ha23, _⟩ := arr5_idx_ok x2 3#usize (by decide)
          obtain ⟨a24, ha24, _⟩ := arr5_idx_ok x2 4#usize (by decide)
          obtain ⟨a30, ha30, _⟩ := arr5_idx_ok x3 0#usize (by decide)
          obtain ⟨a31, ha31, _⟩ := arr5_idx_ok x3 1#usize (by decide)
          obtain ⟨a32, ha32, _⟩ := arr5_idx_ok x3 2#usize (by decide)
          obtain ⟨a33, ha33, _⟩ := arr5_idx_ok x3 3#usize (by decide)
          obtain ⟨a34, ha34, _⟩ := arr5_idx_ok x3 4#usize (by decide)
          simp only [ha00, ha01, ha02, ha03, ha04, ha10, ha11, ha12, ha13, ha14,
            ha20, ha21, ha22, ha23, ha24, ha30, ha31, ha32, ha33, ha34,
            Aeneas.Std.lift, Aeneas.Std.bind_ok]
          have c00 := cast_u32_u64_le a00; have c01 := cast_u32_u64_le a01
          have c02 := cast_u32_u64_le a02; have c03 := cast_u32_u64_le a03; have c04 := cast_u32_u64_le a04
          have c10 := cast_u32_u64_le a10; have c11 := cast_u32_u64_le a11
          have c12 := cast_u32_u64_le a12; have c13 := cast_u32_u64_le a13; have c14 := cast_u32_u64_le a14
          have c20 := cast_u32_u64_le a20; have c21 := cast_u32_u64_le a21
          have c22 := cast_u32_u64_le a22; have c23 := cast_u32_u64_le a23; have c24 := cast_u32_u64_le a24
          have c30 := cast_u32_u64_le a30; have c31 := cast_u32_u64_le a31
          have c32 := cast_u32_u64_le a32; have c33 := cast_u32_u64_le a33; have c34 := cast_u32_u64_le a34
          set t0 := Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a14) (UScalar.cast .U64 a23)) (UScalar.cast .U64 a32)
          set t1 := Std.U64.wrapping_add (UScalar.cast .U64 a24) (UScalar.cast .U64 a33)
          have ht0 : t0.val ≤ 3 * 4294967295 := by
            dsimp only [t0]; rw [u64_add_val_of_lt, u64_add_val_of_lt] <;> try omega
            rw [u64_add_val_of_lt] <;> omega
          have ht1 : t1.val ≤ 2 * 4294967295 := by dsimp only [t1]; rw [u64_add_val_of_lt] <;> omega
          rw [red1_eq_of_lt _ (by
                have hm : (Std.U64.wrapping_mul 6#u64 t0).val ≤ 18 * 4294967295 := by
                  rw [u64_mul_val_of_lt]; change 6 * t0.val ≤ _; omega; change 6 * t0.val < _; omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a01) (UScalar.cast .U64 a10)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a01) (UScalar.cast .U64 a10)) t0).val ≤ 5 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h3 : (Std.U64.wrapping_mul 6#u64 t1).val ≤ 12 * 4294967295 := by rw [u64_mul_val_of_lt]; change 6 * t1.val ≤ _; omega; change 6 * t1.val < _; omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a02) (UScalar.cast .U64 a11)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a02) (UScalar.cast .U64 a11)) (UScalar.cast .U64 a20)).val ≤ 3 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h3 : (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a02) (UScalar.cast .U64 a11)) (UScalar.cast .U64 a20)) t1).val ≤ 5 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h4 : (Std.U64.wrapping_mul 6#u64 (UScalar.cast .U64 a34)).val ≤ 6 * 4294967295 := by rw [u64_mul_val_of_lt]; change 6 * _ ≤ _; omega; change 6 * _ < _; omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a03) (UScalar.cast .U64 a12)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a03) (UScalar.cast .U64 a12)) (UScalar.cast .U64 a21)).val ≤ 3 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h3 : (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a03) (UScalar.cast .U64 a12)) (UScalar.cast .U64 a21)) (UScalar.cast .U64 a30)).val ≤ 4 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                rw [u64_add_val_of_lt] <;> omega),
              red1_eq_of_lt _ (by
                have h1 : (Std.U64.wrapping_add (UScalar.cast .U64 a04) (UScalar.cast .U64 a13)).val ≤ 2 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                have h2 : (Std.U64.wrapping_add (Std.U64.wrapping_add (UScalar.cast .U64 a04) (UScalar.cast .U64 a13)) (UScalar.cast .U64 a22)).val ≤ 3 * 4294967295 := by rw [u64_add_val_of_lt] <;> omega
                rw [u64_add_val_of_lt] <;> omega)]

/-- Component A: unconditional bare function equality for `frob_apply`, plus canonical output. -/
theorem eq_pin9_frob_apply :
    AspisV2Pin8.aspis_core.field.quintic.frob_apply =
      AspisV2.aspis_core.field.quintic.frob_apply := by
  funext a mat
  unfold AspisV2Pin8.aspis_core.field.quintic.frob_apply
    AspisV2.aspis_core.field.quintic.frob_apply
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok a 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok a 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok a 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok a 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok a 4#usize (by decide)
  have m_ok : ∀ (k : Usize), k.val < 4 → ∃ row, Array.index_usize mat k = Result.ok row := by
    intro k hk; have hlt : k.val < mat.val.length := by rw [mat.property]; exact hk
    exact ⟨mat.val[k.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt]⟩
  obtain ⟨m0, hm0⟩ := m_ok 0#usize (by decide); obtain ⟨m1, hm1⟩ := m_ok 1#usize (by decide)
  obtain ⟨m2, hm2⟩ := m_ok 2#usize (by decide); obtain ⟨m3, hm3⟩ := m_ok 3#usize (by decide)
  obtain ⟨m00, hm00, _⟩ := arr5_idx_ok m0 0#usize (by decide); obtain ⟨m01, hm01, _⟩ := arr5_idx_ok m0 1#usize (by decide)
  obtain ⟨m02, hm02, _⟩ := arr5_idx_ok m0 2#usize (by decide); obtain ⟨m03, hm03, _⟩ := arr5_idx_ok m0 3#usize (by decide)
  obtain ⟨m04, hm04, _⟩ := arr5_idx_ok m0 4#usize (by decide)
  obtain ⟨m10, hm10, _⟩ := arr5_idx_ok m1 0#usize (by decide); obtain ⟨m11, hm11, _⟩ := arr5_idx_ok m1 1#usize (by decide)
  obtain ⟨m12, hm12, _⟩ := arr5_idx_ok m1 2#usize (by decide); obtain ⟨m13, hm13, _⟩ := arr5_idx_ok m1 3#usize (by decide)
  obtain ⟨m14, hm14, _⟩ := arr5_idx_ok m1 4#usize (by decide)
  obtain ⟨m20, hm20, _⟩ := arr5_idx_ok m2 0#usize (by decide); obtain ⟨m21, hm21, _⟩ := arr5_idx_ok m2 1#usize (by decide)
  obtain ⟨m22, hm22, _⟩ := arr5_idx_ok m2 2#usize (by decide); obtain ⟨m23, hm23, _⟩ := arr5_idx_ok m2 3#usize (by decide)
  obtain ⟨m24, hm24, _⟩ := arr5_idx_ok m2 4#usize (by decide)
  obtain ⟨m30, hm30, _⟩ := arr5_idx_ok m3 0#usize (by decide); obtain ⟨m31, hm31, _⟩ := arr5_idx_ok m3 1#usize (by decide)
  obtain ⟨m32, hm32, _⟩ := arr5_idx_ok m3 2#usize (by decide); obtain ⟨m33, hm33, _⟩ := arr5_idx_ok m3 3#usize (by decide)
  obtain ⟨m34, hm34, _⟩ := arr5_idx_ok m3 4#usize (by decide)
  have c0 := cast_u32_u64_le a0
  simp only [ha0, ha1, ha2, ha3, ha4, hm0, hm1, hm2, hm3,
    hm00, hm01, hm02, hm03, hm04, hm10, hm11, hm12, hm13, hm14,
    hm20, hm21, hm22, hm23, hm24, hm30, hm31, hm32, hm33, hm34,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨s0n, s0o, hs0n, hs0o, _, s0n_lt, s0o_le, _, s0_mod⟩ := fold_m31_foldpin_le_old _
  rw [hs0n, hs0o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s1n, s1o, hs1n, hs1o, _, s1n_lt, s1o_le, _, s1_mod⟩ := fold_m31_foldpin_le_old _
  rw [hs1n, hs1o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s2n, s2o, hs2n, hs2o, _, s2n_lt, s2o_le, _, s2_mod⟩ := fold_m31_foldpin_le_old _
  rw [hs2n, hs2o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s3n, s3o, hs3n, hs3o, _, s3n_lt, s3o_le, _, s3_mod⟩ := fold_m31_foldpin_le_old _
  rw [hs3n, hs3o]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨s4n, s4o, hs4n, hs4o, _, s4n_lt, s4o_le, _, s4_mod⟩ := fold_m31_foldpin_le_old _
  rw [hs4n, hs4o]; simp only [Aeneas.Std.bind_ok]
  have ha0n : (Std.U64.wrapping_add (UScalar.cast .U64 a0) s0n).val = (UScalar.cast .U64 a0).val + s0n.val :=
    u64_add_val_of_lt _ s0n (by clear s0_mod s1_mod s2_mod s3_mod s4_mod; omega)
  have ha0o : (Std.U64.wrapping_add (UScalar.cast .U64 a0) s0o).val = (UScalar.cast .U64 a0).val + s0o.val :=
    u64_add_val_of_lt _ s0o (by clear s0_mod s1_mod s2_mod s3_mod s4_mod; omega)
  have hb0 : (Std.U64.wrapping_add (UScalar.cast .U64 a0) s0o).val < 2147483647 * 2147483648 := by
    clear s0_mod s1_mod s2_mod s3_mod s4_mod; rw [ha0o]; omega
  have hb1 : s1o.val < 2147483647 * 2147483648 := by clear s0_mod s1_mod s2_mod s3_mod s4_mod; omega
  have hb2 : s2o.val < 2147483647 * 2147483648 := by clear s0_mod s1_mod s2_mod s3_mod s4_mod; omega
  have hb3 : s3o.val < 2147483647 * 2147483648 := by clear s0_mod s1_mod s2_mod s3_mod s4_mod; omega
  have hb4 : s4o.val < 2147483647 * 2147483648 := by clear s0_mod s1_mod s2_mod s3_mod s4_mod; omega
  rw [red1_eq_of_mod_lt (Std.U64.wrapping_add (UScalar.cast .U64 a0) s0n) (Std.U64.wrapping_add (UScalar.cast .U64 a0) s0o)
        hb0 (by rw [ha0n, ha0o]; exact add_mod_congr rfl s0_mod),
      red1_eq_of_mod_lt s1n s1o hb1 s1_mod,
      red1_eq_of_mod_lt s2n s2o hb2 s2_mod,
      red1_eq_of_mod_lt s3n s3o hb3 s3_mod,
      red1_eq_of_mod_lt s4n s4o hb4 s4_mod]

theorem frob_apply_canon (a : AspisV2.aspis_core.field.quintic.Quintic)
    (mat : Array (Array Std.U64 5#usize) 4#usize) :
    ∃ q, AspisV2.aspis_core.field.quintic.frob_apply a mat = Result.ok q ∧ CanonF q := by
  rw [← eq_pin9_frob_apply]
  unfold AspisV2Pin8.aspis_core.field.quintic.frob_apply
  obtain ⟨a0, ha0, _⟩ := arr5_idx_ok a 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr5_idx_ok a 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr5_idx_ok a 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr5_idx_ok a 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr5_idx_ok a 4#usize (by decide)
  have m_ok : ∀ (k : Usize), k.val < 4 → ∃ row, Array.index_usize mat k = Result.ok row := by
    intro k hk; have hlt : k.val < mat.val.length := by rw [mat.property]; exact hk
    exact ⟨mat.val[k.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt]⟩
  obtain ⟨m0, hm0⟩ := m_ok 0#usize (by decide); obtain ⟨m1, hm1⟩ := m_ok 1#usize (by decide)
  obtain ⟨m2, hm2⟩ := m_ok 2#usize (by decide); obtain ⟨m3, hm3⟩ := m_ok 3#usize (by decide)
  obtain ⟨m00, hm00, _⟩ := arr5_idx_ok m0 0#usize (by decide); obtain ⟨m01, hm01, _⟩ := arr5_idx_ok m0 1#usize (by decide)
  obtain ⟨m02, hm02, _⟩ := arr5_idx_ok m0 2#usize (by decide); obtain ⟨m03, hm03, _⟩ := arr5_idx_ok m0 3#usize (by decide)
  obtain ⟨m04, hm04, _⟩ := arr5_idx_ok m0 4#usize (by decide)
  obtain ⟨m10, hm10, _⟩ := arr5_idx_ok m1 0#usize (by decide); obtain ⟨m11, hm11, _⟩ := arr5_idx_ok m1 1#usize (by decide)
  obtain ⟨m12, hm12, _⟩ := arr5_idx_ok m1 2#usize (by decide); obtain ⟨m13, hm13, _⟩ := arr5_idx_ok m1 3#usize (by decide)
  obtain ⟨m14, hm14, _⟩ := arr5_idx_ok m1 4#usize (by decide)
  obtain ⟨m20, hm20, _⟩ := arr5_idx_ok m2 0#usize (by decide); obtain ⟨m21, hm21, _⟩ := arr5_idx_ok m2 1#usize (by decide)
  obtain ⟨m22, hm22, _⟩ := arr5_idx_ok m2 2#usize (by decide); obtain ⟨m23, hm23, _⟩ := arr5_idx_ok m2 3#usize (by decide)
  obtain ⟨m24, hm24, _⟩ := arr5_idx_ok m2 4#usize (by decide)
  obtain ⟨m30, hm30, _⟩ := arr5_idx_ok m3 0#usize (by decide); obtain ⟨m31, hm31, _⟩ := arr5_idx_ok m3 1#usize (by decide)
  obtain ⟨m32, hm32, _⟩ := arr5_idx_ok m3 2#usize (by decide); obtain ⟨m33, hm33, _⟩ := arr5_idx_ok m3 3#usize (by decide)
  obtain ⟨m34, hm34, _⟩ := arr5_idx_ok m3 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, hm0, hm1, hm2, hm3,
    hm00, hm01, hm02, hm03, hm04, hm10, hm11, hm12, hm13, hm14,
    hm20, hm21, hm22, hm23, hm24, hm30, hm31, hm32, hm33, hm34,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨_, hs0, _, _⟩ := fold_m31_foldpin_ok _; rw [hs0]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨_, hs1, _, _⟩ := fold_m31_foldpin_ok _; rw [hs1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨_, hs2, _, _⟩ := fold_m31_foldpin_ok _; rw [hs2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨_, hs3, _, _⟩ := fold_m31_foldpin_ok _; rw [hs3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨_, hs4, _, _⟩ := fold_m31_foldpin_ok _; rw [hs4]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r0, hr0, _, cr0⟩ := red1_pin9_ok _; rw [hr0]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r1, hr1, _, cr1⟩ := red1_pin9_ok _; rw [hr1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r2, hr2, _, cr2⟩ := red1_pin9_ok _; rw [hr2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r3, hr3, _, cr3⟩ := red1_pin9_ok _; rw [hr3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r4, hr4, _, cr4⟩ := red1_pin9_ok _; rw [hr4]; simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [r0, r1, r2, r3, r4], rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cr0 | 1, _ => exact cr1 | 2, _ => exact cr2 | 3, _ => exact cr3 | 4, _ => exact cr4

theorem m31_mul_fast_eq_and_canon (a b : AspisV2.aspis_core.field.M31)
    (ha : a.val < 2147483647) (hb : b.val < 2147483647) :
    ∃ z : AspisV2.aspis_core.field.M31,
      AspisV2Pin8.aspis_core.field.quintic.m31_mul_fast a b = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.m31_mul_fast a b = Result.ok z ∧
      z.val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_mul_fast
    AspisV2.aspis_core.field.quintic.m31_mul_fast
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hm : (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val < 2147483647 * 2147483648 := by
    rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (by decide)
    · rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (by decide)
  obtain ⟨z, hz, _, hzc⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  refine ⟨z, by simp only [hz, Aeneas.Std.bind_ok], by simp only [← red1_eq_of_lt _ hm, hz, Aeneas.Std.bind_ok], hzc⟩

theorem m31_sqn_eq_and_canon (a : AspisV2.aspis_core.field.M31) (n : Usize)
    (ha : a.val < 2147483647) :
    ∃ z : AspisV2.aspis_core.field.M31,
      AspisV2Pin8.aspis_core.field.quintic.m31_sqn a n = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.m31_sqn a n = Result.ok z ∧
      z.val < 2147483647 := by
  have hloop : ∀ (k : ℕ) (x : AspisV2.aspis_core.field.M31) (i : Usize),
      n.val - i.val = k → x.val < 2147483647 →
      ∃ z, AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop x n i = Result.ok z ∧
        AspisV2.aspis_core.field.quintic.m31_sqn_loop x n i = Result.ok z ∧
        z.val < 2147483647 := by
    intro k
    induction k with
    | zero =>
      intro x i hni hx
      have hge : ¬ i < n := Nat.not_lt.mpr (by omega)
      refine ⟨x, ?_, ?_, hx⟩
      · unfold AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
      · unfold AspisV2.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [AspisV2.aspis_core.field.quintic.m31_sqn_loop.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ k ih =>
      intro x i hni hx
      have hlt : i < n := by change i.val < n.val; omega
      obtain ⟨y, hy9, hy7, hyc⟩ := m31_mul_fast_eq_and_canon x x hx hx
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) n.hBounds)
      obtain ⟨z, hz9, hz7, hzc⟩ := ih y (Usize.wrapping_add i 1#usize) (by omega) hyc
      refine ⟨z, ?_, ?_, hzc⟩
      · have hstep : AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop.body n x i =
            Result.ok (ControlFlow.cont (y, Usize.wrapping_add i 1#usize)) := by
          unfold AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop.body
          simp only [hlt, ↓reduceIte, hy9, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        unfold AspisV2Pin8.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [hstep, Aeneas.Std.bind_ok]; exact hz9
      · have hstep : AspisV2.aspis_core.field.quintic.m31_sqn_loop.body n x i =
            Result.ok (ControlFlow.cont (y, Usize.wrapping_add i 1#usize)) := by
          unfold AspisV2.aspis_core.field.quintic.m31_sqn_loop.body
          simp only [hlt, ↓reduceIte, hy7, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        unfold AspisV2.aspis_core.field.quintic.m31_sqn_loop; rw [loop]
        simp only [hstep, Aeneas.Std.bind_ok]; exact hz7
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_sqn AspisV2.aspis_core.field.quintic.m31_sqn
  exact hloop n.val a 0#usize (by simp) ha

theorem m31_inv_eq_and_canon (x : AspisV2.aspis_core.field.M31) (hx : x.val < 2147483647) :
    ∃ z : AspisV2.aspis_core.field.M31,
      AspisV2Pin8.aspis_core.field.quintic.m31_inv x = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.m31_inv x = Result.ok z ∧
      z.val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_inv AspisV2.aspis_core.field.quintic.m31_inv
  obtain ⟨a1, ha19, ha17, ca1⟩ := m31_mul_fast_eq_and_canon x x hx hx
  obtain ⟨x2, hx29, hx27, cx2⟩ := m31_mul_fast_eq_and_canon a1 x ca1 hx
  obtain ⟨a2, ha29, ha27, ca2⟩ := m31_mul_fast_eq_and_canon x2 x2 cx2 cx2
  obtain ⟨x3, hx39, hx37, cx3⟩ := m31_mul_fast_eq_and_canon a2 x ca2 hx
  obtain ⟨s3, hs39, hs37, cs3⟩ := m31_sqn_eq_and_canon x3 3#usize cx3
  obtain ⟨x6, hx69, hx67, cx6⟩ := m31_mul_fast_eq_and_canon s3 x3 cs3 cx3
  obtain ⟨s6, hs69, hs67, cs6⟩ := m31_sqn_eq_and_canon x6 6#usize cx6
  obtain ⟨x12, hx129, hx127, cx12⟩ := m31_mul_fast_eq_and_canon s6 x6 cs6 cx6
  obtain ⟨s12, hs129, hs127, cs12⟩ := m31_sqn_eq_and_canon x12 3#usize cx12
  obtain ⟨x15, hx159, hx157, cx15⟩ := m31_mul_fast_eq_and_canon s12 x3 cs12 cx3
  obtain ⟨s15, hs159, hs157, cs15⟩ := m31_sqn_eq_and_canon x15 14#usize cx15
  obtain ⟨s12_2, hs12_29, hs12_27, cs12_2⟩ := m31_sqn_eq_and_canon x12 2#usize cx12
  obtain ⟨x14, hx149, hx147, cx14⟩ := m31_mul_fast_eq_and_canon s12_2 x2 cs12_2 cx2
  obtain ⟨x29, hx299, hx297, cx29⟩ := m31_mul_fast_eq_and_canon s15 x14 cs15 cx14
  obtain ⟨s29, hs299, hs297, cs29⟩ := m31_sqn_eq_and_canon x29 2#usize cx29
  obtain ⟨res, hr9, hr7, cres⟩ := m31_mul_fast_eq_and_canon s29 x cs29 hx
  refine ⟨res, ?_, ?_, cres⟩
  · simp only [ha19, hx29, ha29, hx39, hs39, hx69, hs69, hx129, hs129, hx159,
      hs159, hs12_29, hx149, hx299, hs299, hr9, Aeneas.Std.bind_ok]
  · simp only [ha17, hx27, ha27, hx37, hs37, hx67, hs67, hx127, hs127, hx157,
      hs157, hs12_27, hx147, hx297, hs297, hr7, Aeneas.Std.bind_ok]

/-- Unconditional bare function equality for `inv_f`. -/
theorem eq_pin9_inv_f :
    AspisV2Pin8.aspis_core.field.quintic.inv_f =
      AspisV2.aspis_core.field.quintic.inv_f := by
  funext x
  unfold AspisV2Pin8.aspis_core.field.quintic.inv_f AspisV2.aspis_core.field.quintic.inv_f
  have hzero : AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO = AspisV2.aspis_core.field.quintic.Quintic.ZERO := by
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO AspisV2.aspis_core.field.quintic.Quintic.ZERO; rfl
  have heq : AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq =
      AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq := by
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq
      AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq; rfl
  have hf1 : AspisV2Pin8.aspis_core.field.quintic.FROB1 = AspisV2.aspis_core.field.quintic.FROB1 := by
    unfold AspisV2Pin8.aspis_core.field.quintic.FROB1 AspisV2.aspis_core.field.quintic.FROB1; rfl
  have hf2 : AspisV2Pin8.aspis_core.field.quintic.FROB2 = AspisV2.aspis_core.field.quintic.FROB2 := by
    unfold AspisV2Pin8.aspis_core.field.quintic.FROB2 AspisV2.aspis_core.field.quintic.FROB2; rfl
  rw [hzero, heq, hf1, hf2, eq_pin9_frob_apply]
  cases hc : AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq x
      AspisV2.aspis_core.field.quintic.Quintic.ZERO with
  | vis _ _ => exact bind_vis_eq _ _ _ _
  | div => exact bind_div_eq _ _
  | ret b =>
    simp only [Aeneas.Std.bind_ok]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨t1, ht1, ct1⟩ := frob_apply_canon x AspisV2.aspis_core.field.quintic.FROB1
      obtain ⟨t2, ht2, ct2⟩ := frob_apply_canon x AspisV2.aspis_core.field.quintic.FROB2
      rw [ht1, ht2]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨a, ha9, ha5, ca⟩ := Quintic_mul_eq_of_le_p t1 t2 ct1.lePF ct2.lePF
      rw [ha9, ha5]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨b, hb, cb⟩ := frob_apply_canon a AspisV2.aspis_core.field.quintic.FROB2
      rw [hb]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨adj, hadj9, hadj5, cadj⟩ := Quintic_mul_eq_of_le_p a b ca.lePF cb.lePF
      rw [hadj9, hadj5]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨x0, hx0, _⟩ := arr5_idx_ok x 0#usize (by decide)
      obtain ⟨x1, hx1, _⟩ := arr5_idx_ok x 1#usize (by decide)
      obtain ⟨x2, hx2, _⟩ := arr5_idx_ok x 2#usize (by decide)
      obtain ⟨x3, hx3, _⟩ := arr5_idx_ok x 3#usize (by decide)
      obtain ⟨x4, hx4, _⟩ := arr5_idx_ok x 4#usize (by decide)
      obtain ⟨d0, hd0, _⟩ := arr5_idx_ok adj 0#usize (by decide)
      obtain ⟨d1, hd1, _⟩ := arr5_idx_ok adj 1#usize (by decide)
      obtain ⟨d2, hd2, _⟩ := arr5_idx_ok adj 2#usize (by decide)
      obtain ⟨d3, hd3, _⟩ := arr5_idx_ok adj 3#usize (by decide)
      obtain ⟨d4, hd4, _⟩ := arr5_idx_ok adj 4#usize (by decide)
      simp only [hx0, hx1, hx2, hx3, hx4, hd0, hd1, hd2, hd3, hd4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      obtain ⟨fc0n, fc0o, hfc0n, hfc0o, _, fc0n_lt, fc0o_le, _, fc0_mod⟩ := fold_m31_foldpin_le_old _
      rw [hfc0n, hfc0o]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨fc5n, fc5o, hfc5n, hfc5o, _, fc5n_lt, fc5o_le, _, fc5_mod⟩ := fold_m31_foldpin_le_old _
      rw [hfc5n, hfc5o]; simp only [Aeneas.Std.bind_ok]
      have h6 : ∀ u : Std.U64, u.val ≤ 10737418238 → (Std.U64.wrapping_mul 6#u64 u).val = 6 * u.val := by
        clear fc0_mod fc5_mod; intro u hu; rw [u64_mul_val_of_lt]; rfl; change 6 * u.val < _; omega
      have hnn : (Std.U64.wrapping_add fc0n (Std.U64.wrapping_mul 6#u64 fc5n)).val = fc0n.val + 6 * fc5n.val := by
        clear fc0_mod fc5_mod; rw [u64_add_val_of_lt, h6 fc5n (by omega)]; rw [h6 fc5n (by omega)]; omega
      have hno : (Std.U64.wrapping_add fc0o (Std.U64.wrapping_mul 6#u64 fc5o)).val = fc0o.val + 6 * fc5o.val := by
        clear fc0_mod fc5_mod; rw [u64_add_val_of_lt, h6 fc5o fc5o_le]; rw [h6 fc5o fc5o_le]; omega
      have hno_lt : (Std.U64.wrapping_add fc0o (Std.U64.wrapping_mul 6#u64 fc5o)).val < 2147483647 * 2147483648 := by
        clear fc0_mod fc5_mod; omega
      obtain ⟨norm, hnorm9, _, cnorm⟩ := red1_pin9_ok (Std.U64.wrapping_add fc0n (Std.U64.wrapping_mul 6#u64 fc5n))
      have hnorm5 : AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_add fc0o (Std.U64.wrapping_mul 6#u64 fc5o)) = Result.ok norm := by
        rw [← red1_eq_of_mod_lt _ _ hno_lt (by rw [hnn, hno]; exact add_mod_congr fc0_mod (mul_mod_congr rfl fc5_mod))]
        exact hnorm9
      rw [hnorm9, hnorm5]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨ninv, hninv9, hninv7, cninv⟩ := m31_inv_eq_and_canon norm cnorm
      rw [hninv9, hninv7]; simp only [Aeneas.Std.bind_ok]
      rw [Quintic_mul_m31_eq_of_lt adj ninv (fun i hi => by
        have h1 := cadj i hi
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt cninv)) (by decide))]
    · simp only [↓reduceIte]

theorem Quintic_pow5_eq_of_canon (a : AspisV2.aspis_core.field.quintic.Quintic) (ha : CanonF a) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 a = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.Quintic.pow5 a = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5
    AspisV2.aspis_core.field.quintic.Quintic.pow5
  obtain ⟨s, hs9, hs5, cs⟩ := Quintic_square_eq_of_le_p a ha.lePF
  obtain ⟨q, hq9, hq5, cq⟩ := Quintic_square_eq_of_le_p s cs.lePF
  obtain ⟨r, hr9, hr5, cr⟩ := Quintic_mul_eq_of_le_p q a cq.lePF ha.lePF
  rw [hs9, hs5]; simp only [Aeneas.Std.bind_ok]
  rw [hq9, hq5]; simp only [Aeneas.Std.bind_ok]
  rw [hr9, hr5]
  exact ⟨r, rfl, rfl, cr⟩

/-- `AspisV2.Quintic.pow5` returns a canonical `Quintic` on canonical inputs. -/
theorem Quintic_pow5_canon (a : AspisV2.aspis_core.field.quintic.Quintic) (ha : CanonF a) :
    ∃ q, AspisV2.aspis_core.field.quintic.Quintic.pow5 a = Result.ok q ∧ CanonF q := by
  obtain ⟨q, _, h5, cq⟩ := Quintic_pow5_eq_of_canon a ha
  exact ⟨q, h5, cq⟩

/-! ### Component A: `DenseDotRel` and `ScalarDotRel` -/

/-- Coupling invariant between FOLDPIN and base `DenseDot` accumulators after `n` canonical pushes. -/
def DenseDotRel (n : ℕ) (d9 d5 : AspisV2.aspis_core.field.quintic.DenseDot) : Prop :=
  ∀ l < 5,
    (d9.sums.val[l]?.getD 0#u64).val ≤ n * 17179869168 ∧
    (d5.sums.val[l]?.getD 0#u64).val ≤ n * 85899345904 ∧
    (d9.sums.val[l]?.getD 0#u64).val % 2147483647 = (d5.sums.val[l]?.getD 0#u64).val % 2147483647

theorem DenseDot_new_rel :
    ∃ d, AspisV2Pin8.aspis_core.field.quintic.DenseDot.new = Result.ok d ∧
      AspisV2.aspis_core.field.quintic.DenseDot.new = Result.ok d ∧
      DenseDotRel 0 d d := by
  refine ⟨{ sums := Array.repeat 5#usize 0#u64 }, rfl, rfl, fun l hl => ?_⟩
  have hget : (Array.repeat 5#usize 0#u64).val[l]? = some 0#u64 := by
    match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [hget]; simp

theorem DenseDot_push_rel {n : ℕ} (hn : n < 1000000)
    {d9 d5 : AspisV2.aspis_core.field.quintic.DenseDot} (hrel : DenseDotRel n d9 d5)
    {x y : AspisV2.aspis_core.field.quintic.Quintic} (hx : CanonF x) (hy : CanonF y) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d9 x y = Result.ok d9' ∧
      AspisV2.aspis_core.field.quintic.DenseDot.push d5 x y = Result.ok d5' ∧
      DenseDotRel (n + 1) d9' d5' := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.push
    AspisV2.aspis_core.field.quintic.DenseDot.push
  obtain ⟨r0, r1, r2, r3, r4, o0, o1, o2, o3, o4, hr9, hr5,
    br0, br1, br2, br3, br4, bo0, bo1, bo2, bo3, bo4, m0, m1, m2, m3, m4⟩ :=
    mul_raw_rel_of_le_p x y hx.lePF hy.lePF
  rw [hr9, hr5]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨ir0, ir1, ir2, ir3, ir4⟩ := arr5_mk_idx r0 r1 r2 r3 r4
  obtain ⟨io0, io1, io2, io3, io4⟩ := arr5_mk_idx o0 o1 o2 o3 o4
  have hupd : ∀ (a : Array Std.U64 5#usize) (i : Usize) (v : Std.U64), i.val < 5 →
      ∃ a', Array.update a i v = Result.ok a' ∧ a'.val[i.val]? = some v ∧
        ∀ j, j ≠ i.val → a'.val[j]? = a.val[j]? := by
    intro a i v hi
    have hlt : i.val < a.val.length := by rw [a.property]; exact hi
    refine ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]),
      by simp [Array.update, List.getElem?_eq_getElem hlt],
      by simp [List.getElem?_set_self hlt],
      fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩
  obtain ⟨s90, hs90, gs90⟩ := arr5_idx_ok d9.sums 0#usize (by decide)
  obtain ⟨a91, ha91, ga91s, ga91n⟩ := hupd d9.sums 0#usize (Std.U64.wrapping_add s90 r0) (by decide)
  obtain ⟨s91, hs91, gs91⟩ := arr5_idx_ok a91 1#usize (by decide)
  obtain ⟨a92, ha92, ga92s, ga92n⟩ := hupd a91 1#usize (Std.U64.wrapping_add s91 r1) (by decide)
  obtain ⟨s92, hs92, gs92⟩ := arr5_idx_ok a92 2#usize (by decide)
  obtain ⟨a93, ha93, ga93s, ga93n⟩ := hupd a92 2#usize (Std.U64.wrapping_add s92 r2) (by decide)
  obtain ⟨s93, hs93, gs93⟩ := arr5_idx_ok a93 3#usize (by decide)
  obtain ⟨a94, ha94, ga94s, ga94n⟩ := hupd a93 3#usize (Std.U64.wrapping_add s93 r3) (by decide)
  obtain ⟨s94, hs94, gs94⟩ := arr5_idx_ok a94 4#usize (by decide)
  obtain ⟨a95, ha95, ga95s, ga95n⟩ := hupd a94 4#usize (Std.U64.wrapping_add s94 r4) (by decide)
  obtain ⟨s50, hs50, gs50⟩ := arr5_idx_ok d5.sums 0#usize (by decide)
  obtain ⟨a51, ha51, ga51s, ga51n⟩ := hupd d5.sums 0#usize (Std.U64.wrapping_add s50 o0) (by decide)
  obtain ⟨s51, hs51, gs51⟩ := arr5_idx_ok a51 1#usize (by decide)
  obtain ⟨a52, ha52, ga52s, ga52n⟩ := hupd a51 1#usize (Std.U64.wrapping_add s51 o1) (by decide)
  obtain ⟨s52, hs52, gs52⟩ := arr5_idx_ok a52 2#usize (by decide)
  obtain ⟨a53, ha53, ga53s, ga53n⟩ := hupd a52 2#usize (Std.U64.wrapping_add s52 o2) (by decide)
  obtain ⟨s53, hs53, gs53⟩ := arr5_idx_ok a53 3#usize (by decide)
  obtain ⟨a54, ha54, ga54s, ga54n⟩ := hupd a53 3#usize (Std.U64.wrapping_add s53 o3) (by decide)
  obtain ⟨s54, hs54, gs54⟩ := arr5_idx_ok a54 4#usize (by decide)
  obtain ⟨a55, ha55, ga55s, ga55n⟩ := hupd a54 4#usize (Std.U64.wrapping_add s54 o4) (by decide)
  simp only [ir0, ir1, ir2, ir3, ir4, io0, io1, io2, io3, io4,
    hs90, ha91, hs91, ha92, hs92, ha93, hs93, ha94, hs94, ha95,
    hs50, ha51, hs51, ha52, hs52, ha53, hs53, ha54, hs54, ha55,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  simp only [UScalar.ofNatCore_val_eq] at gs90 gs91 gs92 gs93 gs94 gs50 gs51 gs52 gs53 gs54 ga91s ga92s ga93s ga94s ga95s ga51s ga52s ga53s ga54s ga55s
  rw [ga91n 1 (by decide)] at gs91
  rw [ga92n 2 (by decide), ga91n 2 (by decide)] at gs92
  rw [ga93n 3 (by decide), ga92n 3 (by decide), ga91n 3 (by decide)] at gs93
  rw [ga94n 4 (by decide), ga93n 4 (by decide), ga92n 4 (by decide), ga91n 4 (by decide)] at gs94
  rw [ga51n 1 (by decide)] at gs51
  rw [ga52n 2 (by decide), ga51n 2 (by decide)] at gs52
  rw [ga53n 3 (by decide), ga52n 3 (by decide), ga51n 3 (by decide)] at gs53
  rw [ga54n 4 (by decide), ga53n 4 (by decide), ga52n 4 (by decide), ga51n 4 (by decide)] at gs54
  refine ⟨{ sums := a95 }, { sums := a55 }, rfl, rfl, fun l hl => ?_⟩
  have hstep : ∀ (u9 u5 v9 v5 : Std.U64),
      u9.val ≤ n * 17179869168 → u5.val ≤ n * 85899345904 →
      u9.val % 2147483647 = u5.val % 2147483647 →
      v9.val ≤ 17179869168 → v5.val ≤ 85899345904 →
      v9.val % 2147483647 = v5.val % 2147483647 →
      (Std.U64.wrapping_add u9 v9).val ≤ (n + 1) * 17179869168 ∧
      (Std.U64.wrapping_add u5 v5).val ≤ (n + 1) * 85899345904 ∧
      (Std.U64.wrapping_add u9 v9).val % 2147483647 = (Std.U64.wrapping_add u5 v5).val % 2147483647 := by
    clear m0 m1 m2 m3 m4
    intro u9 u5 v9 v5 bu9 bu5 mu bv9 bv5 mv
    have h1 : (Std.U64.wrapping_add u9 v9).val = u9.val + v9.val := u64_add_val_of_lt u9 v9 (by clear mu mv; omega)
    have h2 : (Std.U64.wrapping_add u5 v5).val = u5.val + v5.val := u64_add_val_of_lt u5 v5 (by clear mu mv; omega)
    rw [h1, h2]; exact ⟨by clear mu mv; omega, by clear mu mv; omega, add_mod_congr mu mv⟩
  match l, hl with
  | 0, _ =>
    have h0 := hrel 0 (by decide); rw [gs90, gs50] at h0
    simp only [ga95n 0 (by decide), ga94n 0 (by decide), ga93n 0 (by decide), ga92n 0 (by decide), ga91s,
      ga55n 0 (by decide), ga54n 0 (by decide), ga53n 0 (by decide), ga52n 0 (by decide), ga51s, Option.getD_some]
    exact hstep s90 s50 r0 o0 h0.1 h0.2.1 h0.2.2 br0 bo0 m0
  | 1, _ =>
    have h1 := hrel 1 (by decide); rw [gs91, gs51] at h1
    simp only [ga95n 1 (by decide), ga94n 1 (by decide), ga93n 1 (by decide), ga92s,
      ga55n 1 (by decide), ga54n 1 (by decide), ga53n 1 (by decide), ga52s, Option.getD_some]
    exact hstep s91 s51 r1 o1 h1.1 h1.2.1 h1.2.2 br1 bo1 m1
  | 2, _ =>
    have h2 := hrel 2 (by decide); rw [gs92, gs52] at h2
    simp only [ga95n 2 (by decide), ga94n 2 (by decide), ga93s,
      ga55n 2 (by decide), ga54n 2 (by decide), ga53s, Option.getD_some]
    exact hstep s92 s52 r2 o2 h2.1 h2.2.1 h2.2.2 br2 bo2 m2
  | 3, _ =>
    have h3 := hrel 3 (by decide); rw [gs93, gs53] at h3
    simp only [ga95n 3 (by decide), ga94s, ga55n 3 (by decide), ga54s, Option.getD_some]
    exact hstep s93 s53 r3 o3 h3.1 h3.2.1 h3.2.2 br3 bo3 m3
  | 4, _ =>
    have h4 := hrel 4 (by decide); rw [gs94, gs54] at h4
    simp only [ga95s, ga55s, Option.getD_some]
    exact hstep s94 s54 r4 o4 h4.1 h4.2.1 h4.2.2 br4 bo4 m4

theorem DenseDot_finish_eq {n : ℕ} {d9 d5 : AspisV2.aspis_core.field.quintic.DenseDot}
    (hrel : DenseDotRel n d9 d5) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish d9 = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.DenseDot.finish d5 = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish
    AspisV2.aspis_core.field.quintic.DenseDot.finish
  obtain ⟨s90, hs90, gs90⟩ := arr5_idx_ok d9.sums 0#usize (by decide)
  obtain ⟨s91, hs91, gs91⟩ := arr5_idx_ok d9.sums 1#usize (by decide)
  obtain ⟨s92, hs92, gs92⟩ := arr5_idx_ok d9.sums 2#usize (by decide)
  obtain ⟨s93, hs93, gs93⟩ := arr5_idx_ok d9.sums 3#usize (by decide)
  obtain ⟨s94, hs94, gs94⟩ := arr5_idx_ok d9.sums 4#usize (by decide)
  obtain ⟨s50, hs50, gs50⟩ := arr5_idx_ok d5.sums 0#usize (by decide)
  obtain ⟨s51, hs51, gs51⟩ := arr5_idx_ok d5.sums 1#usize (by decide)
  obtain ⟨s52, hs52, gs52⟩ := arr5_idx_ok d5.sums 2#usize (by decide)
  obtain ⟨s53, hs53, gs53⟩ := arr5_idx_ok d5.sums 3#usize (by decide)
  obtain ⟨s54, hs54, gs54⟩ := arr5_idx_ok d5.sums 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at gs90 gs91 gs92 gs93 gs94 gs50 gs51 gs52 gs53 gs54
  have m0 : s90.val % 2147483647 = s50.val % 2147483647 := by have := (hrel 0 (by decide)).2.2; rw [gs90, gs50] at this; exact this
  have m1 : s91.val % 2147483647 = s51.val % 2147483647 := by have := (hrel 1 (by decide)).2.2; rw [gs91, gs51] at this; exact this
  have m2 : s92.val % 2147483647 = s52.val % 2147483647 := by have := (hrel 2 (by decide)).2.2; rw [gs92, gs52] at this; exact this
  have m3 : s93.val % 2147483647 = s53.val % 2147483647 := by have := (hrel 3 (by decide)).2.2; rw [gs93, gs53] at this; exact this
  have m4 : s94.val % 2147483647 = s54.val % 2147483647 := by have := (hrel 4 (by decide)).2.2; rw [gs94, gs54] at this; exact this
  simp only [hs90, hs91, hs92, hs93, hs94, hs50, hs51, hs52, hs53, hs54, Aeneas.Std.bind_ok]
  obtain ⟨z0, hz0, _, cz0⟩ := red_u64_pin9_ok s90
  obtain ⟨z1, hz1, _, cz1⟩ := red_u64_pin9_ok s91
  obtain ⟨z2, hz2, _, cz2⟩ := red_u64_pin9_ok s92
  obtain ⟨z3, hz3, _, cz3⟩ := red_u64_pin9_ok s93
  obtain ⟨z4, hz4, _, cz4⟩ := red_u64_pin9_ok s94
  rw [← red_u64_eq_of_mod s90 s50 m0, ← red_u64_eq_of_mod s91 s51 m1,
      ← red_u64_eq_of_mod s92 s52 m2, ← red_u64_eq_of_mod s93 s53 m3,
      ← red_u64_eq_of_mod s94 s54 m4, hz0, hz1, hz2, hz3, hz4]
  simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], rfl, rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cz0 | 1, _ => exact cz1 | 2, _ => exact cz2 | 3, _ => exact cz3 | 4, _ => exact cz4

/-- Coupling invariant between FOLDPIN and base `ScalarDot` accumulators (4-product fold cadence). -/
def ScalarDotRel (d9 d5 : AspisV2.aspis_core.field.quintic.ScalarDot) : Prop :=
  d9.count = d5.count ∧
  ∀ l < 5,
    (d9.sums.val[l]?.getD 0#u64).val ≤ 2147483646 + (d9.count.val % 4) * 4611686009837453316 ∧
    (d5.sums.val[l]?.getD 0#u64).val ≤ 10737418238 + (d5.count.val % 4) * 4611686009837453316 ∧
    (d9.sums.val[l]?.getD 0#u64).val % 2147483647 = (d5.sums.val[l]?.getD 0#u64).val % 2147483647

theorem ScalarDot_new_rel :
    ∃ d, AspisV2Pin8.aspis_core.field.quintic.ScalarDot.new = Result.ok d ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.new = Result.ok d ∧
      ScalarDotRel d d := by
  refine ⟨{ sums := Array.repeat 5#usize 0#u64, count := 0#usize }, rfl, rfl, rfl, fun l hl => ?_⟩
  have hget : (Array.repeat 5#usize 0#u64).val[l]? = some 0#u64 := by
    match l, hl with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  rw [hget]; simp

theorem ScalarDot_push_rel
    {d9 d5 : AspisV2.aspis_core.field.quintic.ScalarDot} (hrel : ScalarDotRel d9 d5)
    (hcnt : d9.count.val + 1 < 4294967296)
    {x : AspisV2.aspis_core.field.quintic.Quintic} {y : AspisV2.aspis_core.field.M31}
    (hx : CanonF x) (hy : y.val < 2147483647) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push d9 x y = Result.ok d9' ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.push d5 x y = Result.ok d5' ∧
      ScalarDotRel d9' d5' := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push
    AspisV2.aspis_core.field.quintic.ScalarDot.push
  rcases hrel with ⟨hce, hrel⟩
  obtain ⟨x0, hx0, gx0⟩ := arr5_idx_ok x 0#usize (by decide)
  obtain ⟨x1, hx1, gx1⟩ := arr5_idx_ok x 1#usize (by decide)
  obtain ⟨x2, hx2, gx2⟩ := arr5_idx_ok x 2#usize (by decide)
  obtain ⟨x3, hx3, gx3⟩ := arr5_idx_ok x 3#usize (by decide)
  obtain ⟨x4, hx4, gx4⟩ := arr5_idx_ok x 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at gx0 gx1 gx2 gx3 gx4
  have hprod : ∀ a : Std.U32, a.val < 2147483647 →
      (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 y)).val ≤ 4611686009837453316 := by
    intro a ha
    have hle : a.val * y.val ≤ 2147483646 * 2147483646 := Nat.mul_le_mul (by omega) (by omega)
    rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    · exact hle
    · rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
  have bp0 := hprod x0 (by have := hx 0 (by decide); rw [gx0] at this; exact this)
  have bp1 := hprod x1 (by have := hx 1 (by decide); rw [gx1] at this; exact this)
  have bp2 := hprod x2 (by have := hx 2 (by decide); rw [gx2] at this; exact this)
  have bp3 := hprod x3 (by have := hx 3 (by decide); rw [gx3] at this; exact this)
  have bp4 := hprod x4 (by have := hx 4 (by decide); rw [gx4] at this; exact this)
  have hupd : ∀ (a : Array Std.U64 5#usize) (i : Usize) (v : Std.U64), i.val < 5 →
      ∃ a', Array.update a i v = Result.ok a' ∧ a'.val[i.val]? = some v ∧
        ∀ j, j ≠ i.val → a'.val[j]? = a.val[j]? := by
    intro a i v hi
    have hlt : i.val < a.val.length := by rw [a.property]; exact hi
    refine ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]),
      by simp [Array.update, List.getElem?_eq_getElem hlt],
      by simp [List.getElem?_set_self hlt],
      fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩
  obtain ⟨s90, hs90, gs90⟩ := arr5_idx_ok d9.sums 0#usize (by decide)
  obtain ⟨a91, ha91, ga91s, ga91n⟩ := hupd d9.sums 0#usize (Std.U64.wrapping_add s90 (Std.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y))) (by decide)
  obtain ⟨s91, hs91, gs91⟩ := arr5_idx_ok a91 1#usize (by decide)
  obtain ⟨a92, ha92, ga92s, ga92n⟩ := hupd a91 1#usize (Std.U64.wrapping_add s91 (Std.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y))) (by decide)
  obtain ⟨s92, hs92, gs92⟩ := arr5_idx_ok a92 2#usize (by decide)
  obtain ⟨a93, ha93, ga93s, ga93n⟩ := hupd a92 2#usize (Std.U64.wrapping_add s92 (Std.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y))) (by decide)
  obtain ⟨s93, hs93, gs93⟩ := arr5_idx_ok a93 3#usize (by decide)
  obtain ⟨a94, ha94, ga94s, ga94n⟩ := hupd a93 3#usize (Std.U64.wrapping_add s93 (Std.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y))) (by decide)
  have himut : ∀ (a : Array Std.U64 5#usize) (i : Usize) (hi : i.val < 5),
      ∃ x back, Array.index_mut_usize a i = Result.ok (x, back) ∧ a.val[i.val]? = some x ∧
        ∀ v, (back v).val[i.val]? = some v ∧ ∀ j, j ≠ i.val → (back v).val[j]? = a.val[j]? := by
    intro a i hi
    have hlt : i.val < a.val.length := by rw [a.property]; exact hi
    refine ⟨a.val[i.val], a.set i, by simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hlt],
      List.getElem?_eq_getElem hlt, fun v =>
      ⟨by simp [List.getElem?_set_self hlt], fun j hne => by simp [List.getElem?_set_ne (Ne.symm hne)]⟩⟩
  obtain ⟨s94, hs94, gs94⟩ := arr5_idx_ok a94 4#usize (by decide)
  obtain ⟨_, back9, hmut9, _, hback9⟩ := himut a94 4#usize (by decide)
  set a95 := back9 (Std.U64.wrapping_add s94 (Std.U64.wrapping_mul (UScalar.cast .U64 x4) (UScalar.cast .U64 y))) with ha95_def
  have ga95s : a95.val[4]? = some (Std.U64.wrapping_add s94 (Std.U64.wrapping_mul (UScalar.cast .U64 x4) (UScalar.cast .U64 y))) :=
    (hback9 _).1
  have ga95n : ∀ j, j ≠ 4 → a95.val[j]? = a94.val[j]? := (hback9 _).2
  obtain ⟨s50, hs50, gs50⟩ := arr5_idx_ok d5.sums 0#usize (by decide)
  obtain ⟨a51, ha51, ga51s, ga51n⟩ := hupd d5.sums 0#usize (Std.U64.wrapping_add s50 (Std.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y))) (by decide)
  obtain ⟨s51, hs51, gs51⟩ := arr5_idx_ok a51 1#usize (by decide)
  obtain ⟨a52, ha52, ga52s, ga52n⟩ := hupd a51 1#usize (Std.U64.wrapping_add s51 (Std.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y))) (by decide)
  obtain ⟨s52, hs52, gs52⟩ := arr5_idx_ok a52 2#usize (by decide)
  obtain ⟨a53, ha53, ga53s, ga53n⟩ := hupd a52 2#usize (Std.U64.wrapping_add s52 (Std.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y))) (by decide)
  obtain ⟨s53, hs53, gs53⟩ := arr5_idx_ok a53 3#usize (by decide)
  obtain ⟨a54, ha54, ga54s, ga54n⟩ := hupd a53 3#usize (Std.U64.wrapping_add s53 (Std.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y))) (by decide)
  obtain ⟨s54, hs54, gs54⟩ := arr5_idx_ok a54 4#usize (by decide)
  obtain ⟨_, back5, hmut5, _, hback5⟩ := himut a54 4#usize (by decide)
  set a55 := back5 (Std.U64.wrapping_add s54 (Std.U64.wrapping_mul (UScalar.cast .U64 x4) (UScalar.cast .U64 y))) with ha55_def
  have ga55s : a55.val[4]? = some (Std.U64.wrapping_add s54 (Std.U64.wrapping_mul (UScalar.cast .U64 x4) (UScalar.cast .U64 y))) :=
    (hback5 _).1
  have ga55n : ∀ j, j ≠ 4 → a55.val[j]? = a54.val[j]? := (hback5 _).2
  simp only [hx0, hx1, hx2, hx3, hx4, hs90, ha91, hs91, ha92, hs92, ha93, hs93, ha94, hs94, hmut9,
    hs50, ha51, hs51, ha52, hs52, ha53, hs53, ha54, hs54, hmut5, Aeneas.Std.lift, Aeneas.Std.bind_ok,
    Aeneas.Std.uncurry, ← ha95_def, ← ha55_def]
  simp only [UScalar.ofNatCore_val_eq] at gs90 gs91 gs92 gs93 gs94 gs50 gs51 gs52 gs53 gs54 ga91s ga92s ga93s ga94s ga51s ga52s ga53s ga54s
  rw [ga91n 1 (by decide)] at gs91
  rw [ga92n 2 (by decide), ga91n 2 (by decide)] at gs92
  rw [ga93n 3 (by decide), ga92n 3 (by decide), ga91n 3 (by decide)] at gs93
  rw [ga94n 4 (by decide), ga93n 4 (by decide), ga92n 4 (by decide), ga91n 4 (by decide)] at gs94
  rw [ga51n 1 (by decide)] at gs51
  rw [ga52n 2 (by decide), ga51n 2 (by decide)] at gs52
  rw [ga53n 3 (by decide), ga52n 3 (by decide), ga51n 3 (by decide)] at gs53
  rw [ga54n 4 (by decide), ga53n 4 (by decide), ga52n 4 (by decide), ga51n 4 (by decide)] at gs54
  have hcm4 : d9.count.val % 4 ≤ 3 := by omega
  have hadd_mod : ∀ (u9 u5 p : Std.U64),
      u9.val ≤ 2147483646 + (d9.count.val % 4) * 4611686009837453316 →
      u5.val ≤ 10737418238 + (d9.count.val % 4) * 4611686009837453316 →
      u9.val % 2147483647 = u5.val % 2147483647 →
      p.val ≤ 4611686009837453316 →
      (Std.U64.wrapping_add u9 p).val ≤ 2147483646 + (d9.count.val % 4 + 1) * 4611686009837453316 ∧
      (Std.U64.wrapping_add u5 p).val ≤ 10737418238 + (d9.count.val % 4 + 1) * 4611686009837453316 ∧
      (Std.U64.wrapping_add u9 p).val % 2147483647 = (Std.U64.wrapping_add u5 p).val % 2147483647 := by
    intro u9 u5 p bu9 bu5 mu bp
    have h1 : (Std.U64.wrapping_add u9 p).val = u9.val + p.val := u64_add_val_of_lt u9 p (by clear mu; omega)
    have h2 : (Std.U64.wrapping_add u5 p).val = u5.val + p.val := u64_add_val_of_lt u5 p (by clear mu; omega)
    rw [h1, h2]; exact ⟨by clear mu; omega, by clear mu; omega, add_mod_congr mu rfl⟩
  have hc1_val : (Std.Usize.wrapping_add d9.count 1#usize).val = d9.count.val + 1 := by
    rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq]
    have hnb : 32 ≤ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hnb)
    exact Nat.mod_eq_of_lt (by omega)
  have hmod4_and : ((Std.Usize.wrapping_add d9.count 1#usize) &&& 3#usize).val = (d9.count.val + 1) % 4 := by
    rw [UScalar.val_and, hc1_val]; change (d9.count.val + 1) &&& (2 ^ 2 - 1) = (d9.count.val + 1) % 2 ^ 2
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  rw [← hce]
  split_ifs with h0
  · have hdiv4 : (d9.count.val + 1) % 4 = 0 := by
      have := congrArg UScalar.val h0; rw [hmod4_and] at this; exact this
    obtain ⟨v90, hv90, gv90⟩ := arr5_idx_ok a95 0#usize (by decide)
    obtain ⟨f90, hf90, f90v, f90lt⟩ := fold_m31_foldpin_ok v90
    obtain ⟨b91, hb91, gb91s, gb91n⟩ := hupd a95 0#usize f90 (by decide)
    obtain ⟨v91, hv91, gv91⟩ := arr5_idx_ok b91 1#usize (by decide)
    obtain ⟨f91, hf91, f91v, f91lt⟩ := fold_m31_foldpin_ok v91
    obtain ⟨b92, hb92, gb92s, gb92n⟩ := hupd b91 1#usize f91 (by decide)
    obtain ⟨v92, hv92, gv92⟩ := arr5_idx_ok b92 2#usize (by decide)
    obtain ⟨f92, hf92, f92v, f92lt⟩ := fold_m31_foldpin_ok v92
    obtain ⟨b93, hb93, gb93s, gb93n⟩ := hupd b92 2#usize f92 (by decide)
    obtain ⟨v93, hv93, gv93⟩ := arr5_idx_ok b93 3#usize (by decide)
    obtain ⟨f93, hf93, f93v, f93lt⟩ := fold_m31_foldpin_ok v93
    obtain ⟨b94, hb94, gb94s, gb94n⟩ := hupd b93 3#usize f93 (by decide)
    obtain ⟨v94, hv94, gv94⟩ := arr5_idx_ok b94 4#usize (by decide)
    obtain ⟨f94, hf94, f94v, f94lt⟩ := fold_m31_foldpin_ok v94
    obtain ⟨b95, hb95, gb95s, gb95n⟩ := hupd b94 4#usize f94 (by decide)
    obtain ⟨v50, hv50, gv50⟩ := arr5_idx_ok a55 0#usize (by decide)
    obtain ⟨f50, hf50, f50v, f50le⟩ := fold_m31_ok v50
    obtain ⟨b51, hb51, gb51s, gb51n⟩ := hupd a55 0#usize f50 (by decide)
    obtain ⟨v51, hv51, gv51⟩ := arr5_idx_ok b51 1#usize (by decide)
    obtain ⟨f51, hf51, f51v, f51le⟩ := fold_m31_ok v51
    obtain ⟨b52, hb52, gb52s, gb52n⟩ := hupd b51 1#usize f51 (by decide)
    obtain ⟨v52, hv52, gv52⟩ := arr5_idx_ok b52 2#usize (by decide)
    obtain ⟨f52, hf52, f52v, f52le⟩ := fold_m31_ok v52
    obtain ⟨b53, hb53, gb53s, gb53n⟩ := hupd b52 2#usize f52 (by decide)
    obtain ⟨v53, hv53, gv53⟩ := arr5_idx_ok b53 3#usize (by decide)
    obtain ⟨f53, hf53, f53v, f53le⟩ := fold_m31_ok v53
    obtain ⟨b54, hb54, gb54s, gb54n⟩ := hupd b53 3#usize f53 (by decide)
    obtain ⟨v54, hv54, gv54⟩ := arr5_idx_ok b54 4#usize (by decide)
    obtain ⟨f54, hf54, f54v, f54le⟩ := fold_m31_ok v54
    obtain ⟨b55, hb55, gb55s, gb55n⟩ := hupd b54 4#usize f54 (by decide)
    simp only [hv90, hf90, hb91, hv91, hf91, hb92, hv92, hf92, hb93, hv93, hf93, hb94, hv94, hf94, hb95,
      hv50, hf50, hb51, hv51, hf51, hb52, hv52, hf52, hb53, hv53, hf53, hb54, hv54, hf54, hb55, Aeneas.Std.bind_ok]
    simp only [UScalar.ofNatCore_val_eq] at gv90 gv91 gv92 gv93 gv94 gv50 gv51 gv52 gv53 gv54 gb91s gb92s gb93s gb94s gb95s gb51s gb52s gb53s gb54s gb55s
    rw [gb91n 1 (by decide)] at gv91
    rw [gb92n 2 (by decide), gb91n 2 (by decide)] at gv92
    rw [gb93n 3 (by decide), gb92n 3 (by decide), gb91n 3 (by decide)] at gv93
    rw [gb94n 4 (by decide), gb93n 4 (by decide), gb92n 4 (by decide), gb91n 4 (by decide)] at gv94
    rw [gb51n 1 (by decide)] at gv51
    rw [gb52n 2 (by decide), gb51n 2 (by decide)] at gv52
    rw [gb53n 3 (by decide), gb52n 3 (by decide), gb51n 3 (by decide)] at gv53
    rw [gb54n 4 (by decide), gb53n 4 (by decide), gb52n 4 (by decide), gb51n 4 (by decide)] at gv54
    refine ⟨{ sums := b95, count := Std.Usize.wrapping_add d9.count 1#usize },
            { sums := b55, count := Std.Usize.wrapping_add d9.count 1#usize }, rfl, rfl, rfl, fun l hl => ?_⟩
    rw [hc1_val, hdiv4]
    match l, hl with
    | 0, _ =>
      have h0' := hrel 0 (by decide); rw [gs90, gs50] at h0'
      have hm := (hadd_mod s90 s50 _ h0'.1 (hce ▸ h0'.2.1) h0'.2.2 bp0).2.2
      rw [ga95n 0 (by decide), ga94n 0 (by decide), ga93n 0 (by decide), ga92n 0 (by decide), ga91s] at gv90
      rw [ga55n 0 (by decide), ga54n 0 (by decide), ga53n 0 (by decide), ga52n 0 (by decide), ga51s] at gv50
      cases gv90; cases gv50
      simp only [gb95n 0 (by decide), gb94n 0 (by decide), gb93n 0 (by decide), gb92n 0 (by decide), gb91s,
        gb55n 0 (by decide), gb54n 0 (by decide), gb53n 0 (by decide), gb52n 0 (by decide), gb51s, Option.getD_some]
      exact ⟨by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_lt_succ f90lt,
             by simp only [Nat.zero_mul, Nat.add_zero]; exact f50le,
             by rw [f90v, f50v, mod_fold_eq, Nat.mod_mod]; exact hm⟩
    | 1, _ =>
      have h1' := hrel 1 (by decide); rw [gs91, gs51] at h1'
      have hm := (hadd_mod s91 s51 _ h1'.1 (hce ▸ h1'.2.1) h1'.2.2 bp1).2.2
      rw [ga95n 1 (by decide), ga94n 1 (by decide), ga93n 1 (by decide), ga92s] at gv91
      rw [ga55n 1 (by decide), ga54n 1 (by decide), ga53n 1 (by decide), ga52s] at gv51
      cases gv91; cases gv51
      simp only [gb95n 1 (by decide), gb94n 1 (by decide), gb93n 1 (by decide), gb92s,
        gb55n 1 (by decide), gb54n 1 (by decide), gb53n 1 (by decide), gb52s, Option.getD_some]
      exact ⟨by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_lt_succ f91lt,
             by simp only [Nat.zero_mul, Nat.add_zero]; exact f51le,
             by rw [f91v, f51v, mod_fold_eq, Nat.mod_mod]; exact hm⟩
    | 2, _ =>
      have h2' := hrel 2 (by decide); rw [gs92, gs52] at h2'
      have hm := (hadd_mod s92 s52 _ h2'.1 (hce ▸ h2'.2.1) h2'.2.2 bp2).2.2
      rw [ga95n 2 (by decide), ga94n 2 (by decide), ga93s] at gv92
      rw [ga55n 2 (by decide), ga54n 2 (by decide), ga53s] at gv52
      cases gv92; cases gv52
      simp only [gb95n 2 (by decide), gb94n 2 (by decide), gb93s,
        gb55n 2 (by decide), gb54n 2 (by decide), gb53s, Option.getD_some]
      exact ⟨by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_lt_succ f92lt,
             by simp only [Nat.zero_mul, Nat.add_zero]; exact f52le,
             by rw [f92v, f52v, mod_fold_eq, Nat.mod_mod]; exact hm⟩
    | 3, _ =>
      have h3' := hrel 3 (by decide); rw [gs93, gs53] at h3'
      have hm := (hadd_mod s93 s53 _ h3'.1 (hce ▸ h3'.2.1) h3'.2.2 bp3).2.2
      rw [ga95n 3 (by decide), ga94s] at gv93; rw [ga55n 3 (by decide), ga54s] at gv53
      cases gv93; cases gv53
      simp only [gb95n 3 (by decide), gb94s, gb55n 3 (by decide), gb54s, Option.getD_some]
      exact ⟨by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_lt_succ f93lt,
             by simp only [Nat.zero_mul, Nat.add_zero]; exact f53le,
             by rw [f93v, f53v, mod_fold_eq, Nat.mod_mod]; exact hm⟩
    | 4, _ =>
      have h4' := hrel 4 (by decide); rw [gs94, gs54] at h4'
      have hm := (hadd_mod s94 s54 _ h4'.1 (hce ▸ h4'.2.1) h4'.2.2 bp4).2.2
      rw [ga95s] at gv94; rw [ga55s] at gv54
      cases gv94; cases gv54
      simp only [gb95s, gb55s, Option.getD_some]
      exact ⟨by simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_lt_succ f94lt,
             by simp only [Nat.zero_mul, Nat.add_zero]; exact f54le,
             by rw [f94v, f54v, mod_fold_eq, Nat.mod_mod]; exact hm⟩
  · have hndiv4 : (d9.count.val + 1) % 4 ≠ 0 := by
      intro hzero; apply h0; apply UScalar.val_eq_imp; rw [hmod4_and]; exact hzero
    have hrem : (d9.count.val + 1) % 4 = d9.count.val % 4 + 1 := by omega
    refine ⟨{ sums := a95, count := Std.Usize.wrapping_add d9.count 1#usize },
            { sums := a55, count := Std.Usize.wrapping_add d9.count 1#usize }, rfl, rfl, rfl, fun l hl => ?_⟩
    rw [hc1_val, hrem]
    match l, hl with
    | 0, _ =>
      have h0' := hrel 0 (by decide); rw [gs90, gs50] at h0'
      simp only [ga95n 0 (by decide), ga94n 0 (by decide), ga93n 0 (by decide), ga92n 0 (by decide), ga91s,
        ga55n 0 (by decide), ga54n 0 (by decide), ga53n 0 (by decide), ga52n 0 (by decide), ga51s, Option.getD_some]
      exact hadd_mod s90 s50 _ h0'.1 (hce ▸ h0'.2.1) h0'.2.2 bp0
    | 1, _ =>
      have h1' := hrel 1 (by decide); rw [gs91, gs51] at h1'
      simp only [ga95n 1 (by decide), ga94n 1 (by decide), ga93n 1 (by decide), ga92s,
        ga55n 1 (by decide), ga54n 1 (by decide), ga53n 1 (by decide), ga52s, Option.getD_some]
      exact hadd_mod s91 s51 _ h1'.1 (hce ▸ h1'.2.1) h1'.2.2 bp1
    | 2, _ =>
      have h2' := hrel 2 (by decide); rw [gs92, gs52] at h2'
      simp only [ga95n 2 (by decide), ga94n 2 (by decide), ga93s,
        ga55n 2 (by decide), ga54n 2 (by decide), ga53s, Option.getD_some]
      exact hadd_mod s92 s52 _ h2'.1 (hce ▸ h2'.2.1) h2'.2.2 bp2
    | 3, _ =>
      have h3' := hrel 3 (by decide); rw [gs93, gs53] at h3'
      simp only [ga95n 3 (by decide), ga94s, ga55n 3 (by decide), ga54s, Option.getD_some]
      exact hadd_mod s93 s53 _ h3'.1 (hce ▸ h3'.2.1) h3'.2.2 bp3
    | 4, _ =>
      have h4' := hrel 4 (by decide); rw [gs94, gs54] at h4'
      simp only [ga95s, ga55s, Option.getD_some]
      exact hadd_mod s94 s54 _ h4'.1 (hce ▸ h4'.2.1) h4'.2.2 bp4

theorem ScalarDot_finish_eq {d9 d5 : AspisV2.aspis_core.field.quintic.ScalarDot}
    (hrel : ScalarDotRel d9 d5) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish d9 = Result.ok q ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.finish d5 = Result.ok q ∧
      CanonF q := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish
    AspisV2.aspis_core.field.quintic.ScalarDot.finish
  obtain ⟨s90, hs90, gs90⟩ := arr5_idx_ok d9.sums 0#usize (by decide)
  obtain ⟨s91, hs91, gs91⟩ := arr5_idx_ok d9.sums 1#usize (by decide)
  obtain ⟨s92, hs92, gs92⟩ := arr5_idx_ok d9.sums 2#usize (by decide)
  obtain ⟨s93, hs93, gs93⟩ := arr5_idx_ok d9.sums 3#usize (by decide)
  obtain ⟨s94, hs94, gs94⟩ := arr5_idx_ok d9.sums 4#usize (by decide)
  obtain ⟨s50, hs50, gs50⟩ := arr5_idx_ok d5.sums 0#usize (by decide)
  obtain ⟨s51, hs51, gs51⟩ := arr5_idx_ok d5.sums 1#usize (by decide)
  obtain ⟨s52, hs52, gs52⟩ := arr5_idx_ok d5.sums 2#usize (by decide)
  obtain ⟨s53, hs53, gs53⟩ := arr5_idx_ok d5.sums 3#usize (by decide)
  obtain ⟨s54, hs54, gs54⟩ := arr5_idx_ok d5.sums 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at gs90 gs91 gs92 gs93 gs94 gs50 gs51 gs52 gs53 gs54
  have m0 : s90.val % 2147483647 = s50.val % 2147483647 := by have := (hrel.2 0 (by decide)).2.2; rw [gs90, gs50] at this; exact this
  have m1 : s91.val % 2147483647 = s51.val % 2147483647 := by have := (hrel.2 1 (by decide)).2.2; rw [gs91, gs51] at this; exact this
  have m2 : s92.val % 2147483647 = s52.val % 2147483647 := by have := (hrel.2 2 (by decide)).2.2; rw [gs92, gs52] at this; exact this
  have m3 : s93.val % 2147483647 = s53.val % 2147483647 := by have := (hrel.2 3 (by decide)).2.2; rw [gs93, gs53] at this; exact this
  have m4 : s94.val % 2147483647 = s54.val % 2147483647 := by have := (hrel.2 4 (by decide)).2.2; rw [gs94, gs54] at this; exact this
  simp only [hs90, hs91, hs92, hs93, hs94, hs50, hs51, hs52, hs53, hs54, Aeneas.Std.bind_ok]
  obtain ⟨z0, hz0, _, cz0⟩ := red_u64_pin9_ok s90
  obtain ⟨z1, hz1, _, cz1⟩ := red_u64_pin9_ok s91
  obtain ⟨z2, hz2, _, cz2⟩ := red_u64_pin9_ok s92
  obtain ⟨z3, hz3, _, cz3⟩ := red_u64_pin9_ok s93
  obtain ⟨z4, hz4, _, cz4⟩ := red_u64_pin9_ok s94
  rw [← red_u64_eq_of_mod s90 s50 m0, ← red_u64_eq_of_mod s91 s51 m1,
      ← red_u64_eq_of_mod s92 s52 m2, ← red_u64_eq_of_mod s93 s53 m3,
      ← red_u64_eq_of_mod s94 s54 m4, hz0, hz1, hz2, hz3, hz4]
  simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], rfl, rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cz0 | 1, _ => exact cz1 | 2, _ => exact cz2 | 3, _ => exact cz3 | 4, _ => exact cz4


#print axioms Decic_mul_eq_of_canon
#print axioms Decic_mul_add_eq_of_canon
#print axioms Decic_mul_f_eq_of_canon
#print axioms Decic_mul_f_add_eq_of_canon
#print axioms eq_pin9_pack_base4
#print axioms eq_pin9_frob_apply
#print axioms eq_pin9_inv_f
#print axioms Quintic_pow5_eq_of_canon
#print axioms DenseDot_push_rel
#print axioms DenseDot_finish_eq
#print axioms ScalarDot_push_rel
#print axioms ScalarDot_finish_eq

end V2.NKRefine.Pin9VerifierArith
