import E2EUtxoConservation
import AspisPoolHashChainCertified3
import AspisPoolHashCompressionFrame3
import AspisPoolHashNote2
import AspisPoolHashSingleOutput2
import AspisPoolHashBytes3

/-!
# E2EPoolPoseidonBridge — Symbolic Refinement from `AspisX2` Rust Poseidon2 & Decoders to `R0P` / `M31Exact`

Connects the Pool program's extracted Aeneas Rust functions (`AspisX2`, byte-identical between
`main` / `pnland-ed79a5b0bb9` and the HVZK pin `codex/hvzk-pin-20261209` `e2463e06235`) directly
to the mathematical `R0P.poseidonPermutation` and `E2EUtxoConservation` primitives over
`M31Exact = ZMod (2^31 - 1)`, 100% symbolically (zero kernel Poseidon2 evaluation):

1. **Canonical `M31` / `Digest12` → `M31Exact` / `DigestM31` conversions & injectivity**:
   - `m31ToExact_inj`, `digest12ToM31_inj`, `digest12ToM31_zeroDigest`.
2. **Exact Poseidon2 permutation refinement (`permute_optimized_untraced_toM31`)**:
   - Proves that for every canonical 16-word `State`, if
     `AspisX2.aspis_statement.poseidon2.permute_optimized_untraced state = .ok out`, then
     `stateToM31 out = R0P.poseidonPermutation (stateToM31 state)`.
3. **High-level Pool hash & forest bridges**:
   - `poolCompress_toM31`, `poolEmptyLeaf_toM31`, `forestGlobalRoot_toM31`,
   - `single_output_leaf_digest_toM31`,
   - `pool_v1_note_commitment_toM31` (under `AspisContracts.CoreSliceIteratorModel.FieldProjection2`).
4. **Decoder canonicity & magic disjointness**:
   - `digest_is_canonical_true_imp`, `output_lane_canonical_and_lt8`,
   - `load_terminal_inputs_nullifier_canon`,
   - `decode_digest_canonical_canon`, `decode_deposit_canon_and_lt`,
   - `load_deposit_vs_terminal_disjoint`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PoolPoseidonBridge

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisE2E.MerkleForest AspisE2E.UtxoConservation
open AspisV8R15.ExactTowerBase

attribute [local instance] Classical.propDecidable

private theorem bind_ok_inv {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

private theorem fail_not_ok {α : Type} {e : Error} {x : α} (h : Result.fail e = .ok x) : False := by
  have he := congrArg Result.match h
  simp at he

/-! ## 1. Canonical Word / Digest / State Projections & Injectivity -/

def m31ToExact (x : aspis_core.field.M31) : M31 := (x.val : M31)

def digest12ToM31 (d : Digest12) : DigestM31 :=
  fun i => m31ToExact (d.val[i.val]'(by simp))

def stateToM31 (s : State) : Fin 16 → M31 :=
  fun i => m31ToExact (s.val[i.val]'(by simp))

theorem m31ToExact_val_of_canon {x : aspis_core.field.M31} (hx : Canon x) :
    (m31ToExact x).val = x.val := by
  unfold m31ToExact
  have hlt : x.val < P := by simpa [Canon, P] using hx
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem m31ToExact_inj {x y : aspis_core.field.M31} (hx : Canon x) (hy : Canon y)
    (h : m31ToExact x = m31ToExact y) : x = y := by
  apply UScalar.eq_of_val_eq
  have h1 := congrArg ZMod.val h
  rw [m31ToExact_val_of_canon hx, m31ToExact_val_of_canon hy] at h1
  exact h1

theorem digest12ToM31_inj {d1 d2 : Digest12}
    (h1 : CanonicalWords11 d1) (h2 : CanonicalWords11 d2)
    (heq : digest12ToM31 d1 = digest12ToM31 d2) : d1 = d2 := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  have hi8 : i < 8 := by simpa using hi1
  have hEqI : m31ToExact (d1.val[i]'hi1) = m31ToExact (d2.val[i]'hi2) :=
    congrFun heq ⟨i, hi8⟩
  exact m31ToExact_inj (h1 _ (List.getElem_mem hi1)) (h2 _ (List.getElem_mem hi2)) hEqI

theorem digest12ToM31_zeroDigest :
    digest12ToM31 AspisRefine.PoolHash2.zeroDigest = UtxoConservation.zeroDigest := by
  funext i
  unfold digest12ToM31 AspisRefine.PoolHash2.zeroDigest aspis_core.field.M31.ZERO
    UtxoConservation.zeroDigest m31ToExact
  simp only [Aeneas.Std.Array.repeat, UScalar.ofNatCore_val_eq]
  fin_cases i <;> rfl

theorem m31_char_zero : ((2147483647 : Nat) : M31) = 0 := by
  change ((P : Nat) : ZMod P) = 0
  exact ZMod.natCast_self P

theorem modWord3_toM31 (n : Nat) : m31ToExact (modWord3 n) = (n : M31) := by
  unfold m31ToExact modWord3
  simp only [UScalar.ofNatCore_val_eq]
  change ((n % P : Nat) : ZMod P) = (n : ZMod P)
  exact ZMod.natCast_mod n P

theorem pow5Word3_toM31 (x : U32) :
    m31ToExact (pow5Word3 x) = R0P.poseidonPow5 (m31ToExact x) := by
  unfold pow5Word3 R0P.poseidonPow5
  rw [modWord3_toM31]
  have hMod : ∀ a : Nat, ((a % 2147483647 : Nat) : M31) = (a : M31) := fun a => by
    change ((a % P : Nat) : ZMod P) = (a : ZMod P)
    exact ZMod.natCast_mod a P
  simp only [Nat.cast_mul, hMod]
  unfold m31ToExact
  ring

theorem canon_of_words {N : Usize} {s : Array U32 N} (hc : CanonicalWords11 s)
    (i : Nat) (hi : i < N.val) : Canon (s.val[i]'(by simpa using hi)) :=
  hc _ (List.getElem_mem (by simpa using hi))

/-! ## 2. Exact Refinement of `AspisX2` Linear Layers, Constants, and S-Box Loops -/

theorem matResult3_toM31 (a b c d : U32) (k : Fin 4) :
    m31ToExact ((matResult3 a b c d).val[k.val]'(by simp)) =
      R0P.poseidonMat4 ![m31ToExact a, m31ToExact b, m31ToExact c, m31ToExact d] k := by
  fin_cases k <;>
    (simp only [matResult3, Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ,
      modWord3_toM31, R0P.poseidonMat4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat];
     unfold m31ToExact; ring)

private theorem u64_add_val_lt {a b : U64} (h : a.val + b.val < 2 ^ 64) :
    (U64.wrapping_add a b).val = a.val + b.val := by
  rw [U64.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits, UScalar.size, UScalarTy.numBits] using h)

private theorem u64_sub_val_lt {a b : U64} (h : b.val ≤ a.val) :
    (U64.wrapping_sub a b).val = a.val - b.val := by
  rw [U64.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .U64 := by
    have := a.hBounds
    simp only [UScalar.size, UScalarTy.numBits] at *
    omega
  have he : a.val + (UScalar.size .U64 - b.val) = (a.val - b.val) + UScalar.size .U64 := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem cast_u64_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 2 ^ 32 := x.hBounds
  exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits, UScalar.size, UScalarTy.numBits] using
    (lt_trans hx (by decide : 2 ^ 32 < 2 ^ 64)))

private theorem reduce_u62_spec_toM31 (x : U64) :
    aspis_core.field.M31.reduce_u62 x ⦃ fun out => Canon out ∧ m31ToExact out = (x.val : M31) ⦄ := by
  apply spec_mono (reduce_exact3 x)
  intro out ⟨hc, hv⟩
  refine ⟨hc, ?_⟩
  unfold m31ToExact
  rw [hv]
  change ((x.val % P : Nat) : ZMod P) = (x.val : ZMod P)
  exact ZMod.natCast_mod x.val P

private theorem set_get_self (s : State) (k : Usize) (v : U32) (hk : k.val < 16) :
    (Aeneas.Std.Array.set s k v).val[k.val]'(by simp; omega) = v := by
  simp [Array.set_val_eq]

private theorem set_get_ne (s : State) (k : Usize) (v : U32) (j : Nat) (hj : j < 16) (hne : k.val ≠ j) :
    (Aeneas.Std.Array.set s k v).val[j]'(by simp; omega) = s.val[j]'(by simp; omega) := by
  simp [Array.set_val_eq, List.getElem_set_ne hne]

private theorem set16_spec (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 : State)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : U32)
    (hc0 : CanonicalWords11 s0)
    (h0 : Canon v0) (h1 : Canon v1) (h2 : Canon v2) (h3 : Canon v3)
    (h4 : Canon v4) (h5 : Canon v5) (h6 : Canon v6) (h7 : Canon v7)
    (h8 : Canon v8) (h9 : Canon v9) (h10 : Canon v10) (h11 : Canon v11)
    (h12 : Canon v12) (h13 : Canon v13) (h14 : Canon v14) (h15 : Canon v15)
    (e1 : s1 = Aeneas.Std.Array.set s0 0#usize v0)
    (e2 : s2 = Aeneas.Std.Array.set s1 1#usize v1)
    (e3 : s3 = Aeneas.Std.Array.set s2 2#usize v2)
    (e4 : s4 = Aeneas.Std.Array.set s3 3#usize v3)
    (e5 : s5 = Aeneas.Std.Array.set s4 4#usize v4)
    (e6 : s6 = Aeneas.Std.Array.set s5 5#usize v5)
    (e7 : s7 = Aeneas.Std.Array.set s6 6#usize v6)
    (e8 : s8 = Aeneas.Std.Array.set s7 7#usize v7)
    (e9 : s9 = Aeneas.Std.Array.set s8 8#usize v8)
    (e10 : s10 = Aeneas.Std.Array.set s9 9#usize v9)
    (e11 : s11 = Aeneas.Std.Array.set s10 10#usize v10)
    (e12 : s12 = Aeneas.Std.Array.set s11 11#usize v11)
    (e13 : s13 = Aeneas.Std.Array.set s12 12#usize v12)
    (e14 : s14 = Aeneas.Std.Array.set s13 13#usize v13)
    (e15 : s15 = Aeneas.Std.Array.set s14 14#usize v14)
    (e16 : s16 = Aeneas.Std.Array.set s15 15#usize v15) :
    CanonicalWords11 s16 ∧
    (stateToM31 s16 0 = m31ToExact v0 ∧ stateToM31 s16 1 = m31ToExact v1 ∧
     stateToM31 s16 2 = m31ToExact v2 ∧ stateToM31 s16 3 = m31ToExact v3 ∧
     stateToM31 s16 4 = m31ToExact v4 ∧ stateToM31 s16 5 = m31ToExact v5 ∧
     stateToM31 s16 6 = m31ToExact v6 ∧ stateToM31 s16 7 = m31ToExact v7 ∧
     stateToM31 s16 8 = m31ToExact v8 ∧ stateToM31 s16 9 = m31ToExact v9 ∧
     stateToM31 s16 10 = m31ToExact v10 ∧ stateToM31 s16 11 = m31ToExact v11 ∧
     stateToM31 s16 12 = m31ToExact v12 ∧ stateToM31 s16 13 = m31ToExact v13 ∧
     stateToM31 s16 14 = m31ToExact v14 ∧ stateToM31 s16 15 = m31ToExact v15) := by
  have c1 : CanonicalWords11 s1 := e1 ▸ canon_set _ _ _ hc0 h0
  have c2 : CanonicalWords11 s2 := e2 ▸ canon_set _ _ _ c1 h1
  have c3 : CanonicalWords11 s3 := e3 ▸ canon_set _ _ _ c2 h2
  have c4 : CanonicalWords11 s4 := e4 ▸ canon_set _ _ _ c3 h3
  have c5 : CanonicalWords11 s5 := e5 ▸ canon_set _ _ _ c4 h4
  have c6 : CanonicalWords11 s6 := e6 ▸ canon_set _ _ _ c5 h5
  have c7 : CanonicalWords11 s7 := e7 ▸ canon_set _ _ _ c6 h6
  have c8 : CanonicalWords11 s8 := e8 ▸ canon_set _ _ _ c7 h7
  have c9 : CanonicalWords11 s9 := e9 ▸ canon_set _ _ _ c8 h8
  have c10 : CanonicalWords11 s10 := e10 ▸ canon_set _ _ _ c9 h9
  have c11 : CanonicalWords11 s11 := e11 ▸ canon_set _ _ _ c10 h10
  have c12 : CanonicalWords11 s12 := e12 ▸ canon_set _ _ _ c11 h11
  have c13 : CanonicalWords11 s13 := e13 ▸ canon_set _ _ _ c12 h12
  have c14 : CanonicalWords11 s14 := e14 ▸ canon_set _ _ _ c13 h13
  have c15 : CanonicalWords11 s15 := e15 ▸ canon_set _ _ _ c14 h14
  have c16 : CanonicalWords11 s16 := e16 ▸ canon_set _ _ _ c15 h15
  have g : ∀ {a b : State} {k : Usize} {v : U32} {j : Nat} (hj : j < 16),
      a = Aeneas.Std.Array.set b k v → k.val ≠ j →
      a.val[j]'(by simp; omega) = b.val[j]'(by simp; omega) := fun {a b k v j} hj he hne => by
    rw [he]; exact set_get_ne b k v j hj hne
  have gs : ∀ {a b : State} {k : Usize} {v : U32} (hk : k.val < 16),
      a = Aeneas.Std.Array.set b k v → a.val[k.val]'(by simp; omega) = v := fun {a b k v} hk he => by
    rw [he]; exact set_get_self b k v hk
  refine ⟨c16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold stateToM31; congr 1
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide),
        g (by decide) e8 (by decide), g (by decide) e7 (by decide), g (by decide) e6 (by decide), g (by decide) e5 (by decide),
        g (by decide) e4 (by decide), g (by decide) e3 (by decide), g (by decide) e2 (by decide)]; exact gs (by decide) e1
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide),
        g (by decide) e8 (by decide), g (by decide) e7 (by decide), g (by decide) e6 (by decide), g (by decide) e5 (by decide),
        g (by decide) e4 (by decide), g (by decide) e3 (by decide)]; exact gs (by decide) e2
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide),
        g (by decide) e8 (by decide), g (by decide) e7 (by decide), g (by decide) e6 (by decide), g (by decide) e5 (by decide),
        g (by decide) e4 (by decide)]; exact gs (by decide) e3
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide),
        g (by decide) e8 (by decide), g (by decide) e7 (by decide), g (by decide) e6 (by decide), g (by decide) e5 (by decide)]; exact gs (by decide) e4
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide),
        g (by decide) e8 (by decide), g (by decide) e7 (by decide), g (by decide) e6 (by decide)]; exact gs (by decide) e5
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide),
        g (by decide) e8 (by decide), g (by decide) e7 (by decide)]; exact gs (by decide) e6
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide),
        g (by decide) e8 (by decide)]; exact gs (by decide) e7
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide), g (by decide) e9 (by decide)]; exact gs (by decide) e8
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide), g (by decide) e10 (by decide)]; exact gs (by decide) e9
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide), g (by decide) e11 (by decide)]; exact gs (by decide) e10
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide),
        g (by decide) e12 (by decide)]; exact gs (by decide) e11
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide), g (by decide) e13 (by decide)]; exact gs (by decide) e12
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide), g (by decide) e14 (by decide)]; exact gs (by decide) e13
  · rw [g (by decide) e16 (by decide), g (by decide) e15 (by decide)]; exact gs (by decide) e14
  · rw [g (by decide) e16 (by decide)]; exact gs (by decide) e15
  · exact gs (by decide) e16

set_option maxRecDepth 4096 in
theorem external_linear_lazy_spec_toM31 (state : State) (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.external_linear_lazy state
      ⦃ fun out => CanonicalWords11 out ∧ stateToM31 out = R0P.poseidonExternalLinear (stateToM31 state) ⦄ := by
  have hRed : ∀ (x : U64),
      aspis_core.field.M31.reduce_u62 x ⦃ fun out => Canon out ∧ m31ToExact out = (x.val : M31) ⦄ :=
    reduce_u62_spec_toM31
  have hGet : ∀ (arr : State) (k : Usize) (hk : k.val < 16),
      Array.index_usize arr k ⦃ fun x => x = arr.val[k.val]'(by simpa using hk) ⦄ :=
    fun arr k hk => Array.index_usize_spec arr k (by simpa using hk)
  have hGet4 : ∀ (arr : Array U32 4#usize) (k : Usize) (hk : k.val < 4),
      Array.index_usize arr k ⦃ fun x => x = arr.val[k.val]'(by simpa using hk) ⦄ :=
    fun arr k hk => Array.index_usize_spec arr k (by simpa using hk)
  have hUpd : ∀ (arr : State) (k : Usize) (v : U32) (hk : k.val < 16),
      Array.update arr k v ⦃ fun out => out = Aeneas.Std.Array.set arr k v ⦄ :=
    fun arr k v hk => Array.update_spec arr k v (by simpa using hk)
  have hSt : ∀ k : Nat, (hk : k < 16) → Canon (state.val[k]'(by simpa using hk)) :=
    fun k hk => canon_of_words hc k hk
  unfold aspis_statement.poseidon2.external_linear_lazy
  simp only [lift, bind_ok]
  step with hGet as ⟨m, hm⟩
  step with hGet as ⟨m1, hm1⟩
  step with hGet as ⟨m2, hm2⟩
  step with hGet as ⟨m3, hm3⟩
  have hMat0 : aspis_statement.poseidon2.mat4_lazy_values m m1 m2 m3 ⦃ fun r => r = matResult3 m m1 m2 m3 ⦄ :=
    mat_exact3 m m1 m2 m3 (hm ▸ hSt 0 (by decide)) (hm1 ▸ hSt 1 (by decide))
      (hm2 ▸ hSt 2 (by decide)) (hm3 ▸ hSt 3 (by decide))
  step with hMat0 as ⟨r0, hr0⟩
  step with hGet as ⟨m4, hm4⟩
  step with hGet as ⟨m5, hm5⟩
  step with hGet as ⟨m6, hm6⟩
  step with hGet as ⟨m7, hm7⟩
  have hMat1 : aspis_statement.poseidon2.mat4_lazy_values m4 m5 m6 m7 ⦃ fun r => r = matResult3 m4 m5 m6 m7 ⦄ :=
    mat_exact3 m4 m5 m6 m7 (hm4 ▸ hSt 4 (by decide)) (hm5 ▸ hSt 5 (by decide))
      (hm6 ▸ hSt 6 (by decide)) (hm7 ▸ hSt 7 (by decide))
  step with hMat1 as ⟨r1, hr1⟩
  step with hGet as ⟨m8, hm8⟩
  step with hGet as ⟨m9, hm9⟩
  step with hGet as ⟨m10, hm10⟩
  step with hGet as ⟨m11, hm11⟩
  have hMat2 : aspis_statement.poseidon2.mat4_lazy_values m8 m9 m10 m11 ⦃ fun r => r = matResult3 m8 m9 m10 m11 ⦄ :=
    mat_exact3 m8 m9 m10 m11 (hm8 ▸ hSt 8 (by decide)) (hm9 ▸ hSt 9 (by decide))
      (hm10 ▸ hSt 10 (by decide)) (hm11 ▸ hSt 11 (by decide))
  step with hMat2 as ⟨r2, hr2⟩
  step with hGet as ⟨m12, hm12⟩
  step with hGet as ⟨m13, hm13⟩
  step with hGet as ⟨m14, hm14⟩
  step with hGet as ⟨m15, hm15⟩
  have hMat3 : aspis_statement.poseidon2.mat4_lazy_values m12 m13 m14 m15 ⦃ fun r => r = matResult3 m12 m13 m14 m15 ⦄ :=
    mat_exact3 m12 m13 m14 m15 (hm12 ▸ hSt 12 (by decide)) (hm13 ▸ hSt 13 (by decide))
      (hm14 ▸ hSt 14 (by decide)) (hm15 ▸ hSt 15 (by decide))
  step with hMat3 as ⟨r3, hr3⟩
  step with hGet4 as ⟨m16, hm16⟩
  step with hGet4 as ⟨m17, hm17⟩
  step with hGet4 as ⟨m18, hm18⟩
  step with hGet4 as ⟨m19, hm19⟩
  step with hGet4 as ⟨m20, hm20⟩
  step with hGet4 as ⟨m21, hm21⟩
  step with hGet4 as ⟨m22, hm22⟩
  step with hGet4 as ⟨m23, hm23⟩
  step with hGet4 as ⟨m24, hm24⟩
  step with hGet4 as ⟨m25, hm25⟩
  step with hGet4 as ⟨m26, hm26⟩
  step with hGet4 as ⟨m27, hm27⟩
  step with hGet4 as ⟨m28, hm28⟩
  step with hGet4 as ⟨m29, hm29⟩
  step with hGet4 as ⟨m30, hm30⟩
  step with hGet4 as ⟨m31, hm31⟩
  have hLt32 : ∀ (x : U32), (UScalar.cast .U64 x).val < 2 ^ 32 := fun x => by
    rw [cast_u64_val]; exact x.hBounds
  have hAdd5 : ∀ (a b c d e : U32),
      (U64.wrapping_add (UScalar.cast .U64 e)
        (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 a)
          (UScalar.cast .U64 b)) (UScalar.cast .U64 c)) (UScalar.cast .U64 d))).val =
        e.val + (a.val + b.val + c.val + d.val) := by
    intro a b c d e
    have ha := hLt32 a; have hb := hLt32 b; have hc' := hLt32 c; have hd := hLt32 d; have he := hLt32 e
    have h1 := u64_add_val_lt (a := UScalar.cast .U64 a) (b := UScalar.cast .U64 b) (by omega)
    have h2 := u64_add_val_lt (a := U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
      (b := UScalar.cast .U64 c) (by omega)
    have h3 := u64_add_val_lt (a := U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
      (UScalar.cast .U64 c)) (b := UScalar.cast .U64 d) (by omega)
    have h4 := u64_add_val_lt (a := UScalar.cast .U64 e)
      (b := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 a) (UScalar.cast .U64 b))
        (UScalar.cast .U64 c)) (UScalar.cast .U64 d)) (by omega)
    rw [h4, h3, h2, h1, cast_u64_val, cast_u64_val, cast_u64_val, cast_u64_val, cast_u64_val]
  step with hRed as ⟨m32, hm32c, hm32v⟩
  step with hUpd as ⟨s1, hs1⟩
  step with hRed as ⟨m33, hm33c, hm33v⟩
  step with hUpd as ⟨s2, hs2⟩
  step with hRed as ⟨m34, hm34c, hm34v⟩
  step with hUpd as ⟨s3, hs3⟩
  step with hRed as ⟨m35, hm35c, hm35v⟩
  step with hUpd as ⟨s4, hs4⟩
  step with hRed as ⟨m36, hm36c, hm36v⟩
  step with hUpd as ⟨s5, hs5⟩
  step with hRed as ⟨m37, hm37c, hm37v⟩
  step with hUpd as ⟨s6, hs6⟩
  step with hRed as ⟨m38, hm38c, hm38v⟩
  step with hUpd as ⟨s7, hs7⟩
  step with hRed as ⟨m39, hm39c, hm39v⟩
  step with hUpd as ⟨s8, hs8⟩
  step with hRed as ⟨m40, hm40c, hm40v⟩
  step with hUpd as ⟨s9, hs9⟩
  step with hRed as ⟨m41, hm41c, hm41v⟩
  step with hUpd as ⟨s10, hs10⟩
  step with hRed as ⟨m42, hm42c, hm42v⟩
  step with hUpd as ⟨s11, hs11⟩
  step with hRed as ⟨m43, hm43c, hm43v⟩
  step with hUpd as ⟨s12, hs12⟩
  step with hRed as ⟨m44, hm44c, hm44v⟩
  step with hUpd as ⟨s13, hs13⟩
  step with hRed as ⟨m45, hm45c, hm45v⟩
  step with hUpd as ⟨s14, hs14⟩
  step with hRed as ⟨m46, hm46c, hm46v⟩
  step with hUpd as ⟨s15, hs15⟩
  step with hRed as ⟨m47, hm47c, hm47v⟩
  step with hUpd as ⟨s16, hs16⟩
  have ⟨hCanOut, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ :=
    set16_spec state s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16
      m32 m33 m34 m35 m36 m37 m38 m39 m40 m41 m42 m43 m44 m45 m46 m47
      hc hm32c hm33c hm34c hm35c hm36c hm37c hm38c hm39c hm40c hm41c hm42c hm43c hm44c hm45c hm46c hm47c
      hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16
  refine ⟨hCanOut, ?_⟩
  have hM0 : ∀ (c : Nat) (hc : c < 4),
      (((r0.val[c]'(by simp; omega)).val : Nat) : M31) =
      R0P.poseidonMat4 (fun lane => stateToM31 state ⟨0 * 4 + lane.val, by omega⟩) ⟨c, hc⟩ := fun c hc => by
    change m31ToExact (r0.val[c]'(by simp; omega)) = _
    rw [hr0]
    exact (matResult3_toM31 m m1 m2 m3 ⟨c, hc⟩).trans (by
      congr 1; funext l; fin_cases l <;> simp [stateToM31, hm, hm1, hm2, hm3])
  have hM1 : ∀ (c : Nat) (hc : c < 4),
      (((r1.val[c]'(by simp; omega)).val : Nat) : M31) =
      R0P.poseidonMat4 (fun lane => stateToM31 state ⟨1 * 4 + lane.val, by omega⟩) ⟨c, hc⟩ := fun c hc => by
    change m31ToExact (r1.val[c]'(by simp; omega)) = _
    rw [hr1]
    exact (matResult3_toM31 m4 m5 m6 m7 ⟨c, hc⟩).trans (by
      congr 1; funext l; fin_cases l <;> simp [stateToM31, hm4, hm5, hm6, hm7])
  have hM2 : ∀ (c : Nat) (hc : c < 4),
      (((r2.val[c]'(by simp; omega)).val : Nat) : M31) =
      R0P.poseidonMat4 (fun lane => stateToM31 state ⟨2 * 4 + lane.val, by omega⟩) ⟨c, hc⟩ := fun c hc => by
    change m31ToExact (r2.val[c]'(by simp; omega)) = _
    rw [hr2]
    exact (matResult3_toM31 m8 m9 m10 m11 ⟨c, hc⟩).trans (by
      congr 1; funext l; fin_cases l <;> simp [stateToM31, hm8, hm9, hm10, hm11])
  have hM3 : ∀ (c : Nat) (hc : c < 4),
      (((r3.val[c]'(by simp; omega)).val : Nat) : M31) =
      R0P.poseidonMat4 (fun lane => stateToM31 state ⟨3 * 4 + lane.val, by omega⟩) ⟨c, hc⟩ := fun c hc => by
    change m31ToExact (r3.val[c]'(by simp; omega)) = _
    rw [hr3]
    exact (matResult3_toM31 m12 m13 m14 m15 ⟨c, hc⟩).trans (by
      congr 1; funext l; fin_cases l <;> simp [stateToM31, hm12, hm13, hm14, hm15])
  rw [hAdd5 m16 m17 m18 m19 m16] at hm32v
  rw [hAdd5 m20 m21 m22 m23 m20] at hm33v
  rw [hAdd5 m24 m25 m26 m27 m24] at hm34v
  rw [hAdd5 m28 m29 m30 m31 m28] at hm35v
  rw [hAdd5 m16 m17 m18 m19 m17] at hm36v
  rw [hAdd5 m20 m21 m22 m23 m21] at hm37v
  rw [hAdd5 m24 m25 m26 m27 m25] at hm38v
  rw [hAdd5 m28 m29 m30 m31 m29] at hm39v
  rw [hAdd5 m16 m17 m18 m19 m18] at hm40v
  rw [hAdd5 m20 m21 m22 m23 m22] at hm41v
  rw [hAdd5 m24 m25 m26 m27 m26] at hm42v
  rw [hAdd5 m28 m29 m30 m31 m30] at hm43v
  rw [hAdd5 m16 m17 m18 m19 m19] at hm44v
  rw [hAdd5 m20 m21 m22 m23 m23] at hm45v
  rw [hAdd5 m24 m25 m26 m27 m27] at hm46v
  rw [hAdd5 m28 m29 m30 m31 m31] at hm47v
  have hF0 : (0 : Fin 4).val = 0 := rfl
  have hF1 : (1 : Fin 4).val = 1 := rfl
  have hF2 : (2 : Fin 4).val = 2 := rfl
  have hF3 : (3 : Fin 4).val = 3 := rfl
  funext idx
  fin_cases idx
  · change stateToM31 s16 0 = _; rw [g0, hm32v]; simp only [Nat.cast_add]; rw [hm16, hm17, hm18, hm19]
    rw [hM0 0 (by decide), hM1 0 (by decide), hM2 0 (by decide), hM3 0 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 1 = _; rw [g1, hm33v]; simp only [Nat.cast_add]; rw [hm20, hm21, hm22, hm23]
    rw [hM0 1 (by decide), hM1 1 (by decide), hM2 1 (by decide), hM3 1 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 2 = _; rw [g2, hm34v]; simp only [Nat.cast_add]; rw [hm24, hm25, hm26, hm27]
    rw [hM0 2 (by decide), hM1 2 (by decide), hM2 2 (by decide), hM3 2 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 3 = _; rw [g3, hm35v]; simp only [Nat.cast_add]; rw [hm28, hm29, hm30, hm31]
    rw [hM0 3 (by decide), hM1 3 (by decide), hM2 3 (by decide), hM3 3 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 4 = _; rw [g4, hm36v]; simp only [Nat.cast_add]; rw [hm16, hm17, hm18, hm19]
    rw [hM0 0 (by decide), hM1 0 (by decide), hM2 0 (by decide), hM3 0 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 5 = _; rw [g5, hm37v]; simp only [Nat.cast_add]; rw [hm20, hm21, hm22, hm23]
    rw [hM0 1 (by decide), hM1 1 (by decide), hM2 1 (by decide), hM3 1 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 6 = _; rw [g6, hm38v]; simp only [Nat.cast_add]; rw [hm24, hm25, hm26, hm27]
    rw [hM0 2 (by decide), hM1 2 (by decide), hM2 2 (by decide), hM3 2 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 7 = _; rw [g7, hm39v]; simp only [Nat.cast_add]; rw [hm28, hm29, hm30, hm31]
    rw [hM0 3 (by decide), hM1 3 (by decide), hM2 3 (by decide), hM3 3 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 8 = _; rw [g8, hm40v]; simp only [Nat.cast_add]; rw [hm16, hm17, hm18, hm19]
    rw [hM0 0 (by decide), hM1 0 (by decide), hM2 0 (by decide), hM3 0 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 9 = _; rw [g9, hm41v]; simp only [Nat.cast_add]; rw [hm20, hm21, hm22, hm23]
    rw [hM0 1 (by decide), hM1 1 (by decide), hM2 1 (by decide), hM3 1 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 10 = _; rw [g10, hm42v]; simp only [Nat.cast_add]; rw [hm24, hm25, hm26, hm27]
    rw [hM0 2 (by decide), hM1 2 (by decide), hM2 2 (by decide), hM3 2 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 11 = _; rw [g11, hm43v]; simp only [Nat.cast_add]; rw [hm28, hm29, hm30, hm31]
    rw [hM0 3 (by decide), hM1 3 (by decide), hM2 3 (by decide), hM3 3 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 12 = _; rw [g12, hm44v]; simp only [Nat.cast_add]; rw [hm16, hm17, hm18, hm19]
    rw [hM0 0 (by decide), hM1 0 (by decide), hM2 0 (by decide), hM3 0 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 13 = _; rw [g13, hm45v]; simp only [Nat.cast_add]; rw [hm20, hm21, hm22, hm23]
    rw [hM0 1 (by decide), hM1 1 (by decide), hM2 1 (by decide), hM3 1 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 14 = _; rw [g14, hm46v]; simp only [Nat.cast_add]; rw [hm24, hm25, hm26, hm27]
    rw [hM0 2 (by decide), hM1 2 (by decide), hM2 2 (by decide), hM3 2 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring
  · change stateToM31 s16 15 = _; rw [g15, hm47v]; simp only [Nat.cast_add]; rw [hm28, hm29, hm30, hm31]
    rw [hM0 3 (by decide), hM1 3 (by decide), hM2 3 (by decide), hM3 3 (by decide)]; unfold R0P.poseidonExternalLinear; simp only [hF0, hF1, hF2, hF3, Nat.zero_mul, Nat.zero_add]; ring

theorem internal_shifts_eq_r0p (i : Fin 15) :
    (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[i.val]'(by simp)).val =
      R0P.poseidonInternalShifts i := by
  unfold aspis_statement.poseidon2.INTERNAL_SHIFTS R0P.poseidonInternalShifts
  fin_cases i <;> decide

private theorem u64_sum15_val (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : U32)
    (h1 : a1.val < 2147483647) (h2 : a2.val < 2147483647) (h3 : a3.val < 2147483647)
    (h4 : a4.val < 2147483647) (h5 : a5.val < 2147483647) (h6 : a6.val < 2147483647)
    (h7 : a7.val < 2147483647) (h8 : a8.val < 2147483647) (h9 : a9.val < 2147483647)
    (h10 : a10.val < 2147483647) (h11 : a11.val < 2147483647) (h12 : a12.val < 2147483647)
    (h13 : a13.val < 2147483647) (h14 : a14.val < 2147483647) (h15 : a15.val < 2147483647) :
    (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
      (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
      (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
      (UScalar.cast .U64 a1) (UScalar.cast .U64 a2)) (UScalar.cast .U64 a3))
      (UScalar.cast .U64 a4)) (UScalar.cast .U64 a5)) (UScalar.cast .U64 a6))
      (UScalar.cast .U64 a7)) (UScalar.cast .U64 a8)) (UScalar.cast .U64 a9))
      (UScalar.cast .U64 a10)) (UScalar.cast .U64 a11)) (UScalar.cast .U64 a12))
      (UScalar.cast .U64 a13)) (UScalar.cast .U64 a14)) (UScalar.cast .U64 a15)).val =
    a1.val + a2.val + a3.val + a4.val + a5.val + a6.val + a7.val + a8.val +
    a9.val + a10.val + a11.val + a12.val + a13.val + a14.val + a15.val := by
  have c := cast_u64_val
  have step : ∀ (x : U64) (y : U32), x.val < 15 * 2147483647 → y.val < 2147483647 →
      (U64.wrapping_add x (UScalar.cast .U64 y)).val = x.val + y.val := fun x y hx hy => by
    rw [u64_add_val_lt (by rw [c]; omega), c]
  have s2 := step (UScalar.cast .U64 a1) a2 (by rw [c]; omega) h2
  have s3 := step _ a3 (by rw [s2, c]; omega) h3
  have s4 := step _ a4 (by rw [s3, s2, c]; omega) h4
  have s5 := step _ a5 (by rw [s4, s3, s2, c]; omega) h5
  have s6 := step _ a6 (by rw [s5, s4, s3, s2, c]; omega) h6
  have s7 := step _ a7 (by rw [s6, s5, s4, s3, s2, c]; omega) h7
  have s8 := step _ a8 (by rw [s7, s6, s5, s4, s3, s2, c]; omega) h8
  have s9 := step _ a9 (by rw [s8, s7, s6, s5, s4, s3, s2, c]; omega) h9
  have s10 := step _ a10 (by rw [s9, s8, s7, s6, s5, s4, s3, s2, c]; omega) h10
  have s11 := step _ a11 (by rw [s10, s9, s8, s7, s6, s5, s4, s3, s2, c]; omega) h11
  have s12 := step _ a12 (by rw [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, c]; omega) h12
  have s13 := step _ a13 (by rw [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, c]; omega) h13
  have s14 := step _ a14 (by rw [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, c]; omega) h14
  have s15 := step _ a15 (by rw [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, c]; omega) h15
  rw [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, c]

private theorem u64_shift_add_val (full_sum : U64) (hFullLt : full_sum.val < 16 * 2147483647)
    (v : U32) (sh : U8) (hv : v.val < 2147483647) (hsh : sh.val ≤ 16) :
    (U64.wrapping_add full_sum (U64.wrapping_shl (UScalar.cast .U64 v)
      (core.convert.num.FromU32U8.from sh))).val = full_sum.val + v.val * 2 ^ sh.val := by
  have hShVal : (U64.wrapping_shl (UScalar.cast .U64 v) (core.convert.num.FromU32U8.from sh)).val =
      v.val * 2 ^ sh.val := by
    rw [shl_mod3, cast_u64_val]
    have hf : (core.convert.num.FromU32U8.from sh).val = sh.val := by
      simp [core.convert.num.FromU32U8.from_val_eq]
    rw [hf, Nat.mod_eq_of_lt (by omega : sh.val < 64)]
    have hpow : 2 ^ sh.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hsh
    have hmul : v.val * 2 ^ sh.val < 2 ^ 64 := by nlinarith
    exact Nat.mod_eq_of_lt hmul
  have hpow : 2 ^ sh.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hsh
  rw [u64_add_val_lt (by rw [hShVal]; nlinarith), hShVal]

private theorem internal_lane_eq (full x : M31) (k : Fin 15) (s : Nat)
    (hs : R0P.poseidonInternalShifts k = s) :
    full + x * ((2 ^ s : Nat) : M31) = full + x * ((1 <<< R0P.poseidonInternalShifts k : Nat) : M31) := by
  rw [hs, Nat.shiftLeft_eq, one_mul]

private theorem internal_lane_step_eq (state st : State) (full_sum : U64)
    (hFull : full_sum.val < 16 * 2147483647)
    (k sk : Usize) (hk : k.val < 16) (hsk : sk.val < 15) (s : Nat) (hsLe : s ≤ 16)
    (hShVal : (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[sk.val]'(by simp; omega)).val = s)
    (hCanK : (state.val[k.val]'(by simp; omega)).val < 2147483647)
    (hPrev : ∀ j (hj : j < 16), k.val ≤ j → st.val[j]'(by simp; omega) = state.val[j]'(by simp; omega)) :
    ∃ (outk : U32) (st' : State),
      Array.index_usize st k = .ok (state.val[k.val]'(by simp; omega)) ∧
      Array.index_usize aspis_statement.poseidon2.INTERNAL_SHIFTS sk =
        .ok (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[sk.val]'(by simp; omega)) ∧
      aspis_core.field.M31.reduce_u62
        (U64.wrapping_add full_sum
          (U64.wrapping_shl (UScalar.cast .U64 (state.val[k.val]'(by simp; omega)))
            (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[sk.val]'(by simp; omega))))) =
        .ok outk ∧
      Array.update st k outk = .ok st' ∧
      Canon outk ∧
      m31ToExact outk = (full_sum.val : M31) + stateToM31 state ⟨k.val, hk⟩ * ((2 ^ s : Nat) : M31) ∧
      st' = Aeneas.Std.Array.set st k outk ∧
      (∀ j (hj : j < 16), k.val < j → st'.val[j]'(by simp; omega) = state.val[j]'(by simp; omega)) := by
  obtain ⟨mk, hMk, hMkEq⟩ := spec_result (Array.index_usize_spec st k (by simp; omega))
  have hMkState : mk = state.val[k.val]'(by simp; omega) := hMkEq.trans (hPrev k.val hk (le_refl _))
  rw [hMkState] at hMk
  obtain ⟨sh, hSh, hShEq⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.INTERNAL_SHIFTS sk (by simp; omega))
  rw [hShEq] at hSh
  obtain ⟨outk, hRed, hCanOut, hValOut⟩ := spec_result (reduce_u62_spec_toM31
    (U64.wrapping_add full_sum
      (U64.wrapping_shl (UScalar.cast .U64 (state.val[k.val]'(by simp; omega)))
        (core.convert.num.FromU32U8.from (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[sk.val]'(by simp; omega))))))
  obtain ⟨st', hUpd, hSetEq⟩ := spec_result (Array.update_spec st k outk (by simp; omega))
  refine ⟨outk, st', hMk, hSh, hRed, hUpd, hCanOut, ?_, hSetEq, ?_⟩
  · rw [hValOut, u64_shift_add_val full_sum hFull _ _ hCanK (by omega), hShVal, Nat.cast_add, Nat.cast_mul]
    rfl
  · intro j hj hlt
    rw [hSetEq, set_get_ne st k outk j hj (by omega)]
    exact hPrev j hj (by omega)

set_option maxRecDepth 4096 in
theorem internal_linear_lazy_spec_toM31 (state : State) (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.internal_linear_lazy state
      ⦃ fun out => CanonicalWords11 out ∧ stateToM31 out = R0P.poseidonInternalLinear (stateToM31 state) ⦄ := by
  have hGetSt : ∀ (k : Usize) (n : Nat) (hkn : k.val = n) (hn : n < 16),
      Array.index_usize state k = .ok (state.val[n]'(by simp; omega)) := fun k n hkn hn => by
    obtain ⟨v, hv, rfl⟩ := spec_result (Array.index_usize_spec state k (by simp; omega))
    simpa [hkn] using hv
  have hSt : ∀ k : Nat, (hk : k < 16) → (state.val[k]'(by simpa using hk)).val < 2147483647 :=
    fun k hk => canon_of_words hc k hk
  have hPartVal := u64_sum15_val
    (state.val[1]'(by simp)) (state.val[2]'(by simp)) (state.val[3]'(by simp))
    (state.val[4]'(by simp)) (state.val[5]'(by simp)) (state.val[6]'(by simp))
    (state.val[7]'(by simp)) (state.val[8]'(by simp)) (state.val[9]'(by simp))
    (state.val[10]'(by simp)) (state.val[11]'(by simp)) (state.val[12]'(by simp))
    (state.val[13]'(by simp)) (state.val[14]'(by simp)) (state.val[15]'(by simp))
    (hSt 1 (by decide)) (hSt 2 (by decide)) (hSt 3 (by decide))
    (hSt 4 (by decide)) (hSt 5 (by decide)) (hSt 6 (by decide))
    (hSt 7 (by decide)) (hSt 8 (by decide)) (hSt 9 (by decide))
    (hSt 10 (by decide)) (hSt 11 (by decide)) (hSt 12 (by decide))
    (hSt 13 (by decide)) (hSt 14 (by decide)) (hSt 15 (by decide))
  set part_sum := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (UScalar.cast .U64 (state.val[1]'(by simp))) (UScalar.cast .U64 (state.val[2]'(by simp))))
        (UScalar.cast .U64 (state.val[3]'(by simp)))) (UScalar.cast .U64 (state.val[4]'(by simp))))
        (UScalar.cast .U64 (state.val[5]'(by simp)))) (UScalar.cast .U64 (state.val[6]'(by simp))))
        (UScalar.cast .U64 (state.val[7]'(by simp)))) (UScalar.cast .U64 (state.val[8]'(by simp))))
        (UScalar.cast .U64 (state.val[9]'(by simp)))) (UScalar.cast .U64 (state.val[10]'(by simp))))
        (UScalar.cast .U64 (state.val[11]'(by simp)))) (UScalar.cast .U64 (state.val[12]'(by simp))))
        (UScalar.cast .U64 (state.val[13]'(by simp)))) (UScalar.cast .U64 (state.val[14]'(by simp))))
        (UScalar.cast .U64 (state.val[15]'(by simp)))
  have hPartLt : part_sum.val < 15 * 2147483647 := by
    have := hSt 1 (by decide); have := hSt 2 (by decide); have := hSt 3 (by decide)
    have := hSt 4 (by decide); have := hSt 5 (by decide); have := hSt 6 (by decide)
    have := hSt 7 (by decide); have := hSt 8 (by decide); have := hSt 9 (by decide)
    have := hSt 10 (by decide); have := hSt 11 (by decide); have := hSt 12 (by decide)
    have := hSt 13 (by decide); have := hSt 14 (by decide); have := hSt 15 (by decide)
    rw [hPartVal]; omega
  have hPartM31 : (part_sum.val : M31) =
      (List.ofFn (fun i : Fin 15 => stateToM31 state i.succ)).foldl (· + ·) 0 := by
    rw [hPartVal]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_succ, Fin.val_zero, Nat.reduceAdd,
      List.foldl_cons, List.foldl_nil, stateToM31, m31ToExact, Nat.cast_add, zero_add]
  set full_sum := U64.wrapping_add part_sum (UScalar.cast .U64 (state.val[0]'(by simp)))
  have hFullVal : full_sum.val = part_sum.val + (state.val[0]'(by simp)).val := by
    have := hSt 0 (by decide)
    dsimp [full_sum]
    rw [u64_add_val_lt (by rw [cast_u64_val]; omega), cast_u64_val]
  have hFullLt : full_sum.val < 16 * 2147483647 := by
    have := hSt 0 (by decide); rw [hFullVal]; omega
  have hFullM31 : (full_sum.val : M31) =
      (List.ofFn (fun i : Fin 15 => stateToM31 state i.succ)).foldl (· + ·) 0 + stateToM31 state 0 := by
    rw [hFullVal, Nat.cast_add, hPartM31]; rfl
  have hLane0 : (U64.wrapping_sub (U64.wrapping_add part_sum (UScalar.cast .U64 aspis_core.field.P))
      (UScalar.cast .U64 (state.val[0]'(by simp)))).val =
      part_sum.val + 2147483647 - (state.val[0]'(by simp)).val := by
    have hPval : (UScalar.cast .U64 aspis_core.field.P).val = 2147483647 := by
      rw [cast_u64_val]; unfold aspis_core.field.P; decide
    have := hSt 0 (by decide)
    have hA := u64_add_val_lt (a := part_sum) (b := UScalar.cast .U64 aspis_core.field.P) (by omega)
    have hS := u64_sub_val_lt (a := U64.wrapping_add part_sum (UScalar.cast .U64 aspis_core.field.P))
      (b := UScalar.cast .U64 (state.val[0]'(by simp))) (by rw [hA, hPval, cast_u64_val]; omega)
    rw [hS, hA, hPval, cast_u64_val]
  obtain ⟨m16, hRed0, hm16c, hm16v⟩ := spec_result (reduce_u62_spec_toM31
    (U64.wrapping_sub (U64.wrapping_add part_sum (UScalar.cast .U64 aspis_core.field.P))
      (UScalar.cast .U64 (state.val[0]'(by simp)))))
  obtain ⟨s1, hUpd0, hs1⟩ := spec_result (Array.update_spec state 0#usize m16 (by simp))
  have hi1 : ∀ j (hj : j < 16), 1 ≤ j → s1.val[j]'(by simp; omega) = state.val[j]'(by simp; omega) :=
    fun j hj hlt => by rw [hs1, set_get_ne state 0#usize m16 j hj (by simp; omega)]
  have hShT : ∀ i : Fin 15, (aspis_statement.poseidon2.INTERNAL_SHIFTS.val[i.val]'(by simp)).val =
      R0P.poseidonInternalShifts i := internal_shifts_eq_r0p
  obtain ⟨m18, s2, hI1, hS0, hR1, hU1, hm18c, hm18v, hs2, hi2⟩ :=
    internal_lane_step_eq state s1 full_sum hFullLt 1#usize 0#usize (by decide) (by decide) 0 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 1 (by decide)) hi1
  obtain ⟨m20, s3, hI2, hS1, hR2, hU2, hm20c, hm20v, hs3, hi3⟩ :=
    internal_lane_step_eq state s2 full_sum hFullLt 2#usize 1#usize (by decide) (by decide) 1 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 2 (by decide)) (fun j hj h => hi2 j hj (by simp at h ⊢; omega))
  obtain ⟨m22, s4, hI3, hS2, hR3, hU3, hm22c, hm22v, hs4, hi4⟩ :=
    internal_lane_step_eq state s3 full_sum hFullLt 3#usize 2#usize (by decide) (by decide) 2 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 3 (by decide)) (fun j hj h => hi3 j hj (by simp at h ⊢; omega))
  obtain ⟨m24, s5, hI4, hS3, hR4, hU4, hm24c, hm24v, hs5, hi5⟩ :=
    internal_lane_step_eq state s4 full_sum hFullLt 4#usize 3#usize (by decide) (by decide) 3 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 4 (by decide)) (fun j hj h => hi4 j hj (by simp at h ⊢; omega))
  obtain ⟨m26, s6, hI5, hS4, hR5, hU5, hm26c, hm26v, hs6, hi6⟩ :=
    internal_lane_step_eq state s5 full_sum hFullLt 5#usize 4#usize (by decide) (by decide) 4 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 5 (by decide)) (fun j hj h => hi5 j hj (by simp at h ⊢; omega))
  obtain ⟨m28, s7, hI6, hS5, hR6, hU6, hm28c, hm28v, hs7, hi7⟩ :=
    internal_lane_step_eq state s6 full_sum hFullLt 6#usize 5#usize (by decide) (by decide) 5 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 6 (by decide)) (fun j hj h => hi6 j hj (by simp at h ⊢; omega))
  obtain ⟨m30, s8, hI7, hS6, hR7, hU7, hm30c, hm30v, hs8, hi8⟩ :=
    internal_lane_step_eq state s7 full_sum hFullLt 7#usize 6#usize (by decide) (by decide) 6 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 7 (by decide)) (fun j hj h => hi7 j hj (by simp at h ⊢; omega))
  obtain ⟨m32, s9, hI8, hS7, hR8, hU8, hm32c, hm32v, hs9, hi9⟩ :=
    internal_lane_step_eq state s8 full_sum hFullLt 8#usize 7#usize (by decide) (by decide) 7 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 8 (by decide)) (fun j hj h => hi8 j hj (by simp at h ⊢; omega))
  obtain ⟨m34, s10, hI9, hS8, hR9, hU9, hm34c, hm34v, hs10, hi10⟩ :=
    internal_lane_step_eq state s9 full_sum hFullLt 9#usize 8#usize (by decide) (by decide) 8 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 9 (by decide)) (fun j hj h => hi9 j hj (by simp at h ⊢; omega))
  obtain ⟨m36, s11, hI10, hS9, hR10, hU10, hm36c, hm36v, hs11, hi11⟩ :=
    internal_lane_step_eq state s10 full_sum hFullLt 10#usize 9#usize (by decide) (by decide) 10 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 10 (by decide)) (fun j hj h => hi10 j hj (by simp at h ⊢; omega))
  obtain ⟨m38, s12, hI11, hS10, hR11, hU11, hm38c, hm38v, hs12, hi12⟩ :=
    internal_lane_step_eq state s11 full_sum hFullLt 11#usize 10#usize (by decide) (by decide) 12 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 11 (by decide)) (fun j hj h => hi11 j hj (by simp at h ⊢; omega))
  obtain ⟨m40, s13, hI12, hS11, hR12, hU12, hm40c, hm40v, hs13, hi13⟩ :=
    internal_lane_step_eq state s12 full_sum hFullLt 12#usize 11#usize (by decide) (by decide) 13 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 12 (by decide)) (fun j hj h => hi12 j hj (by simp at h ⊢; omega))
  obtain ⟨m42, s14, hI13, hS12, hR13, hU13, hm42c, hm42v, hs14, hi14⟩ :=
    internal_lane_step_eq state s13 full_sum hFullLt 13#usize 12#usize (by decide) (by decide) 14 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 13 (by decide)) (fun j hj h => hi13 j hj (by simp at h ⊢; omega))
  obtain ⟨m44, s15, hI14, hS13, hR14, hU14, hm44c, hm44v, hs15, hi15⟩ :=
    internal_lane_step_eq state s14 full_sum hFullLt 14#usize 13#usize (by decide) (by decide) 15 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 14 (by decide)) (fun j hj h => hi14 j hj (by simp at h ⊢; omega))
  obtain ⟨m46, s16, hI15, hS14, hR15, hU15, hm46c, hm46v, hs16, _⟩ :=
    internal_lane_step_eq state s15 full_sum hFullLt 15#usize 14#usize (by decide) (by decide) 16 (by decide) (by unfold aspis_statement.poseidon2.INTERNAL_SHIFTS; decide) (hSt 15 (by decide)) (fun j hj h => hi15 j hj (by simp at h ⊢; omega))
  have hRun : aspis_statement.poseidon2.internal_linear_lazy state = .ok s16 := by
    unfold aspis_statement.poseidon2.internal_linear_lazy
    simp only [hGetSt 0#usize 0 rfl (by decide), hGetSt 1#usize 1 rfl (by decide),
      hGetSt 2#usize 2 rfl (by decide), hGetSt 3#usize 3 rfl (by decide),
      hGetSt 4#usize 4 rfl (by decide), hGetSt 5#usize 5 rfl (by decide),
      hGetSt 6#usize 6 rfl (by decide), hGetSt 7#usize 7 rfl (by decide),
      hGetSt 8#usize 8 rfl (by decide), hGetSt 9#usize 9 rfl (by decide),
      hGetSt 10#usize 10 rfl (by decide), hGetSt 11#usize 11 rfl (by decide),
      hGetSt 12#usize 12 rfl (by decide), hGetSt 13#usize 13 rfl (by decide),
      hGetSt 14#usize 14 rfl (by decide), hGetSt 15#usize 15 rfl (by decide),
      lift, bind_ok]
    have hFoldP : U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
        (UScalar.cast .U64 (state.val[1]'(by simp))) (UScalar.cast .U64 (state.val[2]'(by simp))))
        (UScalar.cast .U64 (state.val[3]'(by simp)))) (UScalar.cast .U64 (state.val[4]'(by simp))))
        (UScalar.cast .U64 (state.val[5]'(by simp)))) (UScalar.cast .U64 (state.val[6]'(by simp))))
        (UScalar.cast .U64 (state.val[7]'(by simp)))) (UScalar.cast .U64 (state.val[8]'(by simp))))
        (UScalar.cast .U64 (state.val[9]'(by simp)))) (UScalar.cast .U64 (state.val[10]'(by simp))))
        (UScalar.cast .U64 (state.val[11]'(by simp)))) (UScalar.cast .U64 (state.val[12]'(by simp))))
        (UScalar.cast .U64 (state.val[13]'(by simp)))) (UScalar.cast .U64 (state.val[14]'(by simp))))
        (UScalar.cast .U64 (state.val[15]'(by simp))) = part_sum := rfl
    have hFoldF : U64.wrapping_add part_sum (UScalar.cast .U64 (state.val[0]'(by simp))) = full_sum := rfl
    rw [hFoldP, hFoldF, hRed0, bind_ok, hUpd0, bind_ok,
      hI1, bind_ok, hS0, bind_ok, hR1, bind_ok, hU1, bind_ok,
      hI2, bind_ok, hS1, bind_ok, hR2, bind_ok, hU2, bind_ok,
      hI3, bind_ok, hS2, bind_ok, hR3, bind_ok, hU3, bind_ok,
      hI4, bind_ok, hS3, bind_ok, hR4, bind_ok, hU4, bind_ok,
      hI5, bind_ok, hS4, bind_ok, hR5, bind_ok, hU5, bind_ok,
      hI6, bind_ok, hS5, bind_ok, hR6, bind_ok, hU6, bind_ok,
      hI7, bind_ok, hS6, bind_ok, hR7, bind_ok, hU7, bind_ok,
      hI8, bind_ok, hS7, bind_ok, hR8, bind_ok, hU8, bind_ok,
      hI9, bind_ok, hS8, bind_ok, hR9, bind_ok, hU9, bind_ok,
      hI10, bind_ok, hS9, bind_ok, hR10, bind_ok, hU10, bind_ok,
      hI11, bind_ok, hS10, bind_ok, hR11, bind_ok, hU11, bind_ok,
      hI12, bind_ok, hS11, bind_ok, hR12, bind_ok, hU12, bind_ok,
      hI13, bind_ok, hS12, bind_ok, hR13, bind_ok, hU13, bind_ok,
      hI14, bind_ok, hS13, bind_ok, hR14, bind_ok, hU14, bind_ok,
      hI15, bind_ok, hS14, bind_ok, hR15, bind_ok, hU15]
  rw [hRun, spec_ok]
  have ⟨hCanOut, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ :=
    set16_spec state s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16
      m16 m18 m20 m22 m24 m26 m28 m30 m32 m34 m36 m38 m40 m42 m44 m46
      hc hm16c hm18c hm20c hm22c hm24c hm26c hm28c hm30c hm32c hm34c hm36c hm38c hm40c hm42c hm44c hm46c
      hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16
  refine ⟨hCanOut, ?_⟩
  rw [hLane0] at hm16v
  funext idx
  fin_cases idx
  · change stateToM31 s16 0 = _
    have := hSt 0 (by decide)
    rw [g0, hm16v, Nat.cast_sub (by omega), Nat.cast_add, hPartM31, m31_char_zero]
    unfold R0P.poseidonInternalLinear
    simp [stateToM31, m31ToExact]
  · change stateToM31 s16 1 = _; rw [g1, hm18v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((1 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨0, by decide⟩ 0 (by decide)
  · change stateToM31 s16 2 = _; rw [g2, hm20v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((2 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨1, by decide⟩ 1 (by decide)
  · change stateToM31 s16 3 = _; rw [g3, hm22v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((3 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨2, by decide⟩ 2 (by decide)
  · change stateToM31 s16 4 = _; rw [g4, hm24v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((4 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨3, by decide⟩ 3 (by decide)
  · change stateToM31 s16 5 = _; rw [g5, hm26v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((5 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨4, by decide⟩ 4 (by decide)
  · change stateToM31 s16 6 = _; rw [g6, hm28v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((6 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨5, by decide⟩ 5 (by decide)
  · change stateToM31 s16 7 = _; rw [g7, hm30v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((7 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨6, by decide⟩ 6 (by decide)
  · change stateToM31 s16 8 = _; rw [g8, hm32v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((8 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨7, by decide⟩ 7 (by decide)
  · change stateToM31 s16 9 = _; rw [g9, hm34v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((9 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨8, by decide⟩ 8 (by decide)
  · change stateToM31 s16 10 = _; rw [g10, hm36v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((10 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨9, by decide⟩ 10 (by decide)
  · change stateToM31 s16 11 = _; rw [g11, hm38v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((11 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨10, by decide⟩ 12 (by decide)
  · change stateToM31 s16 12 = _; rw [g12, hm40v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((12 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨11, by decide⟩ 13 (by decide)
  · change stateToM31 s16 13 = _; rw [g13, hm42v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((13 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨12, by decide⟩ 14 (by decide)
  · change stateToM31 s16 14 = _; rw [g14, hm44v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((14 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨13, by decide⟩ 15 (by decide)
  · change stateToM31 s16 15 = _; rw [g15, hm46v, hFullM31]; unfold R0P.poseidonInternalLinear; simp only [show ¬ ((15 : Fin 16).val = 0) by decide, ↓reduceDIte]; exact internal_lane_eq _ _ ⟨14, by decide⟩ 16 (by decide)

/-! ### Constant Table Agreement (`AspisX2` ↔ `R0P.PoseidonConstants`) -/

theorem external_initial_eq_r0p (r : Fin 4) (l : Fin 16) :
    m31ToExact ((aspis_statement.poseidon2.EXTERNAL_INITIAL.val[r.val]'(by simp [Array.length])).val[l.val]'(by simp [Array.length])) =
      R0P.poseidonExternalInitial r l := by
  fin_cases r <;> fin_cases l <;>
    simp [m31ToExact, aspis_statement.poseidon2.EXTERNAL_INITIAL, R0P.poseidonExternalInitial]

theorem external_final_eq_r0p (r : Fin 4) (l : Fin 16) :
    m31ToExact ((aspis_statement.poseidon2.EXTERNAL_FINAL.val[r.val]'(by simp [Array.length])).val[l.val]'(by simp [Array.length])) =
      R0P.poseidonExternalFinal r l := by
  fin_cases r <;> fin_cases l <;>
    simp [m31ToExact, aspis_statement.poseidon2.EXTERNAL_FINAL, R0P.poseidonExternalFinal]

theorem internal_constants_eq_r0p (r : Fin 14) :
    m31ToExact (aspis_statement.poseidon2.INTERNAL.val[r.val]'(by simp [Array.length])) =
      R0P.poseidonInternalConstants r := by
  fin_cases r <;>
    simp [m31ToExact, aspis_statement.poseidon2.INTERNAL, R0P.poseidonInternalConstants]

/-! ### S-Box Loop & 3-Phase Permutation Refinement -/

theorem sbox_loop0_spec_toM31 (constants : State) (cc : CanonicalWords11 constants)
    (k : Nat) (hk : k ≤ 16) (state : State) (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
      ⟨index3 k (by omega), index3 16 (by decide)⟩ state constants
      ⦃ fun out => CanonicalWords11 out ∧
          ∀ j : Fin 16, stateToM31 out j =
            if j.val < k then stateToM31 state j
            else R0P.poseidonPow5 (stateToM31 state j + stateToM31 constants j) ⦄ := by
  induction hn : (16 - k) generalizing k state with
  | zero =>
    have hkeq : k = 16 := by omega
    subst hkeq
    have hFin : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
        ⟨index3 16 (by decide), index3 16 (by decide)⟩ state constants = .ok state := by
      have hEq16 : index3 16 (by decide) = Usize.ofNat 16 width16_bound3 :=
        UScalar.eq_of_val_eq (by simp [index3])
      rw [hEq16]
      exact sbox_finished3 constants state
    rw [hFin, spec_ok]
    refine ⟨hc, fun j => ?_⟩
    simp [j.isLt]
  | succ m ih =>
    have hlt : k < 16 := by omega
    have hEqEnd : Usize.ofNat 16 width16_bound3 = index3 16 (by decide) :=
      UScalar.eq_of_val_eq (by simp [index3])
    have hEqNext : nextSmall3 (index3 k (by omega)) (by simp; omega) = index3 (k + 1) (by omega) :=
      UScalar.eq_of_val_eq (by simp [nextSmall3, index3])
    have hStep0 := sbox_body3 constants state (index3 k (by omega)) (by simpa using hlt)
      (canon_of_words hc k hlt) (canon_of_words cc k hlt)
    let nextSt : State := Aeneas.Std.Array.set state (index3 k (by omega))
      (pow5Word3 (modWord3 ((state.val[k]'(by simpa using hlt)).val +
        (constants.val[k]'(by simpa using hlt)).val)))
    have hStep : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body constants
        ⟨index3 k (by omega), index3 16 (by decide)⟩ state =
        .ok (.cont (⟨index3 (k + 1) (by omega), index3 16 (by decide)⟩, nextSt)) := by
      simpa only [← hEqEnd, ← hEqNext, nextSt, index_val3] using hStep0
    rw [sbox_continue3 _ _ _ _ _ hStep]
    have hCanNext : CanonicalWords11 nextSt := by
      apply canon_set _ _ _ hc
      unfold pow5Word3
      exact mod_word_canonical3 _
    have hIH := ih (k + 1) (by omega) nextSt hCanNext (by omega)
    apply spec_mono hIH
    intro out ⟨hco, hval⟩
    refine ⟨hco, fun j => ?_⟩
    rw [hval j]
    by_cases hjk : j.val < k
    · have hjk1 : j.val < k + 1 := by omega
      simp only [hjk, hjk1, ↓reduceIte, nextSt, stateToM31, Array.set_val_eq, index_val3]
      rw [List.getElem_set_ne (by omega)]
    · by_cases hjeq : j.val = k
      · have hjk1 : j.val < k + 1 := by omega
        simp only [hjk, hjk1, ↓reduceIte, nextSt, stateToM31, Array.set_val_eq, index_val3]
        simp only [hjeq, List.getElem_set_self]
        rw [pow5Word3_toM31, modWord3_toM31, Nat.cast_add]
        rfl
      · have hjk1 : ¬ j.val < k + 1 := by omega
        simp only [hjk, hjk1, ↓reduceIte, nextSt, stateToM31, Array.set_val_eq, index_val3]
        rw [List.getElem_set_ne (by omega)]

theorem external_round_loop0_spec_toM31 (k : Nat) (hk : k ≤ 4) (state : State)
    (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0
      ⟨index3 k (by omega), index3 4 (by decide)⟩ state
      ⦃ fun out => CanonicalWords11 out ∧
          stateToM31 out =
            ((List.ofFn (fun r : Fin 4 => R0P.poseidonExternalInitial (K := M31) r)).drop k).foldl
              R0P.poseidonFullRound (stateToM31 state) ⦄ := by
  induction hn : (4 - k) generalizing k state with
  | zero =>
    have hkeq : k = 4 := by omega
    subst hkeq
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0
    rw [loop_done3]
    · rw [spec_ok]
      refine ⟨hc, ?_⟩
      simp
    · simp only [uncurry_apply_pair]
      unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0.body
      rw [range_none3 _ (by simp [index3])]
      simp only [bind_ok]
      rfl
  | succ m ih =>
    have hlt : k < 4 := by omega
    have hNext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        ⟨index3 k (by omega), index3 4 (by decide)⟩ =
        .ok (some (index3 k (by omega)), ⟨index3 (k + 1) (by omega), index3 4 (by decide)⟩) := by
      have h := range_next3 ⟨index3 k (by omega), index3 4 (by decide)⟩ (by simp [index3]; omega) (by simp [index3])
      have hEq : nextSmall3 (index3 k (by omega)) (by simp [index3]; omega) = index3 (k + 1) (by omega) :=
        UScalar.eq_of_val_eq (by simp [nextSmall3, index3])
      simpa [hEq] using h
    obtain ⟨cs, hCs, hCsEq⟩ := spec_result (Array.index_usize_spec
      aspis_statement.poseidon2.EXTERNAL_INITIAL (index3 k (by omega)) (by simpa [index3] using hlt))
    have hCsCanon : CanonicalWords11 cs := by
      rw [hCsEq]; exact initial_constants _ (List.getElem_mem _)
    have hSboxSpec := sbox_loop0_spec_toM31 cs hCsCanon 0 (by decide) state hc
    have hSboxRange : ({ start := 0#usize, «end» := 16#usize } : core.ops.range.Range Usize) =
        ⟨index3 0 (by decide), index3 16 (by decide)⟩ := by
      congr 1 <;> exact UScalar.eq_of_val_eq (by simp [index3])
    rw [← hSboxRange] at hSboxSpec
    obtain ⟨st1, hSt1, hSt1Can, hSt1Val⟩ := spec_result hSboxSpec
    obtain ⟨st2, hSt2, hSt2Can, hSt2Val⟩ := spec_result (external_linear_lazy_spec_toM31 st1 hSt1Can)
    have hBody : aspis_statement.poseidon2.permute_optimized_untraced_loop0.body
        ⟨index3 k (by omega), index3 4 (by decide)⟩ state =
        .ok (.cont (⟨index3 (k + 1) (by omega), index3 4 (by decide)⟩, st2)) := by
      unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0.body
      rw [hNext, bind_ok]
      change (do
        let constants ← aspis_statement.poseidon2.EXTERNAL_INITIAL.index_usize (index3 k (by omega))
        let state1 ← aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
          { start := 0#usize, «end» := 16#usize } state constants
        let state2 ← aspis_statement.poseidon2.external_linear_lazy state1
        Result.ok (ControlFlow.cont (({ start := index3 (k + 1) (by omega), «end» := index3 4 (by decide) } : core.ops.range.Range Usize), state2))) = _
      rw [hCs, bind_tc_ok, hSt1, bind_tc_ok, hSt2, bind_tc_ok]
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0
    rw [loop_cont3 _ _ _ (by simpa only [uncurry_apply_pair] using hBody)]
    have hIH := ih (k + 1) (by omega) st2 hSt2Can (by omega)
    apply spec_mono hIH
    intro out ⟨hco, hval⟩
    refine ⟨hco, ?_⟩
    rw [hval]
    have hDrop : (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalInitial (K := M31) r)).drop k =
        R0P.poseidonExternalInitial ⟨k, hlt⟩ ::
          (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalInitial (K := M31) r)).drop (k + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
      simp only [List.getElem_ofFn]
    rw [hDrop, List.foldl_cons]
    congr 1
    rw [hSt2Val]
    unfold R0P.poseidonFullRound
    congr 1
    funext l
    rw [hSt1Val l]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    have hCL : stateToM31 cs l = R0P.poseidonExternalInitial ⟨k, hlt⟩ l := by
      unfold stateToM31
      rw [hCsEq]
      simpa [index_val3] using external_initial_eq_r0p ⟨k, hlt⟩ l
    rw [hCL]

theorem internal_round_loop1_spec_toM31 (k : Nat) (hk : k ≤ 14) (state : State)
    (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop1
      ⟨index3 k (by omega), index3 14 (by decide)⟩ state
      ⦃ fun out => CanonicalWords11 out ∧
          stateToM31 out =
            ((List.ofFn (fun r : Fin 14 => R0P.poseidonInternalConstants (K := M31) r)).drop k).foldl
              R0P.poseidonInternalRound (stateToM31 state) ⦄ := by
  induction hn : (14 - k) generalizing k state with
  | zero =>
    have hkeq : k = 14 := by omega
    subst hkeq
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1
    rw [loop_done3]
    · rw [spec_ok]; exact ⟨hc, by simp⟩
    · simp only [uncurry_apply_pair]
      unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1.body
      rw [range_none3 _ (by simp [index3])]
      simp only [bind_ok]
      rfl
  | succ m ih =>
    have hlt : k < 14 := by omega
    have hNext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        ⟨index3 k (by omega), index3 14 (by decide)⟩ =
        .ok (some (index3 k (by omega)), ⟨index3 (k + 1) (by omega), index3 14 (by decide)⟩) := by
      have h := range_next3 ⟨index3 k (by omega), index3 14 (by decide)⟩ (by simp [index3]; omega) (by simp [index3])
      have hEq : nextSmall3 (index3 k (by omega)) (by simp [index3]; omega) = index3 (k + 1) (by omega) :=
        UScalar.eq_of_val_eq (by simp [nextSmall3, index3])
      simpa [hEq] using h
    obtain ⟨m0, hm0, hm0Eq⟩ := spec_result (Array.index_usize_spec state 0#usize (by simp))
    obtain ⟨c, hcGet, hcEq⟩ := spec_result (Array.index_usize_spec
      aspis_statement.poseidon2.INTERNAL (index3 k (by omega)) (by simpa [index3] using hlt))
    have hcCan : Canon c := by rw [hcEq]; exact internal_constants _ (List.getElem_mem _)
    have hm0Can : Canon m0 := by rw [hm0Eq]; exact canon_of_words hc 0 (by decide)
    have hAdd := add_returns3 m0 c hm0Can hcCan
    have hPow := pow5_returns3 (modWord3 (m0.val + c.val)) (mod_word_canonical3 _)
    let v0 := pow5Word3 (modWord3 (m0.val + c.val))
    obtain ⟨st1, hSt1, hSt1Eq⟩ := spec_result (Array.update_spec state 0#usize v0 (by simp))
    have hSt1Can : CanonicalWords11 st1 := by
      rw [hSt1Eq]; exact canon_set _ _ _ hc (mod_word_canonical3 _)
    obtain ⟨st2, hSt2, hSt2Can, hSt2Val⟩ := spec_result (internal_linear_lazy_spec_toM31 st1 hSt1Can)
    have hBody : aspis_statement.poseidon2.permute_optimized_untraced_loop1.body
        ⟨index3 k (by omega), index3 14 (by decide)⟩ state =
        .ok (.cont (⟨index3 (k + 1) (by omega), index3 14 (by decide)⟩, st2)) := by
      unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1.body
      rw [hNext, bind_ok]
      change (do
        let m ← state.index_usize 0#usize
        let m1 ← aspis_statement.poseidon2.INTERNAL.index_usize (index3 k (by omega))
        let m2 ← aspis_core.field.M31.add m m1
        let m3 ← aspis_statement.poseidon2.pow5 m2
        let state1 ← Array.update state 0#usize m3
        let state2 ← aspis_statement.poseidon2.internal_linear_lazy state1
        Result.ok (ControlFlow.cont (({ start := index3 (k + 1) (by omega), «end» := index3 14 (by decide) } : core.ops.range.Range Usize), state2))) = _
      rw [hm0, bind_tc_ok, hcGet, bind_tc_ok, hAdd, bind_tc_ok, hPow, bind_tc_ok, hSt1, bind_tc_ok, hSt2, bind_tc_ok]
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop1
    rw [loop_cont3 _ _ _ (by simpa only [uncurry_apply_pair] using hBody)]
    have hIH := ih (k + 1) (by omega) st2 hSt2Can (by omega)
    apply spec_mono hIH
    intro out ⟨hco, hval⟩
    refine ⟨hco, ?_⟩
    rw [hval]
    have hDrop : (List.ofFn (fun r : Fin 14 => R0P.poseidonInternalConstants (K := M31) r)).drop k =
        R0P.poseidonInternalConstants ⟨k, hlt⟩ ::
          (List.ofFn (fun r : Fin 14 => R0P.poseidonInternalConstants (K := M31) r)).drop (k + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
      simp only [List.getElem_ofFn]
    rw [hDrop, List.foldl_cons]
    congr 1
    rw [hSt2Val]
    unfold R0P.poseidonInternalRound
    congr 1
    funext l
    by_cases hl0 : l = 0
    · subst hl0
      have hCEq : (c.val : M31) = R0P.poseidonInternalConstants ⟨k, hlt⟩ := by
        rw [hcEq]
        simpa [index_val3, m31ToExact] using internal_constants_eq_r0p ⟨k, hlt⟩
      simp only [↓reduceIte, stateToM31, hSt1Eq, Array.set_val_eq, UScalar.ofNatCore_val_eq,
        Fin.val_zero, List.getElem_set_self, v0]
      rw [pow5Word3_toM31, modWord3_toM31, Nat.cast_add, hCEq, hm0Eq]
      rfl
    · have hlne : l.val ≠ 0 := fun h => hl0 (Fin.ext h)
      simp only [hl0, ↓reduceIte, stateToM31, hSt1Eq, Array.set_val_eq, UScalar.ofNatCore_val_eq]
      rw [List.getElem_set_ne (by omega)]

theorem external_round_loop2_spec_toM31 (k : Nat) (hk : k ≤ 4) (state : State)
    (hc : CanonicalWords11 state) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop2
      ⟨index3 k (by omega), index3 4 (by decide)⟩ state
      ⦃ fun out => CanonicalWords11 out ∧
          stateToM31 out =
            ((List.ofFn (fun r : Fin 4 => R0P.poseidonExternalFinal (K := M31) r)).drop k).foldl
              R0P.poseidonFullRound (stateToM31 state) ⦄ := by
  induction hn : (4 - k) generalizing k state with
  | zero =>
    have hkeq : k = 4 := by omega
    subst hkeq
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2
    rw [loop_done3]
    · rw [spec_ok]; exact ⟨hc, by simp⟩
    · simp only [uncurry_apply_pair]
      unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2.body
      rw [range_none3 _ (by simp [index3])]
      simp only [bind_ok]
      rfl
  | succ m ih =>
    have hlt : k < 4 := by omega
    have hNext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
        ⟨index3 k (by omega), index3 4 (by decide)⟩ =
        .ok (some (index3 k (by omega)), ⟨index3 (k + 1) (by omega), index3 4 (by decide)⟩) := by
      have h := range_next3 ⟨index3 k (by omega), index3 4 (by decide)⟩ (by simp [index3]; omega) (by simp [index3])
      have hEq : nextSmall3 (index3 k (by omega)) (by simp [index3]; omega) = index3 (k + 1) (by omega) :=
        UScalar.eq_of_val_eq (by simp [nextSmall3, index3])
      simpa [hEq] using h
    obtain ⟨cs, hCs, hCsEq⟩ := spec_result (Array.index_usize_spec
      aspis_statement.poseidon2.EXTERNAL_FINAL (index3 k (by omega)) (by simpa [index3] using hlt))
    have hCsCanon : CanonicalWords11 cs := by
      rw [hCsEq]; exact final_constants _ (List.getElem_mem _)
    have hSboxSpec := sbox_loop0_spec_toM31 cs hCsCanon 0 (by decide) state hc
    have hSboxRange : ({ start := 0#usize, «end» := 16#usize } : core.ops.range.Range Usize) =
        ⟨index3 0 (by decide), index3 16 (by decide)⟩ := by
      congr 1 <;> exact UScalar.eq_of_val_eq (by simp [index3])
    rw [← hSboxRange, ← sbox_loops_same3] at hSboxSpec
    obtain ⟨st1, hSt1, hSt1Can, hSt1Val⟩ := spec_result hSboxSpec
    obtain ⟨st2, hSt2, hSt2Can, hSt2Val⟩ := spec_result (external_linear_lazy_spec_toM31 st1 hSt1Can)
    have hBody : aspis_statement.poseidon2.permute_optimized_untraced_loop2.body
        ⟨index3 k (by omega), index3 4 (by decide)⟩ state =
        .ok (.cont (⟨index3 (k + 1) (by omega), index3 4 (by decide)⟩, st2)) := by
      unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2.body
      rw [hNext, bind_ok]
      change (do
        let constants ← aspis_statement.poseidon2.EXTERNAL_FINAL.index_usize (index3 k (by omega))
        let state1 ← aspis_statement.poseidon2.permute_optimized_untraced_loop2_loop0
          { start := 0#usize, «end» := 16#usize } state constants
        let state2 ← aspis_statement.poseidon2.external_linear_lazy state1
        Result.ok (ControlFlow.cont (({ start := index3 (k + 1) (by omega), «end» := index3 4 (by decide) } : core.ops.range.Range Usize), state2))) = _
      rw [hCs, bind_tc_ok, hSt1, bind_tc_ok, hSt2, bind_tc_ok]
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop2
    rw [loop_cont3 _ _ _ (by simpa only [uncurry_apply_pair] using hBody)]
    have hIH := ih (k + 1) (by omega) st2 hSt2Can (by omega)
    apply spec_mono hIH
    intro out ⟨hco, hval⟩
    refine ⟨hco, ?_⟩
    rw [hval]
    have hDrop : (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalFinal (K := M31) r)).drop k =
        R0P.poseidonExternalFinal ⟨k, hlt⟩ ::
          (List.ofFn (fun r : Fin 4 => R0P.poseidonExternalFinal (K := M31) r)).drop (k + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
      simp only [List.getElem_ofFn]
    rw [hDrop, List.foldl_cons]
    congr 1
    rw [hSt2Val]
    unfold R0P.poseidonFullRound
    congr 1
    funext l
    rw [hSt1Val l]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    have hCL : stateToM31 cs l = R0P.poseidonExternalFinal ⟨k, hlt⟩ l := by
      unfold stateToM31
      rw [hCsEq]
      simpa [index_val3] using external_final_eq_r0p ⟨k, hlt⟩ l
    rw [hCL]

/-- **Exact Symbolic Poseidon2 Permutation Refinement (`permute_optimized_untraced_toM31`)**:
For every canonical 16-word `AspisX2` state, `permute_optimized_untraced` agrees with
`R0P.poseidonPermutation` over `M31Exact`! Zero kernel Poseidon2 reduction. -/
theorem permute_optimized_untraced_toM31 (state out : State)
    (hc : CanonicalWords11 state)
    (h : aspis_statement.poseidon2.permute_optimized_untraced state = .ok out) :
    CanonicalWords11 out ∧ stateToM31 out = R0P.poseidonPermutation (stateToM31 state) := by
  obtain ⟨st1, hSt1, hSt1Can, hSt1Val⟩ := spec_result (external_linear_lazy_spec_toM31 state hc)
  have hLen4 : Slice.len (Array.to_slice aspis_statement.poseidon2.EXTERNAL_INITIAL) = index3 4 (by decide) :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.to_slice, index3])
  have hLen14 : Slice.len (Array.to_slice aspis_statement.poseidon2.INTERNAL) = index3 14 (by decide) :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.to_slice, index3])
  have hLen4f : Slice.len (Array.to_slice aspis_statement.poseidon2.EXTERNAL_FINAL) = index3 4 (by decide) :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.to_slice, index3])
  have hZero : (0#usize : Usize) = index3 0 (by decide) :=
    UScalar.eq_of_val_eq (by simp [index3])
  obtain ⟨st2, hSt2, hSt2Can, hSt2Val⟩ := spec_result (external_round_loop0_spec_toM31 0 (by decide) st1 hSt1Can)
  obtain ⟨st3, hSt3, hSt3Can, hSt3Val⟩ := spec_result (internal_round_loop1_spec_toM31 0 (by decide) st2 hSt2Can)
  obtain ⟨st4, hSt4, hSt4Can, hSt4Val⟩ := spec_result (external_round_loop2_spec_toM31 0 (by decide) st3 hSt3Can)
  have hRun : aspis_statement.poseidon2.permute_optimized_untraced state = .ok st4 := by
    unfold aspis_statement.poseidon2.permute_optimized_untraced
    simp only [lift, bind_ok, hSt1, hLen4, hLen14, hLen4f, hZero, hSt2, hSt3, hSt4]
  have hEq : out = st4 := Result.ok_injective (h.symm.trans hRun)
  subst hEq
  refine ⟨hSt4Can, ?_⟩
  simp only [List.drop_zero] at hSt2Val hSt3Val hSt4Val
  rw [hSt4Val, hSt3Val, hSt2Val, hSt1Val]
  rfl

/-! ## 3. High-Level Pool Hash & Forest Bridges (`poolCompress`, `poolEmptyLeaf`, `noteCommitment`) -/

/-- Exact Pool Poseidon2 compression function (verbatim from M-F1-6 `E2EForestCarriedBorrow.lean`). -/
def poolCompress (left right : Digest12) : Digest12 :=
  if h : ∃ out, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok out then
    Classical.choose h
  else
    AspisRefine.PoolHash2.zeroDigest

/-- Exact Pool empty pair leaf (verbatim from M-F1-6 `E2EForestCarriedBorrow.lean`). -/
def poolEmptyLeaf : Digest12 := chain3 1

theorem poolCompress_spec (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok (poolCompress left right) ∧
    CanonicalWords11 (poolCompress left right) := by
  obtain ⟨out, hEq, hCanon⟩ := tree_parent_success left right hl hr
  have hEx : ∃ o, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok o := ⟨out, hEq⟩
  have hDef : poolCompress left right = Classical.choose hEx := dif_pos hEx
  have hSame : Classical.choose hEx = out := Result.ok_injective ((Classical.choose_spec hEx).symm.trans hEq)
  rw [hDef, hSame]
  exact ⟨hEq, hCanon⟩

theorem poolCompress_eq_of_ok {left right out : Digest12}
    (h : aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok out) :
    poolCompress left right = out := by
  have hEx : ∃ o, aspis_statement.pool_v1.format.pool_v1_tree_parent left right = .ok o := ⟨out, h⟩
  rw [poolCompress, dif_pos hEx]
  exact Result.ok_injective ((Classical.choose_spec hEx).symm.trans h)

theorem poolCompress_toM31 (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    digest12ToM31 (poolCompress left right) =
      nodeCompress (digest12ToM31 left) (digest12ToM31 right) := by
  have hCompCan : CanonicalWords11 (compressionInput3 left right) := by
    unfold compressionInput3
    apply canon_set _ _ _ _ (mod_word_canonical3 _)
    intro x hx
    simp only [Array.make_val, List.mem_append] at hx
    rcases hx with hxL | hxR
    · exact hl x hxL
    · exact hr x hxR
  obtain ⟨out, hPerm, _⟩ := permutation_success (compressionInput3 left right) hCompCan
  have hTree := compression_from_cell3 left right out hl hr hPerm
  rw [poolCompress_eq_of_ok hTree]
  have ⟨_, hM31⟩ := permute_optimized_untraced_toM31 (compressionInput3 left right) out hCompCan hPerm
  have hTweak : ((1095962629 : Nat) : M31) = -(1051521018 : M31) := by
    have hSum : ((1095962629 : Nat) : M31) + ((1051521018 : Nat) : M31) = 0 := by
      rw [← Nat.cast_add]
      have hN : (1095962629 : Nat) + 1051521018 = 2147483647 := by decide
      rw [hN, m31_char_zero]
    linear_combination hSum
  have hTwVal : aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val = 1095962629 := by
    unfold aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK; decide
  have hInEq : stateToM31 (compressionInput3 left right) =
      (fun l : Fin 16 =>
        if h : l.val < 8 then digest12ToM31 left ⟨l.val, h⟩
        else if l.val = 15 then digest12ToM31 right 7 - (1051521018 : M31)
        else digest12ToM31 right ⟨l.val - 8, by omega⟩) := by
    funext l
    by_cases h15 : l.val = 15
    · simp only [h15, ↓reduceIte, stateToM31, compressionInput3,
        Array.set_val_eq, index_val3, List.getElem_set_self, hTwVal, digest12ToM31]
      rw [modWord3_toM31, Nat.cast_add, hTweak]
      simp only [show ¬ (15 < 8) by decide, ↓reduceDIte, m31ToExact]
      have hR7 : (right.val[7]'(by simp)) = (right.val[(7 : Fin 8).val]'(by simp)) := rfl
      rw [hR7]; ring
    · simp only [stateToM31, compressionInput3, Array.set_val_eq, index_val3,
        List.getElem_set_ne (by omega : 15 ≠ l.val), Array.make_val]
      by_cases h8 : l.val < 8
      · simp only [h8, ↓reduceDIte, digest12ToM31]
        congr 1
        exact List.getElem_append_left (by simp; omega)
      · simp only [h8, h15, ↓reduceDIte, ↓reduceIte, digest12ToM31]
        congr 1
        rw [List.getElem_append_right (by simp; omega)]
        simp
  funext i
  unfold digest12ToM31 firstDigest3 nodeCompress digestOf
  have hFi : (Array.make 8#usize [out.val[0], out.val[1], out.val[2], out.val[3],
      out.val[4], out.val[5], out.val[6], out.val[7]]).val[i.val] = out.val[i.val] := by
    fin_cases i <;> rfl
  rw [hFi]
  have hStep : m31ToExact out.val[i.val] = stateToM31 out ⟨i.val, by omega⟩ := rfl
  rw [hStep, hM31, hInEq]
  rfl

theorem poolEmptyLeaf_canon : CanonicalWords11 poolEmptyLeaf :=
  chain_canonical3 1 (by decide)

theorem poolEmptyLeaf_toM31 : digest12ToM31 poolEmptyLeaf = emptyLeaf := by
  have hZ0 : chain3 0 = AspisRefine.PoolHash2.zeroDigest := by
    rw [chain_at_00_3]
    apply Aeneas.Std.Array.ext
    unfold chain_00 AspisRefine.PoolHash2.zeroDigest aspis_core.field.M31.ZERO
    decide
  have hEq : poolEmptyLeaf = poolCompress AspisRefine.PoolHash2.zeroDigest AspisRefine.PoolHash2.zeroDigest := by
    unfold poolEmptyLeaf
    rw [← hZ0]
    exact (poolCompress_eq_of_ok (checked_chain_nat3 0 (by omega))).symm
  rw [hEq, poolCompress_toM31 _ _ zero_canonical zero_canonical, digest12ToM31_zeroDigest]
  rfl

theorem emptyNode_pool_canon (d : Nat) :
    CanonicalWords11 (emptyNode poolCompress poolEmptyLeaf d) := by
  induction d with
  | zero => exact poolEmptyLeaf_canon
  | succ d ih => exact (poolCompress_spec _ _ ih ih).2

theorem emptyNode_pool_toM31 (d : Nat) :
    digest12ToM31 (emptyNode poolCompress poolEmptyLeaf d) =
      emptyNode nodeCompress emptyLeaf d := by
  induction d with
  | zero => exact poolEmptyLeaf_toM31
  | succ d ih =>
    unfold emptyNode
    rw [poolCompress_toM31 _ _ (emptyNode_pool_canon d) (emptyNode_pool_canon d), ih]

theorem subtreeAt_pool_canon (d start : Nat) (leaves : List Digest12)
    (hCan : ∀ x ∈ leaves, CanonicalWords11 x) :
    CanonicalWords11 (subtreeAt poolCompress poolEmptyLeaf d start leaves) := by
  induction d generalizing start with
  | zero =>
    unfold subtreeAt
    by_cases h : start < leaves.length
    · simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hCan _ (List.getElem_mem h)
    · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact poolEmptyLeaf_canon
  | succ d ih =>
    unfold subtreeAt
    exact (poolCompress_spec _ _ (ih start) (ih (start + 2 ^ d))).2

theorem subtreeAt_pool_toM31 (d start : Nat) (leaves : List Digest12)
    (hCan : ∀ x ∈ leaves, CanonicalWords11 x) :
    digest12ToM31 (subtreeAt poolCompress poolEmptyLeaf d start leaves) =
      subtreeAt nodeCompress emptyLeaf d start (leaves.map digest12ToM31) := by
  induction d generalizing start with
  | zero =>
    unfold subtreeAt
    by_cases h : start < leaves.length
    · have hm : start < (leaves.map digest12ToM31).length := by simpa using h
      simp [List.getD, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hm]
    · have hm : (leaves.map digest12ToM31).length ≤ start := by simpa using Nat.le_of_not_lt h
      simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_eq_none hm,
        poolEmptyLeaf_toM31]
  | succ d ih =>
    unfold subtreeAt
    rw [poolCompress_toM31 _ _ (subtreeAt_pool_canon d start leaves hCan)
        (subtreeAt_pool_canon d (start + 2 ^ d) leaves hCan), ih start, ih (start + 2 ^ d)]

/-- Exact refinement from `AspisX2`'s 8-lane depth-20 forest root to `E2EUtxoConservation`'s
`forestGlobalRoot nodeCompress emptyLeaf`! -/
theorem forestGlobalRoot_pool_toM31 (laneLeaves : Fin 8 → List Digest12)
    (hCan : ∀ (i : Fin 8) (d : Digest12), d ∈ laneLeaves i → CanonicalWords11 d) :
    digest12ToM31 (forestGlobalRoot poolCompress poolEmptyLeaf laneLeaves) =
      forestGlobalRoot nodeCompress emptyLeaf (fun i => (laneLeaves i).map digest12ToM31) := by
  unfold forestGlobalRoot forestSuperRoot
  have hLaneCan : ∀ i : Fin 8,
      CanonicalWords11 (subtreeAt poolCompress poolEmptyLeaf 20 0 (laneLeaves i)) :=
    fun i => subtreeAt_pool_canon 20 0 (laneLeaves i) (hCan i)
  have c01 := (poolCompress_spec _ _ (hLaneCan ⟨0, by decide⟩) (hLaneCan ⟨1, by decide⟩)).2
  have c23 := (poolCompress_spec _ _ (hLaneCan ⟨2, by decide⟩) (hLaneCan ⟨3, by decide⟩)).2
  have c45 := (poolCompress_spec _ _ (hLaneCan ⟨4, by decide⟩) (hLaneCan ⟨5, by decide⟩)).2
  have c67 := (poolCompress_spec _ _ (hLaneCan ⟨6, by decide⟩) (hLaneCan ⟨7, by decide⟩)).2
  have c0123 := (poolCompress_spec _ _ c01 c23).2
  have c4567 := (poolCompress_spec _ _ c45 c67).2
  rw [poolCompress_toM31 _ _ c0123 c4567,
      poolCompress_toM31 _ _ c01 c23,
      poolCompress_toM31 _ _ c45 c67,
      poolCompress_toM31 _ _ (hLaneCan ⟨0, by decide⟩) (hLaneCan ⟨1, by decide⟩),
      poolCompress_toM31 _ _ (hLaneCan ⟨2, by decide⟩) (hLaneCan ⟨3, by decide⟩),
      poolCompress_toM31 _ _ (hLaneCan ⟨4, by decide⟩) (hLaneCan ⟨5, by decide⟩),
      poolCompress_toM31 _ _ (hLaneCan ⟨6, by decide⟩) (hLaneCan ⟨7, by decide⟩)]
  simp only [subtreeAt_pool_toM31 20 0 _ (hCan _)]

theorem single_output_leaf_digest_toM31 (commitment leaf : Digest12)
    (w : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1)
    (hc : CanonicalWords11 commitment)
    (hS : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output commitment = .ok (.Ok w))
    (hL : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest w = .ok (.Ok leaf)) :
    CanonicalWords11 leaf ∧
    digest12ToM31 leaf = nodeCompress (digest12ToM31 commitment) UtxoConservation.zeroDigest := by
  obtain ⟨w0, hS0, leaf0, hL0, hLeafCan⟩ := single_output_success commitment hc
  have hwEq : w = w0 := core.result.Result.Ok.inj (Result.ok_injective (hS.symm.trans hS0))
  subst hwEq
  have hLeafEq : leaf = leaf0 := core.result.Result.Ok.inj (Result.ok_injective (hL.symm.trans hL0))
  subst hLeafEq
  refine ⟨hLeafCan, ?_⟩
  have hw0 : w = singleLeaf commitment := by
    unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.single_output at hS0
    have hv := single_validate commitment hc
    dsimp only [singleLeaf, AspisRefine.PoolHash2.zeroDigest] at hv
    simp only [hv, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at hS0
    exact (core.result.Result.Ok.inj (Result.ok_injective hS0)).symm
  subst hw0
  unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLeafWitnessV1.leaf_digest at hL0
  rw [single_validate commitment hc, bind_ok] at hL0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, singleLeaf, bind_ok] at hL0
  obtain ⟨out, hParent, hRes⟩ := bind_ok_inv _ _ _ hL0
  have hOutEq : out = leaf := core.result.Result.Ok.inj (Result.ok_injective hRes)
  subst hOutEq
  rw [← poolCompress_eq_of_ok hParent, poolCompress_toM31 _ _ hc zero_canonical, digest12ToM31_zeroDigest]

/-! ### Exact Refinement of `pool_v1_note_commitment` → `UtxoConservation.noteCommitment` -/

private theorem push_values' {T : Type} {v out : alloc.vec.Vec T} {x : T}
    (h : alloc.vec.Vec.push v x = .ok out) : out.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [alloc.vec.Vec.from_val, List.concat_eq_append]
  · exact False.elim (fail_not_ok h)

private theorem absorb_loop_toM31 (chunk : Slice aspis_core.field.M31)
    (hl : chunk.val.length ≤ 8) (hc : ∀ x ∈ chunk.val, Canon x)
    (idx : Nat) (hidx : idx ≤ chunk.val.length) (st out : State)
    (hst : CanonicalWords11 st)
    (h : aspis_statement.poseidon2.hash_fields_loop0_loop0
      { iter := { slice := chunk, i := idx }, count := index3 idx (by omega) } st = .ok out) :
    CanonicalWords11 out ∧
    (∀ l : Fin 16, stateToM31 out l =
      if hlt : idx ≤ l.val ∧ l.val < chunk.val.length then
        stateToM31 st l + m31ToExact (chunk.val[l.val]'hlt.2)
      else stateToM31 st l) := by
  induction hn : (chunk.val.length - idx) generalizing idx st with
  | zero =>
    have hEq : idx = chunk.val.length := by omega
    subst hEq
    have hBody : aspis_statement.poseidon2.hash_fields_loop0_loop0.body
        { iter := { slice := chunk, i := chunk.val.length }, count := index3 chunk.val.length (by omega) } st =
        .ok (.done st) := by
      unfold aspis_statement.poseidon2.hash_fields_loop0_loop0.body
      have hLenEq : (Slice.len chunk).val = chunk.val.length := rfl
      have hEnum : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31)
          { iter := { slice := chunk, i := chunk.val.length }, count := index3 chunk.val.length (by omega) } =
          .ok (none, { iter := { slice := chunk, i := chunk.val.length }, count := index3 chunk.val.length (by omega) }) := by
        simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
          hLenEq, lt_irrefl, ↓reduceDIte, bind_ok]
        rfl
      rw [hEnum, bind_ok]
      rfl
    unfold aspis_statement.poseidon2.hash_fields_loop0_loop0 at h
    rw [loop_done3 _ _ _ (by simpa only [uncurry_apply_pair] using hBody)] at h
    have hOutEq := Result.ok_injective h
    subst hOutEq
    refine ⟨hst, fun l => ?_⟩
    have hNo : ¬ (chunk.val.length ≤ l.val ∧ l.val < chunk.val.length) := by omega
    simp [hNo]
  | succ m ih =>
    have hlt : idx < chunk.val.length := by omega
    have hlt16 : idx < 16 := by omega
    have hAddCount : (index3 idx (by omega) + 1#usize : Result Usize) = Result.ok (index3 (idx + 1) (by omega)) := by
      obtain ⟨r, hr, hrVal⟩ := spec_result (Usize.add_spec (x := index3 idx (by omega)) (y := 1#usize) (by
        have hs := (20#usize).hSize; simp only [index_val3, UScalar.ofNatCore_val_eq]; scalar_tac))
      have hEq : r = index3 (idx + 1) (by omega) := UScalar.eq_of_val_eq (by simpa [index3] using hrVal)
      rwa [← hEq]
    obtain ⟨cur, hCur, hCurEq⟩ := spec_result (Array.index_usize_spec st (index3 idx (by omega)) (by simp [index3]; omega))
    have hCurCan : Canon cur := by rw [hCurEq]; exact canon_of_words hst idx hlt16
    have hWordCan : Canon (chunk.val[idx]'hlt) := hc _ (List.getElem_mem hlt)
    have hAdd := add_returns3 cur (chunk.val[idx]'hlt) hCurCan hWordCan
    let v := modWord3 (cur.val + (chunk.val[idx]'hlt).val)
    obtain ⟨st1, hSt1, hSt1Eq⟩ := spec_result (Array.update_spec st (index3 idx (by omega)) v (by simp [index3]; omega))
    have hBody : aspis_statement.poseidon2.hash_fields_loop0_loop0.body
        { iter := { slice := chunk, i := idx }, count := index3 idx (by omega) } st =
        .ok (.cont ({ iter := { slice := chunk, i := idx + 1 }, count := index3 (idx + 1) (by omega) }, st1)) := by
      unfold aspis_statement.poseidon2.hash_fields_loop0_loop0.body
      have hLenEq : (Slice.len chunk).val = chunk.val.length := rfl
      have hEnum : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31)
          { iter := { slice := chunk, i := idx }, count := index3 idx (by omega) } =
          .ok (some (index3 idx (by omega), chunk.val[idx]'hlt),
               { iter := { slice := chunk, i := idx + 1 }, count := index3 (idx + 1) (by omega) }) := by
        simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
          hLenEq, hlt, ↓reduceDIte, bind_ok, hAddCount]
        rfl
      rw [hEnum, bind_ok]
      change (do
        let m ← Array.index_usize st (index3 idx (by omega))
        let m1 ← aspis_core.field.M31.add m (chunk.val[idx]'hlt)
        let a ← Array.update st (index3 idx (by omega)) m1
        Result.ok (ControlFlow.cont (({ iter := { slice := chunk, i := idx + 1 }, count := index3 (idx + 1) (by omega) } : WordEnum2), a))) = _
      rw [hCur, bind_tc_ok, hAdd, bind_tc_ok, hSt1, bind_tc_ok]
    unfold aspis_statement.poseidon2.hash_fields_loop0_loop0 at h
    rw [loop_cont3 _ _ _ (by simpa only [uncurry_apply_pair] using hBody)] at h
    have hSt1Can : CanonicalWords11 st1 := by rw [hSt1Eq]; exact canon_set _ _ _ hst (mod_word_canonical3 _)
    obtain ⟨hOutCan, hOutVal⟩ := ih (idx + 1) (by omega) st1 hSt1Can h (by omega)
    refine ⟨hOutCan, fun l => ?_⟩
    rw [hOutVal l]
    by_cases hle : l.val = idx
    · have hCond1 : ¬ (idx + 1 ≤ l.val ∧ l.val < chunk.val.length) := by omega
      have hCond2 : idx ≤ l.val ∧ l.val < chunk.val.length := by omega
      simp only [hCond1, hCond2, ↓reduceDIte]
      unfold stateToM31
      simp only [hSt1Eq, Array.set_val_eq, index_val3, hle, List.getElem_set_self, v]
      rw [modWord3_toM31, Nat.cast_add, hCurEq]
      have hCurAt : st.val[(index3 idx (by omega)).val]'(by simp [index3]; omega) =
          st.val[idx]'(by simp; omega) := by
        simp only [index_val3]
      rw [hCurAt]
      simp only [show ¬ (idx + 1 ≤ idx ∧ True) by omega, show (True ∧ True) from ⟨trivial, trivial⟩,
        ↓reduceDIte]
      rfl
    · by_cases hlt' : idx ≤ l.val ∧ l.val < chunk.val.length
      · have hCond1 : idx + 1 ≤ l.val ∧ l.val < chunk.val.length := by omega
        simp only [hCond1, hlt', ↓reduceDIte, stateToM31, hSt1Eq, Array.set_val_eq, index_val3]
        rw [List.getElem_set_ne (by omega)]
      · have hCond1 : ¬ (idx + 1 ≤ l.val ∧ l.val < chunk.val.length) := by omega
        simp only [hCond1, hlt', ↓reduceDIte, stateToM31, hSt1Eq, Array.set_val_eq, index_val3]
        rw [List.getElem_set_ne (by omega)]

private theorem array_make8_of_state (s : State) (i : Fin 8) :
    (Array.make 8#usize [s.val[(0#usize).val], s.val[(1#usize).val], s.val[(2#usize).val], s.val[(3#usize).val],
        s.val[(4#usize).val], s.val[(5#usize).val], s.val[(6#usize).val], s.val[(7#usize).val]]).val[i.val]'(by simp) =
      s.val[i.val]'(by simp; omega) := by
  fin_cases i <;> rfl

/-- Exact refinement of `AspisX2.aspis_statement.pool_v1.format.pool_v1_note_commitment` to
`E2EUtxoConservation.noteCommitment` over `R0P.poseidonPermutation` and `M31Exact`
(under `FieldProjection2`, the exact slice-chunks iterator projection used by `AspisPoolHashNote2.lean`). -/
theorem pool_v1_note_commitment_toM31
    (view : AspisContracts.CoreSliceIteratorModel.FieldView2)
    (proj : AspisContracts.CoreSliceIteratorModel.FieldProjection2 view)
    (owner salt out : Digest12) (amount asset : U32)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt)
    (ha : Canon amount) (ht : Canon asset)
    (h : aspis_statement.pool_v1.format.pool_v1_note_commitment owner amount asset salt = .ok out) :
    CanonicalWords11 out ∧
    digest12ToM31 out =
      noteCommitment (digest12ToM31 owner) (m31ToExact amount) (m31ToExact asset) (digest12ToM31 salt) := by
  unfold aspis_statement.pool_v1.format.pool_v1_note_commitment aspis_statement.spend.note_commitment at h
  dsimp only at h
  obtain ⟨v1, hv1, hv1Val⟩ := spec_result (append_digest_spec
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 18#usize) owner (by simp [alloc.vec.Vec.with_capacity]))
  rw [hv1, bind_ok] at h
  obtain ⟨v2, hv2, hv2Val⟩ := bind_ok_inv _ _ _ h
  have hv2Eq : v2.val = owner.val ++ [amount] := by
    rw [push_values' hv2, hv1Val]; simp [alloc.vec.Vec.with_capacity]
  obtain ⟨v3, hv3, hv3Val⟩ := bind_ok_inv _ _ _ hv2Val
  have hv3Eq : v3.val = owner.val ++ [amount, asset] := by
    rw [push_values' hv3, hv2Eq]; simp
  obtain ⟨v4, hv4, hv4Val⟩ := spec_result (append_digest_spec v3 salt (by simp [hv3Eq]))
  rw [hv4, bind_ok] at hv3Val
  have hInList : (alloc.vec.Vec.deref v4).val = owner.val ++ [amount, asset] ++ salt.val := by
    simp [alloc.vec.Vec.deref, hv4Val, hv3Eq]
  have hInLen : (alloc.vec.Vec.deref v4).val.length = 18 := by simp [hInList]
  have hInCan : ∀ x ∈ (alloc.vec.Vec.deref v4).val, Canon x := by
    intro x hx
    rw [hInList] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h1 | rfl | rfl) | h2
    · exact ho x h1
    · exact ha
    · exact ht
    · exact hs x h2
  -- Unfold `hash_fields`
  unfold aspis_statement.poseidon2.hash_fields aspis_statement.poseidon2.RATE at hv3Val
  dsimp only at hv3Val
  obtain ⟨st1, hSt1, hSt1Eq⟩ := spec_result (Array.update_spec
    (Array.repeat 16#usize aspis_core.field.M31.ZERO) 8#usize aspis_statement.spend.DOMAIN_NOTE (by decide))
  rw [hSt1, bind_ok] at hv3Val
  simp only [lift, bind_ok] at hv3Val
  have hNine : Usize.wrapping_add 8#usize 1#usize = 9#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt]
    · decide
    · have := (9#usize).hSize; scalar_tac
  rw [hNine] at hv3Val
  obtain ⟨⟨_, back⟩, hIdxMut, _, hBack⟩ := spec_result (Array.index_mut_usize_spec st1 9#usize (by simp))
  rw [hIdxMut, bind_ok] at hv3Val
  have hNotEmpty : core.slice.Slice.is_empty (alloc.vec.Vec.deref v4) = .ok false := by
    unfold core.slice.Slice.is_empty
    simp [hInLen]
  simp only [hNotEmpty, bind_ok, Bool.false_eq_true, ↓reduceIte] at hv3Val
  obtain ⟨it0, hChunks, hLoop⟩ := bind_ok_inv _ _ _ hv3Val
  have hView0 : view it0 = ((alloc.vec.Vec.deref v4).val, 8) := proj.1 _ 8#usize it0 (by decide) hChunks
  set stInit := back (UScalar.cast .U32 (Slice.len (alloc.vec.Vec.deref v4)))
  have hInitEq : stInit = Aeneas.Std.Array.set (Aeneas.Std.Array.set (Array.repeat 16#usize 0#u32) 8#usize 0x4153_0003#u32) 9#usize 18#u32 := by
    have hCast18 : UScalar.cast .U32 (Slice.len (alloc.vec.Vec.deref v4)) = 18#u32 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      simp [Slice.len, hInLen, U32.size, UScalar.size, UScalarTy.numBits]
    dsimp [stInit]
    rw [hBack, hSt1Eq, hCast18]
    unfold aspis_core.field.M31.ZERO aspis_statement.spend.DOMAIN_NOTE
    rfl
  have hInitCan : CanonicalWords11 stInit := by
    rw [hInitEq]
    apply canon_set _ _ _ (canon_set _ _ _ _ (by decide)) (by decide)
    intro x hx; have : x = 0#u32 := by simpa [Array.repeat] using hx
    subst this; decide
  have hInitM31 : stateToM31 stInit = spongeInit 0x4153_0003 18 := by
    funext l; rw [hInitEq]; fin_cases l <;>
      simp [stateToM31, spongeInit, m31ToExact, Array.set_val_eq, Array.repeat]
  obtain ⟨stFinal, hLoopEq, hExtract⟩ := bind_ok_inv _ _ _ hLoop
  -- Unroll the 4 iterations of `hash_fields_loop0` (chunks of sizes 8, 8, 2, then none)
  have stepChunk : ∀ (it : core.slice.iter.Chunks aspis_core.field.M31) (st : State)
      (rem : List aspis_core.field.M31) (hne : rem ≠ [])
      (hView : view it = (rem, 8)) (hRemCan : ∀ x ∈ rem, Canon x) (hStCan : CanonicalWords11 st)
      (hRun : aspis_statement.poseidon2.hash_fields_loop0 it st = .ok stFinal),
      ∃ (it' : core.slice.iter.Chunks aspis_core.field.M31) (st' : State),
        view it' = (rem.drop 8, 8) ∧
        CanonicalWords11 st' ∧
        stateToM31 st' = spongeStep (stateToM31 st)
          (fun j : Fin 8 => if hj : j.val < (rem.take 8).length then m31ToExact ((rem.take 8)[j.val]'hj) else 0) ∧
        aspis_statement.poseidon2.hash_fields_loop0 it' st' = .ok stFinal := by
    intro it st rem hne hView hRemCan hStCan hRun
    unfold aspis_statement.poseidon2.hash_fields_loop0 at hRun
    rw [loop.eq_1] at hRun
    obtain ⟨cf, hBody, hAfter⟩ := bind_ok_inv _ _ _ hRun
    simp only [uncurry_apply_pair] at hBody
    unfold aspis_statement.poseidon2.hash_fields_loop0.body at hBody
    obtain ⟨⟨ans, it'⟩, hNext, hRest⟩ := bind_ok_inv _ _ _ hBody
    obtain ⟨hDrop, hSz, hAns⟩ := proj.2 it ans it' (by rw [hView]; omega) hNext
    cases ans with
    | none => rw [hView] at hAns; exact (hne hAns).elim
    | some part =>
      obtain ⟨_, hPartVal⟩ := hAns
      rw [hView] at hPartVal hDrop hSz
      simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default, bind_ok] at hRest
      obtain ⟨stAbs, hAbs, hRest2⟩ := bind_ok_inv _ _ _ hRest
      obtain ⟨stPerm, hPerm, hRest3⟩ := bind_ok_inv _ _ _ hRest2
      have hCfEq : cf = ControlFlow.cont (it', stPerm) := (Result.ok_injective hRest3).symm
      subst hCfEq
      have hPartLen : part.val.length ≤ 8 := by rw [hPartVal]; simp
      have hPartCan : ∀ x ∈ part.val, Canon x := fun x hx =>
        hRemCan x (List.mem_of_mem_take (hPartVal ▸ hx))
      have hAbsZero : ({ iter := { slice := part, i := 0 }, count := 0#usize } : WordEnum2) =
          { iter := { slice := part, i := 0 }, count := index3 0 (by omega) } := by
        congr 1
      rw [hAbsZero] at hAbs
      obtain ⟨hAbsCan, hAbsM31⟩ := absorb_loop_toM31 part hPartLen hPartCan 0 (by omega) st stAbs hStCan hAbs
      obtain ⟨hPermCan, hPermM31⟩ := permute_optimized_untraced_toM31 stAbs stPerm hAbsCan hPerm
      have hView' : view it' = (rem.drop 8, 8) := Prod.ext hDrop hSz
      refine ⟨it', stPerm, hView', hPermCan, ?_, ?_⟩
      · rw [hPermM31]
        unfold spongeStep absorb
        congr 1
        funext l
        rw [hAbsM31 l]
        by_cases hl8 : l.val < 8
        · by_cases hlp : l.val < part.val.length
          · have hlt' : l.val < (rem.take 8).length := by rwa [← hPartVal]
            simp only [hl8, hlp, Nat.zero_le, true_and, ↓reduceDIte]
            congr 1
            simp only [hlt', ↓reduceDIte, hPartVal]
          · have hlt' : ¬ l.val < (rem.take 8).length := by rwa [← hPartVal]
            simp only [hl8, hlp, hlt', Nat.zero_le, true_and, ↓reduceDIte, add_zero]
        · have hlp : ¬ (0 ≤ l.val ∧ l.val < part.val.length) := by omega
          simp only [hl8, hlp, ↓reduceDIte]
      · exact hAfter
  -- Chunk 1: bytes 0..7 = owner
  obtain ⟨it1, stP1, hV1, hC1, hM1, hL1⟩ := stepChunk it0 stInit _ (by simp [hInList]) hView0 hInCan hInitCan hLoopEq
  -- Chunk 2: bytes 8..15 = [amount, asset] ++ salt[0..5]
  have hDrop1 : (alloc.vec.Vec.deref v4).val.drop 8 = [amount, asset] ++ salt.val := by
    rw [hInList, List.append_assoc, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
    simp
  rw [hDrop1] at hV1
  have hCan1 : ∀ x ∈ ([amount, asset] ++ salt.val), Canon x := by
    intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hsx; exact ha; exact ht; exact hs x hsx
  obtain ⟨it2, stP2, hV2, hC2, hM2, hL2⟩ := stepChunk it1 stP1 _ (by simp) hV1 hCan1 hC1 hL1
  -- Chunk 3: bytes 16..17 = salt[6..7]
  have hDrop2 : ([amount, asset] ++ salt.val).drop 8 = salt.val.drop 6 := by
    simp
  rw [hDrop2] at hV2
  have hCan2 : ∀ x ∈ salt.val.drop 6, Canon x := fun x hx => hs x (List.mem_of_mem_drop hx)
  have hNe2 : salt.val.drop 6 ≠ [] := by
    intro hEmpty
    have := congrArg List.length hEmpty
    simp at this
  obtain ⟨it3, stP3, hV3, hC3, hM3, hL3⟩ := stepChunk it2 stP2 _ hNe2 hV2 hCan2 hC2 hL2
  -- Chunk 4: empty → loop done
  have hDrop3 : (salt.val.drop 6).drop 8 = [] := by
    rw [List.drop_eq_nil_iff]; simp
  rw [hDrop3] at hV3
  unfold aspis_statement.poseidon2.hash_fields_loop0 at hL3
  rw [loop.eq_1] at hL3
  obtain ⟨cf3, hBody3, hAfter3⟩ := bind_ok_inv _ _ _ hL3
  simp only [uncurry_apply_pair] at hBody3
  unfold aspis_statement.poseidon2.hash_fields_loop0.body at hBody3
  obtain ⟨⟨ans3, it4⟩, hNext3, hRest3⟩ := bind_ok_inv _ _ _ hBody3
  obtain ⟨_, _, hAns3⟩ := proj.2 it3 ans3 it4 (by rw [hV3]; omega) hNext3
  cases ans3 with
  | some p => rw [hV3] at hAns3; exact (hAns3.1 rfl).elim
  | none =>
    have hCf3Eq : cf3 = ControlFlow.done stP3 := (Result.ok_injective hRest3).symm
    subst hCf3Eq
    have hFinalEq : stP3 = stFinal := Result.ok_injective hAfter3
    subst hFinalEq
    -- Extract final 8 words from `stP3`
    have hGetP : ∀ k : Usize, (hk : k.val < 8) →
        Array.index_usize stP3 k = .ok (stP3.val[k.val]'(by simp; omega)) := fun k hk => by
      obtain ⟨v, hv, rfl⟩ := spec_result (Array.index_usize_spec stP3 k (by simp; omega))
      exact hv
    simp only [hGetP 0#usize (by decide), hGetP 1#usize (by decide), hGetP 2#usize (by decide),
      hGetP 3#usize (by decide), hGetP 4#usize (by decide), hGetP 5#usize (by decide),
      hGetP 6#usize (by decide), hGetP 7#usize (by decide), bind_ok, Result.ok.injEq] at hExtract
    subst hExtract
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact canon_of_words hC3 _ (by decide)
    · have hCh1 : (fun j : Fin 8 =>
          if hj : j.val < ((alloc.vec.Vec.deref v4).val.take 8).length then
            m31ToExact (((alloc.vec.Vec.deref v4).val.take 8)[j.val]'hj)
          else 0) = digest12ToM31 owner := by
        funext j
        have hTk : (alloc.vec.Vec.deref v4).val.take 8 = owner.val := by
          rw [hInList, List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        simp [hTk, digest12ToM31]
      have hCh2 : (fun j : Fin 8 =>
          if hj : j.val < (([amount, asset] ++ salt.val).take 8).length then
            m31ToExact ((([amount, asset] ++ salt.val).take 8)[j.val]'hj)
          else 0) = (fun i : Fin 8 =>
            if i.val = 0 then m31ToExact amount
            else if i.val = 1 then m31ToExact asset
            else digest12ToM31 salt ⟨i.val - 2, by omega⟩) := by
        funext j
        fin_cases j <;> simp [digest12ToM31, List.getElem_take]
      have hCh3 : (fun j : Fin 8 =>
          if hj : j.val < ((salt.val.drop 6).take 8).length then
            m31ToExact (((salt.val.drop 6).take 8)[j.val]'hj)
          else 0) = (fun i : Fin 8 =>
            if h : i.val < 2 then digest12ToM31 salt ⟨i.val + 6, by omega⟩ else 0) := by
        funext j
        fin_cases j <;> simp [digest12ToM31, List.getElem_take, List.getElem_drop]
      rw [hCh1, hInitM31] at hM1
      rw [hCh2, hM1] at hM2
      rw [hCh3, hM2] at hM3
      funext i
      unfold noteCommitment digestOf digest12ToM31
      rw [array_make8_of_state stP3 i]
      exact congrFun hM3 ⟨i.val, by omega⟩

/-! ## 4. Decoder Canonicity & Magic Disjointness (`AS8D` vs `ASQ8`) -/

private theorem try_branch_cont_inv {T E : Type} {r : core.result.Result T E} {v : T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
      core.ops.control_flow.ControlFlow.Continue.injEq] at h
    subst h; rfl
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at h

private theorem from_residual_ok_false {T E1 E2 : Type}
    {inst : core.convert.From E2 E1} {res : core.result.Result Never E1} {v : T}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst res = .ok (.Ok v)) :
    False := by
  cases res with
  | Ok x => cases x
  | Err _ =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    dsimp only at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h2

private theorem map_err_ok_inv' {T E1 E2 F : Type} {inst : core.ops.function.FnOnce F E1 E2}
    {r : core.result.Result T E1} {f : F} {v : T}
    (h : core.result.Result.map_err inst r f = .ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h; rfl
  | Err _ =>
    unfold core.result.Result.map_err at h
    obtain ⟨_, _, h2⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective h2

theorem digest_is_canonical_loop_true_imp (d : Digest12) (k : Nat) (hk : k ≤ 8)
    (h : aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop d (index3 k (by omega)) = .ok true) :
    ∀ j : Nat, k ≤ j → (hj : j < 8) → Canon (d.val[j]'(by simpa using hj)) := by
  induction hn : (8 - k) generalizing k with
  | zero => intro j hkj hj; omega
  | succ m ih =>
    have hlt : k < 8 := by omega
    have hLtIdx : index3 k (by omega) < Slice.len (Array.to_slice d) := by
      change (index3 k (by omega)).val < (Array.to_slice d).val.length
      simp [index3, Array.to_slice, hlt]
    obtain ⟨w, hw, hwEq⟩ := spec_result (Array.index_usize_spec d (index3 k (by omega)) (by simpa [index3] using hlt))
    by_cases hGe : w ≥ aspis_core.field.P
    · have hBody : aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body
          d (index3 k (by omega)) = .ok (.done false) := by
        unfold aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body
        simp only [lift, bind_ok, hLtIdx, ↓reduceIte, hw, hGe]
      unfold aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop at h
      rw [loop_done3 _ _ _ hBody] at h
      cases Result.ok_injective h
    · have hWCan : Canon (d.val[k]'(by simpa using hlt)) := by
        have hwEq' : w = d.val[k]'(by simpa using hlt) := by simpa only [index_val3] using hwEq
        rw [← hwEq']
        have : ¬ (w.val ≥ 2147483647) := by
          simpa [aspis_core.field.P] using hGe
        unfold Canon; omega
      have hNext : Usize.wrapping_add (index3 k (by omega)) 1#usize = index3 (k + 1) (by omega) := by
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt]
        · simp [index3]
        · have := (20#usize).hSize; simp only [index_val3, UScalar.ofNatCore_val_eq]; scalar_tac
      have hBody : aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body
          d (index3 k (by omega)) = .ok (.cont (index3 (k + 1) (by omega))) := by
        unfold aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop.body
        simp only [lift, bind_ok, hLtIdx, ↓reduceIte, hw, hGe, hNext]
      unfold aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical_loop at h
      rw [loop_cont3 _ _ _ hBody] at h
      have hRest := ih (k + 1) (by omega) h (by omega)
      intro j hkj hj
      by_cases hjk : j = k
      · subst hjk; exact hWCan
      · exact hRest j (by omega) hj

theorem digest_is_canonical_true_imp {d : Digest12}
    (h : aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical d = .ok true) :
    CanonicalWords11 d := by
  have hZ : (0#usize : Usize) = index3 0 (by decide) := UScalar.eq_of_val_eq (by simp [index3])
  unfold aspis_statement.pool_v1.pair_forest_accounts.digest_is_canonical at h
  rw [hZ] at h
  have hAll := digest_is_canonical_loop_true_imp d 0 (by decide) h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact hAll j (Nat.zero_le _) (by simpa using hj)

theorem output_lane_canonical_and_lt8 {n : Digest12} {lane : U8}
    (h : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 n = .ok (.Ok lane)) :
    CanonicalWords11 n ∧ lane.val < 8 := by
  unfold aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 at h
  obtain ⟨b, hb, hRest⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false => simp at hRest
  | true =>
    simp only [↓reduceIte] at hRest
    obtain ⟨b0, _, hRest2⟩ := bind_ok_inv _ _ _ hRest
    simp only [lift, bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at hRest2
    subst hRest2
    refine ⟨digest_is_canonical_true_imp hb, ?_⟩
    have hAnd : (b0 &&& 7#u8).val = b0.val &&& 7 := rfl
    rw [hAnd]
    have hLe : b0.val &&& 7 ≤ 7 := Nat.and_le_right
    omega

private theorem slice_eq_magic_take4'
    {bytes s s1 : Slice U8} {magic : Array U8 4#usize}
    (hSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := 4#usize } = .ok s)
    (hMagic : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) magic () = .ok s1)
    (hNe : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s s1 = .ok false) :
    bytes.val.take 4 = magic.val := by
  have hsEq : s.val = bytes.val.take 4 := by
    simp only [core.slice.index.Slice.index] at hSlice
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hSlice
    dsimp only at hSlice
    split at hSlice
    · have he := Result.ok_injective hSlice
      rw [← he]
      simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
    · exact False.elim (fail_not_ok hSlice)
  have hs1Eq : s1.val = magic.val := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice] at hMagic
    have he := Result.ok_injective hMagic
    rw [← he]
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  unfold core.cmp.PartialEq.ne.trait_default at hNe
  change (do let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1; Result.ok (!b)) = .ok false at hNe
  rw [byte_slice_eq3, bind_tc_ok] at hNe
  have hDec : decide (s = s1) = true := by
    have := Result.ok_injective hNe
    cases hd : decide (s = s1) <;> simp_all
  have hsSame : s = s1 := of_decide_eq_true hDec
  exact hsEq.symm.trans ((congrArg Slice.val hsSame).trans hs1Eq)

/-- Any successful `load_terminal_inputs_v1` proves `CanonicalWords11 nullifier`,
`inputs.output_lane.val < 8`, and `data.val.take 4 = "ASQ8"` (`[65, 83, 81, 56]`). -/
theorem load_terminal_inputs_nullifier_canon
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {inputs : pair_forest.TerminalInputsV1} {n : Digest12}
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (hNull : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok n) :
    CanonicalWords11 n ∧ inputs.output_lane.val < 8 := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf, hCf, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf with
  | Break _ => exact (from_residual_ok_false hLoad).elim
  | Continue p =>
    rcases p with ⟨reqBytes, hints⟩
    obtain ⟨r1, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, hCf1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break _ => exact (from_residual_ok_false hLoad).elim
    | Continue val =>
      obtain ⟨b, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      split at hLoad; · cases Result.ok_injective hLoad
      obtain ⟨ai, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      change (if accounts.len ≤ 1#usize then _ else _) = _ at hLoad
      split at hLoad; · cases Result.ok_injective hLoad
      obtain ⟨ai1, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      change (if accounts.len ≤ 2#usize then _ else _) = _ at hLoad
      split at hLoad; · cases Result.ok_injective hLoad
      obtain ⟨ai2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      obtain ⟨r2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      obtain ⟨cf2, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
      cases cf2 with
      | Break _ => exact (from_residual_ok_false hLoad).elim
      | Continue val1 =>
        obtain ⟨r3, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        obtain ⟨cf3, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
        cases cf3 with
        | Break _ => exact (from_residual_ok_false hLoad).elim
        | Continue val2 =>
          obtain ⟨a, ha, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          obtain ⟨r4, hr4, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          obtain ⟨r5, hr5, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          obtain ⟨cf4, hCf4, hLoad⟩ := bind_ok_inv _ _ _ hLoad
          cases cf4 with
          | Break _ => exact (from_residual_ok_false hLoad).elim
          | Continue val3 =>
            have hr4Ok : r4 = .Ok val3 := map_err_ok_inv' (hr5.trans (congrArg Result.ok (try_branch_cont_inv hCf4)))
            rw [hr4Ok] at hr4
            obtain ⟨r6, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            obtain ⟨cf5, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
            cases cf5 with
            | Break _ => exact (from_residual_ok_false hLoad).elim
            | Continue val4 =>
              obtain ⟨r7, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              obtain ⟨cf6, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
              cases cf6 with
              | Break _ => exact (from_residual_ok_false hLoad).elim
              | Continue _ =>
                cases hPub : val.public with
                | PrivateTransfer pt =>
                  simp only [hPub] at hLoad
                  obtain ⟨⟨fee, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  obtain ⟨lim, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  split_ifs at hLoad
                  · cases Result.ok_injective hLoad
                  · have hInEq : inputs = {
                        request := val, hints := hints, master := val1, checkpoint := val2,
                        lane := val4, output_lane := val3, withdrawal := false,
                        has_fee := (fee != 0#u32)
                      } := (core.result.Result.Ok.inj (Result.ok_injective hLoad)).symm
                    rw [hInEq] at hNull ⊢
                    have haEq : a = n := Result.ok_injective (ha.symm.trans hNull)
                    subst haEq
                    exact output_lane_canonical_and_lt8 hr4
                  · cases Result.ok_injective hLoad
                  · cases Result.ok_injective hLoad
                  · have hInEq : inputs = {
                        request := val, hints := hints, master := val1, checkpoint := val2,
                        lane := val4, output_lane := val3, withdrawal := false,
                        has_fee := (fee != 0#u32)
                      } := (core.result.Result.Ok.inj (Result.ok_injective hLoad)).symm
                    rw [hInEq] at hNull ⊢
                    have haEq : a = n := Result.ok_injective (ha.symm.trans hNull)
                    subst haEq
                    exact output_lane_canonical_and_lt8 hr4
                | Withdrawal wd =>
                  simp only [hPub] at hLoad
                  obtain ⟨⟨fee, _⟩, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  obtain ⟨lim, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
                  split_ifs at hLoad
                  · cases Result.ok_injective hLoad
                  · have hInEq : inputs = {
                        request := val, hints := hints, master := val1, checkpoint := val2,
                        lane := val4, output_lane := val3, withdrawal := true,
                        has_fee := (fee != 0#u32)
                      } := (core.result.Result.Ok.inj (Result.ok_injective hLoad)).symm
                    rw [hInEq] at hNull ⊢
                    have haEq : a = n := Result.ok_injective (ha.symm.trans hNull)
                    subst haEq
                    exact output_lane_canonical_and_lt8 hr4

theorem m31_from_le_bytes_canon {bs : Array U8 4#usize} {v : aspis_core.field.M31}
    (h : aspis_core.field.M31.from_le_bytes bs = .ok (some v)) : Canon v := by
  unfold aspis_core.field.M31.from_le_bytes at h
  simp only [lift, bind_ok] at h
  split_ifs at h with hGe
  · cases Result.ok_injective h
  · have hv := Option.some.inj (Result.ok_injective h)
    subst hv
    have : ¬ ((core.num.U32.from_le_bytes bs).val ≥ 2147483647) := by
      simpa [aspis_core.field.P] using hGe
    unfold Canon; omega

theorem decode_digest_canonical_canon {bytes : Array U8 32#usize} {d : Digest12}
    (h : aspis_statement.atomic_statement.decode_digest_canonical bytes = .ok (.Ok d)) :
    CanonicalWords11 d := by
  unfold aspis_statement.atomic_statement.decode_digest_canonical at h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o0, ho0, h⟩ := bind_ok_inv _ _ _ h
  cases o0 with | none => cases Result.ok_injective h | some v0 =>
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o1, ho1, h⟩ := bind_ok_inv _ _ _ h
  cases o1 with | none => cases Result.ok_injective h | some v1 =>
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o2, ho2, h⟩ := bind_ok_inv _ _ _ h
  cases o2 with | none => cases Result.ok_injective h | some v2 =>
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o3, ho3, h⟩ := bind_ok_inv _ _ _ h
  cases o3 with | none => cases Result.ok_injective h | some v3 =>
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o4, ho4, h⟩ := bind_ok_inv _ _ _ h
  cases o4 with | none => cases Result.ok_injective h | some v4 =>
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o5, ho5, h⟩ := bind_ok_inv _ _ _ h
  cases o5 with | none => cases Result.ok_injective h | some v5 =>
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o6, ho6, h⟩ := bind_ok_inv _ _ _ h
  cases o6 with | none => cases Result.ok_injective h | some v6 =>
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o7, ho7, h⟩ := bind_ok_inv _ _ _ h
  cases o7 with | none => cases Result.ok_injective h | some v7 =>
  have hd : d = Array.make 8#usize [v0, v1, v2, v3, v4, v5, v6, v7] :=
    (core.result.Result.Ok.inj (Result.ok_injective h)).symm
  subst hd
  intro x hx
  simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m31_from_le_bytes_canon ho0
  · exact m31_from_le_bytes_canon ho1
  · exact m31_from_le_bytes_canon ho2
  · exact m31_from_le_bytes_canon ho3
  · exact m31_from_le_bytes_canon ho4
  · exact m31_from_le_bytes_canon ho5
  · exact m31_from_le_bytes_canon ho6
  · exact m31_from_le_bytes_canon ho7

private theorem ite_err_inv {P : Prop} [Decidable P] {T E : Type} {e : E}
    {b : Result (core.result.Result T E)} {v : T}
    (h : (if P then Result.ok (core.result.Result.Err e) else b) = Result.ok (core.result.Result.Ok v)) :
    ¬ P ∧ b = Result.ok (core.result.Result.Ok v) := by
  by_cases hp : P
  · rw [if_pos hp] at h; cases Result.ok_injective h
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

/-- Any successful `decode_pair_forest_deposit_instruction_v1` proves `CanonicalWords11 drv.owner_key`,
`CanonicalWords11 drv.salt`, `drv.amount.val < 2^30`, and `data.val.take 4 = "AS8D"`. -/
theorem decode_deposit_canon_and_lt {data : Slice U8} {drv : deposit.DepositRequestV1}
    (h : pair_forest.decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv)) :
    CanonicalWords11 drv.owner_key ∧ CanonicalWords11 drv.salt ∧ drv.amount.val < 2 ^ 30 ∧
      data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8] := by
  unfold pair_forest.decode_pair_forest_deposit_instruction_v1
    deposit_transport.decode_deposit_instruction_with_magic_v1 at h
  obtain ⟨_, h⟩ := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, h⟩ := ite_err_inv h
  obtain ⟨s, hs, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨hB, h⟩ := ite_err_inv h
  have hMagic : data.val.take 4 = pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC.val :=
    slice_eq_magic_take4' hs hs1 (by simpa [hB] using hb)
  have hMagicVal : pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC.val =
      [65#u8, 83#u8, 56#u8, 68#u8] := by
    unfold pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC; decide
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, h⟩ := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, h⟩ := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, h⟩ := ite_err_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf, _, h⟩ := bind_ok_inv _ _ _ h
  cases cf with
  | Break _ => exact (from_residual_ok_false h).elim
  | Continue _ =>
    simp only [lift, bind_ok] at h
    obtain ⟨_, h⟩ := ite_err_inv h
    cases hOpt : Usize.checked_add deposit_transport.INSTRUCTION_PAYLOAD_OFFSET _ with
    | none =>
      rw [hOpt] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      cases Result.ok_injective h
    | some _ =>
      rw [hOpt] at h
      obtain ⟨_, h⟩ := ite_err_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨cf1, _, h⟩ := bind_ok_inv _ _ _ h
      cases cf1 with
      | Break _ => exact (from_residual_ok_false h).elim
      | Continue val1 =>
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_ok_inv _ _ _ h
        cases cf2 with
        | Break _ => exact (from_residual_ok_false h).elim
        | Continue val2 =>
          obtain ⟨r6, hr6, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨r7, hr7, h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨cf3, hCf3, h⟩ := bind_ok_inv _ _ _ h
          cases cf3 with
          | Break _ => exact (from_residual_ok_false h).elim
          | Continue val3 =>
            have hr6Ok : r6 = .Ok val3 := map_err_ok_inv' (hr7.trans (congrArg Result.ok (try_branch_cont_inv hCf3)))
            rw [hr6Ok] at hr6
            obtain ⟨r8, hr8, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨r9, hr9, h⟩ := bind_ok_inv _ _ _ h
            obtain ⟨cf4, hCf4, h⟩ := bind_ok_inv _ _ _ h
            cases cf4 with
            | Break _ => exact (from_residual_ok_false h).elim
            | Continue val4 =>
              have hr8Ok : r8 = .Ok val4 := map_err_ok_inv' (hr9.trans (congrArg Result.ok (try_branch_cont_inv hCf4)))
              rw [hr8Ok] at hr8
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
              obtain ⟨cf5, _, h⟩ := bind_ok_inv _ _ _ h
              cases cf5 with
              | Break _ => exact (from_residual_ok_false h).elim
              | Continue val5 =>
                simp only [lift, bind_ok] at h
                obtain ⟨_, h⟩ := ite_err_inv h
                obtain ⟨lim, hLim, h⟩ := bind_ok_inv _ _ _ h
                obtain ⟨hGe, h⟩ := ite_err_inv h
                obtain ⟨s8, _, h⟩ := bind_ok_inv _ _ _ h
                have hDrv : drv = {
                    owner_key := val3,
                    amount := core.num.U32.from_le_bytes val5,
                    salt := val4,
                    encrypted_note_payload := s8 } :=
                  (core.result.Result.Ok.inj (Result.ok_injective h)).symm
                subst hDrv
                have hLimVal : lim.val = 2 ^ 30 := by
                  have hSh : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
                    unfold aspis_statement.spend.VALUE_LIMIT; rfl
                  have hEq : lim = 1073741824#u32 := Result.ok_injective (hLim.symm.trans hSh)
                  rw [hEq]; decide
                have hAmtLt : (core.num.U32.from_le_bytes val5).val < 2 ^ 30 := by
                  have : ¬ ((core.num.U32.from_le_bytes val5).val ≥ lim.val) := hGe
                  omega
                exact ⟨decode_digest_canonical_canon hr6, decode_digest_canonical_canon hr8,
                  hAmtLt, hMagic.trans hMagicVal⟩

/-- Any successful `load_terminal_inputs_v1` requires `data.val.take 4 = "ASQ8"` (`[65, 83, 81, 56]`). -/
theorem load_terminal_inputs_magic
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {inputs : pair_forest.TerminalInputsV1}
    (hLoad : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] := by
  unfold pair_forest.load_terminal_inputs_v1 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf, hCf, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases cf with
  | Break _ => exact (from_residual_ok_false hLoad).elim
  | Continue p =>
    rcases p with ⟨reqBytes, hints⟩
    have hrOk : r = .Ok (reqBytes, hints) := try_branch_cont_inv hCf
    rw [hrOk] at hr
    obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    obtain ⟨cf1, hCf1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases cf1 with
    | Break _ => exact (from_residual_ok_false hLoad).elim
    | Continue val =>
      have hr1Ok : r1 = .Ok val := try_branch_cont_inv hCf1
      rw [hr1Ok] at hr1
      -- Extract `reqBytes.val = data.val.take n` from `split_pair_forest_terminal_bump_hints_v1`
      unfold pair_forest.split_pair_forest_terminal_bump_hints_v1 at hr
      simp only [lift, bind_ok] at hr
      cases hSub : Usize.checked_sub (Slice.len data) pair_forest.POOL_V1_PAIR_FOREST_TERMINAL_BUMP_HINT_BYTES with
      | none =>
        rw [hSub] at hr
        obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr
        cases Result.ok_injective hr
      | some splitLen =>
        rw [hSub] at hr
        obtain ⟨⟨body, _⟩, hSp, hr⟩ := bind_ok_inv _ _ _ hr
        obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr; obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr
        obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr; obtain ⟨_, _, hr⟩ := bind_ok_inv _ _ _ hr
        have hBodyEq : body = reqBytes :=
          congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective hr))
        subst hBodyEq
        have hBodyTake : body.val = data.val.take splitLen.val := by
          unfold core.slice.Slice.split_at at hSp
          split_ifs at hSp
          · have hPair := Result.ok_injective hSp
            have h1 := congrArg (fun p => p.1.val) hPair.symm
            simpa [Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, List.splitAt_eq] using h1
          · exact False.elim (fail_not_ok hSp)
        -- Extract `reqBytes.val.take 4 = "ASQ8"` and `reqBytes.val.length = 388` from `decode_terminal_request_box_v1`
        unfold pair_forest.decode_terminal_request_box_v1 at hr1
        obtain ⟨rd, hrd, hr1⟩ := bind_ok_inv _ _ _ hr1
        obtain ⟨rd1, hrd1, hr1⟩ := bind_ok_inv _ _ _ hr1
        obtain ⟨cfd, hCfd, hr1⟩ := bind_ok_inv _ _ _ hr1
        cases cfd with
        | Break _ => exact (from_residual_ok_false hr1).elim
        | Continue val0 =>
          have hrdOk : rd = .Ok val0 := map_err_ok_inv' (hrd1.trans (congrArg Result.ok (try_branch_cont_inv hCfd)))
          rw [hrdOk] at hrd
          unfold aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 at hrd
          dsimp only at hrd
          obtain ⟨lenExp, hLenExp, hrd⟩ := bind_ok_inv _ _ _ hrd
          split_ifs at hrd with hNeLen
          · cases Result.ok_injective hrd
          · obtain ⟨s, hs, hrd⟩ := bind_ok_inv _ _ _ hrd
            obtain ⟨s1, hs1, hrd⟩ := bind_ok_inv _ _ _ hrd
            obtain ⟨b, hb, hrd⟩ := bind_ok_inv _ _ _ hrd
            split_ifs at hrd with hB
            · cases Result.ok_injective hrd
            · have hMagic := slice_eq_magic_take4' hs hs1 (by simpa [hB] using hb)
              have hMagicVal : aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC.val =
                  [65#u8, 83#u8, 81#u8, 56#u8] := by
                unfold aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC
                decide
              have hBodyLen : body.val.length ≥ 4 := by
                have hLen388 : lenExp.val = 388 := by
                  unfold aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES at hLenExp
                  unfold aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES at hLenExp
                  obtain ⟨x1, hx1, hLenExp⟩ := bind_ok_inv _ _ _ hLenExp
                  obtain ⟨x2, hx2, hLenExp⟩ := bind_ok_inv _ _ _ hLenExp
                  have hMax388 : 388 ≤ Usize.max := by
                    have := (388#usize).hBounds; scalar_tac
                  have hx1v : x1.val = 96 := by
                    obtain ⟨_, he, hEq⟩ := spec_result (Usize.mul_spec (x := 3#usize) (y := 32#usize) (by
                      simp only [UScalar.ofNatCore_val_eq]; omega))
                    rw [Result.ok_injective (hx1.symm.trans he), hEq]; rfl
                  have hx2v : x2.val = 104 := by
                    obtain ⟨_, he, hEq⟩ := spec_result (Usize.add_spec (x := 8#usize) (y := x1) (by
                      rw [hx1v]; simp only [UScalar.ofNatCore_val_eq]; omega))
                    rw [Result.ok_injective (hx2.symm.trans he), hEq, hx1v]; rfl
                  obtain ⟨_, he, hEq⟩ := spec_result (Usize.add_spec (x := x2) (y := 284#usize) (by
                    rw [hx2v]; simp only [UScalar.ofNatCore_val_eq]; omega))
                  rw [Result.ok_injective (hLenExp.symm.trans he), hEq, hx2v]; rfl
                have hEqLen : body.val.length = lenExp.val := by
                  simpa using hNeLen
                omega
              have hMin : min 4 splitLen.val = 4 := by
                have hLe : body.val.length ≤ splitLen.val := by rw [hBodyTake]; exact List.length_take_le _ _
                omega
              calc
                data.val.take 4 = (data.val.take splitLen.val).take 4 := by
                  rw [List.take_take, hMin]
                _ = body.val.take 4 := by rw [← hBodyTake]
                _ = [65#u8, 83#u8, 81#u8, 56#u8] := hMagic.trans hMagicVal

/-- `AS8D` deposits and `ASQ8` terminals are strictly disjoint on instruction bytes. -/
theorem load_deposit_vs_terminal_disjoint
    {pool : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {dInputs : pair_forest.DepositInputsV1} {tInputs : pair_forest.TerminalInputsV1}
    (hDep : pair_forest.load_deposit_inputs_v1 pool accounts data = .ok (.Ok dInputs))
    (hTerm : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok tInputs)) :
    False := by
  unfold pair_forest.load_deposit_inputs_v1 at hDep
  obtain ⟨r, hr, hDep⟩ := bind_ok_inv _ _ _ hDep
  obtain ⟨r1, hr1, hDep⟩ := bind_ok_inv _ _ _ hDep
  obtain ⟨cf, hCf, hDep⟩ := bind_ok_inv _ _ _ hDep
  cases cf with
  | Break _ => exact from_residual_ok_false hDep
  | Continue drv =>
    have hrOk : r = .Ok drv := map_err_ok_inv' (hr1.trans (congrArg Result.ok (try_branch_cont_inv hCf)))
    rw [hrOk] at hr
    have hD := (decode_deposit_canon_and_lt hr).2.2.2
    have hT := load_terminal_inputs_magic hTerm
    have hEq := hD.symm.trans hT
    cases hEq

#print axioms m31ToExact_inj
#print axioms digest12ToM31_inj
#print axioms permute_optimized_untraced_toM31
#print axioms poolCompress_toM31
#print axioms poolEmptyLeaf_toM31
#print axioms forestGlobalRoot_pool_toM31
#print axioms single_output_leaf_digest_toM31
#print axioms pool_v1_note_commitment_toM31
#print axioms load_terminal_inputs_nullifier_canon
#print axioms decode_digest_canonical_canon
#print axioms decode_deposit_canon_and_lt
#print axioms load_terminal_inputs_magic
#print axioms load_deposit_vs_terminal_disjoint

end AspisE2E.PoolPoseidonBridge
end
