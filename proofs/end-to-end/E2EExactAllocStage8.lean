import R2LRepairStage8Opening

/-!
# E2EExactAllocStage8 — Exact-Size Honest-Prover Allocation Requirements & Stage 8 Bridge

Defines the exact discrete allocation predicates for the frozen `1b85fbcc301` client prover
(removing the interval over-approximations `n.val ≤ 1048576` in `Stage57AllocationRequirements`
and `n.val ≤ 262144` in `Stage8AllocationRequirements`, AUDIT-B15 finding B15-1) and re-proves
the Stage 8 opening bridge (`prove_from_semantics_eq_closedOpening6_sameRun_exact`) under
`NativeAllocationSuccess Stage8ExactAllocRequirements` only.

Exact call-site inventory at frozen pin `1b85fbcc301`:
- **V3 (`I2.StdVecTryReserveExactRows72Success`)**:
  `crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs:170` (`links.try_reserve_exact(72)` on
  64-element `Vec<PoolV1PairCopyRowLinkV1>`, total `136 × 6 B = 816 B`).
- **V4 (`Stage57ExactAllocRequirements`)**:
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:279,287` (via `crates/aspis-core/src/r0/heap.rs:7`):
    `Vec<usize>` empty reserving `27` (`216 B`) and `2` (`16 B`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:138`:
    `Vec<host_commitment::Word>` empty reserving `27` (`648 B`–`864 B`) and `2` (`48 B`–`64 B`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:142`:
    `Vec<[WideExact; 1024]>` empty reserving `27` (`884,736 B = 864 KiB`) and `2` (`65,536 B = 64 KiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:145` (via `heap.rs:7`):
    `Vec<[u8; 32]>` empty reserving `262,144` (`8,388,608 B = 8 MiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:38`:
    `Vec<Vec<M31>>` and `Vec<Vec<QM31>>` empty reserving `4` (`96 B` each);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29,44` (via `heap.rs:7`):
    `Vec<M31>` (up to `4,194,304 B = 4 MiB`) and `Vec<QM31>` (up to `16,777,216 B = 16 MiB`)
    empty reserving ONLY the 18 discrete sizes in `EncodeExactSize`:
    `{2^k | k < 8} ∪ {2^(18 - d) | d < 9} ∪ {2^20}`
    (`{1, 2, 4, 8, 16, 32, 64, 128, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 1048576}`).
- **V5 (`PTOP.R2L.FixClosure.Stage4AllocSuccess`)**:
  - `crates/aspis-r1-cost-probe/src/prover.rs:435` (called at `prover.rs:344`):
    `Vec<[u8; 32]>` empty reserving `262,144` (`8,388,608 B = 8 MiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:196` (via `heap.rs:7`):
    `Vec<Point<M31>>` empty reserving `262,144` (`2,097,152 B = 2 MiB`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:13`:
    `Vec<Vec<M31>>` empty reserving `9` (`216 B`);
  - `crates/aspis-r1-cost-probe/src/host_commitment.rs:215,224` (via `heap.rs:7`):
    `Vec<M31>` empty reserving `2^(18 - d)` for `d < 9` (`4,096 B` to `1,048,576 B = 1 MiB`).
- **V6 (`Stage8ExactAllocRequirements`)**:
  - `crates/aspis-r1-cost-probe/src/weights.rs:352` (`1024 = 2^10`, `32,768 B`) and
    `crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29` (via `heap.rs:7`):
    `Vec<WideExact>` (up to `8,388,608 B = 8 MiB`) empty reserving ONLY the 17 discrete sizes in
    `EvalExactSize`: `{2^k | k < 8} ∪ {2^(18 - d) | d < 9}`
    (`{1, 2, 4, 8, 16, 32, 64, 128, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144}`);
  - `crates/aspis-r1-cost-probe/src/prover.rs:435` (called at `prover.rs:479`):
    `Vec<[u8; 32]>` empty reserving `262,144` (`8,388,608 B = 8 MiB`).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace AspisE2E.ExactAlloc

open scoped BigOperators Classical
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard Pin3Con
open aspis_core.state_only_hiding aspis_core.state_only_private_merkle
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Causal PVSim.Round23 PVSim.Round23.Provenance
open PTOP PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.Stages
open PTOP.QuickObligations ManySpend.Quick
open PTOP.R2L.X8 PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.Repair PTOP.QuickPin3
open PTOP.ComposeArithmetic23P
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩
local instance : Inhabited (alloc.vec.Vec aspis_core.field.M31) := ⟨alloc.vec.Vec.new _⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩
local instance : Inhabited WideRow :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array U8 32#usize) := ⟨Array.repeat 32#usize 0#u8⟩
local instance : Inhabited (alloc.vec.Vec (Array U8 32#usize)) := ⟨alloc.vec.Vec.new _⟩

/-! ## 1. Exact Discrete Allocation Predicates (V4 & V6) -/

/-- Exact element counts requested by `EncodingDomain::evaluate` on a 256-coefficient slice at
`depth = 0` (`crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29` via
`crates/aspis-core/src/r0/heap.rs:7`):
- `even` / `odd` split buffers at `depth ∈ {0..7}`: `2^k` for `k < 8`
  (`1, 2, 4, 8, 16, 32, 64, 128`);
- `out` / base-case buffers at `depth ∈ {0..8}`: `2^(18 - d)` for `d < 9`
  (`1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144`).
(`Weights::materialize` at `crates/aspis-r1-cost-probe/src/weights.rs:352` also requests `1024 = 2^(18 - 8)`.)
Exactly 17 discrete powers of two; excludes `0, 3, ..., 256, 512` and all non-powers of two. -/
def EvalExactSize (n : Usize) : Prop :=
  (∃ k : Nat, k < 8 ∧ n.val = 2 ^ k) ∨
  (∃ d : Nat, d < 9 ∧ n.val = 2 ^ (18 - d))

/-- Exact element counts requested by `EncodingDomain::encode<T>`
(`crates/aspis-r1-cost-probe/src/host_commitment.rs:22,24,25,29,44` via `heap.rs:7`):
the 17 `EvalExactSize` buffers plus `WORD_LEN = 2^20 = 1,048,576`.
Exactly 18 discrete powers of two; excludes `256, 512, 524,288` and all non-powers of two. -/
def EncodeExactSize (n : Usize) : Prop :=
  EvalExactSize n ∨ n = 1048576#usize

theorem evalExactSize_le_262144 {n : Usize} (h : EvalExactSize n) : n.val ≤ 262144 := by
  rcases h with ⟨k, hk, hval⟩ | ⟨d, hd, hval⟩
  · rw [hval]
    calc 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 262144 := by decide
  · rw [hval]
    calc 2 ^ (18 - d) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 262144 := by decide

theorem encodeExactSize_le_1048576 {n : Usize} (h : EncodeExactSize n) : n.val ≤ 1048576 := by
  rcases h with hEv | rfl
  · exact le_trans (evalExactSize_le_262144 hEv) (by decide)
  · decide

theorem evalExactSize_1024 : EvalExactSize 1024#usize :=
  Or.inr ⟨8, by omega, by decide⟩

/-- Exact `try_reserve_exact` calls reached in Stages 5–6 (`host_commitment.Commitment.build`,
`commitment_lanes`, `EncodingDomain.encode`, `EncodingDomain.evaluate`, `heap.filled`),
quantifying ONLY over the discrete sizes actually requested by the frozen `1b85fbcc301` prover
(largest single buffer: `1,048,576 × 16 B = 16,777,216 B = 16 MiB` for `QM31`). -/
def Stage57ExactAllocRequirements : NativeAllocationRequirements where
  reserve := fun _ _ _ _ => False
  tryReserveExact := fun T A v n =>
    A = alloc.alloc.Global ∧
    ((T = Usize ∧ HEq v (alloc.vec.Vec.new Usize) ∧ (n = 2#usize ∨ n = 27#usize)) ∨
     (T = host_commitment.Word ∧
        HEq v (alloc.vec.Vec.new host_commitment.Word) ∧ (n = 2#usize ∨ n = 27#usize)) ∨
     (T = Array aspis_core.field.wide_exact.WideExact 1024#usize ∧
        HEq v (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) ∧
        (n = 2#usize ∨ n = 27#usize)) ∨
     (T = Array U8 32#usize ∧
        HEq v (alloc.vec.Vec.new (Array U8 32#usize)) ∧ n = 262144#usize) ∨
     (T = alloc.vec.Vec aspis_core.field.M31 ∧
        HEq v (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.M31)) ∧ n = 4#usize) ∨
     (T = alloc.vec.Vec aspis_core.field.QM31 ∧
        HEq v (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.QM31)) ∧ n = 4#usize) ∨
     (T = aspis_core.field.M31 ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.M31) ∧ EncodeExactSize n) ∨
     (T = aspis_core.field.QM31 ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.QM31) ∧ EncodeExactSize n))
  intoBoxedSlice := fun _ _ _ => False

/-- Exact `try_reserve_exact` calls reached in Stage 8 (`Weights.materialize`,
`EncodingDomain.evaluate`, and `derive_private_salts`), quantifying ONLY over the discrete sizes
actually requested by the frozen `1b85fbcc301` prover (largest single buffer:
`262,144 × 32 B = 8,388,608 B = 8 MiB` for `WideExact` and `[u8; 32]`). -/
def Stage8ExactAllocRequirements : NativeAllocationRequirements where
  reserve := fun _ _ _ _ => False
  tryReserveExact := fun T A v n =>
    A = alloc.alloc.Global ∧
    ((T = aspis_core.field.wide_exact.WideExact ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) ∧ EvalExactSize n) ∨
     (T = Array U8 32#usize ∧
        HEq v (alloc.vec.Vec.new (Array U8 32#usize)) ∧ n = 262144#usize))
  intoBoxedSlice := fun _ _ _ => False

/-! ## 2. Exact-Size Stage 8 Prelude (`encoding_domain_evaluate_wide_exact_total_exact` & `stage8_exits_settled_exact`) -/

private theorem deref_mut_bind_ex8 {T R : Type} (v : alloc.vec.Vec T)
    (k : Slice T → (Slice T → alloc.vec.Vec T) → Result R) :
    (do let (s, back) ← lift (alloc.vec.Vec.deref_mut v); k s back) =
    k v.slice (fun s => { slice := s }) := by
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_eq, bind_ok]; rfl

private theorem lift_bind_ex8 {A R : Type} (x : A) (k : A → Result R) :
    (do let y ← lift x; k y) = k x := by
  simp only [lift, bind_tc_eq, bind_ok]

private theorem pair_bind_ok_ex8 {A B R : Type} {m : Result (A × B)} {a : A} {b : B}
    (hm : m = ok (a, b)) (k : A → B → Result R) :
    (do let (x, y) ← m; k x y) = k a b := by
  rw [hm]; simp only [bind_tc_eq, bind_ok]; rfl

private theorem encoding_domain_evaluate_ind_exact (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (htry : ∀ (n : Usize), EvalExactSize n →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∀ (k : Nat), k ≤ 8 →
      ∀ (coeffs : Slice aspis_core.field.wide_exact.WideExact) (depth : Usize),
        depth.val + k = 8 →
        coeffs.val.length = 2 ^ k →
        ∃ val, host_commitment.EncodingDomain.evaluate
          aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
          domain coeffs depth = ok (.Ok val) ∧
          val.val.length = 2 ^ (18 - depth.val) := by
  intro k
  induction k with
  | zero =>
    intro _ coeffs depth hdepth hclen
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hd_lt : depth.val < domain.levels.slice.val.length := by
      change depth.val < domain.levels.val.length; have := hdom.1; omega
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec aspis_core.field.M31)) domain.levels depth =
        ok (domain.levels.slice.val[depth.val]'hd_lt) := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hd_lt]
    let v := domain.levels.slice.val[depth.val]'hd_lt
    have hvlen : v.val.length = 2 ^ (18 - depth.val) := hdom.level_len depth.val (by omega)
    have hcount_val : (alloc.vec.Vec.len v).val = 2 ^ (18 - depth.val) := hvlen
    have hlen1 : Slice.len coeffs = 1#usize := by
      apply UScalar.eq_of_val_eq; simpa [Slice.len, h1v] using hclen
    obtain ⟨t, ht⟩ := slice_index_ok_x8 coeffs 0#usize (by rw [h0v, hclen]; decide)
    obtain ⟨res, hfill, hreslen⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) (alloc.vec.Vec.len v) t (htry _ (Or.inr ⟨depth.val, by omega, hcount_val⟩))
    rw [host_commitment.EncodingDomain.evaluate]
    dsimp only [v] at hfill
    simp only [hv_idx, hlen1, ↓reduceIte, ht,
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField,
      hfill, bind_ok]
    exact ⟨res, rfl, by rw [hreslen, hcount_val]⟩
  | succ m ih =>
    intro hkm coeffs depth hdepth hclen
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have hd_lt : depth.val < domain.levels.slice.val.length := by
      change depth.val < domain.levels.val.length; have := hdom.1; omega
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec aspis_core.field.M31)) domain.levels depth =
        ok (domain.levels.slice.val[depth.val]'hd_lt) := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hd_lt]
    let v := domain.levels.slice.val[depth.val]'hd_lt
    have hvlen : v.val.length = 2 ^ (18 - depth.val) := hdom.level_len depth.val (by omega)
    have hcount_val : (alloc.vec.Vec.len v).val = 2 ^ (18 - depth.val) := hvlen
    have hpow_le : 2 ^ (18 - depth.val) ≤ 262144 := by
      have : 18 - depth.val ≤ 18 := by omega
      calc 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) this
        _ = 262144 := by decide
    have hpow_c_le : 2 ^ (m + 1) ≤ 256 := by
      calc 2 ^ (m + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hkm
        _ = 256 := by decide
    have hpow_ge2 : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hne1 : Slice.len coeffs ≠ 1#usize := by
      intro h
      have hv := congrArg UScalar.val h
      change coeffs.val.length = (1#usize).val at hv
      omega
    obtain ⟨i2, hi2_div, hi2v⟩ := UScalar.div_spec (x := Slice.len coeffs) (y := 2#usize) (by omega)
    have hi2_eq : i2.val = 2 ^ m := by
      have : i2.val = coeffs.val.length / 2 := by simpa [Slice.len, h2v] using hi2v
      rw [this, hclen, Nat.pow_succ]; omega
    let t0 := aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ZERO
    obtain ⟨val, hfill_val, hval_len⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) i2 t0 (htry i2 (Or.inl ⟨m, by omega, hi2_eq⟩))
    obtain ⟨val1, hfill_val1, hval1_len⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) (alloc.vec.Vec.len val) t0
      (htry (alloc.vec.Vec.len val) (Or.inl ⟨m, by omega, by change val.val.length = 2 ^ m; omega⟩))
    obtain ⟨s2, s3, hsplit, hs2len, hs3len⟩ := split_coefficients_loop_total platform coeffs (by omega)
      (2 ^ m) val.slice val1.slice 0#usize
      (by change 2 * val.val.length = coeffs.val.length; rw [hval_len, hi2_eq, hclen, Nat.pow_succ]; omega)
      (by change val1.val.length = val.val.length; rw [hval1_len]; rfl)
      (by change (0#usize).val + 2 ^ m = val.val.length; rw [h0v, hval_len, hi2_eq]; omega)
    have hd1v : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
      usize_wrapping_add_one_x8 platform depth (by omega)
    let val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s2 }
    let val4 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s3 }
    have hval2_len : (alloc.vec.Vec.deref val2).val.length = 2 ^ m := by
      simp only [val2, alloc.vec.Vec.deref, Slice.from_val]
      change s2.val.length = 2 ^ m; rw [hs2len]; change val.val.length = 2 ^ m; omega
    have hval4_len : (alloc.vec.Vec.deref val4).val.length = 2 ^ m := by
      simp only [val4, alloc.vec.Vec.deref, Slice.from_val]
      change s3.val.length = 2 ^ m; rw [hs3len]; change val1.val.length = 2 ^ m; rw [hval1_len]; change val.val.length = 2 ^ m; omega
    obtain ⟨val3, hev1, hval3_len⟩ := ih (by omega) (alloc.vec.Vec.deref val2)
      (Usize.wrapping_add depth 1#usize) (by omega) hval2_len
    obtain ⟨val5, hev2, hval5_len⟩ := ih (by omega) (alloc.vec.Vec.deref val4)
      (Usize.wrapping_add depth 1#usize) (by omega) hval4_len
    obtain ⟨val6, hfill_val6, hval6_len⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) (alloc.vec.Vec.len v) t0
      (htry (alloc.vec.Vec.len v) (Or.inr ⟨depth.val, by omega, hcount_val⟩))
    have h2pow : 2 ^ (18 - depth.val) = 2 * 2 ^ (18 - (depth.val + 1)) := by
      have : 18 - depth.val = (18 - (depth.val + 1)) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    obtain ⟨s10, hmerge, hs10_len⟩ := merge_evaluations_loop_total platform
      (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref val3) (alloc.vec.Vec.deref val5)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hvlen, hval3_len, hd1v, h2pow])
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hvlen, hval5_len, hd1v, h2pow])
      v.val.length val6.slice 0#usize
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; change val6.val.length = v.val.length; rw [hval6_len]; rfl)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega)
    refine ⟨{ slice := s10 }, ?_, ?_⟩
    · rw [host_commitment.EncodingDomain.evaluate]
      dsimp only [v, t0] at hfill_val hfill_val1 hfill_val6 hmerge
      dsimp only [val2, val4] at hev1 hev2
      simp only [hv_idx, hne1, ↓reduceIte, hi2_div,
        hfill_val, hfill_val1, core.result.Result.Insts.CoreOpsTry.branch,
        host_commitment.split_coefficients, host_commitment.merge_evaluations,
        bind_ok]
      rw [deref_mut_bind_ex8, deref_mut_bind_ex8, pair_bind_ok_ex8 hsplit]
      rw [lift_bind_ex8]
      simp only [hev1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [lift_bind_ex8]
      simp only [hev2, hfill_val6, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [deref_mut_bind_ex8]
      simp only [hmerge, bind_ok]
    · change s10.val.length = 2 ^ (18 - depth.val)
      rw [hs10_len]; simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hvlen

theorem encoding_domain_evaluate_wide_exact_total_exact (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (q1 : Slice aspis_core.field.wide_exact.WideExact) (hq1 : q1.val.length = 256)
    (htry : ∀ (n : Usize), EvalExactSize n →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∃ val2, host_commitment.EncodingDomain.evaluate
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
      domain q1 0#usize = ok (.Ok val2) ∧ val2.val.length = 262144 := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨val2, hval2, hlen⟩ := encoding_domain_evaluate_ind_exact platform domain hdom htry 8 (le_refl 8)
    q1 0#usize (by omega) (by rw [hq1]; decide)
  exact ⟨val2, hval2, by rw [hlen, h0v]; decide⟩

theorem stage8_exits_settled_exact
    (platform : I1.PlatformWord64)
    (H : Hash)
    (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (hmsg : backend.messages.val.length = 29)
    (hdom : DomainLevelsOk backend.domain)
    (hctx : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
      reserved ctx = ok (.Ok ()))
    (hseed : ∃ seed, zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok seed)
    (havail : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (hres : StdTryReserveExactContents) :
    Nonempty (Stage8PureHelpersOk H backend sem reserved ctx) := by
  have htry_we : ∀ (n : Usize), EvalExactSize n →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = [] := by
    intro n hn
    obtain ⟨out, hout⟩ := havail.tryReserveExact aspis_core.field.wide_exact.WideExact
      alloc.alloc.Global (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n
      ⟨rfl, Or.inl ⟨rfl, HEq.rfl, hn⟩⟩
    exact ⟨out, hout, by
      have hv := hres _ _ _ _ _ hout
      simpa [alloc.vec.Vec.new] using hv⟩
  have htry_salts : ∃ out : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize = ok (.Ok (), out) ∧
        out.val = [] := by
    obtain ⟨out, hout⟩ := havail.tryReserveExact (Array U8 32#usize)
      alloc.alloc.Global (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize
      ⟨rfl, Or.inr ⟨rfl, HEq.rfl, rfl⟩⟩
    exact ⟨out, hout, by
      have hv := hres _ _ _ _ _ hout
      simpa [alloc.vec.Vec.new] using hv⟩
  have hmsg_deref : (alloc.vec.Vec.deref backend.messages).val.length = 29 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hmsg
  obtain ⟨coefficients, hcoeffs, hcoeffs_len⟩ :=
    opening_coefficients_s2_total platform (alloc.vec.Vec.deref backend.messages) (by omega)
  have hcoeffs_deref : (alloc.vec.Vec.deref coefficients).val.length = 29 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  obtain ⟨scp, hscp⟩ := sem_z_index_1_ok sem
  obtain ⟨we, hwe⟩ := wide_exact_from_qm31_total scp.x
  obtain ⟨we1, hwe1⟩ := wide_exact_from_qm31_total scp.y
  obtain ⟨y1, hy1⟩ := opening_claim_bytes_total platform
    (wide_exact_to_le_bytes_total platform)
    (alloc.vec.Vec.deref coefficients) { x := we, y := we1 } (by omega)
  obtain ⟨t0, ht0_ok⟩ := transcript_new_program_s2_total H sem.transcript.state
  have ht0_hash : t0.hash = H := transcript_new_program_s2_hash H sem.transcript.state ht0_ok
  obtain ⟨⟨gamma, t1⟩, ht1_ok⟩ :=
    transcript_scalar_program_total platform H t0 27#u8 (alloc.vec.Vec.deref y1) true
  have ht1_hash : t1.hash = H :=
    (transcript_scalar_program_state_hash platform H t0 27#u8 (alloc.vec.Vec.deref y1) true ht1_ok).1.trans ht0_hash
  have h29v : (29#usize).val = 29 := rfl
  obtain ⟨gp, hgp⟩ := weights_powers_total platform 29#usize (by omega) gamma
  obtain ⟨q, hq, hq_len⟩ := opening_batch_total platform (alloc.vec.Vec.deref coefficients) gp hcoeffs_deref
  have hq_deref : (alloc.vec.Vec.deref q).val.length = 1024 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hq_len
  obtain ⟨w, hw, hw_var⟩ := weights_new_s2_total platform sem.alpha sem.z
  obtain ⟨inactive, hinactive⟩ := opening_inactive_total platform (alloc.vec.Vec.deref q) hq_deref w hw_var
  obtain ⟨a1, ha1⟩ := wide_exact_to_le_bytes_total platform inactive
  obtain ⟨⟨kappa, t2⟩, ht2_ok⟩ :=
    transcript_scalar_program_total platform H t1 28#u8 (Array.to_slice a1) false
  have ht2_hash : t2.hash = H :=
    (transcript_scalar_program_state_hash platform H t1 28#u8 (Array.to_slice a1) false ht2_ok).1.trans ht1_hash
  obtain ⟨val1, hval1, hval1_len⟩ :=
    weights_materialize_s2_total platform w hw_var kappa (htry_we 1024#usize evalExactSize_1024)
  have hval1_deref : (alloc.vec.Vec.deref val1).val.length = 1024 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hval1_len
  obtain ⟨c0, hc0⟩ := prover_round_total platform (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref val1)
    (by omega) (by omega)
  obtain ⟨c0bytes, hc0bytes, _⟩ := encoded_slice_total platform (Array.to_slice c0)
    (by simp [Array.to_slice, c0.property])
  obtain ⟨⟨alpha0, t3⟩, ht3_ok⟩ :=
    transcript_scalar_program_total platform H t2 29#u8 (alloc.vec.Vec.deref c0bytes) false
  have ht3_hash : t3.hash = H :=
    (transcript_scalar_program_state_hash platform H t2 29#u8 (alloc.vec.Vec.deref c0bytes) false ht3_ok).1.trans ht2_hash
  obtain ⟨q1, hq1, hq1_len⟩ := prover_fold_total platform (alloc.vec.Vec.deref q) (by omega) alpha0 false
  have hq1_deref : (alloc.vec.Vec.deref q1).val.length = 256 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  obtain ⟨w1, hw1, hw1_len⟩ := prover_fold_total platform (alloc.vec.Vec.deref val1) (by omega) alpha0 true
  have hw1_deref : (alloc.vec.Vec.deref w1).val.length = 256 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  obtain ⟨val2, hval2, hval2_len⟩ := encoding_domain_evaluate_wide_exact_total_exact platform
    backend.domain hdom (alloc.vec.Vec.deref q1) hq1_deref htry_we
  have hval2_deref : (alloc.vec.Vec.deref val2).val.length = 262144 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hval2_len
  obtain ⟨val3, hsalts72_ok, hval3_len⟩ :=
    derive_private_salts_program_total platform H reserved ctx hctx hseed htry_salts
  obtain ⟨leaves, hleaves_ok, hleaves_len⟩ := folded_leaves_program_total platform
    (wide_exact_to_le_bytes_total platform) H (alloc.vec.Vec.deref val2) hval2_deref val3 hval3_len
  obtain ⟨val4, htree_ok, htree_levels, htree_top⟩ :=
    binary_tree_new_program_total platform H leaves hleaves_len
  obtain ⟨root, hroot⟩ := binary_tree_root_total platform val4 htree_levels (htree_top (by omega))
  obtain ⟨c1, hc1⟩ := prover_round_total platform (alloc.vec.Vec.deref q1) (alloc.vec.Vec.deref w1)
    (by omega) (by omega)
  obtain ⟨c1bytes, payload, payload1, hc1bytes, hpayload, hpayload1⟩ :=
    stage8_c1_payload_ok platform root c1
  obtain ⟨⟨alpha1, t4⟩, ht4_ok⟩ :=
    transcript_scalar_program_total platform H t3 30#u8 (alloc.vec.Vec.deref payload1) false
  obtain ⟨ht4_hash', s4, ht4_state⟩ :=
    transcript_scalar_program_state_hash platform H t3 30#u8 (alloc.vec.Vec.deref payload1) false ht4_ok
  have ht4_eq : t4 = { state := sourceState s4, hash := H } := by
    cases t4 with
    | mk st h =>
      dsimp only at ht4_hash' ht4_state
      rw [ht4_state, ht4_hash', ht3_hash]
  obtain ⟨final_message, hfinal, hfinal_len⟩ :=
    prover_fold_total platform (alloc.vec.Vec.deref q1) (by omega) alpha1 false
  have hfinal_deref : (alloc.vec.Vec.deref final_message).val.length = 64 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  obtain ⟨fbytes, hfbytes, hfbytes_len⟩ :=
    encoded_slice_total platform (alloc.vec.Vec.deref final_message) (by omega)
  have hfbytes_deref : (alloc.vec.Vec.deref fbytes).val.length < 2 ^ 32 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; omega
  obtain ⟨⟨qres, t5⟩, ht5_ok⟩ :=
    transcript_queries_program_total platform H s4 (alloc.vec.Vec.deref fbytes) hfbytes_deref
  rw [← ht4_eq] at ht5_ok
  exact ⟨{
    hne_s2 := variant_s2_ne_s2
    coefficients := coefficients
    hcoeffs := hcoeffs
    scp := scp
    hscp := hscp
    we := we
    we1 := we1
    hwe := hwe
    hwe1 := hwe1
    y1 := y1
    hy1 := hy1
    semStateBytes := sem.transcript.state
    hsemState := sem_transcript_state_eq oracleDigest sem
    t0 := t0
    ht0_ok := ht0_ok
    gamma := gamma
    t1 := t1
    ht1_ok := ht1_ok
    gp := gp
    hgp := hgp
    q := q
    hq := hq
    w := w
    hw := hw
    inactive := inactive
    hinactive := hinactive
    a1 := a1
    ha1 := ha1
    kappa := kappa
    t2 := t2
    ht2_ok := ht2_ok
    val1 := val1
    hval1 := hval1
    c0 := c0
    hc0 := hc0
    c0bytes := c0bytes
    hc0bytes := hc0bytes
    alpha0 := alpha0
    t3 := t3
    ht3_ok := ht3_ok
    q1 := q1
    w1 := w1
    hq1 := hq1
    hw1 := hw1
    val2 := val2
    hval2 := hval2
    val3 := val3
    hsalts72_ok := hsalts72_ok
    leaves := leaves
    hleaves_ok := hleaves_ok
    val4 := val4
    htree_ok := htree_ok
    hsome_or := some_or_some_eq val4 verifier.Error.Allocation
    root := root
    hroot := hroot
    c1 := c1
    hc1 := hc1
    c1bytes := c1bytes
    hc1bytes := hc1bytes
    payload := payload
    hpayload := hpayload
    payload1 := payload1
    hpayload1 := hpayload1
    alpha1 := alpha1
    t4 := t4
    ht4_ok := ht4_ok
    final_message := final_message
    hfinal := hfinal
    fbytes := fbytes
    hfbytes := hfbytes
    qres := qres
    t5 := t5
    ht5_ok := ht5_ok
  }⟩

theorem stage8_prefix_witness_of_interface_exact
    (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (havail : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (hres : StdTryReserveExactContents)
    (H : Hash)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel) :
    Nonempty (Stage8PrefixWitness H backend built reserved context) := by
  obtain ⟨hp8⟩ := stage8_exits_settled_exact platform H backend built reserved context
    hI.messages_len hI.domain_ok
    (validate_pool_v1_context_of_interface hI)
    ⟨Array.to_slice (sourceState saltSeed), leaf_salt_seed_as_ref_of_interface hasref hI⟩
    havail hres
  exact ⟨buildStage8PrefixWitness H backend built reserved context hp8⟩

/-! ## 3. Exact-Size Folded Evaluation Spec (`encoding_domain_evaluate_spec_exact`) -/

private theorem wide_from_m31_spec_ex8 (m : aspis_core.field.M31) (hm : PVQM31.CanonM31 m) :
    ∃ y, aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok y ∧
      CanonWide y ∧
      absWide y = algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 m) := by
  have hp_val : aspis_core.field.P.val = AspisV8R15.ExactTowerBase.P := by
    simp [aspis_core.field.P, AspisV8R15.ExactTowerBase.P]
  have hm_lt : m.val < aspis_core.field.P.val := by rw [hp_val]; exact hm
  have hp_ne : (aspis_core.field.P.val != 0) = true := by rw [hp_val]; decide
  have hrem : m % aspis_core.field.P = ok m := by
    simp only [HMod.hMod, UScalar.rem, hp_ne, ↓reduceIte]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val]
    exact Nat.mod_eq_of_lt hm_lt
  let q : aspis_core.field.QM31 :=
    { c0 := { a := m, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO }
  have hq_c : PVQM31.CanonQM31 q := by
    have hz : PVQM31.CanonM31 aspis_core.field.M31.ZERO := by
      simp [PVQM31.CanonM31, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P]
    exact ⟨⟨hm, hz⟩, ⟨by simp [q, PVQM31.CanonM31, aspis_core.field.CM31.ZERO, AspisV8R15.ExactTowerBase.P],
      by simp [q, PVQM31.CanonM31, aspis_core.field.CM31.ZERO, AspisV8R15.ExactTowerBase.P]⟩⟩
  obtain ⟨y, hy, cy, ey⟩ := wide_from_qm31_spec q hq_c
  refine ⟨y, ?_, cy, ?_⟩
  · unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
      aspis_core.field.QM31.from_cm31 aspis_core.field.CM31.from_m31
    simp only [hrem, bind_ok]
    exact hy
  · rw [ey]
    have hq_eq : absQ q = algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m) := by
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [q, absQ, absQM31, absCM31, absM31, aspis_core.field.CM31.ZERO,
          aspis_core.field.M31.ZERO, Algebra.algebraMap_eq_smul_one]
    rw [hq_eq, ← IsScalarTower.algebraMap_apply]

private theorem lineBasis_two_mul_ex8 (j : Nat) (x : FieldInstance54.WideE) :
    PTOP.ProtocolRecords.lineBasis (2 * j) x =
      PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  by_cases hj : j = 0
  · subst hj; unfold PTOP.ProtocolRecords.lineBasis; simp
  · have h2j : 2 * j ≠ 0 := by omega
    conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
    simp [h2j, Nat.mul_div_right _ (by omega : 0 < 2)]

private theorem lineBasis_two_mul_add_one_ex8 (j : Nat) (x : FieldInstance54.WideE) :
    PTOP.ProtocolRecords.lineBasis (2 * j + 1) x =
      x * PTOP.ProtocolRecords.lineBasis j (2 * x * x - 1) := by
  have h2j : 2 * j + 1 ≠ 0 := by omega
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
  simp [h2j, hmod, hdiv]

private theorem lineEval_split_ex8 {m : Nat} (f : Fin (2 * m) → FieldInstance54.WideE)
    (x : FieldInstance54.WideE) :
    PTOP.ProtocolRecords.lineEval (n := 2 * m) f x =
      PTOP.ProtocolRecords.lineEval (n := m) (fun j => f ⟨2 * j.val, by omega⟩) (2 * x * x - 1) +
      x * PTOP.ProtocolRecords.lineEval (n := m) (fun j => f ⟨2 * j.val + 1, by omega⟩) (2 * x * x - 1) := by
  let e : _root_.Equiv (Fin m ⊕ Fin m) (Fin (2 * m)) := {
    toFun := fun z => match z with
      | .inl j => ⟨2 * j.val, by omega⟩
      | .inr j => ⟨2 * j.val + 1, by omega⟩
    invFun := fun i =>
      if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
      else .inr ⟨i.val / 2, by omega⟩
    left_inv := by
      rintro (j | j)
      · simp [Nat.mul_div_right _ (by omega : 0 < 2)]
      · have h1 : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * j.val + 1) / 2 = j.val := by omega
        simp [h1, h2]
    right_inv := by
      intro i
      by_cases h : i.val % 2 = 0
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  }
  unfold PTOP.ProtocolRecords.lineEval
  rw [← Fintype.sum_equiv e (fun z => f (e z) * PTOP.ProtocolRecords.lineBasis (e z).val x) _ (fun _ => rfl),
      Fintype.sum_sum_type, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl; intro j _
    dsimp [e]; rw [lineBasis_two_mul_ex8]
  · apply Finset.sum_congr rfl; intro j _
    dsimp [e]; rw [lineBasis_two_mul_add_one_ex8]; ring

private theorem split_coefficients_loop_spec_ex8 (platform : I1.PlatformWord64)
    (coeffs : Slice aspis_core.field.wide_exact.WideExact) (hclen : coeffs.val.length ≤ 256) :
    ∀ (rem : Nat) (even odd : Slice aspis_core.field.wide_exact.WideExact) (j : Usize),
      2 * even.val.length = coeffs.val.length →
      odd.val.length = even.val.length →
      j.val + rem = even.val.length →
      (∀ idx : Nat, idx < j.val →
        even.val[idx]! = coeffs.val[2 * idx]! ∧ odd.val[idx]! = coeffs.val[2 * idx + 1]!) →
      ∃ e' o', host_commitment.split_coefficients_loop coeffs even odd j = ok (e', o') ∧
        e'.val.length = even.val.length ∧ o'.val.length = odd.val.length ∧
        (∀ idx : Nat, idx < even.val.length →
          e'.val[idx]! = coeffs.val[2 * idx]! ∧ o'.val[idx]! = coeffs.val[2 * idx + 1]!) := by
  intro rem
  induction rem with
  | zero =>
    intro even odd j h2e hoe hjr hinv
    have hnot : ¬ (j < Slice.len even) := by
      intro h; change j.val < even.val.length at h; omega
    have hbody : host_commitment.split_coefficients_loop.body coeffs even odd j = ok (.done (even, odd)) := by
      unfold host_commitment.split_coefficients_loop.body; simp only [hnot, ↓reduceIte]
    unfold host_commitment.split_coefficients_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact ⟨even, odd, rfl, rfl, rfl, fun idx hidx => hinv idx (by omega)⟩
  | succ rem ih =>
    intro even odd j h2e hoe hjr hinv
    have h2v : (2#usize).val = 2 := rfl
    have hj_lt : j.val < even.val.length := by omega
    have hlt : j < Slice.len even := by change j.val < even.val.length; exact hj_lt
    have hi1 : (Usize.wrapping_mul 2#usize j).val = 2 * j.val := by
      rw [PlatformWord.usize_wrapping_mul_val 2#usize j (by rw [h2v]; omega), h2v]
    have hi3 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize).val = 2 * j.val + 1 := by
      rw [usize_wrapping_add_one_x8 platform _ (by omega), hi1]
    have ht : Slice.index_usize coeffs (Usize.wrapping_mul 2#usize j) = ok coeffs.val[2 * j.val]! := by
      have hl : (Usize.wrapping_mul 2#usize j).val < coeffs.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec coeffs (Usize.wrapping_mul 2#usize j) (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos coeffs.val _ hl, hi1]
    have ht1 : Slice.index_usize coeffs (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize) =
        ok coeffs.val[2 * j.val + 1]! := by
      have hl : (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize).val < coeffs.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec coeffs (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize) (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos coeffs.val _ hl, hi3]
    have hs : Slice.update even j coeffs.val[2 * j.val]! = ok (even.set j coeffs.val[2 * j.val]!) := by
      unfold Slice.update; simp [show j.val < even.val.length from hj_lt]; rfl
    have hs1 : Slice.update odd j coeffs.val[2 * j.val + 1]! = ok (odd.set j coeffs.val[2 * j.val + 1]!) := by
      unfold Slice.update; simp [show j.val < odd.val.length by omega]; rfl
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : host_commitment.split_coefficients_loop.body coeffs even odd j =
        ok (.cont (even.set j coeffs.val[2 * j.val]!, odd.set j coeffs.val[2 * j.val + 1]!,
          Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.split_coefficients_loop.body
      simp only [hlt, ↓reduceIte, ht, hs, ht1, hs1, lift, bind_tc_eq, bind_ok]
    unfold host_commitment.split_coefficients_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have he_val : (even.set j coeffs.val[2 * j.val]!).val = even.val.set j.val coeffs.val[2 * j.val]! := by
      simp [Slice.set, Slice.setAtNat]
    have ho_val : (odd.set j coeffs.val[2 * j.val + 1]!).val = odd.val.set j.val coeffs.val[2 * j.val + 1]! := by
      simp [Slice.set, Slice.setAtNat]
    have he_len : (even.set j coeffs.val[2 * j.val]!).val.length = even.val.length := by
      rw [he_val, List.length_set]
    have ho_len : (odd.set j coeffs.val[2 * j.val + 1]!).val.length = odd.val.length := by
      rw [ho_val, List.length_set]
    obtain ⟨e', o', hloop, he'l, ho'l, hinv'⟩ :=
      ih (even.set j coeffs.val[2 * j.val]!) (odd.set j coeffs.val[2 * j.val + 1]!)
        (Usize.wrapping_add j 1#usize) (by omega) (by omega) (by omega)
        (by
          intro idx hidx
          rw [hj1] at hidx
          by_cases heq : idx = j.val
          · subst heq
            constructor
            · rw [he_val, getElem!_pos _ _ (by rw [List.length_set]; exact hj_lt),
                  List.getElem_set_self (by rw [List.length_set]; exact hj_lt)]
            · rw [ho_val, getElem!_pos _ _ (by rw [List.length_set]; omega),
                  List.getElem_set_self (by rw [List.length_set]; omega)]
          · constructor
            · rw [he_val, getElem!_pos _ _ (by rw [List.length_set]; omega),
                  List.getElem_set_ne (by omega), ← getElem!_pos even.val idx (by omega)]
              exact (hinv idx (by omega)).1
            · rw [ho_val, getElem!_pos _ _ (by rw [List.length_set]; omega),
                  List.getElem_set_ne (by omega), ← getElem!_pos odd.val idx (by omega)]
              exact (hinv idx (by omega)).2)
    exact ⟨e', o', hloop, by omega, by omega, fun idx hidx => hinv' idx (by omega)⟩

private theorem merge_evaluations_loop_spec_ex8 (platform : I1.PlatformWord64)
    (nodes : Slice aspis_core.field.M31)
    (a b : Slice aspis_core.field.wide_exact.WideExact)
    (hnlen : nodes.val.length ≤ 2 ^ 18)
    (halen : nodes.val.length = 2 * a.val.length)
    (hblen : nodes.val.length = 2 * b.val.length)
    (hnc : ∀ idx : Nat, idx < nodes.val.length → PVQM31.CanonM31 nodes.val[idx]!)
    (hac : ∀ idx : Nat, idx < a.val.length → CanonWide a.val[idx]!)
    (hbc : ∀ idx : Nat, idx < b.val.length → CanonWide b.val[idx]!) :
    ∀ (rem : Nat) (out : Slice aspis_core.field.wide_exact.WideExact) (j : Usize),
      out.val.length = nodes.val.length →
      j.val + rem = nodes.val.length →
      (∀ idx : Nat, idx < j.val →
        CanonWide out.val[idx]! ∧
        absWide out.val[idx]! =
          absWide a.val[idx / 2]! +
            algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 nodes.val[idx]!) *
              absWide b.val[idx / 2]!) →
      ∃ out', host_commitment.merge_evaluations_loop
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok out' ∧
        out'.val.length = nodes.val.length ∧
        (∀ idx : Nat, idx < nodes.val.length →
          CanonWide out'.val[idx]! ∧
          absWide out'.val[idx]! =
            absWide a.val[idx / 2]! +
              algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 nodes.val[idx]!) *
                absWide b.val[idx / 2]!) := by
  intro rem
  induction rem with
  | zero =>
    intro out j houtlen hjr hinv
    have hnot : ¬ (j < Slice.len nodes) := by
      intro h; change j.val < nodes.val.length at h; omega
    have hbody : host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok (.done out) := by
      unfold host_commitment.merge_evaluations_loop.body; simp only [hnot, ↓reduceIte]
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact ⟨out, rfl, houtlen, fun idx hidx => hinv idx (by omega)⟩
  | succ rem ih =>
    intro out j houtlen hjr hinv
    have h2v : (2#usize).val = 2 := rfl
    have hj_lt : j.val < nodes.val.length := by omega
    have hlt : j < Slice.len nodes := by change j.val < nodes.val.length; exact hj_lt
    obtain ⟨i1, hi1, hi1_val⟩ := UScalar.div_spec j (y := 2#usize) (by rw [h2v]; omega)
    have hi1_eq : i1.val = j.val / 2 := by simpa [h2v] using hi1_val
    have ht : Slice.index_usize a i1 = ok a.val[j.val / 2]! := by
      have hl : i1.val < a.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec a i1 (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos a.val _ hl, hi1_eq]
    have hm : Slice.index_usize nodes j = ok nodes.val[j.val]! := by
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec nodes j (by simpa [Slice.length] using hj_lt))
      rw [hx, hval, ← getElem!_pos nodes.val _ hj_lt]
    obtain ⟨t1, ht1, ct1, et1⟩ := wide_from_m31_spec_ex8 nodes.val[j.val]! (hnc j.val hj_lt)
    have ht2 : Slice.index_usize b i1 = ok b.val[j.val / 2]! := by
      have hl : i1.val < b.val.length := by omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec b i1 (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos b.val _ hl, hi1_eq]
    obtain ⟨t3, ht3, ct3, et3⟩ := wide_mul_spec t1 b.val[j.val / 2]! ct1 (hbc (j.val / 2) (by omega))
    obtain ⟨t4, ht4, ct4, et4⟩ := wide_add_spec a.val[j.val / 2]! t3 (hac (j.val / 2) (by omega)) ct3
    have hs : Slice.update out j t4 = ok (out.set j t4) := by
      unfold Slice.update; simp [show j.val < out.val.length by omega]; rfl
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok (.cont (out.set j t4, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add
      simp only [hlt, ↓reduceIte, hi1, ht, hm, ht1, ht2, ht3, ht4, hs, lift, bind_tc_eq, bind_ok]
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have hout_val : (out.set j t4).val = out.val.set j.val t4 := by
      simp [Slice.set, Slice.setAtNat]
    apply ih (out.set j t4) (Usize.wrapping_add j 1#usize) (by rw [hout_val, List.length_set, houtlen]) (by omega)
    intro idx hidx
    rw [hj1] at hidx
    by_cases heq : idx = j.val
    · subst heq
      rw [hout_val, getElem!_pos _ _ (by rw [List.length_set, houtlen]; exact hj_lt),
          List.getElem_set_self (by rw [List.length_set, houtlen]; exact hj_lt)]
      exact ⟨ct4, by rw [et4, et3, et1]⟩
    · rw [hout_val, getElem!_pos _ _ (by rw [List.length_set, houtlen]; omega),
          List.getElem_set_ne (by omega), ← getElem!_pos out.val idx (by omega)]
      exact hinv idx (by omega)

private theorem encoding_domain_evaluate_ind_spec_exact (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues domain domainNode)
    (htry : ∀ (n : Usize), EvalExactSize n →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∀ (k : Nat), k ≤ 8 →
      ∀ (coeffs : Slice aspis_core.field.wide_exact.WideExact) (depth : Usize),
        depth.val + k = 8 →
        coeffs.val.length = 2 ^ k →
        (∀ j : Fin (2 ^ k), CanonWide coeffs.val[j.val]!) →
        ∃ val, host_commitment.EncodingDomain.evaluate
          aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
          domain coeffs depth = ok (.Ok val) ∧
          val.val.length = 2 ^ (18 - depth.val) ∧
          (∀ i : Nat, i < 2 ^ (18 - depth.val) →
            CanonWide val.val[i]! ∧
            absWide val.val[i]! =
              PTOP.ProtocolRecords.lineEval (n := 2 ^ k)
                (fun j => absWide coeffs.val[j.val]!)
                (algebraMap FieldInstance54.M31 FieldInstance54.WideE
                  (absM31 (domain.levels.val[depth.val]!).val[i]!))) := by
  intro k
  induction k with
  | zero =>
    intro _ coeffs depth hdepth hclen hcc
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hd_lt : depth.val < domain.levels.val.length := by have := hdom.ok.hlen; omega
    let v := domain.levels.val[depth.val]!
    have hv_len : v.val.length = 2 ^ (18 - depth.val) := by
      have h := hdom.ok.level_len depth.val (by omega)
      simpa [v, getElem!_pos domain.levels.val depth.val hd_lt] using h
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        domain.levels depth = ok v := by
      have hd_lt' : depth.val < domain.levels.slice.val.length := hd_lt
      have hv_eq : v = domain.levels.slice.val[depth.val]'hd_lt' := by
        dsimp only [v]; exact getElem!_pos domain.levels.val depth.val hd_lt
      rw [hv_eq]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, Slice.index_usize, List.getElem?_eq_getElem hd_lt']
    have hlen_eq1 : Slice.len coeffs = 1#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hclen, h1v])
    have ht0 : Slice.index_usize coeffs 0#usize = ok coeffs.val[0]! := by
      have hl : (0#usize).val < coeffs.val.length := by rw [h0v, hclen]; decide
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Slice.index_usize_spec coeffs 0#usize (by simpa [Slice.length] using hl))
      rw [hx, hval, ← getElem!_pos coeffs.val _ hl, h0v]
    obtain ⟨val, hval, hval_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      (alloc.vec.Vec.len v) coeffs.val[0]!
      (htry (alloc.vec.Vec.len v) (Or.inr ⟨depth.val, by omega, hv_len⟩))
    refine ⟨val, ?_, ?_, ?_⟩
    · rw [host_commitment.EncodingDomain.evaluate]
      simp only [hv_idx, hlen_eq1, ↓reduceIte, ht0, bind_ok]
      exact hval
    · rw [hval_rep, List.length_replicate]; exact hv_len
    · intro i hi
      rw [hval_rep, getElem!_pos _ _ (by rw [List.length_replicate]; exact (by change i < v.val.length; rw [hv_len]; exact hi)),
          List.getElem_replicate]
      refine ⟨hcc ⟨0, by decide⟩, ?_⟩
      unfold PTOP.ProtocolRecords.lineEval
      simp [PTOP.ProtocolRecords.lineBasis]
  | succ m ih =>
    intro hle coeffs depth hdepth hclen hcc
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have hd_lt : depth.val < domain.levels.val.length := by have := hdom.ok.hlen; omega
    let v := domain.levels.val[depth.val]!
    have hv_len : v.val.length = 2 ^ (18 - depth.val) := by
      have h := hdom.ok.level_len depth.val (by omega)
      simpa [v, getElem!_pos domain.levels.val depth.val hd_lt] using h
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec aspis_core.field.M31))
        domain.levels depth = ok v := by
      have hd_lt' : depth.val < domain.levels.slice.val.length := hd_lt
      have hv_eq : v = domain.levels.slice.val[depth.val]'hd_lt' := by
        dsimp only [v]; exact getElem!_pos domain.levels.val depth.val hd_lt
      rw [hv_eq]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, Slice.index_usize, List.getElem?_eq_getElem hd_lt']
    have hne1 : Slice.len coeffs ≠ 1#usize := by
      intro h; have hv := congrArg UScalar.val h
      change coeffs.val.length = (1#usize).val at hv
      rw [hclen, h1v, Nat.pow_succ] at hv
      have := Nat.one_le_two_pow (n := m)
      omega
    obtain ⟨i2, hi2, hi2_val⟩ := UScalar.div_spec (Slice.len coeffs) (y := 2#usize) (by rw [h2v]; omega)
    have hi2_eq : i2.val = 2 ^ m := by
      have h1 : i2.val = coeffs.val.length / 2 := by simpa [h2v] using hi2_val
      rw [hclen, Nat.pow_succ] at h1; omega
    obtain ⟨val, hfill_val, hval_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      i2 aspis_core.field.wide_exact.WideExact.ZERO (htry i2 (Or.inl ⟨m, by omega, hi2_eq⟩))
    have hval_len : val.val.length = 2 ^ m := by rw [hval_rep, List.length_replicate, hi2_eq]
    obtain ⟨val1, hfill_val1, hval1_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      (alloc.vec.Vec.len val) aspis_core.field.wide_exact.WideExact.ZERO
      (htry (alloc.vec.Vec.len val) (Or.inl ⟨m, by omega, hval_len⟩))
    have hval1_len : val1.val.length = 2 ^ m := by rw [hval1_rep, List.length_replicate]; exact hval_len
    have hclen_le : coeffs.val.length ≤ 256 := by
      rw [hclen]; have : 2 ^ (m + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega); omega
    obtain ⟨s2, s3, hsplit, hs2_len, hs3_len, hsplit_val⟩ :=
      split_coefficients_loop_spec_ex8 platform coeffs hclen_le (2 ^ m) val.slice val1.slice 0#usize
        (by change 2 * val.val.length = coeffs.val.length; rw [hval_len, hclen, Nat.pow_succ]; omega)
        (by change val1.val.length = val.val.length; rw [hval1_len, hval_len])
        (by change (0#usize).val + 2 ^ m = val.val.length; rw [h0v, hval_len]; omega)
        (fun _ h => by omega)
    have hd1v : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
      usize_wrapping_add_one_x8 platform depth (by omega)
    let val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s2 }
    let val4 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s3 }
    have hderef_val : ∀ {α : Type} (u : alloc.vec.Vec α), (alloc.vec.Vec.deref u).val = u.val := by
      intro α u; simp [alloc.vec.Vec.deref]
    have hs2_val_len : (alloc.vec.Vec.deref val2).val.length = 2 ^ m := by
      rw [hderef_val]; change s2.val.length = 2 ^ m; rw [hs2_len]; exact hval_len
    have hs3_val_len : (alloc.vec.Vec.deref val4).val.length = 2 ^ m := by
      rw [hderef_val]; change s3.val.length = 2 ^ m; rw [hs3_len]; exact hval1_len
    obtain ⟨val3, hev1, hval3_len, hval3_spec⟩ :=
      ih (by omega) (alloc.vec.Vec.deref val2) (Usize.wrapping_add depth 1#usize) (by omega) hs2_val_len
        (fun j => by
          rw [hderef_val]; change CanonWide s2.val[j.val]!
          rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).1]
          exact hcc ⟨2 * j.val, by rw [Nat.pow_succ]; omega⟩)
    obtain ⟨val5, hev2, hval5_len, hval5_spec⟩ :=
      ih (by omega) (alloc.vec.Vec.deref val4) (Usize.wrapping_add depth 1#usize) (by omega) hs3_val_len
        (fun j => by
          rw [hderef_val]; change CanonWide s3.val[j.val]!
          rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).2]
          exact hcc ⟨2 * j.val + 1, by rw [Nat.pow_succ]; omega⟩)
    have hv_le : (alloc.vec.Vec.len v).val ≤ 262144 := by
      change v.val.length ≤ 262144; rw [hv_len]
      have : 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨val6, hfill_val6, hval6_rep⟩ := heap_filled_val_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy (fun _ => rfl)
      (alloc.vec.Vec.len v) aspis_core.field.wide_exact.WideExact.ZERO
      (htry (alloc.vec.Vec.len v) (Or.inr ⟨depth.val, by omega, hv_len⟩))
    have hval6_len : val6.val.length = v.val.length := by rw [hval6_rep, List.length_replicate]; rfl
    have h2pow : 2 ^ (18 - depth.val) = 2 * 2 ^ (18 - (depth.val + 1)) := by
      have : 18 - depth.val = (18 - (depth.val + 1)) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    obtain ⟨s10, hmerge, hs10_len, hs10_spec⟩ :=
      merge_evaluations_loop_spec_ex8 platform (alloc.vec.Vec.deref v)
        (alloc.vec.Vec.deref val3) (alloc.vec.Vec.deref val5)
        (by rw [hderef_val]; exact hv_le)
        (by rw [hderef_val, hderef_val, hv_len, hval3_len, hd1v, h2pow])
        (by rw [hderef_val, hderef_val, hv_len, hval5_len, hd1v, h2pow])
        (fun idx hidx => by
          rw [hderef_val] at hidx ⊢
          exact hdom.canon depth.val (by omega) idx (by omega))
        (fun idx hidx => by
          rw [hderef_val] at hidx ⊢
          exact (hval3_spec idx (by omega)).1)
        (fun idx hidx => by
          rw [hderef_val] at hidx ⊢
          exact (hval5_spec idx (by omega)).1)
        v.val.length val6.slice 0#usize
        (by rw [hderef_val]; exact hval6_len)
        (by rw [hderef_val]; omega)
        (fun _ h => by omega)
    refine ⟨{ slice := s10 }, ?_, ?_, ?_⟩
    · rw [host_commitment.EncodingDomain.evaluate]
      dsimp only [val2, val4] at hev1 hev2
      simp only [hv_idx, hne1, ↓reduceIte, hi2,
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ZERO,
        hfill_val, hfill_val1,
        core.result.Result.Insts.CoreOpsTry.branch,
        host_commitment.split_coefficients, host_commitment.merge_evaluations, bind_ok]
      rw [deref_mut_bind_ex8, deref_mut_bind_ex8, pair_bind_ok_ex8 hsplit, lift_bind_ex8]
      simp only [hev1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [lift_bind_ex8]
      simp only [hev2, hfill_val6, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [deref_mut_bind_ex8]
      simp only [hmerge, bind_ok]
    · change s10.val.length = 2 ^ (18 - depth.val)
      rw [hs10_len, hderef_val]; exact hv_len
    · intro i hi
      have hsp := hs10_spec i (by rw [hderef_val]; omega)
      refine ⟨hsp.1, ?_⟩
      change absWide s10.val[i]! = _
      rw [hsp.2, hderef_val, hderef_val, hderef_val]
      have hi2_lt : i / 2 < 2 ^ (18 - (Usize.wrapping_add depth 1#usize).val) := by rw [hd1v]; omega
      rw [(hval3_spec (i / 2) hi2_lt).2, (hval5_spec (i / 2) hi2_lt).2, hd1v]
      have hdbl := hdom.doubling depth.val (by omega) i hi
      dsimp only at hdbl
      rw [hdbl]
      have hpow_eq : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      let f : Fin (2 * 2 ^ m) → FieldInstance54.WideE :=
        fun j => absWide coeffs.val[j.val]!
      have hsplit_eq := lineEval_split_ex8 f
        (algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 (domain.levels.val[depth.val]!).val[i]!))
      have hev_fn : (fun j : Fin (2 ^ m) => absWide (alloc.vec.Vec.deref val2).val[j.val]!) =
          (fun j : Fin (2 ^ m) => f ⟨2 * j.val, by omega⟩) := by
        funext j; rw [hderef_val]; change absWide s2.val[j.val]! = _
        rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).1]
      have hodd_fn : (fun j : Fin (2 ^ m) => absWide (alloc.vec.Vec.deref val4).val[j.val]!) =
          (fun j : Fin (2 ^ m) => f ⟨2 * j.val + 1, by omega⟩) := by
        funext j; rw [hderef_val]; change absWide s3.val[j.val]! = _
        rw [(hsplit_val j.val (by change j.val < val.val.length; omega)).2]
      rw [hev_fn, hodd_fn]
      change PTOP.ProtocolRecords.lineEval (fun j => f ⟨2 * j.val, by omega⟩) _ + _ = _
      rw [← hsplit_eq]
      unfold PTOP.ProtocolRecords.lineEval
      exact Fintype.sum_equiv (finCongr hpow_eq.symm) _ _ (fun _ => rfl)

theorem encoding_domain_evaluate_spec_exact (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues domain domainNode)
    (q1 : Slice aspis_core.field.wide_exact.WideExact)
    (hq1_len : q1.val.length = 256)
    (qVals : Fin 256 → FieldInstance54.WideE)
    (hq1_c : ∀ j : Fin 256, CanonWide q1.val[j.val]!)
    (hq1_e : ∀ j : Fin 256, absWide q1.val[j.val]! = qVals j)
    (htry : ∀ (n : Usize), EvalExactSize n →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∃ val2, host_commitment.EncodingDomain.evaluate
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
      domain q1 0#usize = ok (.Ok val2) ∧
      val2.val.length = 2 ^ 18 ∧
      (∀ i : Fin (2 ^ 18),
        CanonWide val2.val[i.val]! ∧
        absWide val2.val[i.val]! = PTOP.ProtocolRecords.lineEval (n := 256) qVals (domainNode i.val)) := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨val2, hval2, hlen, hspec⟩ :=
    encoding_domain_evaluate_ind_spec_exact platform domain domainNode hdom htry
      8 (le_refl 8) q1 0#usize (by omega) hq1_len hq1_c
  refine ⟨val2, hval2, by simpa [h0v] using hlen, fun i => ?_⟩
  obtain ⟨hc, he⟩ := hspec i.val (by simpa [h0v] using i.isLt)
  refine ⟨hc, ?_⟩
  rw [he, h0v, hdom.level0 i.val i.isLt]
  have hfn : (fun j : Fin (2 ^ 8) => absWide q1.val[j.val]!) = qVals := by
    funext j; exact hq1_e j
  rw [hfn]

/-! ## 4. Exact-Size Stage 8 Payloads, Outcome & Opening Bridge -/

theorem stage8_transcript_payloads_eq_exact {Ch : Type}
    (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (hRev : ReverseBitsTotal)
    (H : Hash) (x : Public)
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues backend.domain domainNode)
    (guardPayload : PTOP.GuardModel.Public Ch)
    (w8 : Stage8PrefixWitness H backend built reserved context) :
    let c := issuedTraceRecord guardPayload built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
    let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c
    Stage8TranscriptPayloadsEq w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 ∧
    wideExactEqE5 w8.gamma mv.gammaModel ∧
    wideExactEqE5 w8.kappa mv.kappaModel ∧
    wideExactEqE5 w8.alpha0 mv.alpha0Model ∧
    wideExactEqE5 w8.alpha1 mv.alpha1Model ∧
    wideExactEqE5 w8.inactive (FieldInstanceVb.ext54.symm mv.inactiveVal) ∧
    w8.c1bytes.val.map sourceByte = mv.c1bytesVal ∧
    w8.root = sourceState mv.foldedRoot ∧
    w8.val2.val.length = 2 ^ 18 ∧
    (∀ i : Fin (2 ^ 18), wideExactEqE5 w8.val2.val[i.val]! (mv.wordModel i)) ∧
    PrivateSaltsMatchesModel w8.val3 mv.foldedInput ∧
    w8.val4.levels.val.length = 19 ∧
    (∀ lv, lv < 19 → (w8.val4.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
    (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
      (w8.val4.levels.val[lv]!).val[j]! =
        sourceState (PModel.foldRow x (foldedHash6 H) mv.foldedInput lv j)) := by
  dsimp only
  let c := issuedTraceRecord guardPayload built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
  have h29v : (29#usize).val = 29 := rfl
  have h32v : (32#usize).val = 32 := rfl
  have hderef_val : ∀ {α : Type} (u : alloc.vec.Vec α), (alloc.vec.Vec.deref u).val = u.val := by
    intro α u; simp [alloc.vec.Vec.deref]
  have hca : ValuePointCanonical built.alpha := valuePointCanonical_of_interface platform hI
  have hcz : EndpointCanonical built.z := endpointCanonical_of_interface platform hI
  have hsem_eq : w8.semStateBytes = sourceState semState := by
    have h := semantic_transcript_state_eq_of_interface hI
    simpa using w8.hsemState.symm.trans h
  let s0 := H (OpeningFrame5.start 2 semState).address
  have ht0_eq : w8.t0 = { state := sourceState s0, hash := H } := by
    have h := (w8.ht0 (fun t => .done (ok t))).2
    rw [hsem_eq] at h
    exact transcript_new_eq_model H semState w8.t0 (by simpa [eval] using h)
  let p27 := s8_p27 m5 columnsModel
  have ⟨hy1_len, hy1_map⟩ := w8_y1_eq_model platform H hI w8
  have hy1_map' : w8.y1.val.map sourceByte = p27 := hy1_map
  let g := blockAnswers5 H s0 27 p27
  let gammaModel := gammaSample5 g.squeezed
  have ht1_eval : (eval H (transcriptScalarProgram { state := sourceState s0, hash := H } 27#u8
      (alloc.vec.Vec.deref w8.y1) true (fun p => .done (ok p)))).2 = ok (w8.gamma, w8.t1) := by
    have h1 := (w8.ht1 (fun p => .done (ok p))).2
    rw [ht0_eq] at h1
    simpa [eval] using h1
  obtain ⟨ht1_state, _, hgamma_samp⟩ :=
    transcript_scalar_eq_model platform H s0 27#u8 (alloc.vec.Vec.deref w8.y1) true
      (by rw [hderef_val, hy1_len]; decide) (by decide) w8.gamma w8.t1 ht1_eval
  have ht1_state' : w8.t1 = { state := sourceState g.advanced, hash := H } := by
    simpa [g, hderef_val, hy1_map'] using ht1_state
  have hgamma_w : wideExactEqE5 w8.gamma gammaModel := by
    have hgs : sampler.gamma_sample (sourceState g.squeezed) = ok w8.gamma := by
      simpa [g, hderef_val, hy1_map'] using hgamma_samp
    obtain ⟨w, hw, hwe⟩ := gamma_sample_eq_model platform g.squeezed
    have heq : w = w8.gamma := Result.ok_injective (hw.symm.trans hgs)
    exact heq ▸ hwe
  have hgamma_c : CanonWide w8.gamma := canonWide_of_wideExactEqE5 hgamma_w
  have hgamma_abs : absWide w8.gamma = FieldInstanceVb.ext54 gammaModel :=
    absWide_eq_ext54_of_wideExactEqE5 hgamma_w
  obtain ⟨coeffs', hcoeffs', hclen', hc_entry⟩ :=
    opening_coefficients_spec platform (alloc.vec.Vec.deref backend.messages)
      (by rw [hderef_val]; exact hI.messages_len)
  have hcoeffs_eq : w8.coefficients = coeffs' := by simpa using w8.hcoeffs.symm.trans hcoeffs'
  obtain ⟨gp', hgp', hgp_spec⟩ := weights_powers_spec platform (N := 29#usize) (by omega) w8.gamma hgamma_c
  have hgp_eq : w8.gp = gp' := by simpa using w8.hgp.symm.trans hgp'
  obtain ⟨q', hq', hq'_len, hq'_spec⟩ :=
    opening_batch_spec platform (alloc.vec.Vec.deref w8.coefficients)
      (by rw [hderef_val, hcoeffs_eq]; exact hclen') w8.gp (s8_cVals columnsModel)
      (fun l => (FieldInstanceVb.ext54 gammaModel) ^ l.val)
      (fun l j => by
        rw [hderef_val, hcoeffs_eq, hc_entry l j, hderef_val]
        exact canonWide_of_wideExactEqE5 (hI.messages_eq l (PTOP.ProtocolRecords.s2Row j)))
      (fun l j => by
        rw [hderef_val, hcoeffs_eq, hc_entry l j, hderef_val]
        exact absWide_eq_ext54_of_wideExactEqE5 (hI.messages_eq l (PTOP.ProtocolRecords.s2Row j)))
      (fun l => by rw [hgp_eq]; exact (hgp_spec l.val (by omega)).1)
      (fun l => by rw [hgp_eq, (hgp_spec l.val (by omega)).2, hgamma_abs])
  have hq_eq : w8.q = q' := by simpa using w8.hq.symm.trans hq'
  have hraw7 : ∀ (kind : Fin 7) (j : Fin 1024), ∃ out,
      weights.Weights.raw w8.w
        (Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac))
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok out ∧
      PVQM31.CanonQM31 out ∧ absQ out = rawWeightModel c kind j :=
    fun kind j => weights_raw_all7_spec platform guardPayload built.alpha hca built.z hcz
      w8.w w8.hw (Array.repeat 22#usize 0#u32) hRev kind j
  obtain ⟨inact', hinact', cinact', einact'⟩ :=
    opening_inactive_spec platform (alloc.vec.Vec.deref w8.q) (by rw [hderef_val, hq_eq]; exact hq'_len)
      w8.w (s8_qVals gammaModel columnsModel) (fun j => rawWeightModel c 0 j)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).1)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).2)
      (fun j => by
        obtain ⟨r, hr, cr, er⟩ := hraw7 0 j
        have h0u : Usize.ofNatCore (0 : Fin 7).val (by have := (0 : Fin 7).isLt; scalar_tac) = 0#usize := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.ofNatCore_val_eq]
          exact (show (0#usize).val = 0 from rfl).symm
        rw [h0u] at hr
        exact ⟨r, hr, cr, er⟩)
  have hinact_eq : w8.inactive = inact' := by simpa using w8.hinactive.symm.trans hinact'
  let inactiveVal := s8_inactiveVal c gammaModel columnsModel
  have hinact_w : wideExactEqE5 w8.inactive (FieldInstanceVb.ext54.symm inactiveVal) := by
    apply wideExactEqE5_of_absWide_eq_ext54 (by rw [hinact_eq]; exact cinact')
    rw [hinact_eq, einact', FieldInstanceVb.ext54.apply_symm_apply]
    rfl
  obtain ⟨a1', ha1', ha1_map⟩ := wide_to_le_bytes_eq_encodeE23 platform w8.inactive
    (FieldInstanceVb.ext54.symm inactiveVal) hinact_w
  have ha1_eq : w8.a1 = a1' := by simpa using w8.ha1.symm.trans ha1'
  have ha1_len : w8.a1.val.length = 32 := by rw [w8.a1.property, h32v]
  let p28 := s8_p28 c gammaModel columnsModel
  have ha1_map' : w8.a1.val.map sourceByte = p28 := by rw [ha1_eq]; exact ha1_map
  let k := blockAnswers5 H g.advanced 28 p28
  let kappaModel := ordinarySample5 k.squeezed
  have ht2_eval : (eval H (transcriptScalarProgram { state := sourceState g.advanced, hash := H } 28#u8
      (Array.to_slice w8.a1) false (fun p => .done (ok p)))).2 = ok (w8.kappa, w8.t2) := by
    have h1 := (w8.ht2 (fun p => .done (ok p))).2
    rw [ht1_state'] at h1
    simpa [eval] using h1
  obtain ⟨ht2_state, _, hkappa_samp⟩ :=
    transcript_scalar_eq_model platform H g.advanced 28#u8 (Array.to_slice w8.a1) false
      (by simp [Array.to_slice, ha1_len]) (by decide) w8.kappa w8.t2 ht2_eval
  have ht2_state' : w8.t2 = { state := sourceState k.advanced, hash := H } := by
    simpa [k, Array.to_slice, ha1_map'] using ht2_state
  have hkappa_w : wideExactEqE5 w8.kappa kappaModel := by
    have hks : sampler.ordinary_sample (sourceState k.squeezed) = ok w8.kappa := by
      simpa [k, Array.to_slice, ha1_map'] using hkappa_samp
    obtain ⟨w, hw, hwe⟩ := ordinary_sample_eq_model platform k.squeezed
    have heq : w = w8.kappa := Result.ok_injective (hw.symm.trans hks)
    exact heq ▸ hwe
  have hkappa_c : CanonWide w8.kappa := canonWide_of_wideExactEqE5 hkappa_w
  have hkappa_abs : absWide w8.kappa = FieldInstanceVb.ext54 kappaModel :=
    absWide_eq_ext54_of_wideExactEqE5 hkappa_w
  have htry_wide : ∀ (n : Usize), EvalExactSize n →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = [] := fun n hn => by
    obtain ⟨out, hout⟩ := havail.tryReserveExact aspis_core.field.wide_exact.WideExact alloc.alloc.Global
      (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n ⟨rfl, Or.inl ⟨rfl, HEq.rfl, hn⟩⟩
    exact ⟨out, hout, by have hv := hres _ _ _ _ _ hout; simpa [alloc.vec.Vec.new] using hv⟩
  obtain ⟨val1', hval1', hval1'_len, hval1'_spec⟩ :=
    weights_materialize_spec platform w8.w w8.kappa hkappa_c (rawWeightModel c) hraw7
      (htry_wide 1024#usize evalExactSize_1024)
  have hval1_eq : w8.val1 = val1' := by simpa using w8.hval1.symm.trans hval1'
  obtain ⟨c0', hc0', hc0'_canon, hc0'_abs⟩ :=
    prover_round_eq_protocol_round platform (m := 256) (by omega)
      (alloc.vec.Vec.deref w8.q) (alloc.vec.Vec.deref w8.val1)
      (by rw [hderef_val, hq_eq]; exact hq'_len)
      (by rw [hderef_val, hval1_eq]; exact hval1'_len)
      (s8_qVals gammaModel columnsModel) (s8_wVals c kappaModel)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).1)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).2)
      (fun j => by rw [hderef_val, hval1_eq]; exact (hval1'_spec j).1)
      (fun j => by rw [hderef_val, hval1_eq, (hval1'_spec j).2, hkappa_abs]; rfl)
  have hc0_eq : w8.c0 = c0' := by simpa using w8.hc0.symm.trans hc0'
  obtain ⟨c0b', hc0b', hc0b'_len, hc0b'_map⟩ :=
    encoded_slice_eq_encodeE23 platform (n := 7) (by omega) (Array.to_slice w8.c0)
      (by simpa [Array.to_slice] using w8.c0.property.trans (show (7#usize).val = 7 from rfl))
      (fun r : Fin 7 => FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.round (n := 256)
        (s8_wVals c kappaModel) (s8_qVals gammaModel columnsModel) r))
      (fun r => by
        have hts : (Array.to_slice c0').val = c0'.val := by simp [Array.to_slice]
        apply wideExactEqE5_of_absWide_eq_ext54
        · rw [hc0_eq, hts]; exact hc0'_canon r
        · rw [hc0_eq, hts, hc0'_abs r, FieldInstanceVb.ext54.apply_symm_apply])
  have hc0b_eq : w8.c0bytes = c0b' := by simpa using w8.hc0bytes.symm.trans hc0b'
  have hc0b_len : w8.c0bytes.val.length = 32 * 7 := by rw [hc0b_eq]; exact hc0b'_len
  let p29 := s8_p29 c gammaModel kappaModel columnsModel
  have hc0b_map : w8.c0bytes.val.map sourceByte = p29 := by rw [hc0b_eq]; exact hc0b'_map
  let b0 := blockAnswers5 H k.advanced 29 p29
  let alpha0Model := ordinarySample5 b0.squeezed
  have ht3_eval : (eval H (transcriptScalarProgram { state := sourceState k.advanced, hash := H } 29#u8
      (alloc.vec.Vec.deref w8.c0bytes) false (fun p => .done (ok p)))).2 = ok (w8.alpha0, w8.t3) := by
    have h1 := (w8.ht3 (fun p => .done (ok p))).2
    rw [ht2_state'] at h1
    simpa [eval] using h1
  obtain ⟨ht3_state, _, halpha0_samp⟩ :=
    transcript_scalar_eq_model platform H k.advanced 29#u8 (alloc.vec.Vec.deref w8.c0bytes) false
      (by rw [hderef_val, hc0b_len]; decide) (by decide) w8.alpha0 w8.t3 ht3_eval
  have ht3_state' : w8.t3 = { state := sourceState b0.advanced, hash := H } := by
    simpa [b0, hderef_val, hc0b_map] using ht3_state
  have halpha0_w : wideExactEqE5 w8.alpha0 alpha0Model := by
    have has : sampler.ordinary_sample (sourceState b0.squeezed) = ok w8.alpha0 := by
      simpa [b0, hderef_val, hc0b_map] using halpha0_samp
    obtain ⟨w, hw, hwe⟩ := ordinary_sample_eq_model platform b0.squeezed
    have heq : w = w8.alpha0 := Result.ok_injective (hw.symm.trans has)
    exact heq ▸ hwe
  have halpha0_c : CanonWide w8.alpha0 := canonWide_of_wideExactEqE5 halpha0_w
  have halpha0_abs : absWide w8.alpha0 = FieldInstanceVb.ext54 alpha0Model :=
    absWide_eq_ext54_of_wideExactEqE5 halpha0_w
  let q1Vals : Fin 256 → FieldInstance54.WideE :=
    PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0Model) (s8_qVals gammaModel columnsModel)
  let w1Vals : Fin 256 → FieldInstance54.WideE :=
    PTOP.ProtocolRecords.dual (n := 256) (FieldInstanceVb.ext54 alpha0Model) (s8_wVals c kappaModel)
  obtain ⟨q1', hq1', hq1'_len, hq1'_spec⟩ :=
    prover_fold_spec platform (m := 256) (by omega)
      (alloc.vec.Vec.deref w8.q) (by rw [hderef_val, hq_eq]; exact hq'_len) (s8_qVals gammaModel columnsModel)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).1)
      (fun j => by rw [hderef_val, hq_eq]; exact (hq'_spec j).2)
      w8.alpha0 halpha0_c false
  have hq1_eq : w8.q1 = q1' := by simpa using w8.hq1.symm.trans hq1'
  obtain ⟨w1', hw1', hw1'_len, hw1'_spec⟩ :=
    prover_fold_spec platform (m := 256) (by omega)
      (alloc.vec.Vec.deref w8.val1) (by rw [hderef_val, hval1_eq]; exact hval1'_len) (s8_wVals c kappaModel)
      (fun j => by rw [hderef_val, hval1_eq]; exact (hval1'_spec j).1)
      (fun j => by rw [hderef_val, hval1_eq, (hval1'_spec j).2, hkappa_abs]; rfl)
      w8.alpha0 halpha0_c true
  have hw1_eq : w8.w1 = w1' := by simpa using w8.hw1.symm.trans hw1'
  obtain ⟨val2', hval2', hval2'_len, hval2'_spec⟩ :=
    encoding_domain_evaluate_spec_exact platform backend.domain domainNode hdom
      (alloc.vec.Vec.deref w8.q1) (by rw [hderef_val, hq1_eq]; exact hq1'_len) q1Vals
      (fun j => by rw [hderef_val, hq1_eq]; exact (hq1'_spec j).1)
      (fun j => by rw [hderef_val, hq1_eq]; simpa [q1Vals, halpha0_abs] using (hq1'_spec j).2)
      htry_wide
  have hval2_eq : w8.val2 = val2' := by simpa using w8.hval2.symm.trans hval2'
  let wordModel := s8_wordModel gammaModel alpha0Model columnsModel domainNode
  have hval2_w : ∀ i : Fin (2 ^ 18), wideExactEqE5 w8.val2.val[i.val]! (wordModel i) := by
    intro i
    apply wideExactEqE5_of_absWide_eq_ext54
    · rw [hval2_eq]; exact (hval2'_spec i).1
    · rw [hval2_eq, (hval2'_spec i).2]
      dsimp only [wordModel, s8_wordModel]
      rw [FieldInstanceVb.ext54.apply_symm_apply]
  let d := s8_foldedInput H ctx saltSeed wordModel
  have hpay_folded : FoldedLeafBytesMatchModel (alloc.vec.Vec.deref w8.val2) d :=
    folded_leaf_bytes_match_of_eval platform (alloc.vec.Vec.deref w8.val2)
      (by rw [hderef_val, hval2_eq]; exact hval2'_len) wordModel
      (fun i => by rw [hderef_val]; exact hval2_w i)
      d (fun i hi => by simp [d, s8_foldedInput, hi])
  have htry_salts : ∃ out : alloc.vec.Vec (Array U8 32#usize),
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize =
        ok (core.result.Result.Ok (), out) ∧ out.val = [] := by
    obtain ⟨out, hout⟩ := havail.tryReserveExact (Array U8 32#usize) alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize ⟨rfl, Or.inr ⟨rfl, HEq.rfl, rfl⟩⟩
    exact ⟨out, hout, by have hv := hres _ _ _ _ _ hout; simpa [alloc.vec.Vec.new] using hv⟩
  have hdsalt : ∀ i, i < 2 ^ 18 →
      d.salt i = answer H (saltFrame H ctx saltSeed 0x72 i) := by
    intro i hi
    dsimp only [d, s8_foldedInput]
    unfold answerAt
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  obtain ⟨hsalts_match, htree_len, htree_lvlen, htree_lv, hroot_eq⟩ :=
    w8_folded_tree_all_levels_eq platform hasref H x hI w8 htry_salts d hpay_folded hdsalt
  obtain ⟨c1', hc1', hc1'_canon, hc1'_abs⟩ :=
    prover_round_eq_protocol_round platform (m := 64) (by omega)
      (alloc.vec.Vec.deref w8.q1) (alloc.vec.Vec.deref w8.w1)
      (by rw [hderef_val, hq1_eq]; exact hq1'_len)
      (by rw [hderef_val, hw1_eq]; exact hw1'_len)
      q1Vals w1Vals
      (fun j => by rw [hderef_val, hq1_eq]; exact (hq1'_spec j).1)
      (fun j => by rw [hderef_val, hq1_eq]; simpa [q1Vals, halpha0_abs] using (hq1'_spec j).2)
      (fun j => by rw [hderef_val, hw1_eq]; exact (hw1'_spec j).1)
      (fun j => by rw [hderef_val, hw1_eq]; simpa [w1Vals, halpha0_abs] using (hw1'_spec j).2)
  have hc1_eq : w8.c1 = c1' := by simpa using w8.hc1.symm.trans hc1'
  let c1bytesVal := s8_c1bytes c gammaModel kappaModel alpha0Model columnsModel
  obtain ⟨c1b', hc1b', hc1b'_len, hc1b'_map⟩ :=
    encoded_slice_eq_encodeE23 platform (n := 7) (by omega) (Array.to_slice w8.c1)
      (by simpa [Array.to_slice] using w8.c1.property.trans (show (7#usize).val = 7 from rfl))
      (fun r : Fin 7 => FieldInstanceVb.ext54.symm (PTOP.ProtocolRecords.round (n := 64) w1Vals q1Vals r))
      (fun r => by
        have hts : (Array.to_slice c1').val = c1'.val := by simp [Array.to_slice]
        apply wideExactEqE5_of_absWide_eq_ext54
        · rw [hc1_eq, hts]; exact hc1'_canon r
        · rw [hc1_eq, hts, hc1'_abs r, FieldInstanceVb.ext54.apply_symm_apply])
  have hc1b_eq : w8.c1bytes = c1b' := by simpa using w8.hc1bytes.symm.trans hc1b'
  have hc1b_len : w8.c1bytes.val.length = 32 * 7 := by rw [hc1b_eq]; exact hc1b'_len
  have hc1b_map : w8.c1bytes.val.map sourceByte = c1bytesVal := by rw [hc1b_eq]; exact hc1b'_map
  have hpay0_val : w8.payload.val = w8.root.val := by
    have hspec := I2.spec_to_ok29 (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (Array.to_slice w8.root)
      (by intro a _; rfl))
    obtain ⟨v, hv, hvv⟩ := hspec
    have heq : w8.payload = v := Result.ok_injective (w8.hpayload.symm.trans hv)
    have hv1 : v.val = v.slice.val := rfl
    have hv2 : (Array.to_slice w8.root).val = w8.root.val := by simp [Array.to_slice]
    rw [heq, hv1, ← congrArg Slice.val hvv, hv2]
  have hpay1_val : w8.payload1.val = w8.root.val ++ w8.c1bytes.val := by
    have hfit : w8.payload.val.length + (alloc.vec.Vec.deref w8.c1bytes).val.length ≤ Usize.max := by
      have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
      rw [hpay0_val, w8.root.property, h32v, hderef_val, hc1b_len]; omega
    have h1 := w8.hpayload1
    unfold alloc.vec.Vec.extend_from_slice at h1
    have hfit' : w8.payload.length + (alloc.vec.Vec.deref w8.c1bytes).length ≤ Usize.max := hfit
    simp only [hfit', ↓reduceDIte] at h1
    obtain ⟨l, hl, hlv, _⟩ := I2.spec_to_ok29
      (List.clone_spec (l := (alloc.vec.Vec.deref w8.c1bytes).val) (clone := core.clone.CloneU8.clone) (by intro a _; rfl))
    rw [hl, bind_tc_ok] at h1
    have h2 := Result.ok_injective h1
    rw [← h2, alloc.vec.Vec.from_val, hpay0_val, hlv, hderef_val]
  let p30 := bytes (foldedRoot6 x H d 18) ++ c1bytesVal
  have hp30_len : w8.payload1.val.length = 32 + 32 * 7 := by
    rw [hpay1_val, List.length_append, w8.root.property, h32v, hc1b_len]
  have hp30_map : w8.payload1.val.map sourceByte = p30 := by
    rw [hpay1_val, List.map_append, hroot_eq, sourceState_bytes, hc1b_map]
  let b1 := blockAnswers5 H b0.advanced 30 p30
  let alpha1Model := ordinarySample5 b1.squeezed
  have ht4_eval : (eval H (transcriptScalarProgram { state := sourceState b0.advanced, hash := H } 30#u8
      (alloc.vec.Vec.deref w8.payload1) false (fun p => .done (ok p)))).2 = ok (w8.alpha1, w8.t4) := by
    have h1 := (w8.ht4 (fun p => .done (ok p))).2
    rw [ht3_state'] at h1
    simpa [eval] using h1
  obtain ⟨_, _, halpha1_samp⟩ :=
    transcript_scalar_eq_model platform H b0.advanced 30#u8 (alloc.vec.Vec.deref w8.payload1) false
      (by rw [hderef_val, hp30_len]; decide) (by decide) w8.alpha1 w8.t4 ht4_eval
  have halpha1_w : wideExactEqE5 w8.alpha1 alpha1Model := by
    have has : sampler.ordinary_sample (sourceState b1.squeezed) = ok w8.alpha1 := by
      simpa [b1, hderef_val, hp30_map] using halpha1_samp
    obtain ⟨w, hw, hwe⟩ := ordinary_sample_eq_model platform b1.squeezed
    have heq : w = w8.alpha1 := Result.ok_injective (hw.symm.trans has)
    exact heq ▸ hwe
  have halpha1_c : CanonWide w8.alpha1 := canonWide_of_wideExactEqE5 halpha1_w
  have halpha1_abs : absWide w8.alpha1 = FieldInstanceVb.ext54 alpha1Model :=
    absWide_eq_ext54_of_wideExactEqE5 halpha1_w
  obtain ⟨fm', hfm', hfm'_len, hfm'_spec⟩ :=
    prover_fold_spec platform (m := 64) (by omega)
      (alloc.vec.Vec.deref w8.q1) (by rw [hderef_val, hq1_eq]; exact hq1'_len) q1Vals
      (fun j => by rw [hderef_val, hq1_eq]; exact (hq1'_spec j).1)
      (fun j => by rw [hderef_val, hq1_eq]; simpa [q1Vals, halpha0_abs] using (hq1'_spec j).2)
      w8.alpha1 halpha1_c false
  have hfm_eq : w8.final_message = fm' := by simpa using w8.hfinal.symm.trans hfm'
  let p31 := s8_p31 gammaModel alpha0Model alpha1Model columnsModel
  obtain ⟨fb', hfb', hfb'_len, hfb'_map⟩ :=
    encoded_slice_eq_encodeE23 platform (n := 64) (by omega) (alloc.vec.Vec.deref w8.final_message)
      (by rw [hderef_val, hfm_eq]; exact hfm'_len)
      (fun i : Fin 64 => FieldInstanceVb.ext54.symm
        (PTOP.ProtocolRecords.fold (n := 64) (FieldInstanceVb.ext54 alpha1Model) q1Vals i))
      (fun i => by
        apply wideExactEqE5_of_absWide_eq_ext54
        · rw [hderef_val, hfm_eq]; exact (hfm'_spec i).1
        · rw [hderef_val, hfm_eq, FieldInstanceVb.ext54.apply_symm_apply]
          simpa [halpha1_abs] using (hfm'_spec i).2)
  have hfb_eq : w8.fbytes = fb' := by simpa using w8.hfbytes.symm.trans hfb'
  have hfb_len : w8.fbytes.val.length = 32 * 64 := by rw [hfb_eq]; exact hfb'_len
  have hfb_map : w8.fbytes.val.map sourceByte = p31 := by rw [hfb_eq]; exact hfb'_map
  refine ⟨⟨hy1_map', ha1_map', hc0b_map, hp30_map, hfb_map,
    by omega, by omega, by omega, by omega, by omega⟩,
    hgamma_w, hkappa_w, halpha0_w, halpha1_w,
    hinact_w, hc1b_map, hroot_eq,
    by rw [hval2_eq]; exact hval2'_len, hval2_w,
    hsalts_match, htree_len, htree_lvlen, htree_lv⟩

private theorem array2_index0_ok_ex8 {α : Type} [Inhabited α] (a : Array α 2#usize) :
    Array.index_usize a 0#usize = ok a.val[0]! := by
  have hlen : a.val.length = 2 := by simpa using a.property
  have h0 : (0#usize).val < a.val.length := by rw [hlen]; decide
  have h0' : (0#usize).val < a.length := by simpa [Array.length] using h0
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec a 0#usize h0')
  rw [hx, hval]
  exact congrArg ok (getElem!_pos a.val (0#usize).val h0).symm

private theorem queries_to_vec_ok_ex8 (queries : Array U32 22#usize) :
    ∃ qv : alloc.vec.Vec U32,
      alloc.slice.Slice.to_vec core.clone.CloneU32 (Array.to_slice queries) = ok qv ∧
      qv.val = queries.val := by
  have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 (Array.to_slice queries)
    (fun _ _ => rfl)
  obtain ⟨qv, hqv, hval⟩ := I2.spec_to_ok29 hsp
  exact ⟨qv, hqv, by simpa [Array.to_slice, alloc.vec.Vec.val] using congrArg Slice.val hval.symm⟩

theorem prove_from_semantics_outcome_eq_exact {CheckT Ch : Type}
    (AttemptCheckInst : prover.AttemptCheck CheckT)
    (chk : CheckT)
    (platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (R : GuardLibraryRows2)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (p27 p28 p29 p30 p31 : Bytes)
    (guardPayload : PTOP.GuardModel.Public Ch)
    (traceGuardModel guard4Model decModel : Bool)
    (modelPub : Publication)
    (hpay_vals : ∀ w8 : Stage8PrefixWitness H backend built reserved context,
      Stage8TranscriptPayloadsEq w8 p27 p28 p29 p30 p31)
    (hguards_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      let grec := issuedGuardRecord2 R guardPayload built.alpha built.z
        w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries
      traceGuardModel = decide (PTOP.GuardModel.traceGuard grec) ∧
      guard4Model = decide (PTOP.GuardModel.guard4Fixed grec))
    (hcheck_eq : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize) (qv : alloc.vec.Vec U32),
      w8.qres = .Ok queries → qv.val = queries.val →
      AttemptCheckInst.accepted chk
        { alpha := built.alpha,
          z := Array.make 2#usize [
            Array.make 2#usize [(built.z.val[0]!).x, (built.z.val[0]!).y],
            Array.make 2#usize [w8.scp.x, w8.scp.y]
          ],
          gamma := w8.gamma, kappa := w8.kappa,
          alpha0 := w8.alpha0, alpha1 := w8.alpha1, queries := qv } =
        ok (decModel, chk))
    (hpub_bytes : ∀ (w8 : Stage8PrefixWitness H backend built reserved context)
      (queries : Array U32 22#usize),
      w8.qres = .Ok queries →
      traceGuardModel = true → guard4Model = true → decModel = true →
      ∃ wire : alloc.vec.Vec U8,
        prover.publish_compact
          { variant := .S2, semantic := alloc.vec.Vec.deref built.bytes,
            y1 := alloc.vec.Vec.deref w8.y1, inactive := w8.inactive,
            c0bytes := alloc.vec.Vec.deref w8.c0bytes, root := w8.root,
            c1bytes := alloc.vec.Vec.deref w8.c1bytes,
            fbytes := alloc.vec.Vec.deref w8.fbytes, queries := queries,
            c1 := backend.c1, c2 := backend.c2,
            folded_word := alloc.vec.Vec.deref w8.val2,
            folded_salts := w8.val3, tree := w8.val4 } = ok (.Ok wire) ∧
        wire.val.map sourceByte = compactProofBytesOfPublication modelPub) :
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g := blockAnswers5 H s0 27 p27
    let k := blockAnswers5 H g.advanced 28 p28
    let b0 := blockAnswers5 H k.advanced 29 p29
    let b1 := blockAnswers5 H b0.advanced 30 p30
    let qr := queryAnswers5 H b1.advanced p31
    prover.prove_from_semantics oracleDigest AttemptCheckInst pub .S2 H backend built
      (reserved, context) chk =
      match qr.outcome with
      | .exhausted _ => ok (.Err verifier.Error.Rejected, chk)
      | .accepted _ _ =>
          if !traceGuardModel then ok (.Err verifier.Error.Rejected, chk)
          else if !guard4Model then ok (.Err verifier.Error.Rejected, chk)
          else if decModel then ok (.Ok (compactPayload modelPub).1, chk)
          else ok (.Err verifier.Error.Rejected, chk) := by
  obtain ⟨w8⟩ := stage8_prefix_witness_of_interface_exact platform hasref havail hres H hI
  rw [prove_from_semantics_reduces_to_suffix platform AttemptCheckInst H pub backend built
    reserved context chk w8]
  have hchain := stage8_transcript_chain_eq platform H hI w8 p27 p28 p29 p30 p31 (hpay_vals w8)
  dsimp only at hchain ⊢
  obtain ⟨ht0_eq, ht1_eq, ht2_eq, ht3_eq, ht4_eq,
    hgamma, hkappa, halpha0, halpha1, hqueries_src, hqout⟩ := hchain
  have hP3 : Package3SemanticInputsCanonical built := package3_canonical_of_interface hI
  have hAny : StdIteratorAnyRangeUsize := stdIteratorAnyRangeUsize_of_adopted anyR
  cases hout : (queryAnswers5 H
      (blockAnswers5 H
        (blockAnswers5 H
          (blockAnswers5 H
            (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced
            28 p28).advanced
          29 p29).advanced
        30 p30).advanced
      p31).outcome with
  | exhausted pos =>
    rw [hout] at hqout
    rw [hqout]
    have hsuf := suffix_query_exhausted AttemptCheckInst H backend built chk
      w8.scp w8.y1 w8.w w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1
      w8.c0bytes w8.c1bytes w8.fbytes w8.root w8.val2 w8.val3 w8.val4
      verifier.Error.Transcript w8.t5 query_error_transcript (fun out => .done (ok out))
    exact (congrArg Prod.snd hsuf).trans rfl
  | accepted pos sel =>
    rw [hout] at hqout
    obtain ⟨⟨queries, hqres⟩, _ht5⟩ := hqout
    rw [hqres] at hqueries_src ⊢
    obtain ⟨htg_eq, hg4_eq⟩ := hguards_eq w8 queries hqres
    have hrho := fun k res hk =>
      @transcript_scalar_k_row32_const
        ((core.result.Result (alloc.vec.Vec U8) verifier.Error) × CheckT)
        H w8.t5 k res hk
    cases htg : traceGuardModel with
    | false =>
      have htg_false : ¬ PTOP.GuardModel.traceGuard (issuedGuardRecord2 R guardPayload
          built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
        rw [htg] at htg_eq
        exact of_decide_eq_false htg_eq.symm
      have hsuf := suffix_trace_guard_refused AttemptCheckInst R hAny guardPayload
        H backend built hP3 chk w8.scp w8.y1 w8.w w8.inactive w8.val1
        w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes w8.fbytes
        w8.root w8.val2 w8.val3 w8.val4 queries w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
        w8.hw hqueries_src htg_false (fun out => .done (ok out)) (fun _ => rfl) hrho
      simpa [eval] using hsuf.2
    | true =>
      have htg_true : PTOP.GuardModel.traceGuard (issuedGuardRecord2 R guardPayload
          built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
        rw [htg] at htg_eq
        exact of_decide_eq_true htg_eq.symm
      cases hg4 : guard4Model with
      | false =>
        have hg4_false : ¬ PTOP.GuardModel.guard4Fixed (issuedGuardRecord2 R guardPayload
            built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
          rw [hg4] at hg4_eq
          exact of_decide_eq_false hg4_eq.symm
        have hsuf := suffix_guard4_refused AttemptCheckInst R hAny hactive_masks guardPayload
          H backend built hP3 chk w8.scp w8.y1 w8.w w8.inactive w8.val1
          w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes w8.fbytes
          w8.root w8.val2 w8.val3 w8.val4 queries w8.t0 w8.t1 w8.t2 w8.t3 w8.t4 w8.t5
          (alloc.vec.Vec.deref w8.y1) (Array.to_slice w8.a1) (alloc.vec.Vec.deref w8.c0bytes)
          (alloc.vec.Vec.deref w8.payload1) (alloc.vec.Vec.deref w8.fbytes)
          hgamma w8.hw hkappa w8.hval1 halpha0 halpha1 hqueries_src htg_true hg4_false
          (fun out => .done (ok out)) (fun _ => rfl) hrho
        simpa [eval] using hsuf.2
      | true =>
        have hg4_true : PTOP.GuardModel.guard4Fixed (issuedGuardRecord2 R guardPayload
            built.alpha built.z w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries) := by
          rw [hg4] at hg4_eq
          exact of_decide_eq_true hg4_eq.symm
        have hscp1 := array2_index0_ok_ex8 built.z
        have ha2 := array2_index0_ok_ex8 built.roots
        obtain ⟨qv, hqv, hqv_val⟩ := queries_to_vec_ok_ex8 queries
        have hacc := hcheck_eq w8 queries qv hqres hqv_val
        cases hdec : decModel with
        | false =>
          rw [hdec] at hacc
          have hsuf := suffix_public_check_rejected AttemptCheckInst R hAny hactive_masks
            guardPayload H backend built hP3 chk chk w8.scp (built.z.val[0]!) w8.y1 w8.w
            w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes
            w8.fbytes w8.root (built.roots.val[0]!) w8.val2 w8.val3 w8.val4 queries qv
            w8.t0 w8.t1 w8.t2 w8.t3 w8.t4 w8.t5
            (alloc.vec.Vec.deref w8.y1) (Array.to_slice w8.a1) (alloc.vec.Vec.deref w8.c0bytes)
            (alloc.vec.Vec.deref w8.payload1) (alloc.vec.Vec.deref w8.fbytes)
            hgamma w8.hw hkappa w8.hval1 halpha0 halpha1 hqueries_src htg_true hg4_true
            hscp1 hqv ha2 hacc (fun out => .done (ok out)) (fun _ => rfl) hrho
          simpa [eval] using hsuf.2
        | true =>
          rw [hdec] at hacc
          obtain ⟨wire, hpub_ok, hwire_bytes⟩ := hpub_bytes w8 queries hqres htg hg4 hdec
          have hwire_eq := (publish_compact_eq_compactPayload_of_bytes modelPub wire hwire_bytes).1
          have hsuf := suffix_published AttemptCheckInst R hAny hactive_masks
            guardPayload H backend built hP3 chk chk w8.scp (built.z.val[0]!) w8.y1 w8.w
            w8.inactive w8.val1 w8.gamma w8.kappa w8.alpha0 w8.alpha1 w8.c0bytes w8.c1bytes
            w8.fbytes w8.root (built.roots.val[0]!) w8.val2 w8.val3 w8.val4 queries qv wire
            w8.t0 w8.t1 w8.t2 w8.t3 w8.t4 w8.t5
            (alloc.vec.Vec.deref w8.y1) (Array.to_slice w8.a1) (alloc.vec.Vec.deref w8.c0bytes)
            (alloc.vec.Vec.deref w8.payload1) (alloc.vec.Vec.deref w8.fbytes)
            hgamma w8.hw hkappa w8.hval1 halpha0 halpha1 hqueries_src htg_true hg4_true
            hscp1 hqv ha2 hacc hpub_ok (fun out => .done (ok out)) (fun _ => rfl) hrho
          simpa [eval, compactPayload, hwire_eq] using hsuf.2

theorem prove_from_semantics_outcome_eq_emittedNonDeg_final_exact
    (platform : I1.PlatformWord64)
    (R : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (hRev : ReverseBitsTotal)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    (H : Hash) (x : Public)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (domainNode : Nat → FieldInstance54.WideE)
    (hdom : DomainLevelsValues backend.domain domainNode)
    (hhigh : SemanticRowsHighZero (priorRecords o))
    (hlow : ColumnsLowOnly columnsModel)
    (hc1_ok : ∀ c, backend.c1 = some c → CommitmentWordsLenOk c)
    (hc2_ok : ∀ c, backend.c2 = some c → CommitmentWordsLenOk c)
    (g : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hg_inactive : g.inactive =
      (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
        (PTOP.GuardModel.physicalRow 0))
    (hg_shift : g.shift = nativeShiftPin3)
    (hg_node : ∀ idx, g.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re - 1))
    (foldPoint : Nat → FieldInstance54.WideE × FieldInstance54.WideE)
    (ch : PublicChallenges7)
    (hch_alpha : ch.alpha = m5.alpha)
    (hch_z0 : ch.z0 = m5.z0)
    (hch_z1 : ch.z1 = m5.z1)
    (hch_gamma :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.gamma = mv.gammaModel)
    (hch_kappa :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.kappa = mv.kappaModel)
    (hch_alpha0 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.alpha0 = mv.alpha0Model)
    (hch_alpha1 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      ch.alpha1 = mv.alpha1Model)
    (hch_queries :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      let s0 := H (OpeningFrame5.start 2 semState).address
      let g0 := blockAnswers5 H s0 27 mv.p27
      let k0 := blockAnswers5 H g0.advanced 28 mv.p28
      let b0 := blockAnswers5 H k0.advanced 29 mv.p29
      let b1 := blockAnswers5 H b0.advanced 30 mv.p30
      let qr := queryAnswers5 H b1.advanced mv.p31
      ch.queries = qr.outcome.positions)
    (es : List SEvent)
    (hes_c1_leaf : ∀ idx, leafData8 es .C1 idx = leafData8 o.priorResult.priorCall.privateRun.events .C1 idx)
    (hes_c1_node : ∀ d p, nodeData8 es .C1 d p = nodeData8 o.priorResult.priorCall.privateRun.events .C1 d p)
    (hes_c2_leaf : ∀ idx, leafData8 es .C2 idx = leafData8 o.priorResult.priorCall.privateRun.events .C2 idx)
    (hes_c2_node : ∀ d p, nodeData8 es .C2 d p = nodeData8 o.priorResult.priorCall.privateRun.events .C2 d p)
    (hes_fold_pay : ∀ v (hv : v < 2 ^ 16),
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 => mv.wordModel ⟨4 * v + j.val, by have := j.isLt; omega⟩)).1 =
      ((leafData8 es .folded v).map OpenedLeaf8.payload).getD [])
    (hes_fold_salt : ∀ v, v < 2 ^ 16 →
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      mv.foldedInput.salt v = ((leafData8 es .folded v).map OpenedLeaf8.salt).getD zero)
    (hes_fold_node : ∀ d < 19, ∀ p < 2 ^ (18 - d),
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      PModel.foldRow x (foldedHash6 H) mv.foldedInput d p = (nodeData8 es .folded d p).getD zero)
    (modelPub : Publication)
    (hpub_roots :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      modelPub.roots = (rootData8 o.priorResult.priorCall.privateRun.events .C1,
        rootData8 o.priorResult.priorCall.privateRun.events .C2, mv.foldedRoot))
    (hpub_recs : ∀ r, r < 27 → recordPayload modelPub.records r = recordPayload (priorRecords o) r)
    (hpub_r27 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 27 = mv.p27)
    (hpub_r28 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 28 = mv.p28)
    (hpub_r29 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 29 = mv.p29)
    (hpub_r30 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 30 = mv.p30)
    (hpub_r31 :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      recordPayload modelPub.records 31 = mv.p31)
    (hpub_qs :
      let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
        (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
      let s0 := H (OpeningFrame5.start 2 semState).address
      let g0 := blockAnswers5 H s0 27 mv.p27
      let k0 := blockAnswers5 H g0.advanced 28 mv.p28
      let b0 := blockAnswers5 H k0.advanced 29 mv.p29
      let b1 := blockAnswers5 H b0.advanced 30 mv.p30
      let qr := queryAnswers5 H b1.advanced mv.p31
      modelPub.queries = qr.outcome.positions)
    (hpub_ops :
      modelPub.openings = modelPub.queries.map fun q =>
        ⟨q, openingData8 es .C1 q, openingData8 es .C2 q, openingData8 es .folded (q / 4)⟩) :
    let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode
      (issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev)
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g0 := blockAnswers5 H s0 27 mv.p27
    let k0 := blockAnswers5 H g0.advanced 28 mv.p28
    let b0 := blockAnswers5 H k0.advanced 29 mv.p29
    let b1 := blockAnswers5 H b0.advanced 30 mv.p30
    let qr := queryAnswers5 H b1.advanced mv.p31
    let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
      PTOP.Satisfier.Native.queryPoint foldPoint ch
    prover.prove_from_semantics oracleDigest PTOP.R2L.Asm3.nonDegenerateCheckInst pub .S2 H backend built
      (reserved, context) () =
      match qr.outcome with
      | .exhausted _ => ok (.Err verifier.Error.Rejected, ())
      | .accepted _ _ =>
          if !(decide (PTOP.GuardModel.traceGuard s)) then ok (.Err verifier.Error.Rejected, ())
          else if !(decide (PTOP.GuardModel.guard4Fixed s)) then ok (.Err verifier.Error.Rejected, ())
          else if decide (PTOP.GuardModel.NonDegenerate s) then ok (.Ok (compactPayload modelPub).1, ())
          else ok (.Err verifier.Error.Rejected, ()) := by
  dsimp only
  let c0 := issuedTraceRecord g built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
  let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c0
  let s0 := H (OpeningFrame5.start 2 semState).address
  let g0 := blockAnswers5 H s0 27 mv.p27
  let k0 := blockAnswers5 H g0.advanced 28 mv.p28
  let b0 := blockAnswers5 H k0.advanced 29 mv.p29
  let b1 := blockAnswers5 H b0.advanced 30 mv.p30
  let qr := queryAnswers5 H b1.advanced mv.p31
  let s := PTOP.GuardModel.sourceIssued g s8Rep54 FieldInstanceVb.ext54
    PTOP.Satisfier.Native.queryPoint foldPoint ch
  have hpay_all := fun (w8 : Stage8PrefixWitness H backend built reserved context) =>
    stage8_transcript_payloads_eq_exact platform hasref hres havail hRev H x hI domainNode hdom g w8
  apply prove_from_semantics_outcome_eq_exact PTOP.R2L.Asm3.nonDegenerateCheckInst () platform
    hasref R anyR hres havail hactive_masks H pub built backend reserved context m5
    semState ctx saltSeed o columnsModel hI mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 s
    (decide (PTOP.GuardModel.traceGuard s))
    (decide (PTOP.GuardModel.guard4Fixed s))
    (decide (PTOP.GuardModel.NonDegenerate s))
    modelPub
  · intro w8; exact (hpay_all w8).1
  · intro w8 queries hqres
    obtain ⟨hp, hgam, hkap, ha0, ha1, _⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5; exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hmatch := callSiteChallengesMatch_of_interface platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      queries ch hch_alpha hch_z0 hch_z1 (hch_gamma ▸ hgam) (hch_kappa ▸ hkap)
      (hch_alpha0 ▸ ha0) (hch_alpha1 ▸ ha1) hch_queries hq_pos
    have hg := guards_and_nondeg_eq_of_callSiteMatch R hRevSpec g hg_inactive hg_shift hg_node
      foldPoint H built w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
      w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries hq_src ch hmatch
    exact ⟨hg.1, hg.2.1⟩
  · intro w8 queries qv hqres _
    obtain ⟨hp, hgam, hkap, ha0, ha1, _⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5; exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hmatch := callSiteChallengesMatch_of_interface platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      queries ch hch_alpha hch_z0 hch_z1 (hch_gamma ▸ hgam) (hch_kappa ▸ hkap)
      (hch_alpha0 ▸ ha0) (hch_alpha1 ▸ ha1) hch_queries hq_pos
    have hg := guards_and_nondeg_eq_of_callSiteMatch R hRevSpec g hg_inactive hg_shift hg_node
      foldPoint H built w8.t4 w8.t5 (alloc.vec.Vec.deref w8.fbytes)
      w8.gamma w8.kappa w8.alpha0 w8.alpha1 queries hq_src ch hmatch
    have hck : PVQM31.CanonQM31 w8.kappa.c1 := (PTOP.R2L.S8.canonWide_of_wideExactEqE5 hkap).2
    have hca : PVQM31.CanonQM31 w8.alpha0.c1 := (PTOP.R2L.S8.canonWide_of_wideExactEqE5 ha0).2
    rw [emitted_nonDegenerateCheckInst_accepted_eq _ hck hca, ← hg.2.2]
  · intro w8 queries hqres _ _ _
    obtain ⟨hp, hgam, hkap, ha0, ha1, hinact, hc1b, hroot, hval2_len, hval2_at, hval3, hval4_len, hval4_lv, hval4_at⟩ := hpay_all w8
    have hchain := stage8_transcript_chain_eq platform H hI w8 mv.p27 mv.p28 mv.p29 mv.p30 mv.p31 hp
    dsimp only at hchain
    obtain ⟨_, _, _, _, ht4_eq, _, _, _, _, hq_src, _⟩ := hchain
    rw [hqres] at hq_src
    have hq_eval : (eval H (transcriptQueriesProgram { state := sourceState b1.advanced, hash := H }
        31#u8 (alloc.vec.Vec.deref w8.fbytes) (fun out => .done (ok out)))).2 =
        ok (.Ok queries, w8.t5) := by
      have h5 := (w8.ht5 (fun out => .done (ok out))).2
      rw [ht4_eq, hqres] at h5
      exact h5
    have hq_pos : queries.val.map UScalar.val = qr.outcome.positions := by
      have h := transcript_queries_positions_eq_model platform H b1.advanced
        (alloc.vec.Vec.deref w8.fbytes) (by simpa [alloc.vec.Vec.deref] using hp.p31_len)
        queries w8.t5 hq_eval
      have hfmap : (alloc.vec.Vec.deref w8.fbytes).val.map sourceByte = mv.p31 := by
        simpa [alloc.vec.Vec.deref] using hp.p31_eq
      rwa [hfmap] at h
    have hqr : QueriesInRange queries :=
      transcript_queries_in_range2 R oracleDigest w8.t4 w8.t5 31#u8 (alloc.vec.Vec.deref w8.fbytes) queries hq_src
    obtain ⟨cc1, hcc1, hcv1⟩ := hI.c1_values
    obtain ⟨cc2, hcc2, hcv2⟩ := hI.c2_values
    obtain ⟨hy1_len, _⟩ := w8_y1_eq_model platform H hI w8
    have hy1_hi := y1_high_zero_of_columnsLowOnly platform H hI hlow w8
    have hc0_len : (alloc.vec.Vec.deref w8.c0bytes).val.length = 224 := by
      have h1 : (w8.c0bytes.val.map sourceByte).length = mv.p29.length := congrArg List.length hp.p29_eq
      rw [List.length_map] at h1
      have h2 : mv.p29.length = 32 * 7 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hc1b_len : (alloc.vec.Vec.deref w8.c1bytes).val.length = 224 := by
      have h1 : (w8.c1bytes.val.map sourceByte).length = mv.c1bytesVal.length := congrArg List.length hc1b
      rw [List.length_map] at h1
      have h2 : mv.c1bytesVal.length = 32 * 7 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hfb_len : (alloc.vec.Vec.deref w8.fbytes).val.length = 2048 := by
      have h1 : (w8.fbytes.val.map sourceByte).length = mv.p31.length := congrArg List.length hp.p31_eq
      rw [List.length_map] at h1
      have h2 : mv.p31.length = 32 * 64 := encodeE23_len_eq _
      simpa [alloc.vec.Vec.deref] using h1.trans (by omega)
    have hp30_drop : mv.p30.drop 32 = mv.c1bytesVal := by
      change (bytes mv.foldedRoot ++ mv.c1bytesVal).drop 32 = mv.c1bytesVal
      rw [List.drop_left' (bytes_state_len_eq mv.foldedRoot)]
    obtain ⟨hfs_len, hfs_at⟩ := privateSalts_len_ge_and_at platform w8.val3 mv.foldedInput hval3
    apply publish_compact_eq_model_bytes platform es
      (rootData8 o.priorResult.priorCall.privateRun.events .C1)
      (rootData8 o.priorResult.priorCall.privateRun.events .C2)
      mv.foldedRoot (priorRecords o) hhigh
      { variant := .S2, semantic := alloc.vec.Vec.deref built.bytes,
        y1 := alloc.vec.Vec.deref w8.y1, inactive := w8.inactive,
        c0bytes := alloc.vec.Vec.deref w8.c0bytes, root := w8.root,
        c1bytes := alloc.vec.Vec.deref w8.c1bytes,
        fbytes := alloc.vec.Vec.deref w8.fbytes, queries := queries,
        c1 := backend.c1, c2 := backend.c2,
        folded_word := alloc.vec.Vec.deref w8.val2,
        folded_salts := w8.val3, tree := w8.val4 }
      rfl
      (by simpa [alloc.vec.Vec.deref] using hI.semantic_bytes_eq)
      mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
      (by simpa [alloc.vec.Vec.deref] using hp.p27_eq)
      (by simpa [alloc.vec.Vec.deref] using hy1_len)
      (fun i hi k hk1 hk2 => by
        have h := hy1_hi i (by simp [alloc.vec.Vec.deref, hy1_len]; omega) k hk1 hk2
        have hv := congrArg UScalar.val h
        simpa using hv)
      ⟨w8.a1, w8.ha1, hp.p28_eq⟩
      (by simpa [alloc.vec.Vec.deref] using hp.p29_eq)
      hc0_len
      hroot
      (by rw [hp30_drop]; simpa [alloc.vec.Vec.deref] using hc1b)
      hc1b_len
      (by rw [hp30_drop]; rfl)
      (by simpa [alloc.vec.Vec.deref] using hp.p31_eq)
      hfb_len
      cc1 cc2 hcc1 hcc2
      (commitmentValuesMatch_transport cc1 _ es .C1 c1Lanes hcv1 hes_c1_leaf hes_c1_node)
      (commitmentValuesMatch_transport cc2 _ es .C2 c2Lanes hcv2 hes_c2_leaf hes_c2_node)
      (hc1_ok cc1 hcc1) (hc2_ok cc2 hcc2)
      (fun i hi => hqr i hi)
      (by simpa [alloc.vec.Vec.deref] using hval2_len)
      (fun idx hidx => by
        simpa [alloc.vec.Vec.deref] using PTOP.R2L.S8.canonWide_of_wideExactEqE5 (hval2_at ⟨idx, hidx⟩))
      (fun v hv => by
        have hfp := hes_fold_pay v hv
        dsimp only at hfp
        rw [← hfp]
        refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun j => ?_)
        have hj : 4 * v + j.val < 2 ^ 18 := by have := j.isLt; omega
        have hw := absWide_eq_ext54_of_wideExactEqE5 (hval2_at ⟨4 * v + j.val, hj⟩)
        dsimp only at hw
        dsimp only [alloc.vec.Vec.deref]
        rw [Slice.from_val, hw, FieldInstanceVb.ext54.symm_apply_apply])
      hfs_len
      (fun v hv => by
        have hfs := hes_fold_salt v hv
        dsimp only at hfs
        rw [hfs_at v hv, hfs])
      hval4_len hval4_lv
      (fun d hd p hp_lt => by
        have hfn := hes_fold_node d hd p hp_lt
        dsimp only at hfn
        rw [hval4_at d hd p hp_lt, hfn])
      modelPub hpub_roots hpub_recs hpub_r27 hpub_r28 hpub_r29 hpub_r30 hpub_r31
      (hpub_qs.trans hq_pos.symm)
      (by rw [hpub_ops, hpub_qs, hq_pos])

private abbrev realG_ex8 : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
  realTemplate Compile.unissuedPublic

private theorem realG_ex8_inactive :
    realG_ex8.inactive = (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
      (PTOP.GuardModel.physicalRow 0) := rfl
private theorem realG_ex8_shift : realG_ex8.shift = nativeShiftPin3 := rfl
private theorem realG_ex8_node (idx : Nat) :
    realG_ex8.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re - 1) := by
  change Compile.interpolationNode idx = _
  unfold Compile.interpolationNode Compile.wideEmbedding PTOP.Satisfier.Native.queryPoint
  rfl
private theorem sourceIssued_eq_realIssued_ex8 (ch : PublicChallenges7) :
    PTOP.GuardModel.sourceIssued realG_ex8 s8Rep54 FieldInstanceVb.ext54
      PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch =
    ManySpend.Quick.realIssued ch := rfl

section MVProjectionsEx8
variable {Ch : Type} (H : Hash) (x : Public) (semState : State) (ctx : Context) (saltSeed : State)
  (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5)
  (domainNode : Nat → FieldInstance54.WideE) (c : PTOP.GuardModel.Public Ch)

private theorem mv_gamma_ex8 :
    gammaSample5 (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
      (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).gammaModel := rfl

private theorem mv_kappa_ex8 :
    ordinarySample5 (blockAnswers5 H
      (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).advanced
      28 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p28).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).kappaModel := rfl

private theorem mv_alpha0_ex8 :
    ordinarySample5 (blockAnswers5 H
      (blockAnswers5 H
        (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
          (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).advanced
        28 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p28).advanced
      29 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p29).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha0Model := rfl

private theorem mv_foldedInput_ex8 :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).foldedInput =
      s8_foldedInput H ctx saltSeed
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).wordModel := rfl

private theorem mv_foldedRoot_ex8 :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).foldedRoot =
      foldedRoot6 x H
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).foldedInput 18 := rfl

private theorem mv_alpha1_ex8 :
    ordinarySample5 (blockAnswers5 H
      (blockAnswers5 H
        (blockAnswers5 H
          (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
            (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).advanced
          28 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p28).advanced
        29 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p29).advanced
      30 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p30).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha1Model := rfl

end MVProjectionsEx8

private theorem s8_foldedInput_attempt_ex8 (H : Hash) (ctx : Context) (saltSeed : State)
    (wordModel : Vector5 (2 ^ 18)) :
    (s8_foldedInput H ctx saltSeed wordModel).attempt = 0 := rfl

private theorem s8_foldedInput_payload_lt_ex8 (H : Hash) (ctx : Context) (saltSeed : State)
    (wordModel : Vector5 (2 ^ 18)) (v : Nat) (hv : v < 2 ^ 16) :
    (s8_foldedInput H ctx saltSeed wordModel).payload v =
      encodeE23 (fun j : Fin 4 => wordModel ⟨4 * v + j.val, by omega⟩) := by
  unfold s8_foldedInput
  simp only [hv, ↓reduceDIte]

attribute [local irreducible] R0P.copyInactiveRows realTemplate PTOP.TraceModelP.elig PTOP.TraceModelP.depR
  PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.lineEval
  PTOP.R2L.S8.mkStage8ModelValues
  PTOP.R2L.S8.s8_p27 PTOP.R2L.S8.s8_p28 PTOP.R2L.S8.s8_p29 PTOP.R2L.S8.s8_p31
  PTOP.R2L.S8.s8_wordModel PTOP.R2L.S8.s8_c1bytes PTOP.R2L.S8.s8_inactiveVal
  PVSim.Causal.liftArith521 PTOP.ComposeArithmetic23P.arithmetic523

private theorem findSome?_append_of_right_none_ex8 {α β : Type} (l1 l2 : List α) (f : α → Option β)
    (h2 : l2.findSome? f = none) : (l1 ++ l2).findSome? f = l1.findSome? f := by
  induction l1 with
  | nil => simp [h2]
  | cons a t ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f a with
    | none => exact ih
    | some b => rfl

private theorem findSome?_append_of_left_none_ex8 {α β : Type} (l1 l2 : List α) (f : α → Option β)
    (h1 : l1.findSome? f = none) : (l1 ++ l2).findSome? f = l2.findSome? f := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.findSome?_cons] at h1 ⊢
    cases hfa : f a with
    | none => rw [hfa] at h1; exact ih h1
    | some b => rw [hfa] at h1; cases h1

private theorem findSome?_eq_none_of_forall_ex8 {α β : Type} (l : List α) (f : α → Option β)
    (h : ∀ a ∈ l, f a = none) : l.findSome? f = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.findSome?_cons, h a (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

private theorem leafData8_none_of_noFolded_ex8 (es : List SEvent) (h : NoFoldedEvents es) (i : Nat) :
    leafData8 es .folded i = none := by
  apply findSome?_eq_none_of_forall_ex8
  intro e he
  cases he_eq : e with
  | commit t' l v p c o =>
    by_cases ht : Tree.folded = t'
    · subst ht; exact absurd he_eq ((h e he).1 l v p c o)
    · simp [ht]
  | _ => rfl

private theorem nodeData8_none_of_noFolded_ex8 (es : List SEvent) (h : NoFoldedEvents es) (lvl p : Nat) :
    nodeData8 es .folded lvl p = none := by
  cases lvl with
  | zero => simp [nodeData8, leafData8_none_of_noFolded_ex8 es h p]
  | succ l =>
    apply findSome?_eq_none_of_forall_ex8
    intro e he
    cases he_eq : e with
    | buildNode id t' l' i' le re a b v p' c o =>
      by_cases ht : Tree.folded = t'
      · subst ht; exact absurd he_eq ((h e he).2.1 id l' i' le re a b v p' c o)
      · simp [ht]
    | _ => rfl

private theorem rootData8_folded_append_of_noFolded_ex8 (es1 es2 : List SEvent) (h : NoFoldedEvents es1) :
    rootData8 (es1 ++ es2) .folded = rootData8 es2 .folded := by
  unfold rootData8
  rw [findSome?_append_of_left_none_ex8]
  apply findSome?_eq_none_of_forall_ex8
  intro e he
  cases he_eq : e with
  | treeBuilt id t' ht' j r =>
    by_cases ht : Tree.folded = t'
    · subst ht; exact absurd he_eq ((h e he).2.2 id ht' j r)
    · simp [ht]
  | _ => rfl

private theorem rootData8_folded_foldedEvents6_ex8 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    rootData8 (foldedEvents6 x H d h) .folded = foldedRoot6 x H d h := by
  unfold rootData8 foldedEvents6 bodyEvents3 PModel.closed
  rw [List.map_append, findSome?_append_of_left_none_ex8]
  · simp [foldedEvent6, foldedRoot6]
  · apply findSome?_eq_none_of_forall_ex8
    intro e he
    rw [List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he0
    rcases he0 with ⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩
    · simp [PModel.leafEvent, foldedEvent6]
    · simp [PModel.nodeEvent, foldedEvent6]

private theorem find?_append_left_of_forall_false_ex8 {α : Type} (l1 l2 : List α) (p : α → Bool)
    (h1 : ∀ a ∈ l1, p a = false) : (l1 ++ l2).find? p = l2.find? p := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons, h1 a (by simp)]
    exact ih (fun x hx => h1 x (by simp [hx]))

private theorem find?_append_right_of_forall_false_ex8 {α : Type} (l1 l2 : List α) (p : α → Bool)
    (h2 : ∀ a ∈ l2, p a = false) : (l1 ++ l2).find? p = l1.find? p := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, List.find?_nil]
    induction l2 with
    | nil => rfl
    | cons a t ih =>
      simp only [List.find?_cons, h2 a (by simp)]
      exact ih (fun x hx => h2 x (by simp [hx]))
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p a <;> simp [ih]

attribute [local irreducible] PVSim.Causal.foldedEvents6 PModel.foldRow

theorem prove_from_semantics_eq_closedOpening6_sameRun_exact
    (platform : I1.PlatformWord64)
    (R : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (hRev : ReverseBitsTotal)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    (layout : TraceLayoutObligation23 Compile.maskPivot realG_ex8
      (PTOP.TraceModelP.elig Compile.maskPivot realG_ex8)
      (PTOP.TraceModelP.depR Compile.maskPivot realG_ex8))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (haw : ∀ m k, aw m k = true) (hae : ∀ q, ae q = true)
    (H : Hash) (x : Public)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (r4 : Result4) (sc : SumResult4) (circ : CircleResult4)
    (hsc_alpha : sc.cursor.alpha = m5.alpha)
    (hcirc_z0 : circ.z0 = m5.z0)
    (hcirc_z1 : circ.z1 = m5.z1)
    (hr4_rows_lt27 : ∀ z ∈ r4.rows, z.row < 27)
    (hno_fold : NoFoldedEvents r4.priorCall.privateRun.events)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (hcols : ∀ (l : Fin 29) (j : Fin 1024),
      FieldInstanceVb.ext54 (columnsModel l j) =
        realG_ex8.embedding
          ((arithmeticColumns23 Compile.maskPivot realG_ex8 PTOP.Satisfier.base layout
            PTOP.Satisfier.words PTOP.Satisfier.tower realRep pre index variant
            (restrictOpening21 (restrictMaterial5 m5)).material).1 l (PTOP.TracePhysP.physEquiv j)))
    (hdom : DomainLevelsValues backend.domain PTOP.Satisfier.Native.node)
    (hlow : ColumnsLowOnly columnsModel)
    (hc1_ok : ∀ c, backend.c1 = some c → CommitmentWordsLenOk c)
    (hc2_ok : ∀ c, backend.c2 = some c → CommitmentWordsLenOk c)
    (hI :
      let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG_ex8 PTOP.Satisfier.base layout
        PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
        PTOP.Satisfier.Native.node aw ae)
      let op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed
      Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed
        ⟨r4, some op⟩ columnsModel)
    (hhigh :
      let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG_ex8 PTOP.Satisfier.base layout
        PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
        PTOP.Satisfier.Native.node aw ae)
      let op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed
      SemanticRowsHighZero (priorRecords ⟨r4, some op⟩)) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG_ex8 PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    let op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed
    let o : Result6 := ⟨r4, some op⟩
    prover.prove_from_semantics oracleDigest PTOP.R2L.Asm3.nonDegenerateCheckInst pub .S2 H backend built
      (reserved, context) () =
      match op.cut with
      | .queryExhausted => ok (.Err verifier.Error.Rejected, ())
      | .success =>
          match challenges7 m5.material.semantic sc circ op with
          | none => ok (.Err verifier.Error.Rejected, ())
          | some ch =>
              if !(realModelTraceGuard ch) then ok (.Err verifier.Error.Rejected, ())
              else if !(realModelGuard4 ch) then ok (.Err verifier.Error.Rejected, ())
              else if realModelNonDegenerateCheck ch then ok (.Ok (compactPayload (assemble8 o op ch.queries)).1, ())
              else ok (.Err verifier.Error.Rejected, ())
      | _ => ok (.Err verifier.Error.Rejected, ()) := by
  intro a5 op o
  let c0 := issuedTraceRecord realG_ex8 built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
  let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel PTOP.Satisfier.Native.node c0
  let s0 := H (OpeningFrame5.start 2 semState).address
  let g0 := blockAnswers5 H s0 27 mv.p27
  let k0 := blockAnswers5 H g0.advanced 28 mv.p28
  let b0 := blockAnswers5 H k0.advanced 29 mv.p29
  let b1 := blockAnswers5 H b0.advanced 30 mv.p30
  let qr := queryAnswers5 H b1.advanced mv.p31
  let dModel : PModel.Input := ⟨attempt, mv.foldedInput.payload, mv.foldedInput.salt⟩
  obtain ⟨hop_first, hop_second, hop_queries, hop_tree, hop_cut, hop_rho⟩ :=
    mkStage8ModelValues_eq_closedOpening6 platform hRev layout pre index variant aw ae haw hae
      H x m5 semState attempt ctx saltSeed o columnsModel hI hcols
  let rhoBlock : Block5 :=
    match qr.outcome with
    | .exhausted _ => blockAnswers5 H b1.advanced 32 []
    | .accepted _ st => blockAnswers5 H st 32 []
  let ch0 : PublicChallenges7 :=
    ⟨m5.material.semantic.lambda, m5.material.semantic.chi, m5.material.semantic.later,
     m5.alpha, m5.z0, m5.z1,
     mv.gammaModel, mv.kappaModel, mv.alpha0Model, mv.alpha1Model,
     qr.outcome.positions, Semantic.sample rhoBlock.squeezed⟩
  let es := o.priorResult.priorCall.privateRun.events ++ op.tree
  let modelPub := assemble8 o op ch0.queries
  have hprior_lt27 : ∀ rec ∈ priorRecords o, rec.row < 27 := by
    intro rec hrec
    unfold priorRecords at hrec
    rw [List.mem_append] at hrec
    rcases hrec with h14 | hsem
    · rw [List.mem_filterMap] at h14
      obtain ⟨e, _, he⟩ := h14
      cases e with
      | ordinary ord =>
        cases ord with
        | query q' _ _ _ _ =>
          cases q' with
          | semantic _ r _ p =>
            dsimp only at he
            split_ifs at he with hr
            injection he with hrec_eq
            rw [← hrec_eq, hr]; dsimp only; omega
          | _ => simp at he
        | _ => simp at he
      | _ => simp at he
    · rw [List.mem_map] at hsem
      obtain ⟨z, hz, rfl⟩ := hsem
      exact hr4_rows_lt27 z hz
  have hrecords_eq : modelPub.records =
      priorRecords o ++
        [PublishedRecord8.mk 27 mv.p27, PublishedRecord8.mk 28 mv.p28,
         PublishedRecord8.mk 29 mv.p29, PublishedRecord8.mk 30 mv.p30,
         PublishedRecord8.mk 31 mv.p31] := by
    unfold modelPub assemble8 priorRecords
    dsimp only
    rw [hop_first, hop_second, hop_queries]
    simp only [List.map_cons, List.map_nil, Option.toList_some, List.cons_append, List.nil_append,
      List.append_assoc]
    rfl
  have hmain := prove_from_semantics_outcome_eq_emittedNonDeg_final_exact
    platform R hRevSpec hRev anyR hasref hres havail hactive_masks
    H x pub built backend reserved context m5 semState ctx saltSeed o columnsModel hI
    PTOP.Satisfier.Native.node hdom hhigh hlow hc1_ok hc2_ok
    realG_ex8 realG_ex8_inactive realG_ex8_shift realG_ex8_node Compile.nativeFoldPoint
    ch0 rfl rfl rfl rfl rfl rfl rfl rfl
    es
    (fun idx => findSome?_append_of_right_none_ex8 _ _ _
      (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C1 (by decide) idx))
    (fun d p => by
      cases d with
      | zero =>
        simp only [nodeData8]
        exact congrArg (Option.map OpenedLeaf8.digest)
          (findSome?_append_of_right_none_ex8 _ _ _
            (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C1 (by decide) p))
      | succ l =>
        exact findSome?_append_of_right_none_ex8 _ _ _
          (by rw [hop_tree]; exact nodeData8_foldedEvents6_ne x H dModel 18 .C1 (by decide) (l + 1) p))
    (fun idx => findSome?_append_of_right_none_ex8 _ _ _
      (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C2 (by decide) idx))
    (fun d p => by
      cases d with
      | zero =>
        simp only [nodeData8]
        exact congrArg (Option.map OpenedLeaf8.digest)
          (findSome?_append_of_right_none_ex8 _ _ _
            (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C2 (by decide) p))
      | succ l =>
        exact findSome?_append_of_right_none_ex8 _ _ _
          (by rw [hop_tree]; exact nodeData8_foldedEvents6_ne x H dModel 18 .C2 (by decide) (l + 1) p))
    (fun v hv => by
      dsimp only
      have hl : leafData8 es .folded v =
          some ⟨0x72, dModel.payload v, dModel.salt v, PModel.foldRow x (foldedHash6 H) dModel 0 v⟩ := by
        unfold leafData8
        rw [findSome?_append_of_left_none_ex8 _ _ _ (leafData8_none_of_noFolded_ex8 _ hno_fold v), hop_tree]
        exact leafData8_foldedEvents6_folded x H dModel 18 v (by omega)
      rw [hl]
      change _ = mv.foldedInput.payload v
      rw [mv_foldedInput_ex8]
      exact (s8_foldedInput_payload_lt_ex8 H ctx saltSeed mv.wordModel v hv).symm)
    (fun v hv => by
      dsimp only
      have hl : leafData8 es .folded v =
          some ⟨0x72, dModel.payload v, dModel.salt v, PModel.foldRow x (foldedHash6 H) dModel 0 v⟩ := by
        unfold leafData8
        rw [findSome?_append_of_left_none_ex8 _ _ _ (leafData8_none_of_noFolded_ex8 _ hno_fold v), hop_tree]
        exact leafData8_foldedEvents6_folded x H dModel 18 v (by omega)
      rw [hl]; rfl)
    (fun d hd p hp => by
      dsimp only
      have hn : nodeData8 es .folded d p = some (PModel.foldRow x (foldedHash6 H) dModel d p) := by
        cases d with
        | zero =>
          simp only [nodeData8]
          have hl : leafData8 es .folded p =
              some ⟨0x72, dModel.payload p, dModel.salt p, PModel.foldRow x (foldedHash6 H) dModel 0 p⟩ := by
            unfold leafData8
            rw [findSome?_append_of_left_none_ex8 _ _ _ (leafData8_none_of_noFolded_ex8 _ hno_fold p), hop_tree]
            exact leafData8_foldedEvents6_folded x H dModel 18 p (by simpa using hp)
          rw [hl]; rfl
        | succ l =>
          unfold nodeData8
          dsimp only [es]
          rw [findSome?_append_of_left_none_ex8 _ _ _ (nodeData8_none_of_noFolded_ex8 _ hno_fold (l + 1) p), hop_tree]
          exact nodeData8_foldedEvents6_folded x H dModel 18 (l + 1) p hd hp
      rw [hn, Option.getD_some]
      have hfi0 : mv.foldedInput = ⟨0, mv.foldedInput.payload, mv.foldedInput.salt⟩ := by
        cases h : mv.foldedInput with
        | mk att pay slt =>
          have hatt : att = 0 := by
            have := congrArg PModel.Input.attempt h
            rw [mv_foldedInput_ex8, s8_foldedInput_attempt_ex8] at this
            exact this.symm
          subst hatt; rfl
      conv_lhs => rw [hfi0]
      exact congrFun (foldRow_attempt_indep x (foldedHash6 H) 0 attempt
        mv.foldedInput.payload mv.foldedInput.salt d) p)
    modelPub
    (by
      dsimp only
      change (rootData8 es .C1, rootData8 es .C2, rootData8 es .folded) = _
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · unfold rootData8
        dsimp only [es]
        rw [findSome?_append_of_right_none_ex8 _ _ _
          (by rw [hop_tree]; exact rootData8_findSome_foldedEvents6_ne x H dModel 18 .C1 (by decide))]
      · unfold rootData8
        dsimp only [es]
        rw [findSome?_append_of_right_none_ex8 _ _ _
          (by rw [hop_tree]; exact rootData8_findSome_foldedEvents6_ne x H dModel 18 .C2 (by decide))]
      · dsimp only [es, o]
        rw [rootData8_folded_append_of_noFolded_ex8 _ _ hno_fold, hop_tree,
          rootData8_folded_foldedEvents6_ex8, mv_foldedRoot_ex8]
        unfold foldedRoot6
        have hfi0 : mv.foldedInput = ⟨0, mv.foldedInput.payload, mv.foldedInput.salt⟩ := by
          cases h : mv.foldedInput with
          | mk att pay slt =>
            have hatt : att = 0 := by
              have := congrArg PModel.Input.attempt h
              rw [mv_foldedInput_ex8, s8_foldedInput_attempt_ex8] at this
              exact this.symm
            subst hatt; rfl
        conv_rhs => rw [hfi0]
        exact congrFun (foldRow_attempt_indep x (foldedHash6 H) attempt 0
          mv.foldedInput.payload mv.foldedInput.salt 18) 0)
    (fun r hr => by
      unfold recordPayload
      rw [hrecords_eq, find?_append_right_of_forall_false_ex8]
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false_ex8]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false_ex8]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false_ex8]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false_ex8]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false_ex8]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    rfl
    rfl
  dsimp only at hmain
  rw [hmain]
  cases hqr : qr.outcome with
  | exhausted _ =>
    rw [hop_cut, hqr]
  | accepted _ st =>
    rw [hop_cut, hqr]
    have hch7 : challenges7 m5.material.semantic sc circ op = some ch0 := by
      unfold challenges7
      rw [hop_first, hop_second, hop_queries, hop_rho, hqr]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.pure_def]
      dsimp only [Bind.bind, Option.bind, ch0, rhoBlock, g0, k0, b0, b1, qr]
      rw [hsc_alpha, hcirc_z0, hcirc_z1, mv_gamma_ex8, mv_kappa_ex8, mv_alpha0_ex8, mv_alpha1_ex8, hqr]
    have htg : decide (PTOP.GuardModel.traceGuard (PTOP.GuardModel.sourceIssued realG_ex8 s8Rep54 FieldInstanceVb.ext54
        PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch0)) = realModelTraceGuard ch0 := by
      unfold realModelTraceGuard
      rw [sourceIssued_eq_realIssued_ex8]
    have hg4 : decide (PTOP.GuardModel.guard4Fixed (PTOP.GuardModel.sourceIssued realG_ex8 s8Rep54 FieldInstanceVb.ext54
        PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch0)) = realModelGuard4 ch0 := by
      unfold realModelGuard4
      rw [sourceIssued_eq_realIssued_ex8]
    have hnd : decide (PTOP.GuardModel.NonDegenerate (PTOP.GuardModel.sourceIssued realG_ex8 s8Rep54 FieldInstanceVb.ext54
        PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch0)) = realModelNonDegenerateCheck ch0 := by
      unfold realModelNonDegenerateCheck
      rw [sourceIssued_eq_realIssued_ex8]
    rw [hch7, htg, hg4, hnd]

#print axioms stage8_exits_settled_exact
#print axioms prove_from_semantics_eq_closedOpening6_sameRun_exact

end AspisE2E.ExactAlloc
end
