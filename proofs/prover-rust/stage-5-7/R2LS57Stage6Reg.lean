import PlatformWord
import R2LS57Stage5Exec
import R2LGlueActiveCount
import RegistryLegacyNative10
import RegistryTranslate10
import RegistryTupleReturn10

/-!
# Stage 6 Registry, Active Rows, Padding & Arithmetic Totality (`R2LS57Stage6Reg`)

Proves deterministic totality and exact value alignment for Stage 6's copy registry, active-row
masks/array, padding mask (`apply_h1_padding_mask_total_and_eq`), and shared arithmetic/slice
totality helpers, plus the exact model helper callback `s57HelperExact`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding aspis_statement.pool_v1.pair_forest_hiding
open PVSim PVSim.Prelude PVSim.PreludeJoin
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Model

/-! ## 1. Exact Model Helper Callback (`s57HelperExact`) -/

/-- Exact oracle-free `Semantic.Helper` callback wrapping the real emitted Stage 6 helper closure
`host_semantic.build_with_material.closure_1.call_once` (including `host_semantic.no_pole`). -/
def s57HelperExact (payment : I3.Payment32) (compiled : I1.Compilation) : Semantic.Helper :=
  fun lam chi =>
    let r :=
      (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
        oracleDigest realBackendCommitments).call_once
        (compiled, I3.publicOf32 payment compiled) (q4ToQM31 lam, q4ToQM31 chi)
    open Classical in
    if h : ∃ v, r = ok (.Ok v) then .ok (qm31ListToQ4 (Classical.choose h).val)
    else if r = ok (.Err r1_wire.Error.ActivePole) then .error .activePole
    else .error .publicError

/-! ## 2. Small Arithmetic, Indexing & Stdlib Bridges -/

theorem arr_idx_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < a.val.length) :
    ∃ x, Array.index_usize a i = ok x ∧ x = a.val[i.val]'hi := by
  have hi' : i.val < a.length := hi
  exact I2.spec_to_ok29 (Array.index_usize_spec a i hi')

theorem arr_upd_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize) (x : T)
    (hi : i.val < a.val.length) :
    ∃ a', Array.update a i x = ok a' ∧ a'.val = a.val.set i.val x := by
  have hi' : i.val < a.length := hi
  obtain ⟨nv, hnv, heq⟩ := I2.spec_to_ok29 (Array.update_spec a i x hi')
  exact ⟨nv, hnv, by rw [heq]; simp [Array.set]⟩

theorem arr_idx_mut_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < a.val.length) :
    ∃ p : T × (T → Array T n), Array.index_mut_usize a i = ok p ∧
      p.1 = a.val[i.val]'hi ∧ ∀ x, (p.2 x).val = a.val.set i.val x := by
  have hi' : i.val < a.length := hi
  obtain ⟨p, hp, h1, h2⟩ := I2.spec_to_ok29 (Array.index_mut_usize_spec a i hi')
  exact ⟨p, hp, h1, fun x => by rw [h2]; simp [Array.set]⟩

theorem slice_idx_ok {T : Type} (s : Slice T) (i : Usize)
    (hi : i.val < s.val.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val]'hi := by
  have hi' : i.val < s.length := hi
  exact I2.spec_to_ok29 (Slice.index_usize_spec s i hi')

theorem slice_upd_ok {T : Type} (s : Slice T) (i : Usize) (x : T)
    (hi : i.val < s.val.length) :
    ∃ s', Slice.update s i x = ok s' ∧ s'.val = s.val.set i.val x := by
  have hi' : i.val < s.length := hi
  obtain ⟨nv, hnv, heq⟩ := I2.spec_to_ok29 (Slice.update_spec s i x hi')
  exact ⟨nv, hnv, by rw [heq]; simp [Slice.set, Slice.setAtNat]⟩

theorem slice_idx_mut_ok {T : Type} (s : Slice T) (i : Usize)
    (hi : i.val < s.val.length) :
    ∃ p : T × (T → Slice T), Slice.index_mut_usize s i = ok p ∧
      p.1 = s.val[i.val]'hi ∧ ∀ x, (p.2 x).val = s.val.set i.val x := by
  have hi' : i.val < s.length := hi
  obtain ⟨p, hp, h1, h2⟩ := I2.spec_to_ok29 (Slice.index_mut_usize_spec s i hi')
  exact ⟨p, hp, h1, fun x => by rw [h2]; simp [Slice.set, Slice.setAtNat]⟩

theorem usize_wrapping_add_1_s6 (_platform : I1.PlatformWord64) (x : Usize)
    (hx : x.val + 1 < 1000000) :
    (Std.Usize.wrapping_add x 1#usize).val = x.val + 1 :=
  PlatformWord.usize_wrapping_add_one x (by omega)

theorem usize_size_eq (_platform : I1.PlatformWord64) : 2 ^ 32 ≤ Usize.size :=
  PlatformWord.usize_size_ge

theorem usize_max_eq (_platform : I1.PlatformWord64) : 2 ^ 32 - 1 ≤ Usize.max :=
  PlatformWord.usize_max_ge

theorem usize_wrapping_shr_4_lt64 (_platform : I1.PlatformWord64) (x : Usize)
    (hx : x.val < 1024) :
    (Std.Usize.wrapping_shr x 4#u32).val < (64 : Nat) := by
  have h := PlatformWord.usize_wrapping_shr_val x 4#u32 (by decide)
  have h4 : (4#u32).val = 4 := rfl
  rw [h4] at h
  omega

theorem state_only_poseidon_trace_rows_eq (_platform : I1.PlatformWord64) :
    aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize := by
  unfold aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 10#i32
    (by decide) (by decide) (by decide) 1024#usize (by decide)

theorem m31_add_total_any (a b : aspis_core.field.M31) :
    ∃ c, aspis_core.field.M31.add a b = ok c := by
  unfold aspis_core.field.M31.add
  simp only [lift, bind_tc_eq, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_double_total_any (a : aspis_core.field.M31) :
    ∃ c, aspis_core.field.M31.double a = ok c := by
  unfold aspis_core.field.M31.double
  exact m31_add_total_any a a

theorem m31_sub_total_any (a b : aspis_core.field.M31) :
    ∃ c, aspis_core.field.M31.sub a b = ok c := by
  unfold aspis_core.field.M31.sub
  simp only [lift, bind_tc_eq, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem reduce_u64_total_any (x : U64) :
    ∃ c, aspis_core.field.reduce_u64 x = ok c := by
  unfold aspis_core.field.reduce_u64
  simp only [lift, bind_tc_eq, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_reduce_u64_total_any (x : U64) :
    ∃ c, aspis_core.field.M31.reduce_u64 x = ok c := by
  unfold aspis_core.field.M31.reduce_u64
  obtain ⟨c, hc⟩ := reduce_u64_total_any x
  exact ⟨c, by simp only [hc, bind_tc_eq, bind_ok]⟩

theorem m31_mul_total_any (a b : aspis_core.field.M31) :
    ∃ c, aspis_core.field.M31.mul a b = ok c := by
  unfold aspis_core.field.M31.mul
  simp only [lift, bind_tc_eq, bind_ok]
  obtain ⟨c, hc⟩ := reduce_u64_total_any
    (Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  exact ⟨c, by simp only [hc, bind_tc_eq, bind_ok]⟩

theorem cm31_add_total_any (a b : aspis_core.field.CM31) :
    ∃ c, aspis_core.field.CM31.add a b = ok c := by
  unfold aspis_core.field.CM31.add
  obtain ⟨x, hx⟩ := m31_add_total_any a.a b.a
  obtain ⟨y, hy⟩ := m31_add_total_any a.b b.b
  exact ⟨{ a := x, b := y }, by simp only [hx, hy, bind_tc_eq, bind_ok]⟩

theorem cm31_sub_total_any (a b : aspis_core.field.CM31) :
    ∃ c, aspis_core.field.CM31.sub a b = ok c := by
  unfold aspis_core.field.CM31.sub
  obtain ⟨x, hx⟩ := m31_sub_total_any a.a b.a
  obtain ⟨y, hy⟩ := m31_sub_total_any a.b b.b
  exact ⟨{ a := x, b := y }, by simp only [hx, hy, bind_tc_eq, bind_ok]⟩

theorem cm31_mul_m31_total_any (a : aspis_core.field.CM31) (r : aspis_core.field.M31) :
    ∃ c, aspis_core.field.CM31.mul_m31 a r = ok c := by
  unfold aspis_core.field.CM31.mul_m31
  obtain ⟨x, hx⟩ := m31_mul_total_any a.a r
  obtain ⟨y, hy⟩ := m31_mul_total_any a.b r
  exact ⟨{ a := x, b := y }, by simp only [hx, hy, bind_tc_eq, bind_ok]⟩

theorem cm31_mul_total_any (a b : aspis_core.field.CM31) :
    ∃ c, aspis_core.field.CM31.mul a b = ok c := by
  unfold aspis_core.field.CM31.mul
  obtain ⟨m0, hm0⟩ := m31_mul_total_any a.a b.a
  obtain ⟨m1, hm1⟩ := m31_mul_total_any a.b b.b
  simp only [hm0, hm1, lift, bind_tc_eq, bind_ok]
  obtain ⟨m2, hm2⟩ := m31_reduce_u64_total_any
    (Std.U64.wrapping_mul
      (Std.U64.wrapping_add (core.convert.num.FromU64U32.from a.a) (core.convert.num.FromU64U32.from a.b))
      (Std.U64.wrapping_add (core.convert.num.FromU64U32.from b.a) (core.convert.num.FromU64U32.from b.b)))
  obtain ⟨m, hm⟩ := m31_sub_total_any m0 m1
  obtain ⟨m3, hm3⟩ := m31_sub_total_any m2 m0
  obtain ⟨m4, hm4⟩ := m31_sub_total_any m3 m1
  exact ⟨{ a := m, b := m4 }, by simp only [hm2, hm, hm3, hm4, bind_tc_eq, bind_ok]⟩

theorem mul_by_r_total_any (a : aspis_core.field.CM31) :
    ∃ c, aspis_core.field.mul_by_r a = ok c := by
  unfold aspis_core.field.mul_by_r
  obtain ⟨x1, hx1⟩ := m31_double_total_any a.a
  obtain ⟨x2, hx2⟩ := m31_sub_total_any x1 a.b
  obtain ⟨y1, hy1⟩ := m31_double_total_any a.b
  obtain ⟨y2, hy2⟩ := m31_add_total_any a.a y1
  exact ⟨{ a := x2, b := y2 }, by
    simp only [hx1, hx2, hy1, hy2, bind_tc_eq, bind_ok]⟩

theorem qm31_add_total_any (a b : aspis_core.field.QM31) :
    ∃ c, aspis_core.field.QM31.add a b = ok c := by
  unfold aspis_core.field.QM31.add
  obtain ⟨x, hx⟩ := cm31_add_total_any a.c0 b.c0
  obtain ⟨y, hy⟩ := cm31_add_total_any a.c1 b.c1
  exact ⟨{ c0 := x, c1 := y }, by simp only [hx, hy, bind_tc_eq, bind_ok]⟩

theorem qm31_sub_total_any (a b : aspis_core.field.QM31) :
    ∃ c, aspis_core.field.QM31.sub a b = ok c := by
  unfold aspis_core.field.QM31.sub
  obtain ⟨x, hx⟩ := cm31_sub_total_any a.c0 b.c0
  obtain ⟨y, hy⟩ := cm31_sub_total_any a.c1 b.c1
  exact ⟨{ c0 := x, c1 := y }, by simp only [hx, hy, bind_tc_eq, bind_ok]⟩

theorem qm31_mul_m31_total_any (a : aspis_core.field.QM31) (r : aspis_core.field.M31) :
    ∃ c, aspis_core.field.QM31.mul_m31 a r = ok c := by
  unfold aspis_core.field.QM31.mul_m31
  obtain ⟨x, hx⟩ := cm31_mul_m31_total_any a.c0 r
  obtain ⟨y, hy⟩ := cm31_mul_m31_total_any a.c1 r
  exact ⟨{ c0 := x, c1 := y }, by simp only [hx, hy, bind_tc_eq, bind_ok]⟩

theorem qm31_mul_total_any (a b : aspis_core.field.QM31) :
    ∃ c, aspis_core.field.QM31.mul a b = ok c := by
  unfold aspis_core.field.QM31.mul
  obtain ⟨m0, hm0⟩ := cm31_mul_total_any a.c0 b.c0
  obtain ⟨m1, hm1⟩ := cm31_mul_total_any a.c1 b.c1
  obtain ⟨c, hc⟩ := cm31_add_total_any a.c0 a.c1
  obtain ⟨c1, hc1⟩ := cm31_add_total_any b.c0 b.c1
  obtain ⟨m2, hm2⟩ := cm31_mul_total_any c c1
  obtain ⟨c2, hc2⟩ := mul_by_r_total_any m1
  obtain ⟨c3, hc3⟩ := cm31_add_total_any m0 c2
  obtain ⟨c4, hc4⟩ := cm31_sub_total_any m2 m0
  obtain ⟨c5, hc5⟩ := cm31_sub_total_any c4 m1
  exact ⟨{ c0 := c3, c1 := c5 }, by
    simp only [hm0, hm1, hc, hc1, hm2, hc2, hc3, hc4, hc5, bind_tc_eq, bind_ok]⟩

theorem qm31_eq_total_any (a b : aspis_core.field.QM31) :
    ∃ res : Bool, aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b = ok res := by
  unfold aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  simp only [bind_tc_eq, bind_ok]
  by_cases h1 : a.c0.a = b.c0.a <;> by_cases h2 : a.c0.b = b.c0.b <;>
    by_cases h3 : a.c1.a = b.c1.a <;> by_cases h4 : a.c1.b = b.c1.b <;>
    simp [h1, h2, h3, h4]

theorem qm31_ne_total_any (a b : aspis_core.field.QM31) :
    ∃ res : Bool,
      core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b =
        ok res := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  obtain ⟨res, hres⟩ := qm31_eq_total_any a b
  refine ⟨!res, ?_⟩
  simp only [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31, hres, bind_tc_eq, bind_ok]
  cases res <;> rfl

theorem m31_ne_total_any (a b : aspis_core.field.M31) :
    ∃ res : Bool,
      core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
        ok res := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]
  exact ⟨_, rfl⟩

theorem compress_tagged_tuple_total_any
    (tag : aspis_core.field.M31) (values : Slice aspis_core.field.M31)
    (lambda : aspis_core.field.QM31) :
    ∃ q, aspis_statement.logup.compress_tagged_tuple tag values lambda = ok q := by
  unfold aspis_statement.logup.compress_tagged_tuple aspis_statement.logup.lift
    aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_tc_eq, bind_ok]
  have hsp : aspis_statement.logup.compress_tagged_tuple_loop
      ({ slice := values, i := 0 } : core.slice.iter.Iter aspis_core.field.M31) lambda
      { c0 := { a := tag, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO }
      lambda ⦃ _ => True ⦄ := by
    unfold aspis_statement.logup.compress_tagged_tuple_loop
    apply loop.spec_decr_nat
      (fun st : core.slice.iter.Iter aspis_core.field.M31 ×
          aspis_core.field.QM31 × aspis_core.field.QM31 => st.1.slice.length - st.1.i)
      (fun _ => True)
    · rintro ⟨iter, comp, pow⟩ _
      unfold aspis_statement.logup.compress_tagged_tuple_loop.body
      dsimp only
      by_cases hlt : iter.i < iter.slice.val.length
      · have hnext : core.slice.iter.IteratorSliceIter.next iter =
            ok (some (iter.slice.val[iter.i]'hlt), { slice := iter.slice, i := iter.i + 1 }) := by
          unfold core.slice.iter.IteratorSliceIter.next
          split
          · rfl
          · rename_i hne; exact absurd hlt hne
        rw [hnext]
        simp only [bind_tc_eq, bind_ok]
        obtain ⟨q, hq⟩ := qm31_mul_m31_total_any pow (iter.slice.val[iter.i]'hlt)
        obtain ⟨c1, hc1⟩ := qm31_add_total_any comp q
        obtain ⟨p1, hp1⟩ := qm31_mul_total_any pow lambda
        simp [hq, hc1, hp1, bind_tc_eq, bind_ok, spec_ok]
        omega
      · have hnext : core.slice.iter.IteratorSliceIter.next iter = ok (none, iter) := by
          unfold core.slice.iter.IteratorSliceIter.next
          split
          · rename_i hlt'; exact absurd hlt' hlt
          · rfl
        rw [hnext]
        simp [bind_tc_eq, bind_ok, spec_ok]
    · trivial
  obtain ⟨q, hq, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨q, hq⟩

theorem sortPerm_of_adopted (h : I3.StdSortUnstableU16Adopted16Nov) :
    GlueSortUnstableU16Perm := fun s s' hs => (h s s' hs).1

theorem dedupMem_of_adopted (h : I3.StdVecDedupU16Adopted16Nov) :
    GlueVecDedupU16Mem := by
  have hlen_from : ∀ (a : U16) (l : List U16), (I3.dedupFrom26 a l).length ≤ l.length + 1 := by
    intro a l
    induction l generalizing a with
    | nil => simp [I3.dedupFrom26]
    | cons b t ih =>
      simp only [I3.dedupFrom26]
      split_ifs
      · have := ih a; simp only [List.length_cons]; omega
      · have := ih b; simp only [List.length_cons]; omega
  intro v v' hv
  have hval := h v v' hv
  constructor
  · intro y
    rw [hval]
    cases hv' : v.val with
    | nil => simp [I3.dedupConsec26]
    | cons a t =>
      simp only [I3.dedupConsec26, I3.mem_dedupFrom26, List.mem_cons]
  · rw [hval]
    cases hv' : v.val with
    | nil => simp [I3.dedupConsec26]
    | cons a t =>
      simp only [I3.dedupConsec26, List.length_cons]
      exact hlen_from a t

/-! ## 3. Forest Copy Registry Totality (`build_pool_v1_pair_forest_copy_registry_v1_total`) -/

private theorem first_link_of_kind_total_any (platform : I1.PlatformWord64)
    (legacy : Slice PoolV1PairCopyLinkV1) (kind : PoolV1PairCopyRowLinkKindV1)
    (hlen : legacy.val.length < 1000) :
    ∃ r, first_link_of_kind legacy kind = ok r := by
  have hsp : first_link_of_kind legacy kind ⦃ _ => True ⦄ := by
    unfold first_link_of_kind first_link_of_kind_loop
    apply loop.spec_decr_nat (fun idx : Usize => legacy.val.length - idx.val)
      (fun idx : Usize => idx.val ≤ legacy.val.length)
    · intro idx hidx
      unfold first_link_of_kind_loop.body
      by_cases hlt : idx < Slice.len legacy
      · have hlt_v : idx.val < legacy.val.length := by simpa [Slice.len] using hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨x, hx, _⟩ := slice_idx_ok legacy idx hlt_v
        rw [hx]
        simp only [bind_tc_eq, bind_ok]
        rw [I2.native_kind_eq10]
        simp only [bind_tc_eq, bind_ok]
        split_ifs
        · simp [spec_ok]
        · simp only [lift, bind_tc_eq, bind_ok, spec_ok]
          have hstep := usize_wrapping_add_1_s6 platform idx (by omega)
          exact ⟨by omega, by omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
    · simp
  obtain ⟨r, hr, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨r, hr⟩

private theorem forest_copy_link_total_any (platform : I1.PlatformWord64)
    (legacy : Slice PoolV1PairCopyLinkV1) (scheduled : PoolV1PairCopyRowLinkV1) (id : U16)
    (hlen : legacy.val.length < 1000) :
    ∃ r, forest_copy_link legacy scheduled id = ok r := by
  have h8 : (8#usize).val ≤ 16 := by decide
  unfold forest_copy_link path_kind
  cases hk : scheduled.kind <;> simp only [bind_tc_eq, bind_ok, ↓reduceIte, Bool.false_eq_true]
  all_goals
    first
    | (simp only [lift, bind_tc_eq, bind_ok]
       obtain ⟨p, hp, _⟩ := I2.registry_tuple_cells_total10
          (core.convert.num.FromUsizeU16.from scheduled.producer_row) _ 8#usize h8 _
       rw [hp]
       simp only [bind_tc_eq, bind_ok]
       obtain ⟨c, hc, _⟩ := I2.registry_tuple_cells_total10
          (core.convert.num.FromUsizeU16.from scheduled.consumer_row) _ 8#usize h8 _
       rw [hc]
       simp only [lift, bind_tc_eq, bind_ok]
       split_ifs <;> exact ⟨_, rfl⟩)
    | (obtain ⟨o, ho⟩ := first_link_of_kind_total_any platform legacy scheduled.kind hlen
       simp only [hk] at ho
       rw [ho]
       simp only [bind_tc_eq, bind_ok]
       cases o with
       | none => exact ⟨_, rfl⟩
       | some found =>
         have hlt : found.val < legacy.val.length :=
           (I3.first_link_kind25 legacy _ found ho).1
         obtain ⟨old, hold, _⟩ := slice_idx_ok legacy found hlt
         obtain ⟨p, hp⟩ := I2.translate_aux_tuple_total10 old.producer
         obtain ⟨c, hc⟩ := I2.translate_aux_tuple_total10 old.consumer
         simp only [hold, hp, hc, lift, bind_tc_eq, bind_ok]
         split_ifs <;> exact ⟨_, rfl⟩)

/-- Unconditional totality of `build_pool_v1_pair_forest_copy_registry_v1`. -/
theorem build_pool_v1_pair_forest_copy_registry_v1_total
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success) :
    ∃ r, build_pool_v1_pair_forest_copy_registry_v1 = ok r := by
  obtain ⟨legacy, hleg, _, hleg_len⟩ := I2.legacy_registry_returns10 platform
  have hsched := I2.forest_schedule_returns10 platform contents reserve72
  have hflen : I2.forestVec10.val.length = 136 := by
    simp only [I2.forestVec10, I2.forestModelRows10]; decide
  unfold build_pool_v1_pair_forest_copy_registry_v1
  rw [hleg]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
  rw [hsched]
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, bind_ok]
  have hsp :
      build_pool_v1_pair_forest_copy_registry_v1_loop legacy I2.forestVec10
        (alloc.vec.Vec.with_capacity PoolV1PairCopyLinkV1 (alloc.vec.Vec.len I2.forestVec10))
        none 0#usize ⦃ _ => True ⦄ := by
    unfold build_pool_v1_pair_forest_copy_registry_v1_loop
    apply loop.spec_decr_nat
      (fun st : alloc.vec.Vec PoolV1PairCopyLinkV1 × Option PoolV1PairTraceErrorV1 × Usize =>
        136 - st.2.2.val)
      (fun st => st.2.2.val ≤ 136 ∧ st.1.val.length ≤ st.2.2.val)
    · rintro ⟨out, fail, idx⟩ ⟨hidx, hout⟩
      dsimp only at hidx hout
      unfold build_pool_v1_pair_forest_copy_registry_v1_loop.body
      by_cases hlt : idx < alloc.vec.Vec.len I2.forestVec10
      · have hlt_v : idx.val < 136 := by
          have : idx.val < I2.forestVec10.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte]
        cases fail with
        | some e =>
          simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, spec_ok]
        | none =>
          simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
          have hidx_f : idx.val < I2.forestVec10.slice.val.length := by
            change idx.val < I2.forestVec10.val.length; omega
          obtain ⟨sched, hsched_i, _⟩ := slice_idx_ok I2.forestVec10.slice idx hidx_f
          have hvidx :
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyRowLinkV1)
                I2.forestVec10 idx = ok sched := by
            simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
              core.slice.index.Usize.index, alloc.vec.Vec.deref] using hsched_i
          rw [hvidx]
          simp only [lift, bind_tc_eq, bind_ok]
          obtain ⟨r, hr⟩ := forest_copy_link_total_any platform (alloc.vec.Vec.deref legacy)
            sched (UScalar.cast .U16 (alloc.vec.Vec.len out))
            (by simp [alloc.vec.Vec.deref, hleg_len])
          rw [hr]
          simp only [bind_tc_eq, bind_ok]
          have hstep := usize_wrapping_add_1_s6 platform idx (by omega)
          have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
          have hmod : (idx.val + 1) % Usize.size = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
          cases r with
          | Err e =>
            simp [lift, bind_tc_eq, bind_ok, spec_ok, hmod]
            exact ⟨by omega, by omega, by omega⟩
          | Ok link =>
            have hcap : out.length < Usize.max := by
              have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
              have hlen_o : out.length = out.val.length := rfl
              omega
            obtain ⟨out2, hout2, hout2_v⟩ := I2.spec_to_ok29
              (alloc.vec.Vec.push_spec out link hcap)
            simp [hout2, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
            have hlen2 : out2.val.length = out.val.length + 1 := by simp [hout2_v]
            exact ⟨by omega, by omega, by omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
    · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨⟨out1, fail⟩, hloop, _⟩ := I2.spec_to_ok29 hsp
  rw [hloop]
  simp only [bind_tc_eq, bind_ok]
  cases fail with
  | none =>
    by_cases hlen : out1.val.length =
        aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1.val
    · exact ⟨core.result.Result.Ok out1, by simp [hlen]⟩
    · exact ⟨core.result.Result.Err PoolV1PairTraceErrorV1.CopyLayout, by simp [hlen]⟩
  | some e => exact ⟨core.result.Result.Err e, by simp⟩

/-! ## 4. Active Row Masks & Active Bool Array Exactness -/

private theorem into_iter_next_nil {T : Type} (it : alloc.vec.into_iter.IntoIter T) (h : it.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i hd tl heq; rw [h] at heq; cases heq

private theorem into_iter_next_cons {T : Type} (it : alloc.vec.into_iter.IntoIter T)
    (hd : T) (tl : List T) (h : it.val = hd :: tl) :
    ∃ it1 : alloc.vec.into_iter.IntoIter T,
      alloc.vec.into_iter.IteratorIntoIter.next it = ok (some hd, it1) ∧ it1.val = tl := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i hd' tl' heq
    rw [h] at heq
    cases heq
    exact ⟨_, rfl, by simp⟩

/-- `pool_v1_pair_forest_copy_active_row_masks_v1` always succeeds with `ok (.Ok masks)`. -/
theorem pool_v1_pair_forest_copy_active_row_masks_v1_total
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov) :
    ∃ masks : Array U16 64#usize,
      pool_v1_pair_forest_copy_active_row_masks_v1 = ok (.Ok masks) := by
  obtain ⟨rows2, hrows2, hmem, _⟩ :=
    pool_v1_pair_forest_copy_active_rows_v1_spec platform contents reserve72
      sortTotal (sortPerm_of_adopted sortAdopted) dedupTotal (dedupMem_of_adopted dedupAdopted)
  unfold pool_v1_pair_forest_copy_active_row_masks_v1
  rw [hrows2]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    alloc.vec.IntoIteratorVec.into_iter]
  have hsp :
      pool_v1_pair_forest_copy_active_row_masks_v1_loop
        rows2 (Array.repeat 64#usize 0#u16) ⦃ _ => True ⦄ := by
    unfold pool_v1_pair_forest_copy_active_row_masks_v1_loop
    apply loop.spec_decr_nat
      (fun st : alloc.vec.into_iter.IntoIter U16 × Array U16 64#usize => st.1.val.length)
      (fun st => ∀ y ∈ st.1.val, y.val < 1024)
    · rintro ⟨iter, masks⟩ hlt_all
      dsimp only at hlt_all
      unfold pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
      dsimp only
      cases hval : iter.val with
      | nil =>
        rw [into_iter_next_nil iter hval]
        simp [bind_tc_eq, bind_ok, spec_ok]
      | cons hd tl =>
        obtain ⟨iter1, hnext, hiter1_v⟩ := into_iter_next_cons iter hd tl hval
        simp [hnext, lift, bind_tc_eq, bind_ok]
        have hrow_lt : hd.val < 1024 := hlt_all hd (by rw [hval]; exact List.mem_cons_self)
        let i4 := Std.Usize.wrapping_shr (core.convert.num.FromUsizeU16.from hd) 4#u32
        have hidx_lt : i4.val < 64 := by
          have hf : (core.convert.num.FromUsizeU16.from hd).val = hd.val :=
            core.convert.num.FromUsizeU16.from_val_eq hd
          exact usize_wrapping_shr_4_lt64 platform _ (by omega)
        have hlen64 : masks.val.length = 64 := by
          have h64 : (64#usize).val = 64 := rfl
          simpa [h64] using masks.property
        obtain ⟨cur, hcur, _⟩ := arr_idx_ok masks i4 (by omega)
        let i2 := Std.U16.wrapping_shl 1#u16 ((core.convert.num.FromU32U16.from hd) &&& 15#u32)
        obtain ⟨masks', hupd, _⟩ := arr_upd_ok masks i4 (cur ||| i2) (by omega)
        rw [hcur]
        simp only [lift, bind_tc_eq, bind_ok]
        rw [hupd]
        simp [bind_tc_eq, bind_ok, spec_ok, hiter1_v, hval]
        exact fun y hy => hlt_all y (by rw [hval]; exact List.mem_cons_of_mem hd hy)
    · intro y hy; exact forestActiveNatSet_lt y.val ((hmem y).mp hy)
  obtain ⟨masks, hm, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨masks, by simp only [hm, bind_tc_eq, bind_ok]⟩

private theorem walk_markRow_exact (platform : I1.PlatformWord64)
    (rows : Slice U16) (hrows_lt : ∀ y ∈ rows.val, y.val < 1024)
    (hlen : rows.val.length < 100000) :
    ∀ (k : Nat) (idx : Usize) (acc : Array Bool 1024#usize),
      idx.val + k = rows.val.length →
      (∀ r, r < 1024 → (acc.val[r]! = true ↔ ∃ j, j < idx.val ∧ rows.val[j]!.val = r)) →
      ∃ out : Array Bool 1024#usize,
        PTOP.R2L.Material.walk (PTOP.R2L.Material.markRow rows) k acc idx = ok out ∧
        (∀ r, r < 1024 → (out.val[r]! = true ↔ ∃ j, j < rows.val.length ∧ rows.val[j]!.val = r)) := by
  intro k
  induction k with
  | zero =>
    intro idx acc hsum hinv
    refine ⟨acc, rfl, fun r hr => ?_⟩
    have heq : idx.val = rows.val.length := by omega
    rw [← heq]; exact hinv r hr
  | succ k ih =>
    intro idx acc hsum hinv
    have hidx_lt : idx.val < rows.val.length := by omega
    have h1024 : (1024#usize).val = 1024 := rfl
    have hacc_len : acc.val.length = 1024 := by simpa [h1024] using acc.property
    unfold PTOP.R2L.Material.walk PTOP.R2L.Material.markRow
    obtain ⟨row, hrow, hrow_v⟩ := slice_idx_ok rows idx hidx_lt
    have hrow_eq : row = rows.val[idx.val]! := by
      rw [hrow_v, getElem!_pos rows.val idx.val hidx_lt]
    have hrow_mem : row ∈ rows.val := by
      rw [hrow_v]; exact List.getElem_mem hidx_lt
    have hrow_lt : row.val < 1024 := hrows_lt row hrow_mem
    have hcast_v : (UScalar.cast .Usize row).val = row.val := I3.cast_usize_val25 row
    have hlt_u : UScalar.cast .Usize row < 1024#usize := by
      change (UScalar.cast .Usize row).val < (1024#usize).val; omega
    obtain ⟨acc1, hacc1, hacc1_v⟩ := arr_upd_ok acc (UScalar.cast .Usize row) true (by omega)
    have hstep_v := usize_wrapping_add_1_s6 platform idx (by omega)
    have hinv1 : ∀ r, r < 1024 →
        (acc1.val[r]! = true ↔
          ∃ j, j < (Std.Usize.wrapping_add idx 1#usize).val ∧ rows.val[j]!.val = r) := by
      intro r hr
      have hlen1 : acc1.val.length = 1024 := by simpa [h1024] using acc1.property
      have hget1 : acc1.val[r]! = (acc.val.set (UScalar.cast .Usize row).val true)[r]'(by
          rw [List.length_set]; omega) := by
        rw [getElem!_pos acc1.val r (by omega)]
        simpa only [hacc1_v]
      rw [hget1]
      by_cases hreq : r = row.val
      · subst hreq
        have hset : (acc.val.set (UScalar.cast .Usize row).val true)[row.val]'(by
            rw [List.length_set]; omega) = true := by
          simp [hcast_v]
        rw [hset]
        exact ⟨fun _ => ⟨idx.val, by omega, hrow_eq.symm ▸ rfl⟩, fun _ => rfl⟩
      · have hne : (UScalar.cast .Usize row).val ≠ r := by omega
        have hset : (acc.val.set (UScalar.cast .Usize row).val true)[r]'(by
            rw [List.length_set]; omega) = acc.val[r]'(by omega) :=
          List.getElem_set_ne hne (by rw [List.length_set]; omega)
        rw [hset, ← getElem!_pos acc.val r (by omega), hinv r hr]
        constructor
        · rintro ⟨j, hj, hrv⟩; exact ⟨j, by omega, hrv⟩
        · rintro ⟨j, hj, hrv⟩
          by_cases hji : j = idx.val
          · subst hji; exfalso; exact hreq (by rw [← hrv, ← hrow_eq])
          · exact ⟨j, by omega, hrv⟩
    obtain ⟨out, hout, hout_iff⟩ :=
      ih (Std.Usize.wrapping_add idx 1#usize) acc1 (by omega) hinv1
    refine ⟨out, ?_, hout_iff⟩
    have hacc1' : acc.update (core.convert.num.FromUsizeU16.from row) true = ok acc1 := hacc1
    rw [hrow]; simp only [lift, bind_tc_eq, bind_ok]
    rw [hacc1']; simp only [bind_tc_eq, bind_ok]
    exact hout

/-- `pool_v1_pair_forest_copy_active_rows` succeeds and matches `decide (r ∈ forestActiveNatSet)`
at every row `r < 1024`. -/
theorem pool_v1_pair_forest_copy_active_rows_exact
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov) :
    ∃ active : Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      ∀ r, r < 1024 → active.val[r]! = decide (r ∈ forestActiveNatSet) := by
  obtain ⟨rows2, hrows2, hmem, hlen⟩ :=
    pool_v1_pair_forest_copy_active_rows_v1_spec platform contents reserve72
      sortTotal (sortPerm_of_adopted sortAdopted) dedupTotal (dedupMem_of_adopted dedupAdopted)
  have hderef_val : (alloc.vec.Vec.deref rows2).val = rows2.val := by
    simp [alloc.vec.Vec.deref]
  have hrows_lt : ∀ y ∈ (alloc.vec.Vec.deref rows2).val, y.val < 1024 := fun y hy =>
    forestActiveNatSet_lt y.val ((hmem y).mp (by rwa [hderef_val] at hy))
  have hinit_inv : ∀ r, r < 1024 →
      ((Array.repeat 1024#usize false).val[r]! = true ↔
        ∃ j, j < (0#usize).val ∧ (alloc.vec.Vec.deref rows2).val[j]!.val = r) := by
    intro r hr
    have h1024 : (1024#usize).val = 1024 := rfl
    have hrep : (Array.repeat 1024#usize false).val = List.replicate 1024 false := by
      simp [Array.repeat, h1024]
    have hget : (Array.repeat 1024#usize false).val[r]! = false := by
      rw [hrep, getElem!_pos _ r (by simp [hr]), List.getElem_replicate]
    rw [hget]
    simp
  obtain ⟨active, hwalk, hiff⟩ :=
    walk_markRow_exact platform (alloc.vec.Vec.deref rows2) hrows_lt
      (by rw [hderef_val]; exact hlen)
      (Slice.len (alloc.vec.Vec.deref rows2)).val 0#usize (Array.repeat 1024#usize false)
      (by simp [Slice.len]) hinit_inv
  refine ⟨active, ?_, ?_⟩
  · rw [PTOP.R2L.Material.forest_active]
    unfold PTOP.R2L.Material.forestActive
    rw [hrows2]
    simp only [bind_ok, hwalk]
  · intro r hr
    have hmem_iff : active.val[r]! = true ↔ r ∈ forestActiveNatSet := by
      rw [hiff r hr]
      constructor
      · rintro ⟨j, hj, hrv⟩
        have hy : (alloc.vec.Vec.deref rows2).val[j]! ∈ rows2.val := by
          have hmem' : (alloc.vec.Vec.deref rows2).val[j]! ∈ (alloc.vec.Vec.deref rows2).val := by
            rw [getElem!_pos _ j hj]; exact List.getElem_mem hj
          rw [← hderef_val]; exact hmem'
        rw [← hrv]
        exact (hmem _).mp hy
      · intro hrm
        have hlt16 : r < 2 ^ 16 := by
          have := forestActiveNatSet_lt r hrm; omega
        let y : U16 := UScalar.ofNatCore r hlt16
        have hy_v : y.val = r := rfl
        have hy_mem : y ∈ (alloc.vec.Vec.deref rows2).val := by
          rw [hderef_val]; exact (hmem y).mpr (by rw [hy_v]; exact hrm)
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hy_mem
        exact ⟨j, hj, by rw [getElem!_pos _ j hj, hget, hy_v]⟩
    cases hact : active.val[r]!
    · have hnot : r ∉ forestActiveNatSet := fun h => by
        have := hmem_iff.mpr h; rw [hact] at this; cases this
      simp [hnot]
    · have hin : r ∈ forestActiveNatSet := hmem_iff.mp hact
      simp [hin]

/-! ## 7. Stage 6 Padding Totality & Exact `Semantic.applyPadding` Alignment -/

private theorem qm31_add_toQ4 {a b c : aspis_core.field.QM31}
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b)
    (hc : aspis_core.field.QM31.add a b = ok c) :
    PVQM31.CanonQM31 c ∧ qm31ToQ4 c = Semantic.add (qm31ToQ4 a) (qm31ToQ4 b) := by
  have hm31 : ∀ x y z : aspis_core.field.M31, PVQM31.CanonM31 x → PVQM31.CanonM31 y →
      aspis_core.field.M31.add x y = ok z →
      PVQM31.CanonM31 z ∧ z.val = (x.val + y.val) % 2147483647 := by
    intro x y z hx hy hadd
    obtain ⟨z', hz', cz', ez'⟩ := PVQM31.m31_add_refines x y hx hy
    have heq : z = z' := Result.ok_injective (hadd.symm.trans hz')
    subst heq
    refine ⟨cz', ?_⟩
    have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := by
      unfold AspisV8R15.ExactTowerBase.P; rfl
    have hcast : ((z.val : ZMod AspisV8R15.ExactTowerBase.P)) =
        ((x.val + y.val : Nat) : ZMod AspisV8R15.ExactTowerBase.P) := by
      simpa [PVQM31.absM31, Nat.cast_add] using ez'
    have hmod : z.val % AspisV8R15.ExactTowerBase.P =
        (x.val + y.val) % AspisV8R15.ExactTowerBase.P := by
      have := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast] at this
      exact this
    rw [← hP, ← Nat.mod_eq_of_lt cz', hmod]
  obtain ⟨c', hc', cc', _⟩ := PVQM31.qm31_add_refines a b ha hb
  have heq : c = c' := Result.ok_injective (hc.symm.trans hc')
  subst heq
  unfold aspis_core.field.QM31.add aspis_core.field.CM31.add at hc
  obtain ⟨ca0, hca0, _, _⟩ := PVQM31.m31_add_refines a.c0.a b.c0.a ha.1.1 hb.1.1
  obtain ⟨ca1, hca1, _, _⟩ := PVQM31.m31_add_refines a.c0.b b.c0.b ha.1.2 hb.1.2
  obtain ⟨cb0, hcb0, _, _⟩ := PVQM31.m31_add_refines a.c1.a b.c1.a ha.2.1 hb.2.1
  obtain ⟨cb1, hcb1, _, _⟩ := PVQM31.m31_add_refines a.c1.b b.c1.b ha.2.2 hb.2.2
  simp only [hca0, hca1, hcb0, hcb1, bind_tc_eq, bind_ok] at hc
  have hmk := Result.ok_injective hc
  subst hmk
  refine ⟨cc', ?_⟩
  have h0 := (hm31 _ _ _ ha.1.1 hb.1.1 hca0).2
  have h1 := (hm31 _ _ _ ha.1.2 hb.1.2 hca1).2
  have h2 := (hm31 _ _ _ ha.2.1 hb.2.1 hcb0).2
  have h3 := (hm31 _ _ _ ha.2.2 hb.2.2 hcb1).2
  funext k
  fin_cases k
  · apply Fin.ext; simp [qm31ToQ4, Semantic.add, Causal.f4, h0, Nat.mod_eq_of_lt ha.1.1,
      Nat.mod_eq_of_lt hb.1.1, Nat.mod_eq_of_lt cc'.1.1]
  · apply Fin.ext; simp [qm31ToQ4, Semantic.add, Causal.f4, h1, Nat.mod_eq_of_lt ha.1.2,
      Nat.mod_eq_of_lt hb.1.2, Nat.mod_eq_of_lt cc'.1.2]
  · apply Fin.ext; simp [qm31ToQ4, Semantic.add, Causal.f4, h2, Nat.mod_eq_of_lt ha.2.1,
      Nat.mod_eq_of_lt hb.2.1, Nat.mod_eq_of_lt cc'.2.1]
  · apply Fin.ext; simp [qm31ToQ4, Semantic.add, Causal.f4, h3, Nat.mod_eq_of_lt ha.2.2,
      Nat.mod_eq_of_lt hb.2.2, Nat.mod_eq_of_lt cc'.2.2]

private theorem qm31_eq_zero_of_toQ4_zero {q : aspis_core.field.QM31}
    (hq : PVQM31.CanonQM31 q) (hz : qm31ToQ4 q = Semantic.zero) :
    q = aspis_core.field.QM31.ZERO := by
  have h0 : q4ToQM31 (qm31ToQ4 q) = q := q4ToQM31_qm31ToQ4_of_canon hq
  rw [hz] at h0
  rw [← h0]
  simp [q4ToQM31, f4ToM31, Semantic.zero, aspis_core.field.QM31.ZERO,
    aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]

private theorem semantic_sum_append (l1 l2 : List Semantic.Q) :
    Semantic.sum (l1 ++ l2) = Semantic.add (Semantic.sum l1) (Semantic.sum l2) := by
  have hadd_zero : ∀ x : Semantic.Q, Semantic.add x Semantic.zero = x := by
    intro x; funext k; apply Fin.ext
    simp only [Semantic.add, Semantic.zero, Fin.val_mk, Fin.val_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (x k).isLt
  have hzero_add : ∀ x : Semantic.Q, Semantic.add Semantic.zero x = x := by
    intro x; funext k; apply Fin.ext
    simp only [Semantic.add, Semantic.zero, Fin.val_mk, Fin.val_zero, Nat.zero_add]
    exact Nat.mod_eq_of_lt (x k).isLt
  have hadd_assoc : ∀ x y z : Semantic.Q,
      Semantic.add (Semantic.add x y) z = Semantic.add x (Semantic.add y z) := by
    intro x y z; funext k; apply Fin.ext
    simp only [Semantic.add, Fin.val_mk, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hfold : ∀ (l : List Semantic.Q) (acc : Semantic.Q),
      l.foldl Semantic.add acc = Semantic.add acc (l.foldl Semantic.add Semantic.zero) := by
    intro l
    induction l with
    | nil => intro acc; simp [hadd_zero]
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (Semantic.add acc a), ih (Semantic.add Semantic.zero a), hzero_add, hadd_assoc]
  unfold Semantic.sum
  rw [List.foldl_append]
  exact hfold l2 _

private theorem any_active_row_masked_false (platform : I1.PlatformWord64)
    (padding : Slice aspis_core.field.QM31) (hplen : padding.val.length = 1024)
    (active : Array Bool 1024#usize)
    (hzero : ∀ r, r < 1024 → active.val[r]! = true → padding.val[r]! = aspis_core.field.QM31.ZERO) :
    any_active_row_masked padding active = ok false := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have halen : active.val.length = 1024 := by simpa [h1024] using active.property
  have htr : aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize :=
    state_only_poseidon_trace_rows_eq platform
  have hsp : any_active_row_masked padding active ⦃ b => b = false ⦄ := by
    unfold any_active_row_masked any_active_row_masked_loop
    apply loop.spec_decr_nat (fun st : Bool × Usize => 1024 - st.2.val)
      (fun st => st.1 = false ∧ st.2.val ≤ 1024)
    · rintro ⟨masked, row⟩ ⟨hmk, hrow⟩
      dsimp only at hmk hrow
      subst hmk
      unfold any_active_row_masked_loop.body
      rw [htr]
      simp only [bind_tc_eq, bind_ok]
      by_cases hlt : row < 1024#usize
      · have hlt_v : row.val < 1024 := by change row.val < (1024#usize).val at hlt; omega
        rw [if_pos hlt]
        obtain ⟨b, hb, hbv⟩ := arr_idx_ok active row (by omega)
        obtain ⟨q, hq, hqv⟩ := slice_idx_ok padding row (by omega)
        have hstep := usize_wrapping_add_1_s6 platform row (by omega)
        simp only [hb, hq, bind_tc_eq, bind_ok]
        unfold any_active_row_masked_step
        cases hb_eq : b
        · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_tc_eq, bind_ok, spec_ok]
          exact ⟨⟨trivial, by omega⟩, by omega⟩
        · have ha_true : active.val[row.val]! = true := by
            rw [getElem!_pos active.val row.val (by omega), ← hbv, hb_eq]
          have hqz : q = aspis_core.field.QM31.ZERO := by
            have := hzero row.val hlt_v ha_true
            rw [getElem!_pos padding.val row.val (by omega), ← hqv] at this
            exact this
          have his0 : qm31_is_zero q = ok true := by
            rw [hqz]; unfold qm31_is_zero
            simp [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
              aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
              aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
          simp only [↓reduceIte, his0, lift, bind_tc_eq, bind_ok, spec_ok]
          exact ⟨⟨trivial, by omega⟩, by omega⟩
      · rw [if_neg hlt]
        simp only [spec_ok]
    · exact ⟨rfl, by simp⟩
  obtain ⟨b, hb, hbf⟩ := I2.spec_to_ok29 hsp
  subst hbf; exact hb

private theorem inactive_qm31_rows_sum_eq (platform : I1.PlatformWord64)
    (padding : Slice aspis_core.field.QM31) (hplen : padding.val.length = 1024)
    (hcanon : ∀ r, r < 1024 → PVQM31.CanonQM31 padding.val[r]!)
    (active : Array Bool 1024#usize) :
    ∃ q, inactive_qm31_rows_sum padding active = ok q ∧
      PVQM31.CanonQM31 q ∧
      qm31ToQ4 q = Semantic.sum ((List.finRange 1024).filterMap (fun i =>
        if active.val[i.val]! then none else some (qm31ToQ4 padding.val[i.val]!))) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have halen : active.val.length = 1024 := by simpa [h1024] using active.property
  have htr : aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize :=
    state_only_poseidon_trace_rows_eq platform
  let item : Fin 1024 → Option Semantic.Q := fun i =>
    if active.val[i.val]! then none else some (qm31ToQ4 padding.val[i.val]!)
  have htake_succ : ∀ k (hk : k < 1024),
      (List.finRange 1024).take (k + 1) =
        (List.finRange 1024).take k ++ [⟨k, hk⟩] := by
    intro k hk
    have hlt : k < (List.finRange 1024).length := by simp [hk]
    rw [List.take_succ_eq_append_getElem hlt]
    congr 2; exact List.getElem_finRange hlt
  have hsp :
      inactive_qm31_rows_sum padding active ⦃ q =>
        PVQM31.CanonQM31 q ∧ qm31ToQ4 q = Semantic.sum ((List.finRange 1024).filterMap item) ⦄ := by
    unfold inactive_qm31_rows_sum inactive_qm31_rows_sum_loop
    apply loop.spec_decr_nat (fun st : aspis_core.field.QM31 × Usize => 1024 - st.2.val)
      (fun st => st.2.val ≤ 1024 ∧ PVQM31.CanonQM31 st.1 ∧
        qm31ToQ4 st.1 = Semantic.sum (((List.finRange 1024).take st.2.val).filterMap item))
    · rintro ⟨acc, row⟩ ⟨hrow, hacc_c, hacc_q⟩
      dsimp only at hrow hacc_c hacc_q
      unfold inactive_qm31_rows_sum_loop.body
      rw [htr]
      simp only [bind_tc_eq, bind_ok]
      by_cases hlt : row < 1024#usize
      · have hlt_v : row.val < 1024 := by change row.val < (1024#usize).val at hlt; omega
        rw [if_pos hlt]
        obtain ⟨b, hb, hbv⟩ := arr_idx_ok active row (by omega)
        obtain ⟨q, hq, hqv⟩ := slice_idx_ok padding row (by omega)
        have hstep := usize_wrapping_add_1_s6 platform row (by omega)
        have hb_eq : b = active.val[row.val]! := by
          rw [hbv, getElem!_pos active.val row.val (by omega)]
        have hq_eq : q = padding.val[row.val]! := by
          rw [hqv, getElem!_pos padding.val row.val (by omega)]
        simp only [hb, hq, bind_tc_eq, bind_ok]
        unfold inactive_qm31_rows_sum_step
        cases hbb : b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hqc : PVQM31.CanonQM31 q := by rw [hq_eq]; exact hcanon row.val hlt_v
          obtain ⟨acc1, hacc1, c1, _⟩ := PVQM31.qm31_add_refines acc q hacc_c hqc
          have ⟨_, hq4_add⟩ := qm31_add_toQ4 hacc_c hqc hacc1
          simp only [hacc1, lift, bind_tc_eq, bind_ok, spec_ok]
          refine ⟨⟨by omega, c1, ?_⟩, by omega⟩
          rw [hstep, htake_succ row.val hlt_v, List.filterMap_append, semantic_sum_append]
          have hact_f : active.val[row.val]! = false := hb_eq.symm.trans hbb
          have hitem : item ⟨row.val, hlt_v⟩ = some (qm31ToQ4 q) := by
            simp only [item, hact_f, Bool.false_eq_true, ↓reduceIte, ← hq_eq]
          rw [List.filterMap_cons, hitem, List.filterMap_nil]
          have hsing : Semantic.sum [qm31ToQ4 q] = qm31ToQ4 q := by
            funext k; apply Fin.ext
            simp only [Semantic.sum, List.foldl_cons, List.foldl_nil, Semantic.add, Semantic.zero,
              Fin.val_mk, Fin.val_zero, Nat.zero_add]
            exact Nat.mod_eq_of_lt (qm31ToQ4 q k).isLt
          rw [hsing, ← hacc_q, hq4_add]
        · simp only [↓reduceIte, lift, bind_tc_eq, bind_ok, spec_ok]
          refine ⟨⟨by omega, hacc_c, ?_⟩, by omega⟩
          rw [hstep, htake_succ row.val hlt_v, List.filterMap_append]
          have hact_t : active.val[row.val]! = true := hb_eq.symm.trans hbb
          have hitem : item ⟨row.val, hlt_v⟩ = none := by
            simp only [item, hact_t, ↓reduceIte]
          rw [List.filterMap_cons, hitem, List.filterMap_nil, List.append_nil]
          exact hacc_q
      · have hrow_eq : row.val = 1024 := by
          have : ¬ row.val < (1024#usize).val := hlt; omega
        rw [if_neg hlt]
        simp only [spec_ok]
        have htake_all : (List.finRange 1024).take row.val = List.finRange 1024 := by
          rw [hrow_eq]; exact List.take_of_length_le (by simp)
        rw [htake_all] at hacc_q
        exact ⟨hacc_c, hacc_q⟩
    · refine ⟨by simp, ?_, ?_⟩
      · exact ⟨⟨by simp [PVQM31.CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
            aspis_core.field.M31.ZERO],
          by simp [PVQM31.CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
            aspis_core.field.M31.ZERO]⟩,
         ⟨by simp [PVQM31.CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
            aspis_core.field.M31.ZERO],
          by simp [PVQM31.CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO,
            aspis_core.field.M31.ZERO]⟩⟩
      · simp [qm31ToQ4_zero, Semantic.sum]
  exact I2.spec_to_ok29 hsp

private theorem add_qm31_rows_exact (platform : I1.PlatformWord64)
    (target mask : Slice aspis_core.field.QM31)
    (htlen : target.val.length = 1024) (hmlen : mask.val.length = 1024)
    (htc : ∀ r, r < 1024 → PVQM31.CanonQM31 target.val[r]!)
    (hmc : ∀ r, r < 1024 → PVQM31.CanonQM31 mask.val[r]!) :
    ∃ out : Slice aspis_core.field.QM31,
      add_qm31_rows target mask = ok out ∧
      out.val.length = 1024 ∧
      (∀ r, r < 1024 → PVQM31.CanonQM31 out.val[r]!) ∧
      (∀ r, r < 1024 → qm31ToQ4 out.val[r]! =
        Semantic.add (qm31ToQ4 target.val[r]!) (qm31ToQ4 mask.val[r]!)) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have htr : aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize :=
    state_only_poseidon_trace_rows_eq platform
  have hsp :
      add_qm31_rows target mask ⦃ out =>
        out.val.length = 1024 ∧
        (∀ r, r < 1024 → PVQM31.CanonQM31 out.val[r]!) ∧
        (∀ r, r < 1024 → qm31ToQ4 out.val[r]! =
          Semantic.add (qm31ToQ4 target.val[r]!) (qm31ToQ4 mask.val[r]!)) ⦄ := by
    unfold add_qm31_rows add_qm31_rows_loop
    apply loop.spec_decr_nat (fun st : Slice aspis_core.field.QM31 × Usize => 1024 - st.2.val)
      (fun st => st.2.val ≤ 1024 ∧ st.1.val.length = 1024 ∧
        (∀ r, r < st.2.val → PVQM31.CanonQM31 st.1.val[r]! ∧
          qm31ToQ4 st.1.val[r]! = Semantic.add (qm31ToQ4 target.val[r]!) (qm31ToQ4 mask.val[r]!)) ∧
        (∀ r, st.2.val ≤ r → r < 1024 → st.1.val[r]! = target.val[r]!))
    · rintro ⟨cur, row⟩ ⟨hrow, hclen, hdone, hrest⟩
      dsimp only at hrow hclen hdone hrest
      unfold add_qm31_rows_loop.body
      rw [htr]
      simp only [bind_tc_eq, bind_ok]
      by_cases hlt : row < 1024#usize
      · have hlt_v : row.val < 1024 := by change row.val < (1024#usize).val at hlt; omega
        rw [if_pos hlt]
        obtain ⟨q0, hq0, hq0_v⟩ := slice_idx_ok cur row (by omega)
        obtain ⟨q1, hq1, hq1_v⟩ := slice_idx_ok mask row (by omega)
        have hq0_eq : q0 = target.val[row.val]! := by
          have := hrest row.val (le_refl _) hlt_v
          rw [hq0_v, ← getElem!_pos cur.val row.val (by omega), this]
        have hq1_eq : q1 = mask.val[row.val]! := by
          rw [hq1_v, getElem!_pos mask.val row.val (by omega)]
        have hq0_c : PVQM31.CanonQM31 q0 := by rw [hq0_eq]; exact htc row.val hlt_v
        have hq1_c : PVQM31.CanonQM31 q1 := by rw [hq1_eq]; exact hmc row.val hlt_v
        obtain ⟨q2, hq2, hq2_c, _⟩ := PVQM31.qm31_add_refines q0 q1 hq0_c hq1_c
        have ⟨_, hq2_q4⟩ := qm31_add_toQ4 hq0_c hq1_c hq2
        obtain ⟨nxt, hnxt, hnxt_v⟩ := slice_upd_ok cur row q2 (by omega)
        have hstep := usize_wrapping_add_1_s6 platform row (by omega)
        have hnlen : nxt.val.length = 1024 := by rw [hnxt_v, List.length_set, hclen]
        simp only [hq0, hq1, hq2, hnxt, lift, bind_tc_eq, bind_ok, spec_ok]
        refine ⟨⟨by omega, hnlen, ?_, ?_⟩, by omega⟩
        · intro r hr
          have hget : nxt.val[r]! = (cur.val.set row.val q2)[r]'(by rw [List.length_set]; omega) := by
            rw [getElem!_pos nxt.val r (by omega)]; simpa only [hnxt_v]
          rw [hget]
          by_cases hreq : r = row.val
          · subst hreq
            simp only [List.getElem_set_self]
            exact ⟨hq2_c, by rw [hq2_q4, hq0_eq, hq1_eq]⟩
          · have hne : row.val ≠ r := Ne.symm hreq
            rw [List.getElem_set_ne hne (by rw [List.length_set]; omega),
              ← getElem!_pos cur.val r (by omega)]
            exact hdone r (by omega)
        · intro r hge hr
          have hget : nxt.val[r]! = (cur.val.set row.val q2)[r]'(by rw [List.length_set]; omega) := by
            rw [getElem!_pos nxt.val r (by omega)]; simpa only [hnxt_v]
          rw [hget, List.getElem_set_ne (by omega) (by rw [List.length_set]; omega),
            ← getElem!_pos cur.val r (by omega)]
          exact hrest r (by omega) hr
      · have hrow_eq : row.val = 1024 := by
          have : ¬ row.val < (1024#usize).val := hlt; omega
        rw [if_neg hlt]
        simp only [spec_ok]
        exact ⟨hclen, fun r hr => (hdone r (by omega)).1, fun r hr => (hdone r (by omega)).2⟩
    · dsimp only
      exact ⟨by simp, htlen, fun r hr => by simp at hr, fun _ _ _ => rfl⟩
  exact I2.spec_to_ok29 hsp

/-- Complete Stage 6 padding totality and `Semantic.applyPadding` alignment theorem. -/
theorem apply_h1_padding_mask_total_and_eq
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
    (s4 : Slice aspis_core.field.QM31)
    (hs4_len : s4.val.length = 1024)
    (hs4_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 s4.val[r]!) :
    ∃ s6 : Slice aspis_core.field.QM31,
      apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1_pad_arr) =
        ok (.Ok (), s6) ∧
      s6.val.length = 1024 ∧
      (∀ r, r < 1024 → PVQM31.CanonQM31 s6.val[r]!) ∧
      Semantic.applyPadding pad (qm31ListToQ4 s4.val) = .ok (qm31ListToQ4 s6.val) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hpad_len : h1_pad_arr.val.length = 1024 := by simpa [h1024] using h1_pad_arr.property
  have hpslice_val : (Array.to_slice h1_pad_arr).val = h1_pad_arr.val := by
    simp [Array.to_slice]
  have hplen : (Array.to_slice h1_pad_arr).val.length = 1024 := by rw [hpslice_val]; exact hpad_len
  have hp_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 (Array.to_slice h1_pad_arr).val[r]! := by
    intro r hr
    have hlt_a : r < h1_pad_arr.val.length := by omega
    rw [hpslice_val]
    have hc := hEntry.h1_pad_canon r hr
    rw [getElem!_pos h1_pad_arr.val r hlt_a] at hc ⊢
    exact hc
  obtain ⟨active, hact, hact_eq⟩ := pool_v1_pair_forest_copy_active_rows_exact platform
    contents reserve72 sortTotal sortAdopted dedupTotal dedupAdopted
  have hact_pad : ∀ i : Fin 1024, active.val[i.val]! = pad.active i := fun i => by
    rw [hact_eq i.val i.isLt, hpad_active i]
  have hzero_act : ∀ r, r < 1024 → active.val[r]! = true →
      (Array.to_slice h1_pad_arr).val[r]! = aspis_core.field.QM31.ZERO := by
    intro r hr ha
    have hlt_a : r < h1_pad_arr.val.length := by omega
    have hpa : pad.active ⟨r, hr⟩ = true := by rw [← hact_pad ⟨r, hr⟩]; exact ha
    have hz := hEntry.h1_pad_active_zero ⟨r, hr⟩ hpa
    rw [hpslice_val]
    rw [getElem!_pos h1_pad_arr.val r hlt_a] at hz ⊢
    exact hz
  have hany := any_active_row_masked_false platform (Array.to_slice h1_pad_arr) hplen active hzero_act
  obtain ⟨qsum, hqsum, hqsum_c, hqsum_q4⟩ :=
    inactive_qm31_rows_sum_eq platform (Array.to_slice h1_pad_arr) hplen hp_canon active
  have hqsum_zero_q4 : qm31ToQ4 qsum = Semantic.zero := by
    rw [hqsum_q4]
    have hfilt_eq :
        ((List.finRange 1024).filterMap (fun i =>
          if active.val[i.val]! then none else some (qm31ToQ4 (Array.to_slice h1_pad_arr).val[i.val]!))) =
        ((List.finRange 1024).filterMap (fun i =>
          if pad.active i then none else some (pad.values i))) := by
      congr 1; funext i
      rw [hact_pad i]
      have hlt_a : i.val < h1_pad_arr.val.length := by omega
      have hm := hEntry.h1_pad_matches i
      have hval_eq : qm31ToQ4 (Array.to_slice h1_pad_arr).val[i.val]! = pad.values i := by
        rw [hpslice_val]
        rw [getElem!_pos h1_pad_arr.val i.val hlt_a] at hm ⊢
        exact hm
      rw [hval_eq]
    rw [hfilt_eq]
    exact hEntry.h1_pad_inactive_sum_zero
  have hqsum_zero : qsum = aspis_core.field.QM31.ZERO :=
    qm31_eq_zero_of_toQ4_zero hqsum_c hqsum_zero_q4
  have his0 : qm31_is_zero qsum = ok true := by
    rw [hqsum_zero]; unfold qm31_is_zero
    simp [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
      aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
  obtain ⟨s6, hs6, hs6_len, hs6_c, hs6_q4⟩ :=
    add_qm31_rows_exact platform s4 (Array.to_slice h1_pad_arr) hs4_len hplen hs4_canon hp_canon
  refine ⟨s6, ?_, hs6_len, hs6_c, ?_⟩
  · have htr : aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize :=
      state_only_poseidon_trace_rows_eq platform
    unfold apply_pool_v1_pair_forest_h1_padding_mask_v1
    rw [hact]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    unfold apply_h1_padding_mask_for_active
    rw [htr]
    have hlen_s4 : Slice.len s4 = 1024#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hs4_len, h1024])
    have hlen_p : Slice.len (Array.to_slice h1_pad_arr) = 1024#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, hplen, h1024])
    simp only [hlen_s4, hlen_p, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hany, hqsum, his0, hs6, bind_tc_eq, bind_ok]
  · unfold Semantic.applyPadding
    have hlen_raw : (qm31ListToQ4 s4.val).length = 1024 := by simp [qm31ListToQ4, hs4_len]
    have hno_act : ¬ ∃ i : Fin 1024, pad.active i = true ∧ pad.values i ≠ Semantic.zero := by
      rintro ⟨i, ha, hne⟩
      have hz := hEntry.h1_pad_active_zero i ha
      have hm := hEntry.h1_pad_matches i
      rw [← hm, hz, qm31ToQ4_zero] at hne
      exact hne rfl
    have hcond : ¬ ((qm31ListToQ4 s4.val).length ≠ 1024 ∨
        (∃ i, pad.active i = true ∧ pad.values i ≠ Semantic.zero) ∨
        Semantic.sum ((List.finRange 1024).filterMap (fun i =>
          if pad.active i then none else some (pad.values i))) ≠ Semantic.zero) := by
      push_neg
      exact ⟨hlen_raw, fun i ha => by
        by_contra hne; exact hno_act ⟨i, ha, hne⟩, hEntry.h1_pad_inactive_sum_zero⟩
    rw [if_neg hcond]
    congr 1
    apply List.ext_getElem
    · simp [qm31ListToQ4, hs4_len, hs6_len]
    · intro i hi1 hi2
      have hi1024 : i < 1024 := by simpa [qm31ListToQ4, hs6_len] using hi2
      have hlt_a : i < h1_pad_arr.val.length := by omega
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange, qm31ListToQ4]
      have hadd_i := hs6_q4 i hi1024
      rw [getElem!_pos s6.val i (by omega), getElem!_pos s4.val i (by omega)] at hadd_i
      have hpi : qm31ToQ4 (Array.to_slice h1_pad_arr).val[i]! = pad.values ⟨i, hi1024⟩ := by
        have hm := hEntry.h1_pad_matches ⟨i, hi1024⟩
        rw [hpslice_val]
        rw [getElem!_pos h1_pad_arr.val i hlt_a] at hm ⊢
        exact hm
      rw [hpi] at hadd_i
      exact hadd_i.symm

#print axioms build_pool_v1_pair_forest_copy_registry_v1_total
#print axioms pool_v1_pair_forest_copy_active_row_masks_v1_total
#print axioms pool_v1_pair_forest_copy_active_rows_exact
#print axioms apply_h1_padding_mask_total_and_eq

end PTOP.R2L.S57
end
