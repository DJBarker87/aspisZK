import PlatformWord
import Pin3ConTerminalTotal
import CompilerRowPoseidonStmtEmpty29
import CompilerRowCarryEntry30

/-!
# Helper module for Deliverable (e): `late_append` transition invariants

Proves `late_append_transition_props`, `empty_root_eq_table`, `partialEqArray_m31_ne_false_of_eq`,
and `range_next_usize_x8` / `range_next_usize_done_x8`.
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_semantic_terminal pair_forest_trace incremental_merkle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private theorem array_eq_of_val_eq {α : Type} {n : Usize} {a b : Array α n}
    (h : a.val = b.val) : a = b := by
  have aux : ∀ {m : Nat} {x y : Data.ListN.ListN α m}, x.toList = y.toList → x = y := by
    intro m
    induction m with
    | zero =>
      intro x y _
      cases x; cases y; rfl
    | succ m ih =>
      intro x y hxy
      cases x with | cons xh xt =>
      cases y with | cons yh yt =>
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at hxy
      rw [hxy.1, ih hxy.2]
  cases a with | mk al =>
  cases b with | mk bl =>
  congr 1
  exact aux h

private theorem list_allM_m31_refl (l : List aspis_core.field.M31) :
    List.allM (fun x : aspis_core.field.M31 × aspis_core.field.M31 => do
      let b ← core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x.1 x.2
      ok (!b)) (l.zip l) = ok true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zip_cons_cons, List.allM_cons]
    have hx : core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x x =
        ok false := by
      simp [core.cmp.PartialEq.ne.default, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
    simp only [hx, bind_tc_eq, bind_ok, Bool.not_false, ↓reduceIte, ih]

private theorem eq_of_list_allM_m31 (l1 l2 : List aspis_core.field.M31)
    (hlen : l1.length = l2.length)
    (h : List.allM (fun x : aspis_core.field.M31 × aspis_core.field.M31 => do
      let b ← core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x.1 x.2
      ok (!b)) (l1.zip l2) = ok true) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.allM_cons] at h
      have hxy : core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x y =
          ok (!decide (x = y)) := by
        simp [core.cmp.PartialEq.ne.default, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
      rw [hxy] at h
      simp only [bind_tc_eq, bind_ok, Bool.not_not] at h
      by_cases he : x = y
      · simp only [he, decide_true, ↓reduceIte] at h
        rw [he, ih ys (by simpa using hlen) h]
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        cases Result.ok_injective h

theorem partialEqArray_m31_ne_false_of_eq (a : Array aspis_core.field.M31 8#usize) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a =
      ok false := by
  have heq : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a =
      ok true := by
    unfold core.array.equality.PartialEqArray.eq
    simp only [↓reduceIte]
    exact list_allM_m31_refl a.val
  unfold core.array.equality.PartialEqArray.ne
  rw [heq]
  simp [bind_tc_eq, bind_ok]

private theorem eq_of_partialEqArray_m31_eq_true (a b : Array aspis_core.field.M31 8#usize)
    (h : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      ok true) : a = b := by
  unfold core.array.equality.PartialEqArray.eq at h
  have hlen : a.val.length = b.val.length := by rw [a.property, b.property]
  simp only [hlen, ↓reduceIte] at h
  exact array_eq_of_val_eq (eq_of_list_allM_m31 a.val b.val hlen h)

theorem empty_root_eq_table (hmap : Pin3Con.StdArrayMapTotal)
    (level : Usize) (hl : level.val < 20) :
    empty_root level = ok I3.publicEmptyTable[level.val]! := by
  unfold empty_root
  have hlen : I3.publicEmptyTable.val.length = 21 := by
    have hp := constants.POOL_V1_PAIR_EMPTY_ROOTS_V1.property
    change I3.publicEmptyTable.val.length = 21 at hp
    exact hp
  have hidx : Array.index_usize constants.POOL_V1_PAIR_EMPTY_ROOTS_V1 level =
      ok I3.publicEmptyTable[level.val]! := by
    change Array.index_usize I3.publicEmptyTable level = ok I3.publicEmptyTable[level.val]!
    have hlt : level.val < I3.publicEmptyTable.val.length := by omega
    simp [Array.index_usize, List.getElem?_eq_getElem hlt, List.getElem!_eq_getElem?_getD]
  rw [hidx, bind_ok]
  obtain ⟨out, hout, hpt⟩ := hmap P.Insts.CoreOpsFunctionFnMutTupleU32M31
    I3.publicEmptyTable[level.val]! aspis_core.field.M31.constructor
    (fun x => ok x) (fun _ => rfl) (fun _ => ⟨_, rfl⟩)
  rw [hout]
  congr 1
  apply array_eq_of_val_eq
  apply List.ext_getElem
  · have h1 : out.val.length = 8 := out.property
    have h2 : (I3.publicEmptyTable[level.val]!).val.length = 8 := (I3.publicEmptyTable[level.val]!).property
    omega
  · intro i hi1 hi2
    have h8 : i < 8 := by have hp := out.property; change out.val.length = 8 at hp; omega
    let row := I3.publicEmptyTable[level.val]!
    have hpi := hpt ⟨i, h8⟩
    have hpi' : row[i]! = out[i]! := Result.ok_injective hpi
    rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at hpi'
    rw [getElem!_pos out.val i hi1, getElem!_pos row.val i hi2] at hpi'
    exact hpi'.symm

private theorem validate_frontier_zero_bits (platform : I1.PlatformWord64)
    (next_leaf_index : U64)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    ∀ (k : Nat) (l : Usize), l.val + k = 20 →
      IncrementalMerkleTreeV1.validate_with_empty_roots_loop next_leaf_index frontier empty true l = ok true →
      ∀ j, l.val ≤ j → j < 20 → I2.bit30 next_leaf_index.val j = 0 →
        frontier[j]! = empty[j]! := by
  intro k
  induction k with
  | zero =>
    intro l hl _ j hj1 hj2
    omega
  | succ k ih =>
    intro l hl hloop j hj1 hj2 hbit
    unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop at hloop
    rw [loop.eq_def] at hloop
    dsimp only at hloop
    conv at hloop => lhs; arg 1; unfold IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body
    simp only [I2.POOL_DEPTH_val30, Bool.true_and, bind_tc_eq, bind_ok, Std.bind_assoc] at hloop
    have hlt : l < 20#usize := by change l.val < 20; omega
    simp only [hlt, ↓reduceIte, lift, bind_ok, Std.bind_assoc] at hloop
    have hcast : (UScalar.cast .U32 l).val = l.val := I2.usize_cast_u32_30 platform l (by omega)
    have hbitl : (U64.wrapping_shr next_leaf_index (UScalar.cast .U32 l) &&& 1#u64).val =
        I2.bit30 next_leaf_index.val l.val := by
      rw [I2.u64_bit_val30 next_leaf_index (UScalar.cast .U32 l) (by omega), hcast]
    have hsucc : (Usize.wrapping_add l 1#usize).val = l.val + 1 := I2.usize_succ30 platform l (by omega)
    by_cases hne0 : (U64.wrapping_shr next_leaf_index (UScalar.cast .U32 l) &&& 1#u64 != 0#u64) = true
    · have hbit1 : I2.bit30 next_leaf_index.val l.val = 1 := by
        have hne : I2.bit30 next_leaf_index.val l.val ≠ 0 := by
          intro hz
          have h0 : U64.wrapping_shr next_leaf_index (UScalar.cast .U32 l) &&& 1#u64 = 0#u64 := by
            apply UScalar.eq_of_val_eq
            change (U64.wrapping_shr next_leaf_index (UScalar.cast .U32 l) &&& 1#u64).val = 0
            omega
          simp [h0] at hne0
        unfold I2.bit30 at hne ⊢; omega
      have hne_jl : j ≠ l.val := by intro heq; subst heq; omega
      simp only [hne0, ↓reduceIte, bind_tc_eq, bind_ok] at hloop
      exact ih (Usize.wrapping_add l 1#usize) (by rw [hsucc]; omega) hloop j (by rw [hsucc]; omega) hj2 hbit
    · simp only [hne0, ↓reduceIte, Std.bind_assoc] at hloop
      have hfl : Array.index_usize frontier l = ok frontier[l.val]! := by
        have hltf : l.val < frontier.val.length := by
          have hp := frontier.property; change frontier.val.length = 20 at hp; omega
        simp [Array.index_usize, List.getElem?_eq_getElem hltf, List.getElem!_eq_getElem?_getD]
      have hel : Array.index_usize empty l = ok empty[l.val]! := by
        have hlte : l.val < empty.val.length := by
          have hp := empty.property; change empty.val.length = 21 at hp; omega
        simp [Array.index_usize, List.getElem?_eq_getElem hlte, List.getElem!_eq_getElem?_getD]
      simp only [hfl, hel, bind_tc_eq, bind_ok, Std.bind_assoc] at hloop
      obtain ⟨b, hb, hloop⟩ := I1.bind_returns _ _ _ hloop
      cases b with
      | false =>
        rw [loop.eq_def] at hloop
        have hbody : IncrementalMerkleTreeV1.validate_with_empty_roots_loop.body
            next_leaf_index frontier empty false (Usize.wrapping_add l 1#usize) =
            ok (ControlFlow.done false) := rfl
        rw [hbody] at hloop
        simp only [bind_tc_eq, bind_ok] at hloop
        cases Result.ok_injective hloop
      | true =>
        have heq_l : frontier[l.val]! = empty[l.val]! := eq_of_partialEqArray_m31_eq_true _ _ hb
        by_cases hjl : j = l.val
        · subst hjl; exact heq_l
        · exact ih (Usize.wrapping_add l 1#usize) (by rw [hsucc]; omega) hloop j (by rw [hsucc]; omega) hj2 hbit

private theorem append_core_loop_frontier_inv (platform : I1.PlatformWord64)
    (leaf_index : U64) (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) :
    ∀ (k : Nat) (l : Usize) (fr : Array (Array aspis_core.field.M31 8#usize) 20#usize)
      (carry : Array aspis_core.field.M31 8#usize)
      (fr_out : Array (Array aspis_core.field.M31 8#usize) 20#usize)
      (carry_out : Array aspis_core.field.M31 8#usize) (cl : Usize),
      l.val + k = 20 →
      append_one_core_v1_loop leaf_index empty fr carry l = ok (fr_out, carry_out, cl) →
      I2.Stop30 leaf_index.val l.val cl.val ∧
      (∀ j, j < l.val → fr_out[j]! = fr[j]!) ∧
      (∀ j, l.val ≤ j → j < cl.val → fr_out[j]! = empty[j]!) ∧
      (∀ j, cl.val ≤ j → j < 20 → fr_out[j]! = fr[j]!) := by
  intro k
  induction k with
  | zero =>
    intro l fr carry fr_out carry_out cl hl hloop
    unfold append_one_core_v1_loop at hloop
    rw [loop.eq_def] at hloop
    unfold append_one_core_v1_loop.body at hloop
    have hnotlt : ¬ (l < 20#usize) := by intro hc; change l.val < 20 at hc; omega
    simp only [I2.POOL_DEPTH_val30, hnotlt, ↓reduceIte, bind_tc_eq, bind_ok] at hloop
    have he := Result.ok_injective hloop
    rcases he with ⟨rfl, rfl, rfl⟩
    refine ⟨I2.stop_here30 _ _ (by omega) (by omega), fun _ _ => rfl, fun j h1 h2 => by omega,
      fun _ _ _ => rfl⟩
  | succ k ih =>
    intro l fr carry fr_out carry_out cl hl hloop
    unfold append_one_core_v1_loop at hloop
    rw [loop.eq_def] at hloop
    dsimp only at hloop
    conv at hloop => lhs; arg 1; unfold append_one_core_v1_loop.body
    have hlt : l < 20#usize := by change l.val < 20; omega
    simp only [I2.POOL_DEPTH_val30, hlt, ↓reduceIte, lift, bind_tc_eq, bind_ok, Std.bind_assoc] at hloop
    have hcast : (UScalar.cast .U32 l).val = l.val := I2.usize_cast_u32_30 platform l (by omega)
    have hbitl : (U64.wrapping_shr leaf_index (UScalar.cast .U32 l) &&& 1#u64).val =
        I2.bit30 leaf_index.val l.val := by
      rw [I2.u64_bit_val30 leaf_index (UScalar.cast .U32 l) (by omega), hcast]
    by_cases hb1 : (U64.wrapping_shr leaf_index (UScalar.cast .U32 l) &&& 1#u64) = 1#u64
    · have hbit_eq : I2.bit30 leaf_index.val l.val = 1 := by rw [← hbitl, hb1]; rfl
      simp only [hb1, ↓reduceIte, Std.bind_assoc] at hloop
      obtain ⟨_, _, hloop⟩ := I1.bind_returns _ _ _ hloop
      obtain ⟨carry1, _, hloop⟩ := I1.bind_returns _ _ _ hloop
      obtain ⟨el, hel, hloop⟩ := I1.bind_returns _ _ _ hloop
      obtain ⟨fr1, hfr1, hloop⟩ := I1.bind_returns _ _ _ hloop
      have hel_eq : el = empty[l.val]! := by
        have hlte : l.val < empty.val.length := by
          have hp := empty.property; change empty.val.length = 21 at hp; omega
        have hidx : Array.index_usize empty l = ok empty[l.val]! := by
          simp [Array.index_usize, List.getElem?_eq_getElem hlte, List.getElem!_eq_getElem?_getD]
        exact Result.ok_injective (hel.symm.trans hidx)
      have hl1v : (Usize.wrapping_add l 1#usize).val = l.val + 1 := I2.usize_succ30 platform l (by omega)
      simp only [bind_tc_eq, bind_ok] at hloop
      obtain ⟨hstop, hlt_l1, hmid, hge_cl⟩ :=
        ih (Usize.wrapping_add l 1#usize) fr1 carry1 fr_out carry_out cl (by omega) hloop
      have hupd : ∀ j, j < 20 → fr1[j]! = if j = l.val then el else fr[j]! := fun j hj => by
        have h := I2.upd_val25 fr fr1 l el hfr1 j
        simpa [Array.getElem!_Nat_eq] using h
      refine ⟨I2.stop_step30 _ _ _ (by omega) hbit_eq (by rw [← hl1v]; exact hstop), ?_, ?_, ?_⟩
      · intro j hj
        rw [hlt_l1 j (by omega), hupd j (by omega), if_neg (by omega)]
      · intro j hj1 hj2
        by_cases hjl : j = l.val
        · subst hjl
          rw [hlt_l1 l.val (by omega), hupd l.val (by omega), if_pos rfl, hel_eq]
        · exact hmid j (by omega) hj2
      · intro j hj1 hj2
        have hcl_ge : (Usize.wrapping_add l 1#usize).val ≤ cl.val := hstop.1
        rw [hge_cl j hj1 hj2, hupd j hj2, if_neg (by omega)]
    · have hbit_ne : I2.bit30 leaf_index.val l.val ≠ 1 := by
        intro heq; apply hb1; apply UScalar.eq_of_val_eq
        change (U64.wrapping_shr leaf_index (UScalar.cast .U32 l) &&& 1#u64).val = 1
        omega
      simp only [hb1, ↓reduceIte, bind_tc_eq, bind_ok] at hloop
      have he := Result.ok_injective hloop
      rcases he with ⟨rfl, rfl, rfl⟩
      refine ⟨I2.stop_here30 _ _ (by omega) (by omega), fun _ _ => rfl, fun j h1 h2 => by omega,
        fun _ _ _ => rfl⟩

private theorem u64_checked_add_one_eq (x nl : U64)
    (hlt : x.val < 1048576) (hnl : lift (U64.wrapping_add x 1#u64) = ok nl) :
    U64.checked_add x 1#u64 = some nl := by
  have hnl_val : nl.val = x.val + 1 := by
    have h1 : nl = U64.wrapping_add x 1#u64 := (Result.ok_injective hnl).symm
    rw [h1, U64.wrapping_add_val_eq]
    have hs : UScalar.size .U64 = 2 ^ 64 := by
      simp [U64.size, U64.numBits, UScalarTy.numBits]
    have h1v : (1#u64).val = 1 := rfl
    rw [hs, h1v]
    exact Nat.mod_eq_of_lt (by omega)
  have hs := U64.checked_add_bv_spec x 1#u64
  cases hca : U64.checked_add x 1#u64 with
  | none =>
    rw [hca] at hs
    dsimp only at hs
    have hmax : U64.max = 2 ^ 64 - 1 := by
      simp [U64.max, U64.size, U64.numBits, UScalarTy.numBits]
    change U64.max < x.val + 1 at hs
    omega
  | some v =>
    rw [hca] at hs
    dsimp only at hs
    congr 1
    apply UScalar.eq_of_val_eq
    have hv : v.val = x.val + 1 := by
      have := hs.2.1
      change v.val = x.val + 1 at this
      exact this
    omega

theorem late_append_transition_props (platform : I1.PlatformWord64)
    (records : pair_forest_copy_builder.CopyRecords)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (op : Array aspis_core.field.M31 8#usize)
    (val : pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (h : late_append records s op = ok (.Ok val)) :
    s.sequence = s.next_pair_index ∧
    s.next_pair_index.val < 1048576 ∧
    U64.checked_add s.next_pair_index 1#u64 = some val.next_pair_index ∧
    ∃ (carry : Usize),
      bounded_append_carry s.next_pair_index = ok carry ∧
      ∀ j, j < 20 → j ≠ carry.val →
        val.next_frontier[j]! =
          if j < carry.val ∨ I2.bit30 s.next_pair_index.val j = 0
          then I3.publicEmptyTable[j]!
          else s.frontier[j]! := by
  unfold late_append at h
  by_cases hseq : (s.sequence != s.next_pair_index) = true
  · simp only [hseq, ↓reduceIte] at h; cases Result.ok_injective h
  have hseq_eq : s.sequence = s.next_pair_index := by
    simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hseq
  simp only [hseq, ↓reduceIte] at h
  obtain ⟨empty, hempty, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with source | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  have hsrc_eq : source = ({ next_leaf_index := s.next_pair_index, root := s.current_root, frontier := s.frontier } : IncrementalMerkleTreeV1) := by
    cases r with
    | Err e =>
      simp only [core.result.Result.map_err,
        P.Insts.CoreOpsFunctionFnOnceTuplePoolV1TreeErrorPoolV1PairTraceErrorV1,
        bind_ok] at hr1
      obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
      cases Result.ok_injective hr1
    | Ok src =>
      simp only [core.result.Result.map_err, bind_ok] at hr1
      have hsrc := Result.ok_injective hr1
      injection hsrc with hsrc'
      rw [← hsrc']
      exact I2.from_parts_with_empty30 _ _ _ _ src hr
  have hfrom_props : s.next_pair_index.val ≤ 1048576 ∧
      ∀ j, j < 20 → I2.bit30 s.next_pair_index.val j = 0 → s.frontier[j]! = empty[j]! := by
    cases r with
    | Err e =>
      simp only [core.result.Result.map_err,
        P.Insts.CoreOpsFunctionFnOnceTuplePoolV1TreeErrorPoolV1PairTraceErrorV1,
        bind_ok] at hr1
      obtain ⟨_, _, hr1⟩ := I1.bind_returns _ _ _ hr1
      cases Result.ok_injective hr1
    | Ok src =>
      unfold IncrementalMerkleTreeV1.from_parts_with_empty_roots at hr
      obtain ⟨r0, hr0, hr⟩ := I1.bind_returns _ _ _ hr
      rcases r0 with vim | e
      swap; · simp at hr
      unfold ValidatedIncrementalMerkleTreeV1.from_parts at hr0
      obtain ⟨rv, hrv, hr0⟩ := I1.bind_returns _ _ _ hr0
      obtain ⟨cfv, hcfv, hr0⟩ := I1.bind_returns _ _ _ hr0
      rcases rv with _ | e
      swap
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfv
        cases Result.ok_injective hcfv
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hr0
      unfold IncrementalMerkleTreeV1.validate_with_empty_roots at hrv
      obtain ⟨cap, hcap, hrv⟩ := I1.bind_returns _ _ _ hrv
      have hcap_val : cap = 1048576#u64 := by
        unfold POOL_V1_LEAF_CAPACITY format.POOL_V1_TREE_DEPTH at hcap
        have h1 : (1#u64 <<< 20#usize : Result U64) = ok 1048576#u64 := by
          simp [HShiftLeft.hShiftLeft, UScalar.shiftLeft, UScalarTy.U64_numBits_eq]; rfl
        exact Result.ok_injective (hcap.symm.trans h1)
      rw [hcap_val] at hrv
      by_cases hgt : s.next_pair_index > 1048576#u64
      · simp only [hgt, ↓reduceIte] at hrv; cases Result.ok_injective hrv
      simp only [hgt, ↓reduceIte] at hrv
      obtain ⟨can, hcan, hrv⟩ := I1.bind_returns _ _ _ hrv
      cases can with
      | false => simp at hrv
      | true =>
        refine ⟨by have : ¬ (1048576 < s.next_pair_index.val) := fun hc => hgt hc; omega, ?_⟩
        intro j hj hbit
        exact validate_frontier_zero_bits platform s.next_pair_index s.frontier empty 20 0#usize
          (by decide) hcan j (Nat.zero_le _) hj hbit
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with ⟨next_tree, receipt⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
  cases Result.ok_injective hcf1
  obtain ⟨ar, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bne, _, h⟩ := I1.bind_returns _ _ _ h
  cases bne with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hval_eq : val = ({ next_pair_index := next_tree.next_leaf_index, next_root := next_tree.root, next_frontier := next_tree.frontier } : pair_terminal.PoolV1PairVerifiedAfterstateV1) := by
      have h1 := Result.ok_injective h
      injection h1 with h2
      exact h2.symm
    have happ_core : append_one_core_v1 s.next_pair_index s.frontier op empty =
        ok (.Ok (next_tree, receipt)) := by
      cases r2 with
      | Err e =>
        simp only [core.result.Result.map_err,
          P.Insts.CoreOpsFunctionFnOnceTuplePoolV1TreeErrorPoolV1PairTraceErrorV1,
          bind_ok] at hr3
        obtain ⟨_, _, hr3⟩ := I1.bind_returns _ _ _ hr3
        cases Result.ok_injective hr3
      | Ok p =>
        simp only [core.result.Result.map_err, bind_ok] at hr3
        have hp_eq : p = (next_tree, receipt) := by
          have := Result.ok_injective hr3
          injection this
        rw [hp_eq] at hr2
        unfold IncrementalMerkleTreeV1.append_one_with_empty_roots at hr2
        obtain ⟨ra, hra, hr2⟩ := I1.bind_returns _ _ _ hr2
        obtain ⟨cfa, hcfa, hr2⟩ := I1.bind_returns _ _ _ hr2
        rcases ra with vim | e
        swap
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfa
          cases Result.ok_injective hcfa
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hr2
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfa
        cases Result.ok_injective hcfa
        obtain ⟨hin, hem⟩ := I2.from_parts_inner30 _ _ _ _ _ hra
        obtain ⟨rb, hrb, hr2⟩ := I1.bind_returns _ _ _ hr2
        unfold ValidatedIncrementalMerkleTreeV1.append_one at hrb
        obtain ⟨rc, hrc, hrb⟩ := I1.bind_returns _ _ _ hrb
        rcases rc with ⟨⟨inner, rc'⟩⟩ | e
        swap
        · simp at hrb; subst hrb; simp [core.result.Result.map] at hr2
        simp at hrb
        subst hrb
        rw [hin, hem, hsrc_eq] at hrc
        unfold core.result.Result.map at hr2
        simp only [IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once,
          ValidatedIncrementalMerkleTreeV1.into_inner, bind_ok] at hr2
        obtain ⟨mapped, hm, hr2⟩ := I1.bind_returns _ _ _ hr2
        have e2 : (inner, rc') = mapped := Result.ok_injective hm
        have fin := Result.ok_injective hr2
        injection fin with hfin
        rw [← hfin, ← e2]
        exact hrc
    unfold append_one_core_v1 at happ_core
    obtain ⟨cap, hcap, happ_core⟩ := I1.bind_returns _ _ _ happ_core
    have hcap_val : cap = 1048576#u64 := by
      unfold POOL_V1_LEAF_CAPACITY format.POOL_V1_TREE_DEPTH at hcap
      have h1 : (1#u64 <<< 20#usize : Result U64) = ok 1048576#u64 := by
        simp [HShiftLeft.hShiftLeft, UScalar.shiftLeft, UScalarTy.U64_numBits_eq]; rfl
      exact Result.ok_injective (hcap.symm.trans h1)
    rw [hcap_val] at happ_core
    by_cases hfull : s.next_pair_index = 1048576#u64
    · simp only [hfull, ↓reduceIte] at happ_core; cases Result.ok_injective happ_core
    have hlt_cap : s.next_pair_index.val < 1048576 := by
      have hne : s.next_pair_index.val ≠ 1048576 := fun hc => hfull (UScalar.eq_of_val_eq hc)
      omega
    simp only [hfull, ↓reduceIte] at happ_core
    obtain ⟨⟨fr_loop, carry_loop, cl⟩, hloop, happ_core⟩ := I1.bind_returns _ _ _ happ_core
    obtain ⟨nl, hnl, happ_core⟩ := I1.bind_returns _ _ _ happ_core
    obtain ⟨hstop_cl, _, hlt_cl, hge_cl⟩ :=
      append_core_loop_frontier_inv platform s.next_pair_index empty 20 0#usize s.frontier op
        fr_loop carry_loop cl (by decide) hloop
    obtain ⟨carry, hcarry_ok, hstop_carry⟩ := I2.bounded_append_carry_ok30 platform s.next_pair_index
    have hcl_eq : cl.val = carry.val := I2.stop_unique30 hstop_cl hstop_carry
    have hnl_eq : U64.checked_add s.next_pair_index 1#u64 = some nl :=
      u64_checked_add_one_eq s.next_pair_index nl hlt_cap hnl
    have hlit := I2.pair_empty_roots_literal29 platform empty hempty
    simp only [I2.POOL_DEPTH_val30] at happ_core
    by_cases hcl20 : cl = 20#usize
    · simp only [hcl20, ↓reduceIte] at happ_core
      obtain ⟨_, _, happ_core⟩ := I1.bind_returns _ _ _ happ_core
      have fin := Result.ok_injective happ_core
      injection fin with hfin
      have hnt := congrArg Prod.fst hfin
      dsimp only at hnt
      have hnt_idx : next_tree.next_leaf_index = nl := by rw [← hnt]
      have hnt_fr : next_tree.frontier = fr_loop := by rw [← hnt]
      refine ⟨hseq_eq, hlt_cap, by rw [hval_eq, hnt_idx]; exact hnl_eq, carry, hcarry_ok, ?_⟩
      intro j hj hjne
      rw [hval_eq, hnt_fr]
      have hjlt : j < carry.val := by rw [← hcl_eq, hcl20]; exact hj
      rw [if_pos (Or.inl hjlt), hlt_cl j (Nat.zero_le _) (by omega), hlit j hj]
    · simp only [hcl20, ↓reduceIte] at happ_core
      obtain ⟨fr1, hfr1, happ_core⟩ := I1.bind_returns _ _ _ happ_core
      obtain ⟨rr, _, happ_core⟩ := I1.bind_returns _ _ _ happ_core
      rcases rr with root1 | err
      swap; · simp at happ_core
      simp only [] at happ_core
      obtain ⟨_, _, happ_core⟩ := I1.bind_returns _ _ _ happ_core
      have fin := Result.ok_injective happ_core
      injection fin with hfin
      have hnt := congrArg Prod.fst hfin
      dsimp only at hnt
      have hnt_idx : next_tree.next_leaf_index = nl := by rw [← hnt]
      have hnt_fr : next_tree.frontier = fr1 := by rw [← hnt]
      refine ⟨hseq_eq, hlt_cap, by rw [hval_eq, hnt_idx]; exact hnl_eq, carry, hcarry_ok, ?_⟩
      intro j hj hjne
      rw [hval_eq, hnt_fr]
      have hupd : fr1[j]! = if j = cl.val then carry_loop else fr_loop[j]! := by
        simpa [Array.getElem!_Nat_eq] using I2.upd_val25 fr_loop fr1 cl carry_loop hfr1 j
      rw [hupd, if_neg (by omega)]
      by_cases hjlt : j < carry.val
      · rw [if_pos (Or.inl hjlt), hlt_cl j (Nat.zero_le _) (by omega), hlit j hj]
      · have hjge : cl.val ≤ j := by omega
        rw [hge_cl j hjge hj]
        by_cases hbit0 : I2.bit30 s.next_pair_index.val j = 0
        · rw [if_pos (Or.inr hbit0), hfrom_props.2 j hj hbit0, hlit j hj]
        · rw [if_neg (by omega)]

theorem range_next_usize_x8 (_platform : I1.PlatformWord64) (k e : Usize) (hke : k.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := k, «end» := e } =
      ok (some k, { start := Usize.wrapping_add k 1#usize, «end» := e }) := by
  have he_lt : e.val < UScalar.size .Usize := PlatformWord.usize_val_lt_uscalar_size e
  have hmax : UScalar.max .Usize = UScalar.size .Usize - 1 := by
    rw [UScalar.max, UScalar.size_def]
  have h1v : (1#usize).val = 1 := rfl
  have hadd : k.val + (1#usize).val ≤ UScalar.max .Usize := by rw [h1v, hmax]; omega
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.iter.range.UScalarStep.forward_checked core.cmp.PartialOrdUsize
    core.cmp.impls.PartialOrdUsize.lt core.clone.CloneUsize
  have hcmp : (decide (k.val < e.val)) = true := decide_eq_true hke
  simp only [bind_ok, hcmp, ↓reduceIte, hadd, ↓reduceDIte]
  congr 1; congr 1; congr 1
  apply UScalar.eq_of_val_eq
  have hw : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
    rw [Usize.wrapping_add_val_eq, h1v]
    exact Nat.mod_eq_of_lt (by omega)
  simp [hw, h1v]

theorem range_next_usize_done_x8 (k : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := k, «end» := k } =
      ok (none, { start := k, «end» := k }) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  have hcmp : (decide (k.val < k.val)) = false := decide_eq_false (Nat.lt_irrefl k.val)
  simp only [bind_ok, hcmp, Bool.false_eq_true, ↓reduceIte]

#print axioms late_append_transition_props

end PTOP.R2L.X8
end
