import PlatformWord
import R2LS57WriteCols
import R2LCompileCanonicalRest
import R2LCompilePublicShape
import R2LGluePureHelpers8
import Pin3ConPoseidonTotal

/-!
# Stage 5 Forward Execution (`R2LS57Stage5Exec`)

Steps `host_semantic.build_with_material` forward through all of Stage 5:
1. Entry length checks (`noised_c1.c1`, `compiled.semantic_c1.c1` = 16), `Public.transition`
   (`public_transition_of_payment`), `PartialEqShared.ne` (`late_public_statement_ne_self_false`),
   and `core.array.from_fn 26#usize` (`build_with_material_from_fn_total`).
2. `host_semantic.noncanonical_inputs` (`R2LS57Columns.stage5_noncanonical_inputs_false`) and
   `host_semantic.first_columns` (`R2LS57WriteCols.first_columns_eq`).
3. `backendCommitC1Program`: `write_c1_columns_total`, `commitment_lanes_c1_ok`,
   `encode_lanes_total`, `c1_fibre_bytes_of_entry`, `heap_filled_32bytes_ok`,
   `c1_salts_matches_model`, `stage5_c1_tree_all_levels_cps_eq`, and `Commitment.root`.
4. `Public.public_bytes` (`compile_public_bytes_returns` + `source_public_bytes`),
   `stage6_semantic_new_cps_eq`, and `Slice.to_vec` (`bytes0`).

Outputs a concrete Stage 5 continuation identity ready for Stage 6 (`R2LS57Stage6Exec`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.Facts PTOP.R2L.X8

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited WideLane :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_semantic.Column :=
  ⟨host_semantic.Column.Extension (Array.repeat 1024#usize aspis_core.field.QM31.ZERO)⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩
local instance : Inhabited (alloc.vec.Vec aspis_core.field.M31) :=
  ⟨alloc.vec.Vec.new aspis_core.field.M31⟩
local instance : Inhabited (alloc.vec.Vec (Array U8 32#usize)) :=
  ⟨alloc.vec.Vec.new (Array U8 32#usize)⟩
local instance : Inhabited (Array U8 32#usize) :=
  ⟨Array.repeat 32#usize 0#u8⟩

private theorem bind_ok_right_s57 {α : Type} (m : Result α) :
    Aeneas.Std.bind m ok = m :=
  bind_pure m

private theorem getElem!_eq_getElem_any {α : Type} {i : Inhabited α} (l : List α) {r : Nat}
    (hr : r < l.length) :
    @getElem! (List α) Nat α _ _ i l r = l[r]'hr :=
  @getElem!_pos (List α) Nat α _ _ _ i l r hr

/-! ## 1. Reflexivity of `PoolV1PairLatePublicStatementV1` `PartialEq` -/

private theorem partialEq_array_eq_self {T : Type} {N : Usize}
    (inst : core.cmp.PartialEq T T)
    (hne : ∀ x : T, inst.ne x x = ok false) (a : Array T N) :
    core.array.equality.PartialEqArray.eq inst a a = ok true := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [↓reduceIte]
  suffices h : ∀ l : List T,
      List.allM (fun (p : T × T) => do let b ← inst.ne p.1 p.2; ok (!b)) (List.zip l l) = ok true from
    h a.val
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zip_cons_cons, List.allM_cons, hne x, bind_tc_ok, bind_ok, Bool.not_false,
      ↓reduceIte]
    exact ih

private theorem partialEq_array_ne_self {T : Type} {N : Usize}
    (inst : core.cmp.PartialEq T T)
    (hne : ∀ x : T, inst.ne x x = ok false) (a : Array T N) :
    core.array.equality.PartialEqArray.ne inst a a = ok false := by
  unfold core.array.equality.PartialEqArray.ne
  rw [partialEq_array_eq_self inst hne a, bind_tc_ok]
  rfl

private theorem partialEq_u8_ne_self (x : U8) : core.cmp.PartialEqU8.ne x x = ok false := by
  simp [core.cmp.PartialEqU8, core.cmp.PartialEq.ne.trait_default]

private theorem partialEq_m31_ne_self (x : aspis_core.field.M31) :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = ok false := by
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31
  dsimp only
  unfold core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  simp [bind_tc_ok, bind_ok]

theorem late_public_statement_ne_self_false
    (st : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1) :
    core.cmp.impls.PartialEqShared.ne
      aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1.Insts.CoreCmpPartialEqPoolV1PairLatePublicStatementV1
      st st = ok false := by
  have heq_snap :
      aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1.Insts.CoreCmpPartialEqPoolV1PairLiveSnapshotV1.eq
        st.live_snapshot st.live_snapshot = ok true := by
    unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1.Insts.CoreCmpPartialEqPoolV1PairLiveSnapshotV1.eq
    simp only [↓reduceIte]
    rw [partialEq_array_eq_self core.cmp.PartialEqU8 partialEq_u8_ne_self st.live_snapshot.pool,
        bind_ok]
    simp only [↓reduceIte]
    rw [partialEq_array_eq_self core.cmp.PartialEqU8 partialEq_u8_ne_self st.live_snapshot.deployment_domain,
        bind_ok]
    simp only [↓reduceIte]
    rw [partialEq_array_eq_self aspis_core.field.M31.Insts.CoreCmpPartialEqM31 partialEq_m31_ne_self
        st.live_snapshot.current_root, bind_ok]
    simp only [↓reduceIte]
    exact partialEq_array_eq_self
      (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31)
      (fun a => partialEq_array_ne_self aspis_core.field.M31.Insts.CoreCmpPartialEqM31
        partialEq_m31_ne_self a)
      st.live_snapshot.frontier
  have heq_after :
      aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1.Insts.CoreCmpPartialEqPoolV1PairVerifiedAfterstateV1.eq
        st.candidate_afterstate st.candidate_afterstate = ok true := by
    unfold aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1.Insts.CoreCmpPartialEqPoolV1PairVerifiedAfterstateV1.eq
    simp only [↓reduceIte]
    rw [partialEq_array_eq_self aspis_core.field.M31.Insts.CoreCmpPartialEqM31 partialEq_m31_ne_self
        st.candidate_afterstate.next_root, bind_ok]
    simp only [↓reduceIte]
    exact partialEq_array_eq_self
      (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31)
      (fun a => partialEq_array_ne_self aspis_core.field.M31.Insts.CoreCmpPartialEqM31
        partialEq_m31_ne_self a)
      st.candidate_afterstate.next_frontier
  have heq_late :
      aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1.Insts.CoreCmpPartialEqPoolV1PairLatePublicStatementV1.eq
        st st = ok true := by
    unfold aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1.Insts.CoreCmpPartialEqPoolV1PairLatePublicStatementV1.eq
    rw [heq_snap, bind_ok]
    simp only [↓reduceIte]
    exact heq_after
  unfold core.cmp.impls.PartialEqShared.ne
  dsimp only [aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1.Insts.CoreCmpPartialEqPoolV1PairLatePublicStatementV1]
  unfold core.cmp.PartialEq.ne.default
  rw [heq_late, bind_tc_ok]
  rfl

theorem public_transition_of_payment (payment : I3.Payment32) (compiled : I1.Compilation) :
    r0.Public.transition (I3.publicOf32 payment compiled) = ok compiled.public_statement := by
  cases payment <;>
    simp [I3.publicOf32, r0.Public.transition, r0.Public.semantic,
      private_public, withdrawal_public]

/-! ## 2. Totality of `core.array.from_fn 26#usize` for Merged `c1` -/

private theorem vec_clone_m31_eq_self (v : alloc.vec.Vec aspis_core.field.M31) :
    alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone v = ok v := by
  unfold alloc.vec.CloneVec.clone
  have hsp := Slice.clone_spec (s := v.slice) (clone := aspis_core.field.M31.Insts.CoreCloneClone.clone)
    (fun _ _ => rfl)
  obtain ⟨s, hs, hseq⟩ := exists_of_wp_spec hsp
  rw [hs, bind_tc_ok]
  congr 1
  cases v
  dsimp only at hseq
  rw [← hseq]

theorem build_with_material_from_fn_total (_platform : I1.PlatformWord64)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize) :
    ∃ c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize,
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments)
        (noised_c1, mask_only) = ok c1 := by
  have h16v : (16#usize).val = 16 := rfl
  have h10v : (10#usize).val = 10 := rfl
  have h26v : (26#usize).val = 26 := rfl
  have hn_len : noised_c1.c1.val.length = 16 := by simpa [h16v] using noised_c1.c1.property
  have hm_len : mask_only.val.length = 10 := by simpa [h10v] using mask_only.property
  apply Pin3Con.from_fn_total_usize 26#usize
    (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
      oracleDigest realBackendCommitments)
    (noised_c1, mask_only)
  intro i hi
  dsimp only [host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31]
  unfold host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut
  by_cases hlt : i < 16#usize
  · simp only [hlt, ↓reduceIte]
    have hlt' : i.val < noised_c1.c1.val.length := by
      have : i.val < (16#usize).val := hlt
      omega
    have hidx : Array.index_usize noised_c1.c1 i = ok (noised_c1.c1.val[i.val]!) := by
      simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt',
        getElem!_pos noised_c1.c1.val i.val hlt']
    refine ⟨noised_c1.c1.val[i.val]!, ?_⟩
    change (do
      let v ← Array.index_usize noised_c1.c1 i
      let v1 ← alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone v
      ok (v1, (noised_c1, mask_only))) = _
    rw [hidx, bind_tc_ok, vec_clone_m31_eq_self, bind_tc_ok]
  · simp only [hlt, ↓reduceIte]
    have hge : 16 ≤ i.val := by
      have : ¬ (i.val < (16#usize).val) := hlt
      omega
    have hsub : (Usize.wrapping_sub i 16#usize).val = i.val - 16 := by
      simpa [h16v] using PlatformWord.usize_wrapping_sub_val i 16#usize (by rw [h16v]; omega)
    have hlt' : (Usize.wrapping_sub i 16#usize).val < mask_only.val.length := by omega
    have hidx : Array.index_usize mask_only (Usize.wrapping_sub i 16#usize) =
        ok (mask_only.val[(Usize.wrapping_sub i 16#usize).val]!) := by
      simp only [Array.index_usize, Array.getElem?_Usize_eq]
      rw [List.getElem?_eq_getElem hlt', getElem!_pos mask_only.val (Usize.wrapping_sub i 16#usize).val hlt']
    refine ⟨mask_only.val[(Usize.wrapping_sub i 16#usize).val]!, ?_⟩
    change (do
      let i' ← lift (Usize.wrapping_sub i 16#usize)
      let v ← Array.index_usize mask_only i'
      let v1 ← alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone v
      ok (v1, (noised_c1, mask_only))) = _
    simp only [lift, bind_tc_ok]
    rw [hidx, bind_tc_ok, vec_clone_m31_eq_self, bind_tc_ok]

/-! ## 3. `heap.filled`, `FIBRE_COUNT`, `Commitment.root`, and `TryFromU32Usize` Helpers -/

theorem fibre_count_eq (_platform : I1.PlatformWord64) :
    aspis_core.r0.FIBRE_COUNT = ok 262144#usize := by
  unfold aspis_core.r0.FIBRE_COUNT
  exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 18#i32
    (by decide) (by decide) (by decide) 262144#usize (by decide)

theorem heap_filled_32bytes_ok (_platform : I1.PlatformWord64)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements) :
    ∃ initLeaves : alloc.vec.Vec (Array U8 32#usize),
      aspis_core.r0.heap.filled (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
        262144#usize (Array.repeat 32#usize 0#u8) = ok (.Ok initLeaves) ∧
      initLeaves.val.length = 2 ^ 18 := by
  have h262 : (262144#usize).val = 2 ^ 18 := by decide
  have hreq : Stage57AllocationRequirements.tryReserveExact (Array U8 32#usize) alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize := by
    refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, rfl⟩)))⟩
  obtain ⟨out, hout_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq
  have hclone :
      (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8).cloneInst.clone
        (Array.repeat 32#usize 0#u8) = ok (Array.repeat 32#usize 0#u8) := by
    have hsp := core.array.CloneArray.clone_spec core.clone.CloneU8 (Array.repeat 32#usize 0#u8)
      (fun _ _ => rfl)
    obtain ⟨y, hy, hyx⟩ := exists_of_wp_spec hsp
    subst hyx
    exact hy
  have hres_sp := alloc.vec.Vec.resize_spec
    (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8).cloneInst out 262144#usize
    (Array.repeat 32#usize 0#u8) hclone
  obtain ⟨initLeaves, hinit_ok, hinit_eq⟩ := exists_of_wp_spec hres_sp
  refine ⟨initLeaves, ?_, ?_⟩
  · unfold aspis_core.r0.heap.filled
    rw [pair_bind_ok_s57 hout_ok]
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hinit_ok, bind_ok]
  · rw [hinit_eq]
    have hlen_res : ((out.val).resize (262144#usize).val (Array.repeat 32#usize 0#u8)).length =
        (262144#usize).val := by
      scalar_tac
    rw [hlen_res, h262]

theorem commitment_root_of_level18 (_platform : I1.PlatformWord64)
    (comm : host_commitment.Commitment) (root : Array U8 32#usize)
    (hlen : comm.tree.levels.val.length = 19)
    (h18 : (comm.tree.levels.val[18]!).val = [root]) :
    host_commitment.Commitment.root comm = ok root := by
  have h18_cast : (UScalar.cast .Usize multiproof.LEAF_BITS).val = 18 := by
    rw [PlatformWord.cast_u32_to_usize_val]
    unfold multiproof.LEAF_BITS
    decide
  unfold host_commitment.Commitment.root multiproof.BinaryTree.root
  simp only [lift, bind_ok]
  have hlt1 : (UScalar.cast .Usize multiproof.LEAF_BITS).val < comm.tree.levels.val.length := by omega
  have hidx1 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec (Array U8 32#usize)))
      comm.tree.levels (UScalar.cast .Usize multiproof.LEAF_BITS) =
      ok (comm.tree.levels.val[18]!) := by
    unfold alloc.vec.Vec.index
    dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
    unfold core.slice.index.Usize.index
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec comm.tree.levels.slice _ hlt1)
    rw [hx, hval]
    congr 1
    change comm.tree.levels.val[(UScalar.cast .Usize multiproof.LEAF_BITS).val] = comm.tree.levels.val[18]!
    have hp := getElem!_pos comm.tree.levels.val (UScalar.cast .Usize multiproof.LEAF_BITS).val hlt1
    rw [← hp, h18_cast]
  rw [hidx1, bind_ok]
  have h0v : (0#usize).val = 0 := rfl
  have hlt2 : (0#usize).val < (comm.tree.levels.val[18]!).val.length := by rw [h18, h0v]; simp
  unfold alloc.vec.Vec.index
  dsimp only [core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref]
  unfold core.slice.index.Usize.index
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec (comm.tree.levels.val[18]!).slice 0#usize hlt2)
  rw [hx, hval]
  congr 1
  have hp := getElem!_pos (comm.tree.levels.val[18]!).val (0#usize).val hlt2
  have hget : ((comm.tree.levels.val[18]!).val)[(0#usize).val]! = root := by
    rw [h18, h0v]; rfl
  exact hp.symm.trans hget

private theorem try_from_u32_usize_ok (u : Usize) (hu : u.val < 2 ^ 32) :
    ∃ lenU32 : U32,
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from u = ok (.Ok lenU32) ∧
      lenU32.val = u.val := by
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec u
  obtain ⟨r, hr, hspec⟩ := exists_of_wp_spec hsp
  have hle : u.val ≤ U32.max := by scalar_tac
  obtain ⟨lenU32, rfl, hv⟩ := hspec.1 hle
  exact ⟨lenU32, hr, hv⟩

private theorem slice_to_vec_root_val (root : Array U8 32#usize) :
    ∃ v : alloc.vec.Vec U8,
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice root) = ok v ∧
      v.val = root.val := by
  have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (Array.to_slice root)
    (fun _ _ => rfl)
  obtain ⟨v, hv, heq⟩ := exists_of_wp_spec hsp
  refine ⟨v, hv, ?_⟩
  have heq' : v.val = (Array.to_slice root).val := congrArg Slice.val heq.symm
  simpa [Array.to_slice] using heq'

/-! ## 4. Stage 5 Forward Execution Theorem -/

/-- Forward execution of `host_semantic.build_with_material` through all of Stage 5.
Consumes `Stage5EntryRelation`, runs C1 column writing, encoding, salted Merkle tree,
public-bytes serialization, and semantic transcript initialization, and hands off exact
Stage 5→6 values together with the continuation program identity. -/
theorem stage5_exec_forward
    (platform : I1.PlatformWord64)
    (guard2 : PTOP.R2L.C.GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (H : Hash) (a : Nat) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let c1Root := PModel.foldRow x H d1 18 0
    let semStart := H (frameAddress x (.start c1Root))
    let fnOnceInst :=
      host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
        oracleDigest realBackendCommitments
    ∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (comm1 : host_commitment.Commitment)
      (backend1 : prover.Backend Hash)
      (bytes0 : alloc.vec.Vec U8),
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
          oracleDigest realBackendCommitments)
        (noised_c1, mask_only) = ok c1 ∧
      backend1.hash = H ∧
      backend1.domain = domain ∧
      backend1.variant = .S2 ∧
      backend1.c1 = some comm1 ∧
      backend1.c2 = none ∧
      backend1.c2_salts = some c2_salts ∧
      backend1.messages.val.length = 29 ∧
      (∀ i, i < 16 → ∀ r, r < 1024 →
        (backend1.messages.val[i]!).val[r]! = wideExactOfM31 ((noised_c1.c1[i]!).val[r]!)) ∧
      (∀ j, j < 10 → ∀ r, r < 1024 →
        (backend1.messages.val[16 + j]!).val[r]! = wideExactOfM31 ((mask_only[j]!).val[r]!)) ∧
      (∀ r, r < 1024 →
        (backend1.messages.val[28]!).val[r]! = wideExactOfQM31 (d_arr.val[r]!)) ∧
      comm1.lanes.val = c1Lanes ∧
      comm1.words.val.length = 27 ∧
      (∀ w ∈ comm1.words.val,
        match w with
        | host_commitment.Word.Base v => v.val.length = 2 ^ 20
        | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) ∧
      (∀ u, u < 2 ^ 18 →
        fibreModelBytes (alloc.vec.Vec.deref comm1.words) (alloc.vec.Vec.deref comm1.lanes) u =
          ready.payload u) ∧
      comm1.private_salts = some c1_salts ∧
      comm1.tree.levels.val.length = 19 ∧
      (∀ lv, lv < 19 → (comm1.tree.levels.val[lv]!).val.length = 2 ^ (18 - lv)) ∧
      (∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
        (comm1.tree.levels.val[lv]!).val[j]! = sourceState (PModel.foldRow x H d1 lv j)) ∧
      bytes0.val = (sourceState c1Root).val ∧
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H
        (semanticScalarStepProgram bytes0
          { state := sourceState semStart, hash := H, next_row := 0#u8 } 0#u8
          (Array.to_slice (Std.Array.empty Std.U8)) backend1
          (fun val4 bytes1 val3 =>
            semanticScalarStepProgram bytes1 val3 1#u8
              (Array.to_slice (Std.Array.empty Std.U8)) backend1
              (fun val6 bytes2 val5 =>
                resultProgram (fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (val4, val6))
                  fun r6 =>
                match r6 with
                | .Err e => .done (ok (.Err e, backend1))
                | .Ok val7 =>
                  let dm := alloc.vec.Vec.deref_mut val7
                  resultProgram
                    (aspis_prover.state_only_hiding.apply_pool_v1_pair_forest_h1_padding_mask_v1
                      dm.1 (Array.to_slice h1_pad_arr)) fun p7 =>
                  resultProgram
                    (core.result.Result.map_err
                      (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                        oracleDigest fnOnceInst realBackendCommitments) p7.1 ()) fun r8 =>
                  match r8 with
                  | .Err e => .done (ok (.Err e, backend1))
                  | .Ok _ =>
                    let h1_slice := alloc.vec.Vec.deref (dm.2 p7.2)
                    resultProgram
                      (core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice :
                        Result (core.result.Result (Array aspis_core.field.QM31 1024#usize)
                          core.array.TryFromSliceError)) fun r9 =>
                    resultProgram
                      (core.result.Result.map_err
                        (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                          oracleDigest fnOnceInst realBackendCommitments) r9 ())
                      fun (r10 : core.result.Result (Array aspis_core.field.QM31 1024#usize) r1_wire.Error) =>
                    core.result.Result.casesOn r10
                      (fun val9 =>
                      resultProgram
                        (aspis_statement.state_only_semantic.state_only_copy_helper_sum
                          (Array.to_slice val9)) fun o =>
                      resultProgram
                        (match o with
                        | none => ok false
                        | some sum =>
                          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                            aspis_core.field.QM31.ZERO) fun h1_zero =>
                      if h1_zero then
                        backendCommitC2Program backend1 (Array.make 2#usize [val9, g_arr]) fun pc2 =>
                        match pc2.1 with
                        | .Err e => .done (ok (.Err e, pc2.2))
                        | .Ok val10 =>
                          buildHelperScalarsProgram fnOnceInst (I3.publicOf32 payment compiled) c1 d_arr
                            g_arr .S2 pc2.2 val4 val6 (sourceState c1Root) val10 val9 bytes2 val5
                            (fun out => .done (ok out))
                      else .done (ok (.Err r1_wire.Error.Public, backend1)))
                      (fun e => .done (ok (.Err e, backend1))))
              (fun out => .done (ok out)))
          (fun out => .done (ok out)))).2 := by
  intro x d1 c1Root semStart fnOnceInst
  have h16v : (16#usize).val = 16 := rfl
  have h26v : (26#usize).val = 26 := rfl
  have h29v : (29#usize).val = 29 := rfl
  -- 1. Emitted source-to-program lowering
  have hsrc : host_semantic.build_with_material oracleDigest realBackendCommitments
      (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H (buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled noised_c1
        mask_only d_arr g_arr h1_pad_arr (stage5Backend0 H domain messages0 c1_salts c2_salts)
        H .S2 (fun out => .done (ok out)))).2 := by
    have hlink := stage5to7_emitted_source_link platform H
      (payment := payment) (compiled := compiled) (noised_c1 := noised_c1)
      (mask_only := mask_only) (d_arr := d_arr) (g_arr := g_arr) (h1_pad_arr := h1_pad_arr)
      (c1_salts := c1_salts) (c2_salts := c2_salts) (domain := domain) (messages0 := messages0)
      (fun out => .done (ok out))
    simpa [eval, bind_ok_right_s57] using hlink
  -- 2. Entry length checks, transition, PartialEq, and from_fn
  have hlen_noised : (Slice.len (Array.to_slice noised_c1.c1) != 16#usize) = false := by
    have : Slice.len (Array.to_slice noised_c1.c1) = 16#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.to_slice, noised_c1.c1.property]
    simp [this]
  have hlen_comp : (Slice.len (Array.to_slice compiled.semantic_c1.c1) != 16#usize) = false := by
    have : Slice.len (Array.to_slice compiled.semantic_c1.c1) = 16#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.to_slice, compiled.semantic_c1.c1.property]
    simp [this]
  have htrans := public_transition_of_payment payment compiled
  have hne := late_public_statement_ne_self_false compiled.public_statement
  obtain ⟨c1, hc1_from⟩ := build_with_material_from_fn_total platform noised_c1 mask_only
  -- 3. noncanonical_inputs & first_columns
  have hnoncanon := stage5_noncanonical_inputs_false platform hEntry c1 hc1_from
  obtain ⟨hc1_len, hc1_canon⟩ := c1_merged_shape_and_canon hEntry c1 hc1_from
  have hc1_len' : ∀ i, i < 26 → (c1.val[i]!).val.length = 1024 := fun i hi => by
    simpa [Array.getElem!_Nat_eq] using hc1_len i hi
  obtain ⟨first, hfirst_ok, hfirst_base, hfirst_ext⟩ := first_columns_eq platform c1 d_arr hc1_len'
  -- 4. write_c1_columns
  let dm0 := alloc.vec.Vec.deref_mut messages0
  have hdm0_len : dm0.1.val.length = 29 := by
    simp only [dm0, alloc.vec.Vec.deref_mut]
    exact hEntry.messages0_len
  obtain ⟨s1, hs1_ok, hs1_len, hs1_base, hs1_26, hs1_27, hs1_28⟩ :=
    write_c1_columns_total platform dm0.1 hdm0_len first d_arr
      (fun i hi => by
        obtain ⟨a, ha_eq, ha_val⟩ := hfirst_base i hi
        refine ⟨a, ha_eq, fun r hr => ?_⟩
        have ha_len : a.val.length = 1024 := by
          have h1024 : (1024#usize).val = 1024 := rfl
          simpa [h1024] using a.property
        have hlt_a : r < a.val.length := by omega
        rw [getElem!_eq_getElem_any a.val hlt_a]
        have hc := hc1_canon i hi r hr
        have hlt_c : r < (c1.val[i]!).val.length := by rw [hc1_len' i hi]; exact hr
        have hpos2 := getElem!_pos (c1.val[i]!).val r hlt_c
        have ha_el : a.val[r]'hlt_a = (c1.val[i]!).val[r]'hlt_c := by
          simp [ha_val]
        rw [ha_el, ← hpos2]
        simpa [Array.getElem!_Nat_eq, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P] using hc)
      hfirst_ext
      (fun r hr => by
        have hd_len : d_arr.val.length = 1024 := by
          have h1024 : (1024#usize).val = 1024 := rfl
          simpa [h1024] using d_arr.property
        have hlt_d : r < d_arr.val.length := by omega
        rw [getElem!_eq_getElem_any d_arr.val hlt_d]
        have hc := hEntry.d_canon r hr
        rw [getElem!_eq_getElem_any d_arr.val hlt_d] at hc
        exact hc)
  let v1 := dm0.2 s1
  have hv1_val : v1.val = s1.val := rfl
  have hv1_len : (alloc.vec.Vec.deref v1).val.length = 29 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hv1_val, hs1_len]
  have hlanes_ne : (Slice.len (alloc.vec.Vec.deref v1) != aspis_core.r0.opening.LANES) = false := by
    have : Slice.len (alloc.vec.Vec.deref v1) = aspis_core.r0.opening.LANES := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, aspis_core.r0.opening.LANES, hv1_len, h29v]
    simp [this]
  -- 5. PrivateSalts.len, FIBRE_COUNT, commitment_lanes .C1, try_reserve_exact, encode_lanes
  have hsalts_len : host_commitment.PrivateSalts.len c1_salts = ok 262144#usize := by
    unfold host_commitment.PrivateSalts.len
    congr 1
    apply UScalar.eq_of_val_eq
    change c1_salts.val.length = (262144#usize).val
    have h262 : (262144#usize).val = 2 ^ 18 := by decide
    rw [hEntry.c1_salts_len, h262]
  have hfibre := fibre_count_eq platform
  obtain ⟨lanes1, hlanes1_ok, hlanes1_val⟩ := commitment_lanes_c1_ok guard2 hAlloc
  have hlanes1_len_u : alloc.vec.Vec.len lanes1 = 27#usize := by
    apply UScalar.eq_of_val_eq
    change lanes1.val.length = (27#usize).val
    have h27 : (27#usize).val = 27 := rfl
    rw [hlanes1_val, h27]; rfl
  have hreq_w : Stage57AllocationRequirements.tryReserveExact host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes1) := by
    rw [hlanes1_len_u]
    exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inr rfl⟩)⟩
  obtain ⟨w0, hw0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_w
  have hw0_eq : w0 = alloc.vec.Vec.new host_commitment.Word := by
    have hval := guard2.tryReserveContents host_commitment.Word alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) w0 (alloc.vec.Vec.len lanes1) (.Ok ()) hw0_ok
    cases w0
    congr 1
    apply Slice.ext
    exact hval
  subst hw0_eq
  have hreq_s : Stage57AllocationRequirements.tryReserveExact WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) (alloc.vec.Vec.len lanes1) := by
    rw [hlanes1_len_u]
    exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inr rfl⟩))⟩
  obtain ⟨saved0, hsaved0_ok⟩ := hAlloc.tryReserveExact _ _ _ _ hreq_s
  have hsaved0_eq : saved0 = alloc.vec.Vec.new WideLane := by
    have hval := guard2.tryReserveContents WideLane alloc.alloc.Global
      (alloc.vec.Vec.new WideLane) saved0 (alloc.vec.Vec.len lanes1) (.Ok ()) hsaved0_ok
    cases saved0
    congr 1
    apply Slice.ext
    exact hval
  subst hsaved0_eq
  have hlanes1_dlen : (alloc.vec.Vec.deref lanes1).val.length = 27 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]; rfl
  have hlanes1_lt : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
      (alloc.vec.Vec.deref lanes1).val[j]!.val < 29 := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    rw [hv] at hj ⊢
    simp only [c1Lanes, List.length_cons, List.length_nil] at hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
    | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 =>
      rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
    | n + 27 => omega
  have hclean1 : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
      let l := ((alloc.vec.Vec.deref lanes1).val[j]!).val
      let arr := (alloc.vec.Vec.deref v1).val[l]!
      (l < 26 → ∀ r, r < 1024 → BaseWideClean arr.val[r]!) ∧
      (26 ≤ l → ∀ r, r < 1024 → ExtWideClean arr.val[r]!) := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    have hdv1 : (alloc.vec.Vec.deref v1).val = s1.val := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hv1_val]
    dsimp only
    rw [hv, hdv1]
    constructor
    · intro hl26 r hr
      have hlt26 : (c1Lanes[j]!).val < 26 := hl26
      obtain ⟨a, ha_eq, _⟩ := hfirst_base (c1Lanes[j]!).val hlt26
      rw [hs1_base (c1Lanes[j]!).val hlt26 a ha_eq, wideLaneOfM31_getElem! a hr]
      simp [BaseWideClean, wideExactOfM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    · intro hge26 r hr
      have hl28 : (c1Lanes[j]!).val = 28 := by
        rw [hlanes1_dlen] at hj
        match j with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
        | 19 | 20 | 21 | 22 | 23 | 24 | 25 =>
          exfalso; rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits] at hge26
        | 26 => rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
        | n + 27 => omega
      rw [hl28, hs1_28, wideLaneOfQM31_getElem! d_arr hr]
      simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  obtain ⟨words1, saved1, henc1_ok, hwords1_len, _, hwords1_shape⟩ :=
    encode_lanes_total guard2 hAlloc domain hEntry.domain_ok hdom_xy
      (alloc.vec.Vec.deref v1) hv1_len (alloc.vec.Vec.deref lanes1) (by omega) hlanes1_lt hclean1
      (alloc.vec.Vec.new host_commitment.Word) rfl (alloc.vec.Vec.new WideLane) rfl
  -- 6. C1 fibre payload & salts & all-19-levels Merkle tree
  have hpay1 : ∀ u, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref words1) (alloc.vec.Vec.deref lanes1) u = ready.payload u :=
    c1_fibre_bytes_of_entry hEntry hc1_from hfirst_ok hs1_ok hlanes1_ok henc1_ok
  have hsalts1 := c1_salts_matches_model a hEntry
  obtain ⟨initLeaves, hfilled_ok, hinit_len⟩ := heap_filled_32bytes_ok platform hAlloc
  have hwords1_dlen : 27 ≤ (alloc.vec.Vec.deref words1).val.length := by
    have h1 := hwords1_len
    simp only [alloc.vec.Vec.deref, Slice.from_val] at h1 ⊢
    rw [h1, hlanes1_val]
    decide
  have hbase_lane : ∀ j, j < 26 → (alloc.vec.Vec.deref lanes1).val[j]!.val < 26 := by
    intro j hj
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    rw [hv]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
    | 19 | 20 | 21 | 22 | 23 | 24 | 25 =>
      rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
    | n + 26 => omega
  have hsec_lane : 26 ≤ (alloc.vec.Vec.deref lanes1).val[26]!.val := by
    have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
    rw [hv]; rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
  have hbase_word : ∀ j, j < 26 → ∃ v : alloc.vec.Vec aspis_core.field.M31,
      (alloc.vec.Vec.deref words1).val[j]! = .Base v ∧ 2 ^ 20 ≤ v.val.length := by
    intro j hj
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape j (by rw [hlanes1_dlen]; omega)).1 (hbase_lane j hj)
    exact ⟨v, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hv_eq, by omega⟩
  have hsec_word : ∃ v : alloc.vec.Vec aspis_core.field.QM31,
      (alloc.vec.Vec.deref words1).val[26]! = .Secure v ∧ 2 ^ 20 ≤ v.val.length := by
    obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape 26 (by rw [hlanes1_dlen]; omega)).2 hsec_lane
    exact ⟨v, by simpa [alloc.vec.Vec.deref, Slice.from_val] using hv_eq, by omega⟩
  obtain ⟨tree1, htree1_len, htree1_llen, htree1_node, htree1_18, htree1_cps⟩ :=
    stage5_c1_tree_all_levels_cps_eq platform H x
      (alloc.vec.Vec.deref lanes1) (alloc.vec.Vec.deref words1)
      hlanes1_dlen hwords1_dlen hbase_lane hsec_lane hbase_word hsec_word
      c1_salts d1 (fun u hu => hpay1 u hu) hsalts1 initLeaves hinit_len
  let comm1 : host_commitment.Commitment := {
    time := .C1, lanes := lanes1, messages := saved1, words := words1,
    tree := tree1, private_salts := some c1_salts
  }
  have hroot1 : host_commitment.Commitment.root comm1 = ok (sourceState c1Root) :=
    commitment_root_of_level18 platform comm1 (sourceState c1Root) htree1_len htree1_18
  let backend1 : prover.Backend Hash := {
    hash := H, domain := domain, variant := .S2, messages := v1,
    c1 := some comm1, c2 := none, c1_salts := none, c2_salts := some c2_salts
  }
  -- 7. Public bytes, semanticTranscriptNewProgram, Slice.to_vec
  obtain ⟨pubVec, hpub_ok⟩ := Compile.compile_public_bytes_returns platform payment compiled hcomp
  have hpub_bytes : (alloc.vec.Vec.deref pubVec).val.map sourceByte = x.pubBytes := by
    have hsb := Compile.source_public_bytes (I3.publicOf32 payment compiled) pubVec hpub_ok
    have hmb : Compile.modelByte = sourceByte := funext fun b => by
      apply Fin.ext
      simp [Compile.modelByte, sourceByte]
    rw [hmb] at hsb
    simpa [x, alloc.vec.Vec.deref, Slice.from_val] using hsb.symm
  have hpub_len_lt : (Slice.len (alloc.vec.Vec.deref pubVec)).val < 2 ^ 32 := by
    have hlen : (alloc.vec.Vec.deref pubVec).val.length = x.pubBytes.length := by
      have := congrArg List.length hpub_bytes
      simpa using this
    have hxlen : x.pubBytes.length ≤ 131072 := by
      have hprop := x.2
      change 79 + x.pubBytes.length ≤ 131072 at hprop
      omega
    change (alloc.vec.Vec.deref pubVec).val.length < 2 ^ 32
    omega
  obtain ⟨lenU32, htry_u32, hlen_u32⟩ := try_from_u32_usize_ok
    (Slice.len (alloc.vec.Vec.deref pubVec)) hpub_len_lt
  have hlen_u32_x : lenU32.val = x.pubBytes.length := by
    rw [hlen_u32]
    have := congrArg List.length hpub_bytes
    simpa [Slice.len] using this
  obtain ⟨bytes0, hbytes0_ok, hbytes0_val⟩ := slice_to_vec_root_val (sourceState c1Root)
  -- 8. Message lane facts on backend1.messages (= v1, with v1.val = s1.val)
  have h015 := I3.c1_from_fn_lanes23 oracleDigest realBackendCommitments noised_c1 mask_only c1 hc1_from
  have h1625 := c1_from_fn_mask_only oracleDigest realBackendCommitments noised_c1 mask_only c1 hc1_from
  have hcomm1_words_ok : ∀ w ∈ comm1.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20 := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hj27 : j < 27 := by
      have hl : comm1.words.val.length = 27 := by rw [hwords1_len, hlanes1_dlen]
      omega
    have hpos : words1.val[j]! = comm1.words.val[j]'hj := by
      simp [comm1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    by_cases h26 : j < 26
    · obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape j (by rw [hlanes1_dlen]; omega)).1 (hbase_lane j h26)
      rw [← hpos, hv_eq]; exact hv_len
    · have hj26 : j = 26 := by omega
      subst hj26
      obtain ⟨v, hv_eq, hv_len⟩ := (hwords1_shape 26 (by rw [hlanes1_dlen]; omega)).2 hsec_lane
      rw [← hpos, hv_eq]; exact hv_len
  refine ⟨c1, comm1, backend1, bytes0, hc1_from, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, hcomm1_words_ok, hpay1, rfl, htree1_len, htree1_llen, htree1_node, hbytes0_val, ?_⟩
  · simpa [backend1, hv1_val] using hs1_len
  · intro i hi r hr
    obtain ⟨a_i, ha_eq, ha_val⟩ := hfirst_base i (by omega)
    have hlane_i : backend1.messages.val[i]! = wideLaneOfM31 a_i := by
      simpa [backend1, hv1_val] using hs1_base i (by omega) a_i ha_eq
    rw [hlane_i, wideLaneOfM31_getElem! a_i hr]
    congr 1
    have ha_len : a_i.val.length = 1024 := by
      have h1024 : (1024#usize).val = 1024 := rfl
      simpa [h1024] using a_i.property
    have hci : (c1.val[i]!).val = (noised_c1.c1[i]!).val := by
      simpa [Array.getElem!_Nat_eq] using h015 i hi
    have hlt_a : r < a_i.val.length := by omega
    have hlt_n : r < (noised_c1.c1[i]!).val.length := by rw [hEntry.noised_c1_len i hi]; exact hr
    rw [getElem!_eq_getElem_any a_i.val hlt_a, getElem!_eq_getElem_any (noised_c1.c1[i]!).val hlt_n]
    have hval_eq : a_i.val = (noised_c1.c1[i]!).val := ha_val.trans hci
    generalize a_i.val = l1 at hlt_a hval_eq ⊢
    subst hval_eq
    rfl
  · intro j hj r hr
    obtain ⟨a_j, ha_eq, ha_val⟩ := hfirst_base (16 + j) (by omega)
    have hlane_j : backend1.messages.val[16 + j]! = wideLaneOfM31 a_j := by
      simpa [backend1, hv1_val] using hs1_base (16 + j) (by omega) a_j ha_eq
    rw [hlane_j, wideLaneOfM31_getElem! a_j hr]
    congr 1
    have ha_len : a_j.val.length = 1024 := by
      have h1024 : (1024#usize).val = 1024 := rfl
      simpa [h1024] using a_j.property
    have hcj : (c1.val[16 + j]!).val = (mask_only[j]!).val := by
      simpa [Array.getElem!_Nat_eq] using h1625 j hj
    have hlt_a : r < a_j.val.length := by omega
    have hlt_m : r < (mask_only[j]!).val.length := by rw [hEntry.mask_only_len j hj]; exact hr
    rw [getElem!_eq_getElem_any a_j.val hlt_a, getElem!_eq_getElem_any (mask_only[j]!).val hlt_m]
    have hval_eq : a_j.val = (mask_only[j]!).val := ha_val.trans hcj
    generalize a_j.val = l1 at hlt_a hval_eq ⊢
    subst hval_eq
    rfl
  · intro r hr
    have hlane_28 : backend1.messages.val[28]! = wideLaneOfQM31 d_arr := by
      simpa [backend1, hv1_val] using hs1_28
    rw [hlane_28, wideLaneOfQM31_getElem! d_arr hr]
    congr 1
    have hd_len : d_arr.val.length = 1024 := by
      have h1024 : (1024#usize).val = 1024 := rfl
      simpa [h1024] using d_arr.property
    have hlt_d : r < d_arr.val.length := by omega
    rw [getElem!_eq_getElem_any d_arr.val hlt_d, getElem!_eq_getElem_any d_arr.val hlt_d]
  · exact hlanes1_val
  · rw [hwords1_len, hlanes1_dlen]
  · -- 9. Step through buildWithMaterialProgram → buildWithHelperModeProgram → Stage 6
    rw [hsrc]
    unfold buildWithMaterialProgram
    simp only [hlen_noised, hlen_comp, Bool.false_eq_true, ↓reduceIte,
      htrans, hne, hc1_from, result_program_ok]
    unfold buildWithHelperModeProgram
    simp only [hnoncanon, Bool.false_eq_true, ↓reduceIte, hfirst_ok, result_program_ok]
    unfold backendCommitC1Program
    dsimp only [dm0] at hs1_ok
    simp only [stage5Backend0, hs1_ok, result_program_ok, core.option.Option.take, some_or_some_eq]
    unfold commitmentNewSaltedProgram
    dsimp only [v1, dm0] at hlanes_ne henc1_ok
    simp only [hlanes_ne, Bool.false_eq_true, ↓reduceIte, hsalts_len, hfibre,
      hlanes1_ok, hw0_ok, hsaved0_ok, henc1_ok, hfilled_ok,
      core.result.Result.map_err, result_program_ok]
    have htag_c1 : aspis_core.r0.merkle.C1_TAG = 113#u8 := by
      unfold aspis_core.r0.merkle.C1_TAG; rfl
    rw [htag_c1]
    rw [(htree1_cps _).2]
    simp only [some_or_some_eq, core.result.Result.map_err, result_program_ok]
    rw [hroot1]
    simp only [result_program_ok, hpub_ok, core.result.Result.map_err]
    rw [(stage6_semantic_new_cps_eq H x (alloc.vec.Vec.deref pubVec) c1Root lenU32
      htry_u32 hpub_bytes hlen_u32_x _).2]
    simp only [hbytes0_ok, result_program_ok]
    rfl

#print axioms late_public_statement_ne_self_false
#print axioms build_with_material_from_fn_total
#print axioms heap_filled_32bytes_ok
#print axioms stage5_exec_forward

end PTOP.R2L.S57
end
