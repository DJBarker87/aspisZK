import Seeds7

namespace V2.Prover7.Withdrawal
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine3
open aspis_statement.pool_v1 aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_tree_profile
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private theorem returns {A B : Type} {r : Result A} {k : A → Result B} {b : B}
    (h : Std.bind r k = Result.ok b) :
    ∃ a, r = Result.ok a ∧ k a = Result.ok b := by
  cases r with
  | ret a => exact ⟨a,rfl,by rwa [bind_ok] at h⟩
  | vis i k => simp [bind_vis] at h
  | div => simp [bind_div] at h

-- Specialised range step from TraceNoiseFull.
private theorem usize_lt_pow' (n : ℕ) (h : n ≤ 2048) : n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : (2048 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  omega

private theorem range_next_lt' (s e : Usize) (h : s.val < e.val) (he : e.val ≤ 2048) :
    ∃ s1 : Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } =
        Result.ok (some s, { start := s1, «end» := e }) ∧
      s1.val = s.val + 1 := by
  let s1 : Usize := UScalar.ofNatCore (s.val + 1) (usize_lt_pow' (s.val + 1) (by omega))
  refine ⟨s1, ?_, rfl⟩
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = Result.ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, h]
  have hcl : liftFun1 core.clone.impls.CloneUsize.clone s = Result.ok s := by
    simp [liftFun1, core.clone.impls.CloneUsize.clone]
  rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok]
  have hfc : core.iter.range.UScalarStep.forward_checked s 1#usize = Result.ok (some s1) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hltmax : s.val < UScalar.max .Usize := by
      have h1 : (2048 : ℕ) < UScalar.max .Usize := by
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max, UScalarTy.numBits]
      omega
    simp [hltmax, s1]
  rw [hfc, bind_ok]

/-- First auxiliary row after the 57 Poseidon blocks, in the first column. -/
def checkedBit := core.iter.traits.iterator.Iterator.any.default
  (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
  fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
  { start := 0#usize, «end» := 30#usize } (1008#usize,912#usize,0#usize)

private theorem trace_rows : POOL_V1_PAIR_TRACE_ROWS = Result.ok 1024#usize := by
  unfold POOL_V1_PAIR_TRACE_ROWS
  change UScalar.shiftLeft_IScalar 1#usize 10#i32 = _
  have lt : (10#i32).toNat < UScalarTy.Usize.numBits := by
    change 10 < UScalarTy.Usize.numBits
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  rw [UScalar.shiftLeft_IScalar, ite_eq_left (by decide), UScalar.shiftLeft, ite_eq_left lt]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (10 : ℕ)).toNat = 1024
  rw [BitVec.toNat_shiftLeft]
  exact Nat.mod_eq_of_lt (usize_lt_pow' 1024 (by decide))

private theorem at_aux {b}
    (h : pool_v1_pair_forest_relation_free_mask_cell_v1 912#usize 0#usize = Result.ok b) :
    ∃ y, checkedBit = Result.ok y := by
  have pose : forest_poseidon_row 912#usize = Result.ok false := by
    unfold forest_poseidon_row POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 POOL_V1_PAIR_TRACE_BLOCK_ROWS
    rw [bind_lift]
    have e : Usize.wrapping_mul 57#usize 16#usize = 912#usize := by
      apply UScalar.val_eq_imp
      rw [Usize.wrapping_mul_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow' 912 (by decide))
    rw [e]
    simp
  have valueStart : POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = Result.ok 1008#usize := by
    have mul (x y z : Usize) (h : x.val * y.val = z.val) : (x * y : Result Usize) = .ok z := by
      change UScalar.mul x y = _
      unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
      rw [h]
      have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
      simp [hz, Result.ofOption]
      congr 1
    unfold POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
    exact mul _ _ _ rfl
  unfold pool_v1_pair_forest_relation_free_mask_cell_v1 at h
  rw [trace_rows,bind_ok,ite_eq_right (by decide),POOL_V1_PAIR_TRACE_COLUMNS,
    ite_eq_right (by decide),pose,bind_ok] at h
  simp only [Bool.false_eq_true,ite_false] at h
  obtain ⟨x,hx,_⟩ := returns h
  unfold forest_aux_cell_is_used at hx
  rw [valueStart,bind_ok] at hx
  obtain ⟨p,hp,_⟩ := returns hx
  unfold fee_conservation.is_partial_bit_cell at hp
  obtain ⟨y,hy,_⟩ := returns hp
  exact ⟨y,hy⟩

private theorem to_aux (n : ℕ) (s : Usize) (hs : s.val + n = 912)
    (v w : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (h : pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
      ⟨s,1024#usize⟩ v 0#usize = Result.ok w) :
    ∃ y, checkedBit = Result.ok y := by
  induction n generalizing s v
  all_goals
    obtain ⟨t,ht,st⟩ := range_next_lt' s 1024#usize (by change s.val < 1024; omega) (by decide)
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨flow,hf,hk⟩ := returns h
    dsimp only at hf
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body at hf
    rw [ht,bind_ok] at hf
    obtain ⟨b,hb,hnext⟩ := returns hf
  case zero =>
      have eq : s = 912#usize := UScalar.val_eq_imp _ _ hs
      subst s
      exact at_aux hb
  case succ n ih =>
      cases b
      · simp only [Bool.false_eq_true,ite_false,Result.ok.injEq] at hnext
        subst flow
        exact ih t (by omega) v hk
      · simp only [ite_true,bind_lift] at hnext
        obtain ⟨v',_,he⟩ := returns hnext
        rw [Result.ok.injEq] at he
        subst flow
        exact ih t (by omega) v' hk

private theorem first_column {cells}
    (h : pool_v1_pair_forest_relation_free_mask_cells_v1 = Result.ok (.Ok cells)) :
    ∃ y, checkedBit = Result.ok y := by
  unfold pool_v1_pair_forest_relation_free_mask_cells_v1 at h
  obtain ⟨r,_,hr⟩ := returns h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr
  | Ok links =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at hr
    obtain ⟨w,hw,_⟩ := returns hr
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0 at hw
    rw [loop] at hw
    obtain ⟨flow,hf,_⟩ := returns hw
    dsimp only at hf
    unfold pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body at hf
    rw [POOL_V1_PAIR_TRACE_COLUMNS] at hf
    obtain ⟨_,hne,_⟩ := range_next_lt' 0#usize 16#usize (by decide) (by decide)
    rw [hne,bind_ok] at hf
    simp only [trace_rows,bind_ok] at hf
    obtain ⟨v,hv,_⟩ := returns hf
    exact to_aux 912 0#usize rfl _ v hv

/-- Even with the pure SHA-256 instance, mask material success requires an
external Iterator.any call in the relation-free cell enumeration. -/
theorem material_needs_any (mat : StateOnlyMaskMaterial) (pr : PreReservedNonce)
    (run : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref alg
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext digest0 nonce) entropy
      { statement_digest := digest0, mask_nonce := nonce, consumed := false } =
      Result.ok (.Ok mat,pr)) : ∃ y, checkedBit = Result.ok y := by
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref at run
  split_ifs at run
  · simp at run
  · simp at run
  · obtain ⟨r,hr,h⟩ := returns run
    cases r with
    | Ok c => exact first_column hr
    | Err e =>
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once] at h

#print axioms material_needs_any
end
end V2.Prover7.Withdrawal
