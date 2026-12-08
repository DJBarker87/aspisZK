import R2LX8LateAppend
import R2LCompileCanonicalSource
import R2LCompileCanonicalBridge

/-!
# Deliverable (e): `ValidSemanticPublic` for every compiled payment

Proves that for every `(payment, compiled)` satisfying `I3.CompileReturn32 payment compiled`,
the semantic public view satisfies `Pin3Con.ValidSemanticPublic` (and therefore
`Pin3Con.ValidPublic (I3.publicOf32 payment compiled)`).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_semantic_terminal pair_forest_trace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- `Option<u64>` equality row (same family as `I1.StdOptionEqU32`). -/
def StdOptionEqU64 : Prop :=
  ∀ a b : Option U64,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      ok (decide (a = b))

/-- `validate_transition_loop` succeeds when `a1[j]!` matches the expected slot for all `j ≠ carry`. -/
private theorem validate_transition_loop_ok (platform : I1.PlatformWord64)
    (hmap : Pin3Con.StdArrayMapTotal)
    (a a1 : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (index : U64) (carry : Usize)
    (hspec : ∀ j, j < 20 → j ≠ carry.val →
      a1[j]! = if j < carry.val ∨ I2.bit30 index.val j = 0 then I3.publicEmptyTable[j]! else a[j]!) :
    ∀ (k : Nat) (l : Usize), l.val + k = 20 →
      validate_transition_loop { start := l, «end» := 20#usize } a a1 index carry = ok (.Ok ()) := by
  intro k
  induction k with
  | zero =>
    intro l hl
    unfold validate_transition_loop
    rw [loop.eq_def]
    have heq : l = 20#usize := UScalar.eq_of_val_eq (by change l.val = 20; omega)
    subst heq
    have hbody : validate_transition_loop.body a a1 index carry { start := 20#usize, «end» := 20#usize } =
        ok (ControlFlow.done (.Ok ())) := by
      unfold validate_transition_loop.body
      simp [range_next_usize_done_x8]
    rw [hbody]
    simp [bind_tc_eq, bind_ok]
  | succ k ih =>
    intro l hl
    unfold validate_transition_loop
    rw [loop.eq_def]
    have hlt : l.val < 20 := by omega
    have hlt_u : l < 20#usize := by change l.val < 20; exact hlt
    let l1 : Usize := Usize.wrapping_add l 1#usize
    have hl1v : l1.val = l.val + 1 := I2.usize_succ30 platform l (by omega)
    have hnext := range_next_usize_x8 platform l 20#usize (by change l.val < 20; exact hlt)
    let r1 : core.ops.range.Range Usize := { start := l1, «end» := 20#usize }
    by_cases heqc : l = carry
    · have hclt : carry < 20#usize := by rw [← heqc]; exact hlt_u
      have hbody : validate_transition_loop.body a a1 index carry { start := l, «end» := 20#usize } =
          ok (ControlFlow.cont r1) := by
        unfold validate_transition_loop.body
        rw [hnext, bind_ok]
        change (if l = carry then if carry < 20#usize then ok (ControlFlow.cont r1) else _ else _) = _
        rw [if_pos heqc, if_pos hclt]
      rw [hbody]
      simp only [bind_tc_eq, bind_ok]
      exact ih l1 (by omega)
    · have hlne : l.val ≠ carry.val := fun hc => heqc (UScalar.eq_of_val_eq hc)
      have ha1_idx : Array.index_usize a1 l = ok a1[l.val]! := by
        have hlen : l.val < a1.val.length := by
          have hp := a1.property; change a1.val.length = 20 at hp; omega
        simp [Array.index_usize, List.getElem?_eq_getElem hlen, List.getElem!_eq_getElem?_getD]
      have ha_idx : Array.index_usize a l = ok a[l.val]! := by
        have hlen : l.val < a.val.length := by
          have hp := a.property; change a.val.length = 20 at hp; omega
        simp [Array.index_usize, List.getElem?_eq_getElem hlen, List.getElem!_eq_getElem?_getD]
      have hspec_l := hspec l.val hlt hlne
      have hbody : validate_transition_loop.body a a1 index carry { start := l, «end» := 20#usize } =
          ok (ControlFlow.cont r1) := by
        unfold validate_transition_loop.body
        rw [hnext, bind_ok]
        change (if l = carry then _ else _) = _
        rw [if_neg heqc]
        have hstep : ∀ (expected : Array aspis_core.field.M31 8#usize),
            a1[l.val]! = expected →
            (do
              let a2 ← Array.index_usize a1 l
              let b ← core.array.equality.PartialEqArray.ne
                aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a2 expected
              if b then
                ok (ControlFlow.done (@core.result.Result.Err Unit
                  PoolV1PairForestSemanticTerminalErrorV1
                  PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition))
              else ok (ControlFlow.cont r1)) =
            (ok (ControlFlow.cont r1) : Result (ControlFlow (core.ops.range.Range Usize)
              (core.result.Result Unit PoolV1PairForestSemanticTerminalErrorV1))) := by
          intro exp hexp
          rw [ha1_idx, bind_ok, hexp, partialEqArray_m31_ne_false_of_eq]
          simp [bind_tc_eq, bind_ok]
        by_cases hltc : l < carry
        · have hltcv : l.val < carry.val := hltc
          simp only [hltc, ↓reduceIte, empty_root_eq_table hmap l hlt, bind_tc_eq, bind_ok]
          exact hstep I3.publicEmptyTable[l.val]! (by rw [hspec_l, if_pos (Or.inl hltcv)])
        · have hgecv : ¬ (l.val < carry.val) := hltc
          simp only [hltc, ↓reduceIte, lift, bind_tc_eq, bind_ok]
          have hcast : (UScalar.cast .U32 l).val = l.val := I2.usize_cast_u32_30 platform l (by omega)
          have hbitl : (U64.wrapping_shr index (UScalar.cast .U32 l) &&& 1#u64).val =
              I2.bit30 index.val l.val := by
            rw [I2.u64_bit_val30 index (UScalar.cast .U32 l) (by omega), hcast]
          by_cases hbit0 : (U64.wrapping_shr index (UScalar.cast .U32 l) &&& 1#u64) = 0#u64
          · have hb0 : I2.bit30 index.val l.val = 0 := by rw [← hbitl, hbit0]; rfl
            simp only [hbit0, ↓reduceIte, empty_root_eq_table hmap l hlt, bind_tc_eq, bind_ok]
            exact hstep I3.publicEmptyTable[l.val]! (by rw [hspec_l, if_pos (Or.inr hb0)])
          · have hbn0 : I2.bit30 index.val l.val ≠ 0 := by
              intro hz; apply hbit0; apply UScalar.eq_of_val_eq
              change (U64.wrapping_shr index (UScalar.cast .U32 l) &&& 1#u64).val = 0
              omega
            simp only [hbit0, ↓reduceIte, ha_idx, bind_tc_eq, bind_ok]
            exact hstep a[l.val]! (by rw [hspec_l, if_neg (by omega)])
      rw [hbody]
      simp only [bind_tc_eq, bind_ok]
      exact ih l1 (by omega)

/-- `validate_transition sp = ok (.Ok ())` from snapshot matches + `late_append` success. -/
theorem validate_transition_of_late_append (platform : I1.PlatformWord64)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hopt64 : StdOptionEqU64)
    (sp : SemanticPublic)
    (records : pair_forest_copy_builder.CopyRecords)
    (op : Array aspis_core.field.M31 8#usize)
    (hpool : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      sp.transition.live_snapshot.pool sp.pool = ok false)
    (hdom : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      sp.transition.live_snapshot.deployment_domain sp.deployment_domain = ok false)
    (hlate : late_append records sp.transition.live_snapshot op =
      ok (.Ok sp.transition.candidate_afterstate)) :
    validate_transition sp = ok (.Ok ()) := by
  obtain ⟨hseq, hlt_cap, hchk, carry, hcarry, hspec⟩ :=
    late_append_transition_props platform records sp.transition.live_snapshot op
      sp.transition.candidate_afterstate hlate
  unfold validate_transition
  simp only [hpool, hdom, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok]
  have hseq_f : (sp.transition.live_snapshot.sequence != sp.transition.live_snapshot.next_pair_index) =
      false := by simp [hseq]
  simp only [hseq_f, Bool.false_eq_true, ↓reduceIte]
  have hcap_eq : pair_tree_profile.POOL_V1_PAIR_CAPACITY = ok 1048576#u64 := by
    unfold pair_tree_profile.POOL_V1_PAIR_CAPACITY pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    simp [HShiftLeft.hShiftLeft, UScalar.shiftLeft, UScalarTy.U64_numBits_eq]; rfl
  rw [hcap_eq, bind_ok]
  have hnotge : ¬ (sp.transition.live_snapshot.next_pair_index ≥ 1048576#u64) := by
    intro hc; change 1048576 ≤ sp.transition.live_snapshot.next_pair_index.val at hc; omega
  simp only [hnotge, ↓reduceIte, lift, bind_ok, hchk]
  have hopt_ne : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (some sp.transition.candidate_afterstate.next_pair_index)
      (some sp.transition.candidate_afterstate.next_pair_index) = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption]
    rw [hopt64]
    simp
  simp only [hopt_ne, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok, hcarry]
  exact validate_transition_loop_ok platform hmap
    sp.transition.live_snapshot.frontier sp.transition.candidate_afterstate.next_frontier
    sp.transition.live_snapshot.next_pair_index carry hspec 20 0#usize (by decide)

/-- `validate_fee` returning `Ok ()` implies `fee_amount < 2^30 = 1073741824`. -/
theorem fee_lt_of_validate_fee (fee : U32) (payout : Array U8 32#usize)
    (h : payment_relation.validate_fee fee payout = ok (.Ok ())) :
    fee.val < 1073741824 := by
  unfold payment_relation.validate_fee at h
  simp only [I1.value_limit_eq, bind_tc_eq, bind_ok] at h
  by_cases hge : fee ≥ 1073741824#u32
  · simp only [hge, ↓reduceIte] at h
    cases Result.ok_injective h
  · have hlt : ¬ (1073741824 ≤ fee.val) := fun hc =>
      hge (show (1073741824#u32 : U32).val ≤ fee.val from hc)
    omega

private theorem invalid_withdrawal_amount_of_validate (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : payment_relation.validate_pool_v1_withdrawal_public_v1 p = ok (.Ok ())) :
    invalid_withdrawal_amount (some p.amount) = ok false := by
  unfold payment_relation.validate_pool_v1_withdrawal_public_v1 at h
  obtain ⟨cp, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, _, h⟩ := I1.bind_returns _ _ _ h
  rcases cf with _ | residual
  · obtain ⟨rf, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cff, _, h⟩ := I1.bind_returns _ _ _ h
    rcases cff with _ | residual
    · simp only [I1.value_limit_eq, bind_tc_eq, bind_ok] at h
      by_cases h0 : p.amount = 0#u32
      · simp only [h0, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [h0, ↓reduceIte] at h
        by_cases hge : p.amount ≥ 1073741824#u32
        · simp only [hge, ↓reduceIte] at h; cases Result.ok_injective h
        · unfold invalid_withdrawal_amount
          have hshl : U32.wrapping_shl 1#u32 30#u32 = 1073741824#u32 := by decide
          simp only [h0, hshl, hge, ↓reduceIte, lift, bind_tc_eq, bind_ok, decide_false]
    · rcases residual with x | e; · cases x
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h
  · rcases residual with x | e; · cases x
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h

private theorem transfer_snapshot_matches
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.pool p.pool = ok false ∧
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.deployment_domain p.deployment_domain = ok false := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf0, _, h⟩ := I1.bind_returns _ _ _ h
  rcases cf0 with _ | res
  · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases cf1 with _ | res
    · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf2, _, h⟩ := I1.bind_returns _ _ _ h
      rcases cf2 with _ | res
      · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨cf3, _, h⟩ := I1.bind_returns _ _ _ h
        rcases cf3 with _ | res
        · obtain ⟨b0, hb0, h⟩ := I1.bind_returns _ _ _ h
          cases b0
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
            cases b1
            · exact ⟨hb0, hb1⟩
            · simp only [↓reduceIte] at h; cases Result.ok_injective h
          · simp only [↓reduceIte] at h; cases Result.ok_injective h
        · rcases res with x | e; · cases x
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h
      · rcases res with x | e; · cases x
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h
    · rcases res with x | e; · cases x
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h
  · rcases res with x | e; · cases x
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h

private theorem withdrawal_valid_and_snapshot_matches
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : payment_relation.PoolV1PaymentRelationContextV1)
    (s : pair_tree_profile.PoolV1PairLiveSnapshotV1) (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    invalid_withdrawal_amount (some p.amount) = ok false ∧
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.pool p.pool = ok false ∧
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.deployment_domain p.deployment_domain = ok false := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf0, _, h⟩ := I1.bind_returns _ _ _ h
  rcases cf0 with _ | res
  · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, _, h⟩ := I1.bind_returns _ _ _ h
    rcases cf1 with _ | res
    · obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf2, hcf2, h⟩ := I1.bind_returns _ _ _ h
      rcases cf2 with _ | res
      · have hval : invalid_withdrawal_amount (some p.amount) = ok false := by
          cases r2 with
          | Err e =>
            simp only [core.result.Result.map_err,
              P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairTraceErrorV1,
              bind_ok] at hr3
            obtain ⟨_, _, hr3⟩ := I1.bind_returns _ _ _ hr3
            have he := Result.ok_injective hr3; subst r3
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            cases Result.ok_injective hcf2
          | Ok u =>
            cases u
            have hval' := invalid_withdrawal_amount_of_validate _ hr2
            exact hval'
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨cf3, _, h⟩ := I1.bind_returns _ _ _ h
        rcases cf3 with _ | res
        · obtain ⟨b0, hb0, h⟩ := I1.bind_returns _ _ _ h
          cases b0
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
            cases b1
            · exact ⟨hval, hb0, hb1⟩
            · simp only [↓reduceIte] at h; cases Result.ok_injective h
          · simp only [↓reduceIte] at h; cases Result.ok_injective h
        · rcases res with x | e; · cases x
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h
      · rcases res with x | e; · cases x
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h
    · rcases res with x | e; · cases x
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h
  · rcases res with x | e; · cases x
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at h; cases Result.ok_injective h

/-- Every compiled payment (`I3.CompileReturn32 payment compiled`) satisfies all four checks of
    `Pin3Con.ValidSemanticPublic`. -/
theorem valid_semantic_public_of_compile_return32 (platform : I1.PlatformWord64)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hopt64 : StdOptionEqU64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled) :
    Pin3Con.ValidSemanticPublic (PTOP.R2L.Compile.semanticView (I3.publicOf32 payment compiled)) := by
  have hfee_valid := (PTOP.R2L.Compile.compile_asset_live_canonical platform payment compiled returned).2.2
  have hfee_lt := fee_lt_of_validate_fee _ _ hfee_valid
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, h⟩ := returned
    obtain ⟨hpool, hdom⟩ := transfer_snapshot_matches p w ctx s compiled h
    obtain ⟨anchor, hf, _⟩ := I2.transfer_entry28 p w ctx s compiled h
    obtain ⟨records, op, val, _, _, hlate, hafter, hlive⟩ := I2.compile_late30 _ _ _ _ _ _ _ compiled hf
    refine ⟨?_, hfee_lt, hfee_valid, ?_⟩
    · unfold invalid_withdrawal_amount; rfl
    · apply validate_transition_of_late_append platform hmap hopt64 _ records op
      · change core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
          compiled.public_statement.live_snapshot.pool p.pool = ok false
        rw [hlive]; exact hpool
      · change core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
          compiled.public_statement.live_snapshot.deployment_domain p.deployment_domain = ok false
        rw [hlive]; exact hdom
      · change late_append records compiled.public_statement.live_snapshot op =
          ok (.Ok compiled.public_statement.candidate_afterstate)
        rw [hlive, hafter]; exact hlate
  | Withdrawal p =>
    obtain ⟨w, ctx, s, h⟩ := returned
    obtain ⟨hw_ok, hpool, hdom⟩ := withdrawal_valid_and_snapshot_matches p w ctx s compiled h
    obtain ⟨anchor, hf, _⟩ := I2.withdrawal_entry28 p w ctx s compiled h
    obtain ⟨records, op, val, _, _, hlate, hafter, hlive⟩ := I2.compile_late30 _ _ _ _ _ _ _ compiled hf
    refine ⟨hw_ok, hfee_lt, hfee_valid, ?_⟩
    apply validate_transition_of_late_append platform hmap hopt64 _ records op
    · change core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        compiled.public_statement.live_snapshot.pool p.pool = ok false
      rw [hlive]; exact hpool
    · change core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        compiled.public_statement.live_snapshot.deployment_domain p.deployment_domain = ok false
      rw [hlive]; exact hdom
    · change late_append records compiled.public_statement.live_snapshot op =
        ok (.Ok compiled.public_statement.candidate_afterstate)
      rw [hlive, hafter]; exact hlate

/-- Corollary: `Pin3Con.ValidPublic` holds for every compiled payment. -/
theorem valid_public_of_compile_return32 (platform : I1.PlatformWord64)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hopt64 : StdOptionEqU64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled) :
    Pin3Con.ValidPublic (I3.publicOf32 payment compiled) :=
  ⟨PTOP.R2L.Compile.semanticView (I3.publicOf32 payment compiled),
   PTOP.R2L.Compile.semantic_payment payment compiled,
   valid_semantic_public_of_compile_return32 platform hmap hopt64 payment compiled returned⟩

#print axioms fee_lt_of_validate_fee
#print axioms valid_semantic_public_of_compile_return32
#print axioms valid_public_of_compile_return32

end PTOP.R2L.X8
end
